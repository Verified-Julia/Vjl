# Inflate: a verified DEFLATE decoder

`inflate!(buf, nin)` decodes the raw DEFLATE stream (RFC 1951) held in `buf[1:nin]` and
writes the output after it. On success it returns the output length, which matches
`inflate_valid_size`, and the output bytes match `inflate_result` in [Spec.jl](Spec.jl).
On invalid input, or when the output does not fit, it returns `-1`. The contract assumes
`length(buf) < 2^56`. [VJL-GAPS.md](VJL-GAPS.md) lists what VJL made hard.

## Speed

Silesia corpus, raw deflate at zlib levels 1 and 6 and libdeflate level 12; MB/s of output
on one pinned core of a Ryzen 9 5950X, all decoders measured in the same run. libdeflate is
built from its current source; isa-l is built with nasm and called through `isal_inflate_stateless`.
This is the verified decoder as it currently stands, measured on 11 December 2026.

| | zlib | libdeflate | isa-l | vjl |
| --- | --- | --- | --- | --- |
| all 36 streams | 599 | 1464 | 1306 | 1374 |
| dickens, zlib -6 | 503 | 1461 | 1319 | 1564 |
| mozilla, zlib -6 | 529 | 1155 | 1059 | 1156 |
| mr, zlib -6 | 539 | 1409 | 1228 | 1377 |
| nci, zlib -6 | 1546 | 5343 | 4587 | 3521 |
| ooffice, zlib -6 | 367 | 819 | 770 | 900 |
| osdb, zlib -6 | 623 | 1513 | 1250 | 1111 |
| reymont, zlib -6 | 604 | 1975 | 1782 | 1942 |
| samba, zlib -6 | 759 | 2023 | 1725 | 1712 |
| sao, zlib -6 | 425 | 699 | 602 | 641 |
| webster, zlib -6 | 573 | 1789 | 1611 | 1635 |
| x-ray, zlib -6 | 336 | 657 | 600 | 696 |
| xml, zlib -6 | 1197 | 3891 | 3383 | 2965 |

vjl is 5% faster than isa-l and 2.3 times as fast as zlib over all streams, and 6% slower
than libdeflate. It is faster than libdeflate on dickens, ooffice and x-ray, and on mr and
reymont at libdeflate's level 12, and as fast on mozilla at zlib -6. It loses most on nci
and xml, whose long matches mostly need the two-lookup path, and on osdb and samba, which
are three quarters literals: a uniform entry spends about 38 instructions on a literal
where libdeflate spends about 10. Across the variants measured on this machine, the
fastest reached 97–98% of libdeflate, and the same build varied by 1–2% between runs.

## Specification

[Spec.jl](Spec.jl) is a state machine over bit positions. The state `h` is `-1` between
blocks, `-2` after the final block, and otherwise the header position of the current block.
Each step returns the next position, the next state, and what to emit: a literal, a match,
a stored copy, nothing, done, or an error. Huffman decoding follows the RFC literally: at
code length `n`, find the symbol whose canonical code equals the next `n` bits read most
significant bit first. Code-length rules follow zlib and puff. An incomplete code is allowed
only when every length is at most 1. The code-length code must be complete. End of block
must have a code. The spec agrees with zlib on 30k fuzzed streams, and the decoder agrees
with zlib on over a million.

Every spec function is total in VJL's syntactic sense, because a partial definition anywhere
makes the generated lemmas time out. Guarded indexing and literal divisors are total since
gap 5, so `inflate_byte` and `inflate_table` index under a guard. Header fields and extra
bits are read with the contract library's `lsb_bits(d, p, n)`, the `n` bits from position
`p` on, least significant first; `inflate_code_bits` reads a Huffman code from the same bits
most significant first. A step returns a named tuple `(next, block, kind, arg1, arg2)`, and
a decoded symbol is `(sym, len)`, so the spec reads `s.kind` and `t.len` instead of
positional fields.

## Proof structure

| File | Content |
| --- | --- |
| `Bits.lean` | the spec's `lsb_bits` as the library's `streamBits`, bit windows, u64 shift/or/and lemmas |
| `Huffman.lean` | the impl's canonical decoder `idec` equals the spec's `huff_decode` |
| `Tables.lean` | entry encodings, loop invariants for the table builders, bit-field lemmas |
| `Copy.lean` | the LZ77 list model `lzc`, equal to the spec's `inflate_repeat` |
| `Semantics.lean` | one spec step per decoded symbol; the relation `Rel` between decoder states |
| `ClSem.lean`, `ClSteps.lean` | the spec's code-length decoder, step by step; the `inflate_lens!` invariants |
| `DynSem.lean`, `DynSteps.lean` | the spec's code-length list and header fields, read from the bit window |
| `Steps.lean` | the decoder's bit window and one spec step per literal, length or failure |
| `Stored.lean`, `Top.lean` | stored blocks, and the steps of the top-level block loop: headers, block ends, failures |
| `Main.lean` | the fixed code lengths and the invariants of `inflate!`'s table setup loops |
| `Program.lean` | every helper's contract and loop invariant |
| `*P.lean`, `Refill.lean`, `Load.lean`, `Counts.lean`, `Sort.lean`, `Slow.lean`, `Misc.lean` | one module per function's obligations |
| `Accel.lean` | the fused entry `fuseU`, its form `fuseF` from the distance summaries `dd` and `ee`, invariants of the fast path's copy, table and run loops |
| `FastSem.lean` | what a fused entry means: one spec step for a literal, two for a fused match (`uni_entry`, `len_entry`), and the failure lemmas; bit-field normal forms for the entry fields |
| `DprepP.lean`, `FconstP.lean`, `FvalP.lean`, `LittabP.lean`, `LitcodeP.lean` | the one-pass literal and fused table builder; `LittabP` reuses the table builder's invariants and adds one: every slot of the fused table is `fuseF` of the literal table's current entry |
| `CopyUP.lean`, `UentP.lean`, `LentP.lean`, `RunP.lean`, `StepP.lean`, `FastP.lean` | obligations of the fast path's functions |

Status: every function is proved, including `inflate!` (`MainP.lean`), the table setup
`inflate_tables!` (`TablesP.lean`) and the fast path (`FastP.lean` and the modules it imports). [../Inflate.lean](../Inflate.lean) imports all proof
modules and proves `verified : Claims` with `vjl_verify`.

## What I learned

**Make the proof independent of Kraft's inequality.** The table builder writes a slot only
while it is still empty, and only for codes that fit in their length. Each slot then holds
the shortest matching code, which is exactly what the spec's first-match decode returns,
even for oversubscribed codes. The slow path cannot read a symbol of the wrong length
either: `code - first` stays nonnegative while no earlier length has matched
(`nohit_nonneg`). Neither proof needs prefix-freeness.

**Treat bits past the input as zeros.** The impl reads past the end of input as zero bits
instead of checking every read. The invariant `Rel` has two halves. While the position is
within the input, the current state yields the same final size and output as the initial
state. Once the position passes the end, the spec's answer is `-1`. Positions only grow, and
`inflate!` ends with a single position check. One checked branch per symbol becomes one
check per stream.

**Keep functions small enough for VJL.** Obligation count grows with paths through inlined
code. Moving the table lookup, the length/distance decode and the match copy into contracted
helpers cut the block loop from 323 obligations (105 s just to generate) to 70 (5 s).
Julia inlines the helpers, so speed did not change.

**Choose Julia forms that lower without branches.** Signed shift amounts branch on the sign.
Unsigned amounts (`0x08`, `(l & 63) % UInt8`) lower to one primitive. Masks (`& 0x1f`) and
shifts by constants become `%` and `/` by powers of two, which `lia` handles.

**State invariants in Lean, and keep what the loop forgets.** Facts from before a loop and
the entry values of reassigned scalars were lost at the loop head until gaps 7 and 8 were
fixed, so they went into the invariant structure, and the decoder's functions copy their
parameters into the locals that their loops reassign.

**Fetch hypotheses with `with_reducible assumption`.** Plain `assumption` and `‹_›`
unfold `IntTy.*.InRange` down to `2^63` literals and hit the recursion limit.

**Normalise bit operations first, then do arithmetic.** Each proof first rewrites every
`IntTy.*.wrap (BitOp.apply …)` into `/`, `%` and `2^k` with concrete `have` lemmas, then
lets `lia` finish. Order matters: once a shift has been rewritten, a mask lemma stated over
the unrewritten shift no longer matches.

**Pass tables as arguments the code ignores.** `inflate_lens!` decodes with a 7-bit table,
but its contract has to say which canonical code that table encodes, so the function also
takes `clsorted` and `clcount`, which it never reads (gap 9). The contract quantifies over
every length list `CL` the tables are canonical for, so the caller picks the spec's list.

**Split loops so each owns one spec function.** The dynamic header became three functions,
one per spec recursion: `inflate_clens!` for `inflate_cl_length`, `inflate_lens!` for
`inflate_cl_end` and `inflate_cl_value`, and `inflate_dynamic!` for `inflate_dyn_ok`. Each
loop invariant then needs only a single spec function's step lemmas.

**Fuzz before proving.** Each change was fuzzed against zlib first; that
caught a swapped code-length order, a 1-bit end-of-block case, and a spec that demanded
3 bits too many.

**Allocate scratch arrays in the function that uses them.** Obligation generation slows
sharply with the number of array parameters, because every pair needs an aliasing fact
(gap 18). `inflate!` and `inflate_tables!` once took 15 arrays, and generation timed out.
After the length arrays and code-length tables moved into `inflate_tables!` and
`inflate_dynamic!` as local `zeros(...)`, `inflate!` generates in 6 s. A local allocation is
also fresh, so it needs no aliasing proof at all.

**Say which statuses a helper returns.** A caller that tests `status < 0` must rule out a
positive status that would continue with garbage, so every status-returning contract
states `result = 0 ∨ result = -1` (gap 21).

**Reach unnamed values by unifying with the goal.** After two calls to the same helper the
first results once appeared only as `tab'✝` (gap 16); they are now named `tab'_1`, and new
proofs should use the names. Instead of naming them, fetch each fact with
a pattern that pins it down, such as `(by with_reducible assumption : _ = 0 → SymTabs _ _ _ 0
(Int.toNat 11) ∧ _)`, and apply it with `ok0 _ (by …) (by …)`, so that Lean fills in the
hidden variable from the type it expects. The entry value of a modified buffer is bound
the same way, through the loop-invariant hypothesis that mentions it (gap 19).

**Give a hot loop body helpers with contracts.** With both entry kinds inline,
`inflate_run!`'s goals exhausted 16 million heartbeats while their bit fields were being
normalised. As `@inline` helpers with contracts (`inflate_uent!`, `inflate_lent!`), the loop
generates its 53 obligations in 5 s and proves them in 9 s. Julia inlines the helpers;
speed did not change.

**Normalise in lemmas, not in the goal's context.** `simp only [...] at *` and `lia` over
a goal with dozens of hypotheses were the slow steps, and `lia` sometimes gave up. Each
normalisation is now a theorem (`lent_norm1`, `lent_norm2`, `u64_ent`) whose side
conditions are proved inside it, in a small context, and is applied with one `simp only`
pass per goal.

**Pick normal forms that need no facts about the data.** A shift amount
`(l + x + m) & 63` becomes `(l + x + m) % 64` for any nonnegative value. Only the goals
after the code-length checks remove the `% 64`, using the table facts. A lemma that
required `< 64` up front failed in every goal where the fact was not yet known, silently
inside `try`, and the failed `lia` attempts cost most of the time.

**Mind the names of tuple results.** The third component of a result named `res_2` prints
as `res_2.2.2.1`, which reads like a projection of `res`. Naming the components with
`vjl_spec f returns (...)` (gap 13) avoids the confusion.

**Give `vjl verify` the proof file.** `vjl verify X.jl` without a second argument tries an
automatically generated proof, and its errors then point into a `Proof.lean` that is not
the one in the example.

**Prove a second table through the first one's invariant.** The fused table is written in
the same loop as the literal table, slot by slot. Its invariant says only that every slot
of the fused table is `fuseF` of the literal table's current entry at that slot, which
holds after both tables are cleared and survives every write to the pair. It never
mentions canonical codes, so the literal table's proof carried over unchanged and the new
invariant took a few lemmas.

**A proof the elaborator accepts can still fail in the kernel.** VJL's automation proved
the bounds of `((i >> x) & 255) + 1` in `inflate_fval` with a term the kernel rejected
with "deep recursion detected", even with `maxRecDepth` at two million. The error names
only the theorem, so I found the step by cutting the script short with `all_goals sorry`
at different points. Starting from `vjl_vc` instead of `vjl_auto2` and proving the ten
goals by hand fixed it.

**Frames once dropped the facts about the parts of a returned tuple.** After
`x, islen, cf, lenf, lim, add, mask = inflate_fconst(e, l)`, the loop that follows saw the
seven variables without their values, so they are in the fill loop's invariant. Frames
keep such facts since gap 29.
