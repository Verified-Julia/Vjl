# How it works

```
X.jl   --> Julia (parse, lower, infer) --> compiler/ --> Gen.X: IR, contracts, Claims
X.lean --> sandboxed Lean --> vjl-export --> vjl-check (kernel replay) --> verdict
```

Julia parses the program and infers its types. The compiler resolves every call to a
modelled primitive, a compiled method or a library contract, and generates a Lean module
whose `Claims` states the contracts against the interpreter in `lean/Vjl/Model/`. A proof
of `Claims` is compiled in a sandbox, exported as text, and replayed by the kernel against
the separately generated statement.

| Path | Contents |
| --- | --- |
| `bin/vjl`, `scripts/` | Command line, installer, `doctor`, tools that rename cases and hypotheses in proofs |
| `bin/vjl-lsp`, `lsp/` | Language server (untrusted) |
| `contracts/` | `VJLContracts`, the annotations as a light package for verified packages |
| `compiler/src/` | Julia to IR and contracts to Lean (trusted) |
| `lean/Vjl/Model/` | IR, interpreter, primitives, meaning of contracts (trusted) |
| `lean/VjlCheck.lean` | Kernel replay of exported proofs (trusted) |
| `lean/Vjl/Proof/` | Verification conditions, their soundness proof, tactics |
| `proofs/` | Shared mathematics for proofs, using Mathlib |
| `examples/` | Programs, contracts and proofs |
| `docs/` | Reference for contracts, proofs, packages and the editor |
| `test/` | `julia test/run.jl` runs the quick suite, `--full` everything |
