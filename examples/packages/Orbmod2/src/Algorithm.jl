# Not AGPL-3.0: this file is derived from upstream/OrbitsMod2.jl, a Hecke.jl file at commit 221d6cb4b09b4a09ec470704a9d5ad808402991f.
# The notice below is that file's notice and governs the code derived from it. See upstream/NOTICE.
# The function orbmod2 and dependencies were ported by and AI from the Pari/GP code of Gaëtan Chenevier and Olivier Taïbi, 2026:
# https://olitb.net/pro/uni29/
# The functionality to compute orbits and stabilizers of subspaces was added in cooperation with AI assistants (Glaude Opus 4.8, GPT 5.4), 2026.
# Simon Brandhorst takes responsibility for correctness.
#
# Copyright (C) 2026 Simon Brandhorst, Gaëtan Chenevier and Olivier Taïbi, 2026
# Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted, provided that the above copyright notice and this permission notice appear in all copies.
#
# THE SOFTWARE IS PROVIDED “AS IS” AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.


_mod2_bit(::Type{T}, x::Integer) where {T <: Unsigned} = isodd(x) ? one(T) : zero(T)
_mod2_bit(::Type{T}, x::ZZRingElem) where {T <: Unsigned} = is_odd(x) ? one(T) : zero(T)
_mod2_bit(::Type{T}, x::FqFieldElem) where {T <: Unsigned} = iszero(x) ? zero(T) : one(T)

# Inputs: T is the packed word type, gens is a nonempty vector of n x n matrices.
function _pack_linear_generators_mod2(::Type{T}, gens::Vector) where {T <: Unsigned}
  isempty(gens) && throw(ArgumentError("at least one generator is required"))
  n = nrows(gens[1])
  ncols(gens[1]) != n && throw(ArgumentError("generators must be square matrices"))
  maxdim = 8 * sizeof(T) - 1
  n > maxdim && throw(ArgumentError("dimension > $maxdim not implemented for $T"))
  packed = Vector{T}(undef, n * length(gens))
  pos = 1
  for g in gens
    nrows(g) == n && ncols(g) == n || throw(ArgumentError("generators must have common size"))
    # Pack each column as a bit vector so row-action becomes bit operations.
    @inbounds for j in 1:n
      x = zero(T)
      for i in 1:n
        x |= _mod2_bit(T, g[i, j]) << (i - 1)
      end
      packed[pos] = x
      pos += 1
    end
  end
  return packed, n
end

@inline _parity_popcnt_mod2(x::T) where {T <: Unsigned} = isodd(count_ones(x)) ? one(T) : zero(T)

# Inputs: M is packed column data, offset selects one generator block, x is a packed row vector, n is the dimension.
function _matact_mod2(M::Vector{T}, offset::Int, x::T, n::Int) where {T <: Unsigned}
  res = zero(T)
  @inbounds for i in 0:(n - 1)
    res |= _parity_popcnt_mod2(M[offset + i] & x) << i
  end
  return res
end

function _is_new_mod2!(x::T, seen::Vector{T}, chunk_shift::Int, chunk_mask::T) where {T <: Unsigned}
  @modifies seen
  @requires chunk_shift == 6 && chunk_mask == UInt64(63) && big(x) < 64 * big(length(seen))
  @ensures result == !orb_marked(old(seen), big(x))
  @ensures orb_inserts(old(seen), seen, big(x))
  # Chunked bitset membership test/update for x.
  i = Int(x >> chunk_shift) + 1
  b = one(T) << (x & chunk_mask)
  @inbounds if !iszero(seen[i] & b)
    return false
  end
  @inbounds seen[i] |= b
  return true
end

# Inputs: x is the current scan position; seen is the visited bitset split into chunks.
function _find_next_after_mod2!(x::T, seen::Vector{T}, chunk_shift::Int, chunk_mask::T) where {T <: Unsigned}
  @modifies seen
  @requires chunk_shift == 6 && chunk_mask == UInt64(63) && big(x) < 64 * big(length(seen)) &&
            all(z -> orb_marked(seen, z), big(0):big(x)) &&
            any(z -> !orb_marked(seen, z), big(x)+1:min(64*big(length(seen))-1, big(typemax(UInt64))))
  @ensures big(x) < big(result) < 64 * big(length(seen))
  @ensures !orb_marked(old(seen), big(result)) &&
           all(z -> orb_marked(old(seen), z), big(0):big(result)-1)
  @ensures orb_inserts(old(seen), seen, big(result))
  i = Int(x >> chunk_shift) + 1
  # Skip chunks that are fully marked, then locate first zero bit in the next chunk.
  @inbounds while seen[i] == typemax(T)
    i += 1
  end
  y = @inbounds seen[i]
  v = T(i - 1) << chunk_shift
  v += trailing_ones(y)
  xnew = T(v)
  @inbounds seen[Int(xnew >> chunk_shift) + 1] |= one(T) << (xnew & chunk_mask)
  return xnew
end

# Inputs: seen is the visited bitset; n and chunk_shift define the expected full pattern.
function _check_seen_mod2(seen::Vector{T}, n::Int, chunk_shift::Int) where {T <: Unsigned}
  @requires chunk_shift == 6 && 0 <= n <= 63 && big(length(seen)) == big(2)^max(n-6, 0) &&
            orb_complete(seen, n)
  @ensures orb_complete(seen, n)
  if n < chunk_shift
    expected = (one(T) << (1 << n)) - one(T)
    seen[1] == expected || error("not finished")
    return
  end
  for x in seen
    x == typemax(T) || error("not finished")
  end
end

@doc raw"""
    orbmod2([T::Type{<:Unsigned},] gens::Vector)

Compute the orbits of the right linear action of `gens` on `F_2^n`
(row vectors, `v -> v * g`, entries reduced modulo `2`).

# Input
- `T`: optional unsigned word type (`UInt16`, `UInt32`, `UInt64`, ...),
  default is `UInt64`.
- `gens`: a nonempty vector of square `n×n` matrices with entries interpreted modulo `2`.
  All matrices must have the same size, and `n <= 8*sizeof(T)-1`.
  Each generator must be invertible modulo two. A singular generator raises `ArgumentError`.
  The visited bitset must fit in Julia's array address space.

# Output
Return a vector of pairs `(len, rep)` of type `Tuple{T, T}`.
Each pair describes one orbit:
- `len`: orbit length,
- `rep`: orbit representative encoded as a bit vector in `T`
  (bit `i-1` is the `i`-th coordinate in `F_2`).
"""
function orbmod2(::Type{T}, gens::Vector) where {T <: Unsigned}
  @requires orbit_input(gens)
  @ensures orbit_partition(gens, result)
  packed, n = _pack_linear_generators_mod2(T, gens)
  ngens = length(gens)
  # if T = Uint32, then chunk_shift = 5, chunk_mask = 31 = in binary: 0...011111
  chunk_shift = trailing_zeros(8 * sizeof(T))  #
  chunk_mask = T((8 * sizeof(T)) - 1)  #
  # Split the state space into word-sized chunks: `x >> chunk_shift` gives the
  # chunk index in `seen`, and `x & chunk_mask` gives the bit position inside
  # that chunk.
  chunks = UInt128(1) << max(n - chunk_shift, 0)
  chunks <= typemax(Int) ÷ sizeof(T) || throw(ArgumentError("visited bitset exceeds addressable size"))
  seen = zeros(T, Int(chunks))
  todo = T[]
  seen[1] = one(T)
  seen_cnt = UInt128(1)
  total = UInt128(1) << n
  next = zero(T)
  orb_len = one(T)
  res = Tuple{T, T}[]
  while true
    if !isempty(todo)
      x = pop!(todo)
      @inbounds for i in 0:(ngens - 1)
        y = _matact_mod2(packed, i * n + 1, x, n)
        iszero(y) && throw(ArgumentError("generator is singular modulo 2"))
        if _is_new_mod2!(y, seen, chunk_shift, chunk_mask)
          push!(todo, y)
          seen_cnt += 1
          orb_len += 1
        end
      end
    else
      # Finished one orbit: record its size and representative.
      push!(res, (orb_len, next))
      if seen_cnt == total
        _check_seen_mod2(seen, n, chunk_shift)
        break
      end
      next = _find_next_after_mod2!(next, seen, chunk_shift, chunk_mask)
      seen_cnt += 1
      push!(todo, next)
      orb_len = one(T)
    end
  end
  return res
end
orbmod2(gens::Vector) = orbmod2(UInt64, gens)
