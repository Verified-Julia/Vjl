# Iterator type: partitions of n into k parts with values in v and every value
# occurring according to the multiplicities in mu
struct PartitionsFixedNumPartsAndValues{T<:IntegerUnion}
  n::T
  k::Int
  v::Vector{T}
  mu::Vector{Int}

  function PartitionsFixedNumPartsAndValues(n::T, k::Int, v::Vector{T}, mu::Vector{Int}) where {T <: IntegerUnion}
    @req n >= 0 "n >= 0 required"
    @req k >= 0 "k >= 0 required"
    @req length(mu) == length(v) "mu and v should have the same length"

    # The search in `iterate` relies on this
    @req all([v[i] < v[i + 1] for i in 1:length(v) - 1]) "v must be strictly increasing"

    # Partitions have no zero parts
    @req all(>(0), v) "Entries of v must be positive"

    # For safety
    @req all(>(0), mu) "Entries of mu must be positive"
    return new{T}(n, k, v, mu)
  end
end

# Internal type: state of the iterator, a backtracking search over the
# multiplicities of the values. `W` is the type of the sums, see `_sum_type`.
mutable struct PartitionsFixedNumPartsAndValuesState{T<:IntegerUnion, W<:IntegerUnion}
  x::Vector{T}      # current partition, x[1:k - t] is set
  w::Vector{W}      # the values as W
  lev::Vector{Int}  # stack of the indices l of the values in use
  cnt::Vector{Int}  # cnt[d] = multiplicity of v[lev[d]]
  depth::Int
  t::Int            # number of parts still to choose
  s::W              # sum of the parts still to choose
  C::Vector{Int}    # C[l] = number of parts available with values in v[1:l - 1]
  sums::Vector{W}   # sums[l] = sum of these parts
  minsums::Vector{W}
  capped::Int       # first level on which some maxsum exceeds typemax(W), or r + 1
end
