# Backtracking search over the multiplicities of the values
#
# Notation. a[l] is the number of parts equal to v[l]. The search fixes
# a[r], a[r - 1], ..., a[1] in this order. A state is the number t and the
# sum s of the parts still to choose, from the values v[1:l]. At most
# c[j] = min(mu[j], k, div(n, v[j])) copies of v[j] are available; no
# partition uses more. C[l] and sums[l] count and add up the available parts
# with values in v[1:l - 1].
#
# Order. Each a[l] runs from its largest admissible value down, while the
# levels above l stay fixed. So every multiplicity vector is visited at most
# once, in lexicographically decreasing order of (a[r], ..., a[1]), which is
# the lexicographically decreasing order of the partitions.
#
# Pruning. Let minsum(t) be the sum of the t smallest available parts and
# maxsum(l, t) the sum of the t largest ones with values in v[1:l]. For
# t <= C[l + 1] the t smallest parts lie in v[1:l], so minsum needs no l.
# A state has a completion only if
#
#   (B)  t <= C[l + 1]  and  minsum(t) <= s <= maxsum(l, t).
#
# The converse fails, as the sums of t parts need not form an interval, so the
# search can run into dead ends. Avoiding them is hard in general: with all
# mu[j] = 1, deciding whether there is any partition is subset sum with exactly
# k terms, which is NP-complete when k is part of the input.
#
# Three facts let the search skip ranges of multiplicities:
#
#   (L)  If a completion uses v[l], then v[l] <= s - minsum(t - 1), as its
#        other t - 1 parts sum to at least minsum(t - 1). So a = 0 on all
#        levels above the largest such l.
#   (M1) Using a copies of v[l] leaves t - a parts with sum s - a*v[l] for
#        v[1:l - 1]. For t - a <= C[l], s - a*v[l] - minsum(t - a) strictly
#        decreases in a: a step subtracts v[l] and adds back a part of at
#        most v[l - 1] < v[l]. So the a satisfying the lower bound of (B) form
#        an interval starting at the smallest a allowed by capacity.
#   (M2) Likewise, maxsum(l - 1, t - a) - (s - a*v[l]) strictly increases in
#        a. So if the upper bound of (B) fails for some a, it fails for all
#        smaller a, including a = 0.
#
# Every cut below follows from (B), (L), (M1) or (M2), so no partition is
# lost. When t reaches 0, (B) forces s = 0, so x is a partition of n.
#
# Algorithm "partb" in [RJ76] solves the same problem, but its bounds ignore
# the multiplicities and it misses partitions, see
# https://github.com/oscar-system/Oscar.jl/issues/6498

# The type of the sums in the search: signed, as differences can be negative,
# and wider than an unsigned T, as W - T would promote to an unsigned type.
# An abstract T can hold values of any size.
function _sum_type(::Type{T}) where T
  isconcretetype(T) || return ZZRingElem
  W = promote_type(T, Int)
  return W <: Unsigned ? widen(signed(W)) : W
end

# Capping at typemax(W) >= n
#
# The search tests y > maxsum(l, t) only for y <= n, and y < minsum(t) and
# w[i] <= s - minsum(t) only for y < n and w[i] > 0. So minsum and maxsum may be
# capped at typemax(W) without changing any outcome.

# x + y for 0 <= x and 0 <= y <= typemax(W), capped at typemax(W)
function _add_capped(x::W, y) where W
  W <: Base.BitInteger || return x + y
  s, overflow = Base.Checked.add_with_overflow(x, W(y))
  return overflow ? typemax(W) : s
end

# maxsum(l, t) as a U, capped, summing the available parts from w[l] downwards
function _max_sum_capped(C::Vector{Int}, w::Vector, l::Int, t::Int, ::Type{U}) where U
  m = zero(U)
  while t > 0
    c = min(C[l + 1] - C[l], t)
    m = _add_capped(m, c * w[l])
    t -= c
    l -= 1
  end
  return m
end

# maxsum(l, t) for 0 <= t <= min(k, C[l + 1]): all available parts with values
# in w[p + 1:l] and the rest from w[p], capped. Below level st.capped, every
# maxsum fits into W, so the wrapped differences of the prefix sums are exact.
@inline function _max_sum(st::PartitionsFixedNumPartsAndValuesState{T, W}, l::Int, t::Int) where {T, W}
  @inbounds begin
    C = st.C
    w = st.w
    sums = st.sums
    t == 0 && return zero(W)
    l >= st.capped && return @noinline _max_sum_capped(C, w, l, t, W)
    rest = C[l + 1] - t
    p = _search_down(C, rest, l)
    return sums[l + 1] - sums[p + 1] + (C[p + 1] - rest) * w[p]
  end
end

# Return `nothing` if there are obviously no partitions
function _initial_state(P::PartitionsFixedNumPartsAndValues{T}) where T
  n = base(P)
  k = parts(P)
  v = values(P)
  mu = multiplicities(P)
  W = _sum_type(T)

  # The search computes with w, the values as W, as the values of an abstract T
  # can be of a type narrower than n. Values above n never occur. Capping at
  # div(n, v[l]) keeps every product c * w[l] at most n. The prefix sums may
  # wrap around.
  r = searchsortedlast(v, n)
  w = T === W ? v : W[v[l] for l in 1:r]
  C = zeros(Int, r + 1)
  sums = zeros(W, r + 1)
  for l in 1:r
    c = min(mu[l], k)
    q = div(n, v[l])
    if q < c
      c = Int(q)
    end
    C[l + 1] = C[l] + c
    sums[l + 1] = sums[l] + c * w[l]
  end
  k > C[end] && return nothing
  k == 0 && !iszero(n) && return nothing

  # maxsum(r, k) bounds every maxsum and minsum. Computing it in a wider type
  # tells whether it exceeds typemax(W).
  U = W <: Base.BitInteger ? widen(W) : W
  M = _max_sum_capped(C, w, r, k, U)
  M < n && return nothing

  # The largest maxsum on level l, maxsum(l, min(k, C[l + 1])), increases with
  # l. Find the first level where it exceeds typemax(W), by bisection.
  capped = r + 1
  if W <: Base.BitInteger && M > typemax(W)
    lo = 0
    capped = r
    while capped - lo > 1
      mid = (lo + capped) >> 1
      if _max_sum_capped(C, w, mid, min(k, C[mid + 1]), U) > typemax(W)
        capped = mid
      else
        lo = mid
      end
    end
  end

  # minsums[t + 1] = minsum(t), capped
  minsums = Vector{W}(undef, k + 1)
  minsums[1] = zero(W)
  l = 1
  for t in 1:k
    while C[l + 1] < t
      l += 1
    end
    minsums[t + 1] = _add_capped(minsums[t], w[l])
  end

  # Not zeros(T, k), as zero(T) need not exist, e.g. for T = Union{Int8, UInt8}
  x = Vector{T}(undef, k)
  d = min(k, r)
  return PartitionsFixedNumPartsAndValuesState{T, W}(x, w, zeros(Int, d), zeros(Int, d), 0, k, W(n), C, sums, minsums, capped)
end

# Return the largest i <= hi with a[i] <= y, or 0 if there is none, for sorted a.
# Gallop downwards from hi, as the result is typically close to hi.
function _search_down(a::Vector, y, hi::Int)
  @inbounds begin
    hi == 0 && return 0
    a[hi] <= y && return hi
    step = 1
    lo = hi - 1
    while lo >= 1 && a[lo] > y
      hi = lo
      step *= 2
      lo = hi - step
    end
    lo = max(lo, 0)

    # a[lo] <= y < a[hi], reading a[0] as -Inf
    while hi - lo > 1
      mid = (lo + hi) >> 1
      if a[mid] <= y
        lo = mid
      else
        hi = mid
      end
    end
    return lo
  end
end

# Fill the remaining parts with values in v[1:top], each as often as possible.
# Return false at a dead end. The levels pushed so far then stay on the stack,
# with st.t parts of sum st.s left to fill, and `_next!` backtracks from there.
# The arithmetic uses st.w, the output v.
function _descend!(st::PartitionsFixedNumPartsAndValuesState, v::Vector, top::Int)
  @inbounds begin
    x = st.x
    w = st.w
    C = st.C
    minsums = st.minsums
    k = length(x)
    t = st.t
    s = st.s
    found = true
    while t > 0
      # The largest l allowed by (L); no l means no completion
      l = _search_down(w, s - minsums[t], top)
      if l == 0
        found = false
        break
      end

      # The largest a satisfying the lower bound of (B), by bisection, valid
      # by (M1). An a below lo leaves more than C[l] parts for v[1:l - 1].
      # lo = 1 passes by the choice of l, so a cut here has lo > 1, hence
      # t > C[l], and a = 0 fails as well.
      lo = max(1, t - C[l])
      hi = min(C[l + 1] - C[l], t)
      if lo > hi || s - lo * w[l] < minsums[t - lo + 1]
        found = false
        break
      end
      if s - hi * w[l] >= minsums[t - hi + 1]
        lo = hi
      end
      while lo < hi
        mid = (lo + hi + 1) >> 1
        if s - mid * w[l] >= minsums[t - mid + 1]
          lo = mid
        else
          hi = mid - 1
        end
      end
      a = lo

      # Upper bound of (B); if it fails for this a, it fails for all smaller
      # a by (M2), and larger a fail the lower bound
      if s - a * w[l] > _max_sum(st, l - 1, t - a)
        found = false
        break
      end

      st.depth += 1
      st.lev[st.depth] = l
      st.cnt[st.depth] = a
      for i in k - t + 1:k - t + a
        x[i] = v[l]
      end
      t -= a
      s -= a * w[l]
      top = l - 1
    end
    st.t = t
    st.s = s
    return found
  end
end

# Move to the next partition by using the last value on the stack once less.
# Return false if there is none.
function _next!(st::PartitionsFixedNumPartsAndValuesState, v::Vector)
  @inbounds begin
    w = st.w
    while st.depth > 0
      d = st.depth
      l = st.lev[d]
      c = st.cnt[d] - 1
      t = st.t + 1
      s = st.s + w[l]

      # c copies of v[l]. The lower bound of (B) held for c + 1, so it holds
      # by (M1). If capacity or the upper bound fails, it fails for all
      # smaller c by (M2), so level l is done.
      if t > st.C[l] || s > _max_sum(st, l - 1, t)
        st.t = t + c
        st.s = s + c * w[l]
        st.depth = d - 1
        continue
      end

      # c = 0 removes v[l] from the stack; the search continues below it
      st.t = t
      st.s = s
      if c == 0
        st.depth = d - 1
      else
        st.cnt[d] = c
      end
      _descend!(st, v, l - 1) && return true
    end
    return false
  end
end

function iterate(P::PartitionsFixedNumPartsAndValues{T}, st::Union{Nothing, PartitionsFixedNumPartsAndValuesState{T}} = nothing) where T
  v = values(P)
  if isnothing(st)
    st = _initial_state(P)
    isnothing(st) && return nothing
    found = _descend!(st, v, length(st.C) - 1) || _next!(st, v)
  else
    found = _next!(st, v)
  end
  found || return nothing
  return partition(copy(st.x), check = false), st
end
