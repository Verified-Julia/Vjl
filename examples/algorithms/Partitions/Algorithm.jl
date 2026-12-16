# Not AGPL-3.0: this file transcribes Oscar.jl pull request 6526, which is licensed under GPL-3.0-or-later. See upstream/NOTICE and ../README.md.

function _sum_type(::Type{T}) where T
  isconcretetype(T) || return ZZRingElem
  W = promote_type(T, Int)
  return W <: Unsigned ? widen(signed(W)) : W
end

function _add_capped(x::W, y) where W
  W <: Base.BitInteger || return x + y
  s, overflow = Base.Checked.add_with_overflow(x, W(y))
  return overflow ? typemax(W) : s
end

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

@inline function _max_sum(C::Vector{Int}, w::Vector{W}, sums::Vector{W}, capped::Int, l::Int, t::Int) where W
  @inbounds begin
    t == 0 && return zero(W)
    l >= capped && return @noinline _max_sum_capped(C, w, l, t, W)
    rest = C[l + 1] - t
    p = _search_down(C, rest, l)
    return sums[l + 1] - sums[p + 1] + (C[p + 1] - rest) * w[p]
  end
end

function _capacities!(C::Vector{Int}, sums::Vector{W}, n::T, k::Int, v::Vector{T}, w::Vector{W}, mu::Vector{Int}, r::Int) where {T, W}
  for l in 1:r
    c = min(mu[l], k)
    q = div(n, v[l])
    if q < c
      c = Int(q)
    end
    C[l + 1] = C[l] + c
    sums[l + 1] = sums[l] + c * w[l]
  end
  return nothing
end

function _capped_level(C::Vector{Int}, w::Vector{W}, r::Int, k::Int, M::U) where {W, U}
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
  return capped
end

function _minsums!(minsums::Vector{W}, C::Vector{Int}, w::Vector{W}, k::Int) where W
  minsums[1] = zero(W)
  l = 1
  for t in 1:k
    while C[l + 1] < t
      l += 1
    end
    minsums[t + 1] = _add_capped(minsums[t], w[l])
  end
  return nothing
end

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

function _descend!(x::Vector{T}, w::Vector{W}, lev::Vector{Int}, cnt::Vector{Int}, depth::Int, t::Int, s::W,
                   C::Vector{Int}, sums::Vector{W}, minsums::Vector{W}, capped::Int, v::Vector{T}, top::Int) where {T, W}
  @inbounds begin
    k = length(x)
    found = true
    while t > 0
      l = _search_down(w, s - minsums[t], top)
      if l == 0
        found = false
        break
      end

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

      if s - a * w[l] > _max_sum(C, w, sums, capped, l - 1, t - a)
        found = false
        break
      end

      depth += 1
      lev[depth] = l
      cnt[depth] = a
      for i in k - t + 1:k - t + a
        x[i] = v[l]
      end
      t -= a
      s -= a * w[l]
      top = l - 1
    end
    return found, depth, t, s
  end
end

function _next!(x::Vector{T}, w::Vector{W}, lev::Vector{Int}, cnt::Vector{Int}, depth::Int, t::Int, s::W,
                C::Vector{Int}, sums::Vector{W}, minsums::Vector{W}, capped::Int, v::Vector{T}) where {T, W}
  @inbounds begin
    while depth > 0
      d = depth
      l = lev[d]
      c = cnt[d] - 1
      t = t + 1
      s = s + w[l]

      if t > C[l] || s > _max_sum(C, w, sums, capped, l - 1, t)
        t = t + c
        s = s + c * w[l]
        depth = d - 1
        continue
      end

      if c == 0
        depth = d - 1
      else
        cnt[d] = c
      end
      found, depth, t, s = _descend!(x, w, lev, cnt, depth, t, s, C, sums, minsums, capped, v, l - 1)
      found && return true, depth, t, s
    end
    return false, depth, t, s
  end
end

function _same(x::Vector{T}, p::Vector{T}) where T
  length(x) == length(p) || return false
  i = 0
  while i < length(x)
    i += 1
    x[i] == p[i] || return false
  end
  return true
end

function _in_partitions!(p::Vector{T}, x::Vector{T}, w::Vector{W}, lev::Vector{Int}, cnt::Vector{Int}, n::W, C::Vector{Int},
                         sums::Vector{W}, minsums::Vector{W}, capped::Int, v::Vector{T}) where {T, W}
  k = length(x)
  found, depth, t, s = @inbounds _descend!(x, w, lev, cnt, 0, k, n, C, sums, minsums, capped, v, length(C) - 1)
  if !found
    found, depth, t, s = _next!(x, w, lev, cnt, depth, t, s, C, sums, minsums, capped, v)
  end
  while found
    _same(x, p) && return true
    found, depth, t, s = _next!(x, w, lev, cnt, depth, t, s, C, sums, minsums, capped, v)
  end
  return false
end

function _in_partitions(p::Vector{T}, n::T, k::Int, v::Vector{T}, mu::Vector{Int}) where T
  W = _sum_type(T)

  r = searchsortedlast(v, n)
  w = v
  C = zeros(Int, r + 1)
  sums = zeros(W, r + 1)
  _capacities!(C, sums, n, k, v, w, mu, r)
  k > C[end] && return false
  k == 0 && !iszero(n) && return false

  U = W <: Base.BitInteger ? widen(W) : W
  M = _max_sum_capped(C, w, r, k, U)
  M < n && return false

  capped = _capped_level(C, w, r, k, M)

  minsums = Vector{W}(undef, k + 1)
  _minsums!(minsums, C, w, k)

  x = Vector{T}(undef, k)
  d = min(k, r)
  lev = zeros(Int, d)
  cnt = zeros(Int, d)
  return _in_partitions!(p, x, w, lev, cnt, W(n), C, sums, minsums, capped, v)
end
