# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function act(table::Vector{Int64}, point::Int64)::Int64
  return getindex(table, point)
end

function compose_tables(left::Vector{Int64}, right::Vector{Int64})::Vector{Int64}
  result = copy(right)
  n = length(right)
  i = 0
  while i < n
    i = i + 1
    result[i] = left[right[i]]
  end
  return result
end

function invert_table(table::Vector{Int64})::Vector{Int64}
  result = copy(table)
  n = length(table)
  i = 0
  while i < n
    i = i + 1
    result[table[i]] = i
  end
  return result
end

function sift_insert(table::Vector{Vector{Int64}}, n::Int64, g::Vector{Int64})::Bool
  h = g
  offset = 0
  i = 0
  while i < n
    i = i + 1
    j = h[i]
    if i < j
      slot = offset + j
      t = table[slot]
      if length(t) == 0
        table[slot] = h
        return true
      end
      h = compose_tables(invert_table(t), h)
    end
    offset = offset + n
  end
  return false
end

function sims_table(generators::Vector{Vector{Int64}}, n::Int64)::Vector{Vector{Int64}}
  sentinel = Vector{Int64}()
  table = Vector{Vector{Int64}}()
  size = 0
  i = 0
  while i < n
    i = i + 1
    j = 0
    while j < n
      j = j + 1
      push!(table, sentinel)
      size = size + 1
    end
  end
  k = 0
  while k < length(generators)
    k = k + 1
    sift_insert(table, n, generators[k])
  end
  changed = true
  while changed
    changed = false
    a = 0
    while a < size
      a = a + 1
      left = table[a]
      if 0 < length(left)
        b = 0
        while b < size
          b = b + 1
          right = table[b]
          if 0 < length(right)
            if sift_insert(table, n, compose_tables(left, right))
              changed = true
            end
          end
        end
      end
    end
  end
  return table
end

function schreier_sims(generators::Vector{Vector{Int64}}, n::Int64)::Vector{Vector{Int64}}
  table = sims_table(generators, n)
  size = length(table)
  strong = Vector{Vector{Int64}}()
  c = 0
  while c < size
    c = c + 1
    if 0 < length(table[c])
      push!(strong, table[c])
    end
  end
  return strong
end

function contains(generators::Vector{Vector{Int64}}, n::Int64, g::Vector{Int64})::Bool
  table = sims_table(generators, n)
  h = g
  offset = 0
  i = 0
  while i < n
    i = i + 1
    j = h[i]
    if i < j
      t = table[offset + j]
      if length(t) == 0
        return false
      end
      h = compose_tables(invert_table(t), h)
    end
    offset = offset + n
  end
  return true
end

function group_order(generators::Vector{Vector{Int64}}, n::Int64)::BigInt
  table = sims_table(generators, n)
  order = big(1)
  offset = 0
  i = 0
  while i < n
    i = i + 1
    count = 1
    j = 0
    while j < n
      j = j + 1
      if 0 < length(table[offset + j])
        count = count + 1
      end
    end
    order = order * big(count)
    offset = offset + n
  end
  return order
end

function base_points(generators::Vector{Vector{Int64}}, n::Int64)::Vector{Int64}
  table = sims_table(generators, n)
  base = Vector{Int64}()
  offset = 0
  i = 0
  while i < n
    i = i + 1
    moved = false
    j = 0
    while j < n
      j = j + 1
      if 0 < length(table[offset + j])
        moved = true
      end
    end
    if moved
      push!(base, i)
    end
    offset = offset + n
  end
  return base
end
const ID3 = [1, 2, 3]
const SWAP = [2, 1, 3]
const CYCLE = [2, 3, 1]
const CYCLE4 = [2, 3, 4, 1]
const SWAP4 = [2, 1, 3, 4]
gens(xs...) = [copy(x) for x in xs]
const CASES = Any[
    (compose_tables, (copy(SWAP), copy(CYCLE))), (invert_table, (copy(CYCLE),)),
    (act, (copy(CYCLE), 2)), (act, (copy(CYCLE), 4)),
    (group_order, (gens(SWAP, CYCLE), 3)), (group_order, (gens(CYCLE), 3)),
    (group_order, (gens(ID3), 3)), (group_order, (gens(CYCLE4, SWAP4), 4)),
    (group_order, (Vector{Vector{Int64}}(), 3)),
    (schreier_sims, (gens(SWAP, CYCLE), 3)), (schreier_sims, (gens(CYCLE4), 4)),
    (base_points, (gens(CYCLE4, SWAP4), 4)), (base_points, (gens(SWAP), 3)),
    (contains, (gens(CYCLE), 3, copy(SWAP))), (contains, (gens(CYCLE), 3, [3, 1, 2])),
    (contains, (gens(CYCLE4, SWAP4), 4, [4, 3, 2, 1])), (sims_table, (gens(SWAP), 2)),
]
