# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

include(joinpath(@__DIR__, "..", "..", "examples", "algorithms", "IsometryBacktrack.jl"))

using Random

const EXAMPLE = joinpath(@__DIR__, "..", "..", "examples", "algorithms", "IsometryBacktrack.jl")

rows(A::AbstractMatrix) = [Vector{Int64}(A[i, :]) for i in 1:size(A, 1)]
matrix(G, n) = Int64[G[i][j] for i in 1:n, j in 1:n]

function random_gram(rng, n, e)
    while true
        B = rand(rng, -e:e, n, n)
        G = rows(B * B')
        det(G, n) > 0 && return G
    end
end

function random_unimodular(rng, n, steps)
    V = Matrix{Int64}(I_n(n))
    for _ in 1:steps
        i, j = rand(rng, 1:n), rand(rng, 1:n)
        r = rand(rng, 1:4)
        if r == 1 && i != j
            V[i, :], V[j, :] = V[j, :], V[i, :]
        elseif r == 2
            V[i, :] = -V[i, :]
        elseif i != j
            V[i, :] += rand(rng, (-1, 1)) * V[j, :]
        end
    end
    return V
end

I_n(n) = [i == j ? 1 : 0 for i in 1:n, j in 1:n]

conjugate(V, G, n) = rows(V * matrix(G, n) * V')

function rows_reference(GL, GM, n)
    det(GL, n) == det(GM, n) || return false
    A = matrix(GM, n)
    b = maximum(GL[i][i] for i in 1:n)
    box = [Int64(Base.isqrt(div(b * det(delete(GM, j, j, n), n - 1), det(GM, n)))) for j in 1:n]
    wanted = Set(GL[i][i] for i in 1:n)
    cands = Tuple{Vector{Int64},Vector{Int64},Int64}[]
    for t in Iterators.product((-r:r for r in box)...)
        x = collect(Int64, t)
        xa = A * x
        q = x' * xa
        q in wanted && push!(cands, (x, xa, q))
    end
    chosen = Vector{Vector{Int64}}()
    function extend(i)
        i > n && return true
        for (x, xa, q) in cands
            q == GL[i][i] && all(k -> xa' * chosen[k] == GL[i][k], 1:i-1) || continue
            push!(chosen, x)
            extend(i + 1) && return true
            pop!(chosen)
        end
        return false
    end
    return extend(1)
end

function expected(GL, GM, n)
    n == 0 && return isometric(GL, GM, n), :spec
    R = radius(GL, GM, n)
    big(2R + 1)^(n * n) <= 200_000 && return isometric(GL, GM, n), :spec
    return rows_reference(GL, GM, n), :rows
end

contract(GL, GM, U, iso) =
    iso ? square(U, length(GL)) && transform(U, GM, length(GL)) == GL : length(U) == 0

function checked(ex)
    ex isa Expr || return ex
    if ex.head === :macrocall && ex.args[1] in (Symbol("@requires"), Symbol("@ensures"))
        return nothing
    end
    args = map(checked, ex.args)
    if ex.head === :call
        f = args[1]
        f === :+ && length(args) == 3 && return Expr(:call, :(Base.Checked.checked_add), args[2:end]...)
        f === :- && length(args) == 3 && return Expr(:call, :(Base.Checked.checked_sub), args[2:end]...)
        f === :- && length(args) == 2 && return Expr(:call, :(Base.Checked.checked_neg), args[2])
        f === :* && length(args) == 3 && return Expr(:call, :(Base.Checked.checked_mul), args[2:end]...)
        f === :div && return Expr(:call, :(Base.Checked.checked_div), args[2:end]...)
        f === :fld && return Expr(:call, :(Base.Checked.checked_fld), args[2:end]...)
    end
    return Expr(ex.head, args...)
end

function checked_module()
    M = Module(:CheckedIsometry)
    for st in Meta.parseall(read(EXAMPLE, String)).args
        st isa Expr && st.head === :function && Core.eval(M, checked(st))
    end
    return M
end

function edge_bound(n)
    c = 1
    while 2 * big(factorial(n))^2 * big(c + 1)^(2n + 1) <= typemax(Int64)
        c += 1
    end
    return c
end

function consistency()
    rng = MersenneTwister(20261124)
    failures = String[]
    counts = Dict{Symbol,Int}()
    note(k) = (counts[k] = get(counts, k, 0) + 1)
    pairs = Any[]
    for n in 1:4, _ in 1:(n <= 2 ? 40 : 25)
        GL = random_gram(rng, n, n <= 2 ? 2 : 1)
        push!(pairs, (GL, conjugate(random_unimodular(rng, n, 6), GL, n), true))
        push!(pairs, (GL, random_gram(rng, n, n <= 2 ? 2 : 1), nothing))
    end
    bydet = Dict{Tuple{Int,BigInt},Vector{Any}}()
    for n in 2:4, _ in 1:60
        G = random_gram(rng, n, 1)
        push!(get!(bydet, (n, det(G, n)), Any[]), G)
    end
    for (_, gs) in bydet, a in 1:length(gs)-1
        push!(pairs, (gs[a], gs[a + 1], nothing))
    end
    push!(pairs, ([[1, 0], [0, 6]], [[2, 0], [0, 3]], false))
    push!(pairs, ([[2, 1], [1, 2]], [[2, -1], [-1, 2]], true))
    push!(pairs, ([[2, 1], [1, 4]], [[2, -1], [-1, 4]], true))
    push!(pairs, ([[2, 1], [1, 3]], [[1, 0], [0, 5]], false))
    push!(pairs, ([[3, 1, 1], [1, 3, 1], [1, 1, 3]], [[3, -1, -1], [-1, 3, -1], [-1, -1, 3]], false))
    push!(pairs, (Vector{Vector{Int64}}(), Vector{Vector{Int64}}(), true))
    trapL = rows([i == j ? (i == 7 ? 1 : 2) : 0 for i in 1:7, j in 1:7])
    trapM = rows([i == j ? (i == 1 ? 3 : i == 7 ? 1 : 2) : ((i == 1 && 2 <= j <= 6) || (j == 1 && 2 <= i <= 6) ? 1 : 0)
                  for i in 1:7, j in 1:7])
    push!(pairs, (trapL, trapM, false))
    for (GL, GM, truth) in pairs
        n = length(GL)
        if !(gram_ok(GL, n) && gram_ok(GM, n))
            note(:skipped)
            continue
        end
        U = isometry_backtrack(GL, GM)
        flag = is_isometric_backtrack(GL, GM)
        want, how = n == 7 ? (det(GL, n) == det(GM, n), :det) : expected(GL, GM, n)
        note(how)
        found = n == 0 || !isempty(U)
        ok = flag == found && (want === nothing || want == found) && (truth === nothing || truth == found) &&
             (want === nothing || contract(GL, GM, U, want))
        found && !isempty(U) && (ok &= abs(det(U, n)) == 1)
        ok || push!(failures, "GL = $GL, GM = $GM: result $U, expected $want ($how), known $truth")
        note(found ? :isometric : :not_isometric)
    end
    C = checked_module()
    for n in 1:7
        c = edge_bound(n)
        A = [[i == j ? c : c - 1 for j in 1:n] for i in 1:n]
        S = [[i == j ? c : (-1)^(i + j) * (c - 1) for j in 1:n] for i in 1:n]
        D = [[i == j ? c : 0 for j in 1:n] for i in 1:n]
        for (GL, GM, truth) in ((A, S, true), (A, D, n == 1), (D, D, true))
            gram_ok(GL, n) && gram_ok(GM, n) || (push!(failures, "edge case n = $n, c = $c violates the precondition"); continue)
            U = try
                Base.invokelatest(Base.invokelatest(getglobal, C, :isometry_backtrack), GL, GM)
            catch e
                push!(failures, "edge case n = $n, c = $c: $(sprint(showerror, e))")
                continue
            end
            U == isometry_backtrack(GL, GM) && truth == !isempty(U) &&
                (!truth || transform(U, GM, n) == GL) ||
                push!(failures, "edge case n = $n, c = $c: result $U")
            note(:edge)
        end
    end
    summary = join(("$k $(counts[k])" for k in sort(collect(keys(counts)))), ", ")
    if !isempty(failures)
        foreach(f -> println("  isometry_backtrack: ", f), failures[1:min(end, 10)])
        error("isometry_backtrack disagrees with its specification in $(length(failures)) cases")
    end
    println("  isometry_backtrack.jl: consistent with the specification ($summary)")
end

consistency()

const CASES = Any[
    (isqrt, (0,)), (isqrt, (1,)), (isqrt, (2,)), (isqrt, (3,)), (isqrt, (4,)), (isqrt, (24,)),
    (isqrt, (25,)), (isqrt, (26,)), (isqrt, (999_999_999_999,)), (isqrt, (1_000_000_000_000,)),
    (isqrt, (-5,)),
    (bareiss, ([[2, 1], [1, 2]], 2)), (bareiss, ([[3, 1, 1], [1, 3, 1], [1, 1, 3]], 3)),
    (bareiss, ([[4, 2, 0], [2, 5, 1], [0, 1, 2]], 3)),
    (short_vectors, ([[2, 1], [1, 2]], 2, 2)), (short_vectors, ([[2, 1], [1, 3]], 2, 3)),
    (short_vectors, ([[1, 0], [0, 1]], 2, 2)), (short_vectors, ([[5]], 1, 20)),
    (isometry_backtrack, ([[2, 1], [1, 2]], [[2, -1], [-1, 2]])),
    (isometry_backtrack, ([[2, 1], [1, 3]], [[2, -1], [-1, 3]])),
    (isometry_backtrack, ([[1, 0], [0, 6]], [[2, 0], [0, 3]])),
    (isometry_backtrack, ([[3]], [[3]])), (isometry_backtrack, ([[3]], [[4]])),
    (isometry_backtrack, (Vector{Vector{Int64}}(), Vector{Vector{Int64}}())),
    (is_isometric_backtrack, ([[2, 1], [1, 2]], [[2, 0], [0, 2]])),
    (is_isometric_backtrack, ([[1, 0], [0, 2]], [[1, 0], [0, 2]])),
]
