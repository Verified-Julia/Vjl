# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec function fact(n::Int64)
    @decreases n
    return n <= 0 ? big(1) : n * fact(n - 1)
end

@spec delete(A::Vector{Vector{Int64}}, i::Int64, j::Int64, n::Int64) =
    [[A[p < i ? p : p + 1][q < j ? q : q + 1] for q in 1:n-1] for p in 1:n-1]

@spec function det(A::Vector{Vector{Int64}}, n::Int64)
    @decreases n
    return n <= 0 ? big(1) : sum((-1)^(j + 1) * A[1][j] * det(delete(A, 1, j, n), n - 1) for j in 1:n)
end

@spec leading(A::Vector{Vector{Int64}}, k::Int64) = [A[p][1:k] for p in 1:k]

@spec square(A::Vector{Vector{Int64}}, n::Int64) =
    length(A) == n && all(r -> length(r) == n, A)

@spec symmetric(A::Vector{Vector{Int64}}, n::Int64) =
    all(i -> all(j -> A[i][j] == A[j][i], 1:n), 1:n)

@spec positive_definite(A::Vector{Vector{Int64}}, n::Int64) =
    all(k -> det(leading(A, k), k) > 0, 1:n)

@spec small(A::Vector{Vector{Int64}}, n::Int64) =
    all(i -> all(j -> 2 * fact(n)^2 * big(abs(A[i][j]))^(2n + 1) <= typemax(Int64), 1:n), 1:n)

@spec gram_ok(A::Vector{Vector{Int64}}, n::Int64) =
    square(A, n) && symmetric(A, n) && positive_definite(A, n) && small(A, n)

@spec transform(U::Vector{Vector{Int64}}, G::Vector{Vector{Int64}}, n::Int64) =
    [[sum(sum(U[i][a] * G[a][c] * U[k][c] for c in 1:n) for a in 1:n) for k in 1:n] for i in 1:n]

@spec trace(A::Vector{Vector{Int64}}, n::Int64) = sum(big(A[i][i]) for i in 1:n)

@spec adj_trace(A::Vector{Vector{Int64}}, n::Int64) = sum(det(delete(A, j, j, n), n - 1) for j in 1:n)

@spec function radius(GL::Vector{Vector{Int64}}, GM::Vector{Vector{Int64}}, n::Int64)
    t = trace(GL, n) * adj_trace(GM, n)
    D = det(GM, n)
    return count(r -> r * r * D <= t, 1:t)
end

@spec cube(c::Int64, n::Int64, R::Int64) =
    [[mod(fld(c, (2R + 1)^(n * (i - 1) + j - 1)), 2R + 1) - R for j in 1:n] for i in 1:n]

@spec isometry_in_box(GL::Vector{Vector{Int64}}, GM::Vector{Vector{Int64}}, n::Int64, R::Int64) =
    any(c -> transform(cube(c, n, R), GM, n) == GL, 0:(2R + 1)^(n * n) - 1)

@spec isometric(GL::Vector{Vector{Int64}}, GM::Vector{Vector{Int64}}, n::Int64) =
    n <= 0 || (det(GL, n) == det(GM, n) && isometry_in_box(GL, GM, n, radius(GL, GM, n)))

function zero_vector(n::Int64)
    v = Vector{Int64}()
    i = 0
    while i < n
        i = i + 1
        push!(v, 0)
    end
    return v
end

function bareiss(G::Vector{Vector{Int64}}, n::Int64)
    A = Vector{Int64}()
    i = 0
    while i < n
        i = i + 1
        j = 0
        while j < n
            j = j + 1
            push!(A, G[i][j])
        end
    end
    prev = 1
    k = 0
    while k < n
        k = k + 1
        akk = A[(k - 1) * n + k]
        i = k
        while i < n
            i = i + 1
            aik = A[(i - 1) * n + k]
            j = k
            while j < n
                j = j + 1
                A[(i - 1) * n + j] = div(akk * A[(i - 1) * n + j] - aik * A[(k - 1) * n + j], prev)
            end
        end
        prev = akk
    end
    return A
end

function pivot(A::Vector{Int64}, n::Int64, k::Int64)
    if k == 0
        return 1
    end
    return A[(k - 1) * n + k]
end

function isqrt(K::Int64)
    if K <= 0
        return 0
    end
    s = K
    while true
        t = div(s + div(K, s), 2)
        if t >= s
            return s
        end
        s = t
    end
end

function dot(u::Vector{Int64}, v::Vector{Int64}, n::Int64)
    s = 0
    j = 0
    while j < n
        j = j + 1
        s = s + u[j] * v[j]
    end
    return s
end

function times_gram(x::Vector{Int64}, G::Vector{Vector{Int64}}, n::Int64)
    y = zero_vector(n)
    a = 0
    while a < n
        a = a + 1
        c = 0
        while c < n
            c = c + 1
            y[c] = y[c] + x[a] * G[a][c]
        end
    end
    return y
end

function level_sum(A::Vector{Int64}, n::Int64, st::Vector{Int64}, k::Int64)
    s = 0
    i = k
    while i < n
        i = i + 1
        s = s + A[(k - 1) * n + i] * st[i]
    end
    return s
end

function partial_norm(A::Vector{Int64}, n::Int64, st::Vector{Int64}, k::Int64)
    P = 0
    j = n
    while j > k
        w = pivot(A, n, j) * st[j] + level_sum(A, n, st, j)
        P = div(pivot(A, n, j - 1) * P + w * w, pivot(A, n, j))
        j = j - 1
    end
    return P
end

function level_range(A::Vector{Int64}, n::Int64, b::Int64, st::Vector{Int64}, k::Int64)
    s = level_sum(A, n, st, k)
    dk = pivot(A, n, k - 1)
    dk1 = pivot(A, n, k)
    K = dk * (b * dk1 - partial_norm(A, n, st, k))
    if K < 0
        return (1, 0)
    end
    r = isqrt(K)
    return (-fld(r + s, dk1), fld(r - s, dk1))
end

function slice_vector(st::Vector{Int64}, offset::Int64, n::Int64)
    v = Vector{Int64}()
    i = 0
    while i < n
        i = i + 1
        push!(v, st[offset + i])
    end
    return v
end

function rows_of(st::Vector{Int64}, n::Int64)
    rows = Vector{Vector{Int64}}()
    p = n
    while p < length(st)
        push!(rows, slice_vector(st, p, n))
        p = p + n
    end
    return rows
end

function enumerate_short(G::Vector{Vector{Int64}}, A::Vector{Int64}, n::Int64, b::Int64)
    st = zero_vector(n)
    k = n
    st[k] = level_range(A, n, b, st, k)[1]
    while k <= n
        if st[k] > level_range(A, n, b, st, k)[2]
            st[k] = 0
            k = k + 1
            if k <= n
                st[k] = st[k] + 1
            end
        elseif k == 1
            v = slice_vector(st, 0, n)
            q = dot(times_gram(v, G, n), v, n)
            if 0 < q && q <= b
                i = 0
                while i < n
                    i = i + 1
                    push!(st, st[i])
                end
            end
            st[1] = st[1] + 1
        else
            k = k - 1
            st[k] = level_range(A, n, b, st, k)[1]
        end
    end
    return rows_of(st, n)
end

function short_vectors(G::Vector{Vector{Int64}}, n::Int64, b::Int64)
    return enumerate_short(G, bareiss(G, n), n, b)
end

function gram_images(vecs::Vector{Vector{Int64}}, G::Vector{Vector{Int64}}, n::Int64)
    vgs = Vector{Vector{Int64}}()
    p = 0
    while p < length(vecs)
        p = p + 1
        push!(vgs, times_gram(vecs[p], G, n))
    end
    return vgs
end

function norms_of(vecs::Vector{Vector{Int64}}, vgs::Vector{Vector{Int64}}, n::Int64)
    norms = Vector{Int64}()
    p = 0
    while p < length(vecs)
        p = p + 1
        push!(norms, dot(vgs[p], vecs[p], n))
    end
    return norms
end

function agrees(vg::Vector{Int64}, images::Vector{Vector{Int64}}, m::Int64, row::Vector{Int64}, n::Int64)
    t = 0
    while t < m
        t = t + 1
        if dot(vg, images[t], n) != row[t]
            return false
        end
    end
    return true
end

function count_matching(vgs::Vector{Vector{Int64}}, norms::Vector{Int64}, images::Vector{Vector{Int64}},
                        m::Int64, row::Vector{Int64}, target::Int64, n::Int64)
    count = 0
    p = 0
    while p < length(norms)
        p = p + 1
        if norms[p] == target && agrees(vgs[p], images, m, row, n)
            count = count + 1
        end
    end
    return count
end

function unit_vectors(n::Int64)
    units = Vector{Vector{Int64}}()
    i = 0
    while i < n
        i = i + 1
        e = zero_vector(n)
        e[i] = 1
        push!(units, e)
    end
    return units
end

function level_counts(vgs::Vector{Vector{Int64}}, norms::Vector{Int64}, GL::Vector{Vector{Int64}},
                      units::Vector{Vector{Int64}}, level::Int64, n::Int64)
    counts = zero_vector(n)
    j = level
    while j < n
        j = j + 1
        counts[j] = count_matching(vgs, norms, units, level, GL[j], GL[j][j], n)
    end
    return counts
end

function fingerprint(vgs::Vector{Vector{Int64}}, norms::Vector{Int64}, GL::Vector{Vector{Int64}},
                     units::Vector{Vector{Int64}}, n::Int64)
    fp = Vector{Vector{Int64}}()
    level = 0
    while level <= n
        push!(fp, level_counts(vgs, norms, GL, units, level, n))
        level = level + 1
    end
    return fp
end

function fits(vgs::Vector{Vector{Int64}}, norms::Vector{Int64}, images::Vector{Vector{Int64}},
              level::Int64, GL::Vector{Vector{Int64}}, fp::Vector{Vector{Int64}}, n::Int64)
    j = level
    while j < n
        j = j + 1
        if count_matching(vgs, norms, images, level, GL[j], GL[j][j], n) != fp[level + 1][j]
            return false
        end
    end
    return true
end

function append_row(X::Vector{Vector{Int64}}, v::Vector{Int64})
    Z = Vector{Vector{Int64}}()
    i = 0
    while i < length(X)
        i = i + 1
        push!(Z, X[i])
    end
    push!(Z, v)
    return Z
end

function gather(vecs::Vector{Vector{Int64}}, choice::Vector{Int64}, m::Int64)
    images = Vector{Vector{Int64}}()
    i = 0
    while i < m
        i = i + 1
        push!(images, vecs[choice[i]])
    end
    return images
end

function acceptable(vecs::Vector{Vector{Int64}}, vgs::Vector{Vector{Int64}}, norms::Vector{Int64},
                    choice::Vector{Int64}, level::Int64, p::Int64,
                    GL::Vector{Vector{Int64}}, fp::Vector{Vector{Int64}}, n::Int64)
    images = gather(vecs, choice, level - 1)
    if norms[p] != GL[level][level] || !agrees(vgs[p], images, level - 1, GL[level], n)
        return false
    end
    return fits(vgs, norms, append_row(images, vecs[p]), level, GL, fp, n)
end

function search(vecs::Vector{Vector{Int64}}, vgs::Vector{Vector{Int64}}, norms::Vector{Int64},
                GL::Vector{Vector{Int64}}, fp::Vector{Vector{Int64}}, n::Int64)
    nv = length(norms)
    choice = zero_vector(n)
    level = 1
    while level >= 1
        p = choice[level] + 1
        while p <= nv && !acceptable(vecs, vgs, norms, choice, level, p, GL, fp, n)
            p = p + 1
        end
        if p <= nv
            choice[level] = p
            if level == n
                return gather(vecs, choice, n)
            end
            level = level + 1
        else
            choice[level] = 0
            level = level - 1
        end
    end
    return Vector{Vector{Int64}}()
end

function verify(U::Vector{Vector{Int64}}, GM::Vector{Vector{Int64}}, GL::Vector{Vector{Int64}}, n::Int64)
    i = 0
    while i < n
        i = i + 1
        ug = times_gram(U[i], GM, n)
        l = 0
        while l < n
            l = l + 1
            if dot(ug, U[l], n) != GL[i][l]
                return false
            end
        end
    end
    return true
end

function isometry_backtrack(GL::Vector{Vector{Int64}}, GM::Vector{Vector{Int64}})
    @requires length(GM) == length(GL) && gram_ok(GL, length(GL)) && gram_ok(GM, length(GL))
    @ensures isometric(GL, GM, length(GL)) ?
             square(result, length(GL)) && transform(result, GM, length(GL)) == GL : length(result) == 0
    n = length(GL)
    none = Vector{Vector{Int64}}()
    if n == 0
        return none
    end
    if bareiss(GL, n)[n * n] != bareiss(GM, n)[n * n]
        return none
    end
    b = 0
    i = 0
    while i < n
        i = i + 1
        b = max(b, GL[i][i])
    end
    vL = short_vectors(GL, n, b)
    gL = gram_images(vL, GL, n)
    nL = norms_of(vL, gL, n)
    vM = short_vectors(GM, n, b)
    gM = gram_images(vM, GM, n)
    nM = norms_of(vM, gM, n)
    fp = fingerprint(gL, nL, GL, unit_vectors(n), n)
    if !fits(gM, nM, none, 0, GL, fp, n)
        return none
    end
    U = search(vM, gM, nM, GL, fp, n)
    if length(U) == n && verify(U, GM, GL, n)
        return U
    end
    return none
end

function is_isometric_backtrack(GL::Vector{Vector{Int64}}, GM::Vector{Vector{Int64}})
    @requires length(GM) == length(GL) && gram_ok(GL, length(GL)) && gram_ok(GM, length(GL))
    @ensures result ? isometric(GL, GM, length(GL)) : !isometric(GL, GM, length(GL))
    return length(GL) == 0 || length(isometry_backtrack(GL, GM)) > 0
end
