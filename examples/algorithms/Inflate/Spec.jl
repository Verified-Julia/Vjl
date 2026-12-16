using VJL.Spec

@spec inflate_byte(d::Vector{UInt8}, i::Int64) = 1 <= i <= length(d) ? d[i] + 0 : 0

@spec function inflate_code_bits(d::Vector{UInt8}, p::Int64, n::Int64)
    @decreases n
    return n <= 0 ? 0 : 2 * inflate_code_bits(d, p, n - 1) + lsb_bits(d, p + n - 1, 1)
end

@spec inflate_fits(d::Vector{UInt8}, p::Int64) = 0 <= p <= 8 * length(d)

@spec inflate_align(q::Int64) = 8 * fld(q + 7, 8)

@spec inflate_table(t::Vector{Int64}, i::Int64) = (k = i + 1; 1 <= k <= length(t) ? t[k] : 0)

@spec huff_count(lens::Vector{Int64}, n::Int64) = count(l -> l == n, lens)

@spec function huff_first(lens::Vector{Int64}, n::Int64)
    @decreases n
    return n <= 1 ? 0 : 2 * (huff_first(lens, n - 1) + huff_count(lens, n - 1))
end

@spec huff_rank(lens::Vector{Int64}, s::Int64, n::Int64) = count(k -> k <= s && lens[k] == n, 1:length(lens))

@spec huff_code(lens::Vector{Int64}, s::Int64) =
    huff_first(lens, inflate_table(lens, s)) + huff_rank(lens, s, inflate_table(lens, s))

@spec huff_room(lens::Vector{Int64}) = sum((1 <= l <= 15 ? 2^(15 - l) : 0) for l in lens)

@spec huff_short(lens::Vector{Int64}) = all(l -> l <= 1, lens)

@spec huff_usable(lens::Vector{Int64}) = huff_room(lens) == 2^15 || (huff_room(lens) < 2^15 && huff_short(lens))

@spec huff_match(lens::Vector{Int64}, n::Int64, c::Int64, s::Int64) =
    inflate_table(lens, s) == n && huff_code(lens, s) == c

@spec function huff_find(lens::Vector{Int64}, n::Int64, c::Int64, s::Int64)
    @decreases length(lens) - s
    return s < 0 || s >= length(lens) ? -1 : huff_match(lens, n, c, s) ? s : huff_find(lens, n, c, s + 1)
end

@spec huff_symbol(d::Vector{UInt8}, p::Int64, lens::Vector{Int64}, n::Int64) =
    huff_find(lens, n, inflate_code_bits(d, p, n), 0)

@spec function huff_decode(d::Vector{UInt8}, p::Int64, lens::Vector{Int64}, n::Int64)
    @decreases 16 - n
    s = huff_symbol(d, p, lens, n)
    return n < 1 || n > 15 || !inflate_fits(d, p + n) ? (sym = -1, len = 0) :
           s >= 0 ? (sym = s, len = n) : huff_decode(d, p, lens, n + 1)
end

@spec inflate_length_base(i::Int64) =
    inflate_table([3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
                   163, 195, 227, 258], i)

@spec inflate_length_extra(i::Int64) =
    inflate_table([0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0], i)

@spec inflate_dist_base(i::Int64) =
    inflate_table([1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
                   2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577], i)

@spec inflate_dist_extra(i::Int64) =
    inflate_table([0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13], i)

@spec inflate_nlen(d::Vector{UInt8}, h::Int64) = lsb_bits(d, h + 3, 5) + 257

@spec inflate_ndist(d::Vector{UInt8}, h::Int64) = lsb_bits(d, h + 8, 5) + 1

@spec inflate_ncode(d::Vector{UInt8}, h::Int64) = lsb_bits(d, h + 13, 4) + 4

@spec inflate_cl_length(d::Vector{UInt8}, h::Int64, k::Int64, order::Vector{Int64}) =
    sum((j <= inflate_ncode(d, h) && order[j] == k ? lsb_bits(d, h + 14 + 3 * j, 3) : 0) for j in 1:length(order))

@spec inflate_cl_lengths(d::Vector{UInt8}, h::Int64) =
    [inflate_cl_length(d, h, k, [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]) for k in 0:18]

@spec inflate_cl_start(d::Vector{UInt8}, h::Int64) = h + 17 + 3 * inflate_ncode(d, h)

@spec inflate_cl_repeat(d::Vector{UInt8}, q::Int64, s::Int64, prev::Int64) =
    s == 16 ? (prev < 0 || !inflate_fits(d, q + 2) ? (next = -1, val = 0, count = 0) :
               (next = q + 2, val = prev, count = 3 + lsb_bits(d, q, 2))) :
    s == 17 ? (!inflate_fits(d, q + 3) ? (next = -1, val = 0, count = 0) :
               (next = q + 3, val = 0, count = 3 + lsb_bits(d, q, 3))) :
    (!inflate_fits(d, q + 7) ? (next = -1, val = 0, count = 0) : (next = q + 7, val = 0, count = 11 + lsb_bits(d, q, 7)))

@spec inflate_cl_instr(d::Vector{UInt8}, p::Int64, cl::Vector{Int64}, prev::Int64) =
    (t = huff_decode(d, p, cl, 1);
     t.len == 0 ? (next = -1, val = 0, count = 0) :
     t.sym < 16 ? (next = p + t.len, val = t.sym, count = 1) : inflate_cl_repeat(d, p + t.len, t.sym, prev))

@spec function inflate_cl_end(d::Vector{UInt8}, p::Int64, cl::Vector{Int64}, i::Int64, prev::Int64, m::Int64)
    @decreases m - i
    s = inflate_cl_instr(d, p, cl, prev)
    return i >= m ? p :
           s.next >= 0 && s.count >= 1 && i + s.count <= m ? inflate_cl_end(d, s.next, cl, i + s.count, s.val, m) : -1
end

@spec function inflate_cl_value(d::Vector{UInt8}, p::Int64, cl::Vector{Int64}, i::Int64, prev::Int64, m::Int64,
                                k::Int64)
    @decreases m - i
    s = inflate_cl_instr(d, p, cl, prev)
    return i < m && s.next >= 0 && s.count >= 1 && i + s.count <= m ?
           (k < i + s.count ? s.val : inflate_cl_value(d, s.next, cl, i + s.count, s.val, m, k)) : 0
end

@spec inflate_nlens(d::Vector{UInt8}, h::Int64) = inflate_nlen(d, h) + inflate_ndist(d, h)

@spec inflate_dyn_length(d::Vector{UInt8}, h::Int64, k::Int64) =
    inflate_cl_value(d, inflate_cl_start(d, h), inflate_cl_lengths(d, h), 0, -1, inflate_nlens(d, h), k)

@spec inflate_dyn_end(d::Vector{UInt8}, h::Int64) =
    inflate_cl_end(d, inflate_cl_start(d, h), inflate_cl_lengths(d, h), 0, -1, inflate_nlens(d, h))

@spec inflate_fixed(d::Vector{UInt8}, h::Int64) = lsb_bits(d, h + 1, 2) == 1

@spec inflate_litlen_lengths(d::Vector{UInt8}, h::Int64) =
    inflate_fixed(d, h) ? [k < 144 ? 8 : k < 256 ? 9 : k < 280 ? 7 : 8 for k in 0:287] :
    [inflate_dyn_length(d, h, k) for k in 0:inflate_nlen(d, h)-1]

@spec inflate_dist_lengths(d::Vector{UInt8}, h::Int64) =
    inflate_fixed(d, h) ? [5 for k in 0:29] :
    [inflate_dyn_length(d, h, inflate_nlen(d, h) + k) for k in 0:inflate_ndist(d, h)-1]

@spec inflate_dyn_sizes_ok(d::Vector{UInt8}, h::Int64) =
    inflate_fits(d, h + 17) && inflate_nlen(d, h) <= 286 && inflate_ndist(d, h) <= 30

@spec inflate_cl_ok(d::Vector{UInt8}, h::Int64) =
    inflate_fits(d, inflate_cl_start(d, h)) && huff_room(inflate_cl_lengths(d, h)) == 2^15

@spec inflate_lens_ok(d::Vector{UInt8}, h::Int64) =
    inflate_dyn_end(d, h) >= 0 && inflate_dyn_length(d, h, 256) != 0

@spec inflate_codes_ok(d::Vector{UInt8}, h::Int64) =
    huff_usable(inflate_litlen_lengths(d, h)) && huff_usable(inflate_dist_lengths(d, h))

@spec inflate_dyn_ok(d::Vector{UInt8}, h::Int64) =
    inflate_dyn_sizes_ok(d, h) && inflate_cl_ok(d, h) && inflate_lens_ok(d, h) && inflate_codes_ok(d, h)

@spec inflate_error(p::Int64) = (next = p, block = -1, kind = -1, arg1 = 0, arg2 = 0)

@spec inflate_stored(d::Vector{UInt8}, p::Int64, s::Int64) =
    (len = lsb_bits(d, s, 16);
     !inflate_fits(d, s + 32) || len + lsb_bits(d, s + 16, 16) != 65535 || !inflate_fits(d, s + 32 + 8 * len) ?
     inflate_error(p) :
     (next = s + 32 + 8 * len, block = lsb_bits(d, p, 1) == 1 ? -2 : -1, kind = 3, arg1 = len,
      arg2 = fld(s + 32, 8) + 1))

@spec inflate_header(d::Vector{UInt8}, p::Int64) =
    (btype = lsb_bits(d, p + 1, 2);
     btype == 0 ? inflate_stored(d, p, inflate_align(p + 3)) :
     btype == 1 ? (next = p + 3, block = p, kind = 0, arg1 = 0, arg2 = 0) :
     btype == 2 && inflate_dyn_ok(d, p) ? (next = inflate_dyn_end(d, p), block = p, kind = 0, arg1 = 0, arg2 = 0) :
     inflate_error(p))

@spec inflate_lit(d::Vector{UInt8}, p::Int64, h::Int64) = huff_decode(d, p, inflate_litlen_lengths(d, h), 1)

@spec inflate_dist(d::Vector{UInt8}, r::Int64, h::Int64) = huff_decode(d, r, inflate_dist_lengths(d, h), 1)

@spec inflate_copy_end(d::Vector{UInt8}, p::Int64, r::Int64, h::Int64, len::Int64, ds::Int64, n::Int64) =
    (extra = inflate_dist_extra(ds);
     dist = inflate_dist_base(ds) + lsb_bits(d, r, min(extra, 13));
     !inflate_fits(d, r + extra) || dist > n ? inflate_error(p) :
     (next = r + extra, block = h, kind = 2, arg1 = len, arg2 = dist))

@spec inflate_copy(d::Vector{UInt8}, p::Int64, q::Int64, h::Int64, i::Int64, n::Int64) =
    (extra = inflate_length_extra(i);
     r = q + extra;
     u = inflate_dist(d, r, h);
     !inflate_fits(d, r) || u.len == 0 || u.sym >= 30 ? inflate_error(p) :
     inflate_copy_end(d, p, r + u.len, h, inflate_length_base(i) + lsb_bits(d, q, min(extra, 5)), u.sym, n))

@spec inflate_symbol(d::Vector{UInt8}, p::Int64, h::Int64, n::Int64) =
    (t = inflate_lit(d, p, h);
     t.len == 0 ? inflate_error(p) :
     t.sym < 256 ? (next = p + t.len, block = h, kind = 1, arg1 = t.sym, arg2 = 0) :
     t.sym == 256 ? (next = p + t.len, block = lsb_bits(d, h, 1) == 1 ? -2 : -1, kind = 0, arg1 = 0, arg2 = 0) :
     t.sym > 285 ? inflate_error(p) :
     inflate_copy(d, p, p + t.len, h, t.sym - 257, n))

@spec inflate_step(d::Vector{UInt8}, p::Int64, h::Int64, n::Int64) =
    h == -2 ? (next = p, block = -2, kind = 4, arg1 = 0, arg2 = 0) :
    h == -1 ? (p < 0 || !inflate_fits(d, p + 3) ? inflate_error(p) : inflate_header(d, p)) :
    inflate_symbol(d, p, h, n)

@spec function inflate_repeat(out::Vector{Int64}, b::Int64, a::Int64)
    @decreases a
    return a <= 0 ? out : inflate_repeat([out; [inflate_table(out, length(out) - b)]], b, a - 1)
end

@spec inflate_emit(d::Vector{UInt8}, kind::Int64, a::Int64, b::Int64, out::Vector{Int64}) =
    kind == 1 ? [out; [a]] :
    kind == 2 ? inflate_repeat(out, b, a) :
    kind == 3 ? [out; [inflate_byte(d, b + k) for k in 0:a-1]] :
    out

@spec inflate_emitted(kind::Int64, a::Int64) = kind == 1 ? 1 : kind == 2 || kind == 3 ? a : 0

@spec function inflate_out(d::Vector{UInt8}, p::Int64, h::Int64, out::Vector{Int64})
    @decreases 8 * length(d) - p
    s = inflate_step(d, p, h, length(out))
    return s.kind >= 0 && s.kind != 4 && p < s.next <= 8 * length(d) ?
           inflate_out(d, s.next, s.block, inflate_emit(d, s.kind, s.arg1, s.arg2, out)) : out
end

@spec function inflate_size(d::Vector{UInt8}, p::Int64, h::Int64, n::Int64)
    @decreases 8 * length(d) - p
    s = inflate_step(d, p, h, n)
    return s.kind == 4 ? n :
           s.kind >= 0 && p < s.next <= 8 * length(d) ?
           inflate_size(d, s.next, s.block, n + inflate_emitted(s.kind, s.arg1)) : -1
end

@spec inflate_result(d::Vector{UInt8}) = inflate_out(d, 0, -1, Int64[])

@spec inflate_valid_size(d::Vector{UInt8}) = inflate_size(d, 0, -1, 0)
