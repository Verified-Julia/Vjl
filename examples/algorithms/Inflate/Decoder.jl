const LIT_BITS = 11
const DIST_BITS = 8
const CL_BITS = 7

@inline function inflate_load(buf::Vector{UInt8}, i::Int64)
    @inbounds return UInt64(buf[i]) | (UInt64(buf[i + 1]) << 0x08) | (UInt64(buf[i + 2]) << 0x10) |
                     (UInt64(buf[i + 3]) << 0x18) | (UInt64(buf[i + 4]) << 0x20) | (UInt64(buf[i + 5]) << 0x28) |
                     (UInt64(buf[i + 6]) << 0x30) | (UInt64(buf[i + 7]) << 0x38)
end

@inline function inflate_store!(buf::Vector{UInt8}, i::Int64, x::UInt64)
    @inbounds begin
        buf[i] = x % UInt8
        buf[i + 1] = (x >> 0x08) % UInt8
        buf[i + 2] = (x >> 0x10) % UInt8
        buf[i + 3] = (x >> 0x18) % UInt8
        buf[i + 4] = (x >> 0x20) % UInt8
        buf[i + 5] = (x >> 0x28) % UInt8
        buf[i + 6] = (x >> 0x30) % UInt8
        buf[i + 7] = (x >> 0x38) % UInt8
    end
    return nothing
end

@inline function inflate_refill(buf::Vector{UInt8}, nin::Int64, bb::UInt64, ip::Int64, cnt::Int64)
    if ip + 7 <= nin
        return (bb | (inflate_load(buf, ip) << ((cnt & 63) % UInt8)), ip + ((63 - cnt) >> 0x03), cnt | 56)
    end
    b = bb
    i = ip
    c = cnt
    while c < 56
        if i <= nin
            @inbounds b = b | (UInt64(buf[i]) << ((c & 63) % UInt8))
        end
        i += 1
        c += 8
    end
    return (b, i, c)
end

function inflate_counts!(count::Vector{Int64}, lens::Vector{Int64}, n::Int64)
    room = 0
    @inbounds begin
        l = 0
        while l < 16
            count[l + 1] = 0
            l += 1
        end
        s = 0
        while s < n
            count[lens[s + 1] + 1] += 1
            s += 1
        end
        l = 1
        while l < 16
            room += count[l + 1] << ((15 - l) % UInt8)
            l += 1
        end
    end
    return room
end

function inflate_sort!(sorted::Vector{Int64}, offs::Vector{Int64}, count::Vector{Int64}, lens::Vector{Int64},
                       n::Int64)
    @inbounds begin
        offs[1] = 0
        offs[2] = 0
        l = 1
        while l < 15
            offs[l + 2] = offs[l + 1] + count[l + 1]
            l += 1
        end
        s = 0
        while s < n
            l = lens[s + 1]
            if l > 0
                sorted[offs[l + 1] + 1] = s
                offs[l + 1] += 1
            end
            s += 1
        end
    end
    return nothing
end

@inline inflate_lbase(i::Int64) = i < 8 ? i + 3 : i == 28 ? 258 : ((4 + (i & 3)) << (((i - 4) >> 0x02) % UInt8)) + 3

@inline inflate_lextra(i::Int64) = i < 8 || i == 28 ? 0 : (i - 4) >> 0x02

@inline inflate_dbase(i::Int64) = i < 4 ? i + 1 : ((2 + (i & 1)) << (((i >> 0x01) - 1) % UInt8)) + 1

@inline inflate_dextra(i::Int64) = i < 4 ? 0 : (i >> 0x01) - 1

@inline inflate_lit_entry(s::Int64, l::Int64) =
    s < 256 ? UInt32((s << 0x10) | l) :
    s == 256 ? UInt32((2 << 0x08) | l) :
    s < 286 ? UInt32((inflate_lbase(s - 257) << 0x10) | (inflate_lextra(s - 257) << 0x0a) | (1 << 0x08) | l) :
    UInt32((3 << 0x08) | l)

@inline inflate_dist_entry(s::Int64, l::Int64) =
    s < 30 ? UInt32((inflate_dbase(s) << 0x10) | (inflate_dextra(s) << 0x0a) | l) : UInt32((3 << 0x08) | l)

@inline inflate_cl_entry(s::Int64, l::Int64) = UInt32((s << 0x10) | l)

function inflate_table!(tab::Vector{UInt32}, sorted::Vector{Int64}, count::Vector{Int64}, tb::Int64, kind::Int64)
    @inbounds begin
        size = 1 << (tb % UInt8)
        j = 0
        while j < size
            tab[j + 1] = 0x00000000
            j += 1
        end
        code = 0
        idx = 0
        l = 1
        while l <= tb
            c = count[l + 1]
            while c > 0
                s = sorted[idx + 1]
                e = kind == 0 ? inflate_lit_entry(s, l) : kind == 1 ? inflate_dist_entry(s, l) : inflate_cl_entry(s, l)
                if code < 1 << (l % UInt8)
                    r = 0
                    k = 0
                    while k < l
                        r = (r << 0x01) | ((code >> (k % UInt8)) & 1)
                        k += 1
                    end
                    j = r
                    while j < size
                        if tab[j + 1] == 0x00000000
                            tab[j + 1] = e
                        end
                        j += 1 << (l % UInt8)
                    end
                end
                code += 1
                idx += 1
                c -= 1
            end
            code = code << 0x01
            l += 1
        end
    end
    return nothing
end

function inflate_slow(sorted::Vector{Int64}, count::Vector{Int64}, bb::UInt64)
    code = 0
    first = 0
    idx = 0
    l = 1
    @inbounds while l <= 15
        code = code | Int64((bb >> ((l - 1) % UInt8)) & 0x1)
        c = count[l + 1]
        if code - first < c
            return (sorted[idx + code - first + 1], l)
        end
        idx += c
        first = (first + c) << 0x01
        code = code << 0x01
        l += 1
    end
    return (-1, 0)
end

@inline function inflate_litsym(bb::UInt64, littab::Vector{UInt32}, litsorted::Vector{Int64}, litcount::Vector{Int64})
    @inbounds e = littab[Int64(bb & 0x00000000000007ff) + 1]
    if e == 0x00000000
        s, l = inflate_slow(litsorted, litcount, bb)
        if l != 0
            e = inflate_lit_entry(s, l)
        end
    end
    return e
end

@inline function inflate_distsym(bb::UInt64, distab::Vector{UInt32}, distsorted::Vector{Int64},
                                 distcount::Vector{Int64})
    @inbounds e = distab[Int64(bb & 0x00000000000000ff) + 1]
    if e == 0x00000000
        s, l = inflate_slow(distsorted, distcount, bb)
        if l != 0
            e = inflate_dist_entry(s, l)
        end
    end
    return e
end

@inline function inflate_lendist(bb::UInt64, e::UInt32, distab::Vector{UInt32}, distsorted::Vector{Int64},
                                 distcount::Vector{Int64})
    x = Int64((e >> 0x0a) & 0x0000001f)
    len = Int64(e >> 0x10) + Int64(bb & ((UInt64(1) << (x % UInt8)) - UInt64(1)))
    b = bb >> (x % UInt8)
    f = inflate_distsym(b, distab, distsorted, distcount)
    l = Int64(f & 0x0000001f)
    if l == 0 || (f >> 0x08) & 0x00000003 == 0x00000003
        return (b, x, len, 0, -1)
    end
    b = b >> (l % UInt8)
    y = Int64((f >> 0x0a) & 0x0000001f)
    dist = Int64(f >> 0x10) + Int64(b & ((UInt64(1) << (y % UInt8)) - UInt64(1)))
    b = b >> (y % UInt8)
    return (b, x + l + y, len, dist, 0)
end

function inflate_block!(buf::Vector{UInt8}, nin::Int64, bb0::UInt64, ip0::Int64, cnt0::Int64, op0::Int64, hdr::Int64,
                        littab::Vector{UInt32}, distab::Vector{UInt32}, litsorted::Vector{Int64},
                        litcount::Vector{Int64}, distsorted::Vector{Int64}, distcount::Vector{Int64})
    bb = bb0
    ip = ip0
    cnt = cnt0
    op = op0
    lim = length(buf)
    @inbounds while true
        bb, ip, cnt = inflate_refill(buf, nin, bb, ip, cnt)
        ip > nin + 9 && return (bb, ip, cnt, op, -1)
        e = inflate_litsym(bb, littab, litsorted, litcount)
        if (e >> 0x08) & 0x000000ff == 0x00000000 && e & 0x0000001f != 0x00000000
            l = Int64(e & 0x0000001f)
            bb = bb >> (l % UInt8)
            cnt -= l
            op > lim && return (bb, ip, cnt, op, -1)
            buf[op] = (e >> 0x10) % UInt8
            op += 1
            e = inflate_litsym(bb, littab, litsorted, litcount)
            if (e >> 0x08) & 0x000000ff == 0x00000000 && e & 0x0000001f != 0x00000000
                l = Int64(e & 0x0000001f)
                bb = bb >> (l % UInt8)
                cnt -= l
                op > lim && return (bb, ip, cnt, op, -1)
                buf[op] = (e >> 0x10) % UInt8
                op += 1
            end
            continue
        end
        l = Int64(e & 0x0000001f)
        l == 0 && return (bb, ip, cnt, op, -1)
        bb = bb >> (l % UInt8)
        cnt -= l
        k = (e >> 0x08) & 0x00000003
        k == 0x00000002 && return (bb, ip, cnt, op, 0)
        k == 0x00000003 && return (bb, ip, cnt, op, -1)
        bb, used, len, dist, st = inflate_lendist(bb, e, distab, distsorted, distcount)
        cnt -= used
        st < 0 && return (bb, ip, cnt, op, -1)
        dist > op - nin - 1 && return (bb, ip, cnt, op, -1)
        op + len - 1 > lim && return (bb, ip, cnt, op, -1)
        inflate_copy!(buf, op, dist, len)
        op += len
    end
end

@inline function inflate_copy!(buf::Vector{UInt8}, op::Int64, dist::Int64, len::Int64)
    if dist >= 8 && op + len + 7 <= length(buf)
        src = op - dist
        stop = op + len
        o = op
        while o < stop
            inflate_store!(buf, o, inflate_load(buf, src))
            o += 8
            src += 8
        end
    elseif dist == 1 && op + len + 7 <= length(buf)
        v = UInt64(@inbounds buf[op - 1]) * 0x0101010101010101
        o = op
        stop = op + len
        while o < stop
            inflate_store!(buf, o, v)
            o += 8
        end
    else
        k = 0
        while k < len
            @inbounds buf[op + k] = buf[op + k - dist]
            k += 1
        end
    end
    return nothing
end

function inflate_clens!(buf::Vector{UInt8}, nin::Int64, bb0::UInt64, ip0::Int64, cnt0::Int64, cllens::Vector{Int64},
                        ncode::Int64)
    bb = bb0
    ip = ip0
    cnt = cnt0
    j = 0
    while j < 19
        @inbounds cllens[j + 1] = 0
        j += 1
    end
    j = 0
    while j < ncode
        bb, ip, cnt = inflate_refill(buf, nin, bb, ip, cnt)
        k = j == 0 ? 16 : j == 1 ? 17 : j == 2 ? 18 : j == 3 ? 0 : iseven(j) ? 8 + (j - 4) >> 0x01 : 7 - (j - 4) >> 0x01
        @inbounds cllens[k + 1] = Int64(bb & 0x0000000000000007)
        bb = bb >> 0x03
        cnt -= 3
        j += 1
    end
    return (bb, ip, cnt)
end

function inflate_lens!(buf::Vector{UInt8}, nin::Int64, bb0::UInt64, ip0::Int64, cnt0::Int64, lens::Vector{Int64},
                       m::Int64, cltab::Vector{UInt32}, clsorted::Vector{Int64}, clcount::Vector{Int64})
    bb = bb0
    ip = ip0
    cnt = cnt0
    i = 0
    prev = -1
    while i < m
        bb, ip, cnt = inflate_refill(buf, nin, bb, ip, cnt)
        ip > nin + 9 && return (bb, ip, cnt, -1)
        @inbounds e = cltab[Int64(bb & 0x000000000000007f) + 1]
        l = Int64(e & 0x0000001f)
        s = Int64(e >> 0x10)
        l == 0 && return (bb, ip, cnt, -1)
        bb = bb >> (l % UInt8)
        cnt -= l
        if s < 16
            @inbounds lens[i + 1] = s
            prev = s
            i += 1
        else
            v = 0
            r = 0
            if s == 16
                prev < 0 && return (bb, ip, cnt, -1)
                v = prev
                r = 3 + Int64(bb & 0x0000000000000003)
                bb = bb >> 0x02
                cnt -= 2
            elseif s == 17
                r = 3 + Int64(bb & 0x0000000000000007)
                bb = bb >> 0x03
                cnt -= 3
            else
                r = 11 + Int64(bb & 0x000000000000007f)
                bb = bb >> 0x07
                cnt -= 7
            end
            i + r > m && return (bb, ip, cnt, -1)
            k = 0
            while k < r
                @inbounds lens[i + k + 1] = v
                k += 1
            end
            i += r
            prev = v
        end
    end
    return (bb, ip, cnt, 0)
end

function inflate_dynamic!(buf::Vector{UInt8}, nin::Int64, bb0::UInt64, ip0::Int64, cnt0::Int64, lens::Vector{Int64})
    cltab = Vector{UInt32}(undef, 1 << (CL_BITS % UInt8))
    clsorted = zeros(Int64, 19)
    clcount = zeros(Int64, 16)
    cllens = zeros(Int64, 19)
    cloffs = zeros(Int64, 16)
    bb, ip, cnt = inflate_refill(buf, nin, bb0, ip0, cnt0)
    nlen = Int64(bb & 0x000000000000001f) + 257
    ndist = Int64((bb >> 0x05) & 0x000000000000001f) + 1
    ncode = Int64((bb >> 0x0a) & 0x000000000000000f) + 4
    bb = bb >> 0x0e
    cnt -= 14
    (nlen > 286 || ndist > 30) && return (bb, ip, cnt, 0, 0, -1)
    bb, ip, cnt = inflate_clens!(buf, nin, bb, ip, cnt, cllens, ncode)
    inflate_counts!(clcount, cllens, 19) == 32768 || return (bb, ip, cnt, 0, 0, -1)
    inflate_sort!(clsorted, cloffs, clcount, cllens, 19)
    inflate_table!(cltab, clsorted, clcount, CL_BITS, 2)
    bb, ip, cnt, status = inflate_lens!(buf, nin, bb, ip, cnt, lens, nlen + ndist, cltab, clsorted, clcount)
    status < 0 && return (bb, ip, cnt, 0, 0, -1)
    8 * (ip - 1) - cnt > 8 * nin && return (bb, ip, cnt, 0, 0, -1)
    @inbounds lens[257] == 0 && return (bb, ip, cnt, 0, 0, -1)
    return (bb, ip, cnt, nlen, ndist, 0)
end

function inflate_usable(room::Int64, lens::Vector{Int64}, n::Int64)
    room == 32768 && return true
    room > 32768 && return false
    s = 0
    @inbounds while s < n
        lens[s + 1] > 1 && return false
        s += 1
    end
    return true
end

function inflate_stored!(buf::Vector{UInt8}, nin::Int64, ip0::Int64, cnt0::Int64, op0::Int64)
    cnt = cnt0 - (cnt0 & 7)
    ip = ip0 - (cnt >> 0x03)
    ip + 3 > nin && return (ip, op0, -1)
    @inbounds len = Int64(buf[ip]) | (Int64(buf[ip + 1]) << 0x08)
    @inbounds nlen = Int64(buf[ip + 2]) | (Int64(buf[ip + 3]) << 0x08)
    len + nlen == 65535 || return (ip, op0, -1)
    ip += 4
    ip + len - 1 > nin && return (ip, op0, -1)
    op0 + len - 1 > length(buf) && return (ip, op0, -1)
    k = 0
    while k < len
        @inbounds buf[op0 + k] = buf[ip + k]
        k += 1
    end
    return (ip + len, op0 + len, 0)
end

function inflate_fixed_lens!(litlens::Vector{Int64}, distlens::Vector{Int64})
    s = 0
    while s < 288
        @inbounds litlens[s + 1] = s < 144 ? 8 : s < 256 ? 9 : s < 280 ? 7 : 8
        s += 1
    end
    s = 0
    while s < 30
        @inbounds distlens[s + 1] = 5
        s += 1
    end
    return nothing
end

function inflate_copy_lens!(litlens::Vector{Int64}, distlens::Vector{Int64}, lens::Vector{Int64}, nlit::Int64,
                            ndist::Int64)
    s = 0
    while s < nlit
        @inbounds litlens[s + 1] = lens[s + 1]
        s += 1
    end
    s = 0
    while s < ndist
        @inbounds distlens[s + 1] = lens[nlit + s + 1]
        s += 1
    end
    return nothing
end

function inflate_code!(tab::Vector{UInt32}, sorted::Vector{Int64}, count::Vector{Int64}, offs::Vector{Int64},
                       lens::Vector{Int64}, n::Int64, tb::Int64, kind::Int64, dyn::Bool)
    room = inflate_counts!(count, lens, n)
    if dyn
        inflate_usable(room, lens, n) || return -1
    end
    inflate_sort!(sorted, offs, count, lens, n)
    inflate_table!(tab, sorted, count, tb, kind)
    return 0
end

function inflate_dprep!(dd::Vector{UInt64}, ee::Vector{Int64}, distab::Vector{UInt32})
    k = 0
    while k < 256
        @inbounds g = distab[k + 1]
        m = Int64(g & 0x0000001f)
        y = Int64((g >> 0x0a) & 0x0000001f)
        @inbounds dd[k + 1] = UInt64(g >> 0x10) * 0x0000010000000000 + UInt64(m) * 0x0000000000000101 + UInt64(y)
        @inbounds ee[k + 1] = m != 0 && (g >> 0x08) & 0x00000003 != 0x00000003 ? (y > 11 ? m + y - 11 : m) : 99
        k += 1
    end
    return nothing
end

@inline function inflate_fconst(e::UInt32, l::Int64)
    x = Int64((e >> 0x0a) & 0x0000001f)
    cf = (e >> 0x08) & 0x000000ff == 0x00000000 ?
         0x0004000001000000 + UInt64((e >> 0x10) & 0x000000ff) * 0x0000000000010000 + UInt64(l) * 0x0000000000000101 :
         UInt64(l) + 0x0000000000008000
    lenf = UInt64(e >> 0x10) * 0x0000010000000000 + UInt64(x) * 0x0000000000010000 + 0x000000000000c000 + UInt64(l)
    add = UInt64(e >> 0x10) * 0x0000000002000000 + UInt64(l + x) * 0x0000000000000101
    return (x, (e >> 0x08) & 0x00000003 == 0x00000001, cf, lenf, 11 - l - x, add, (1 << (x % UInt8)) - 1)
end

@inline function inflate_fval(islen::Bool, cf::UInt64, lenf::UInt64, lim::Int64, add::UInt64, mask::Int64, x::Int64,
                              i::Int64, dd::Vector{UInt64}, ee::Vector{Int64})
    islen || return cf
    kk = ((i >> (x % UInt8)) & 255) + 1
    @inbounds v = ee[kk] <= lim ? dd[kk] + add + UInt64(i & mask) * 0x0000000002000000 : lenf
    return v
end

function inflate_littab!(tab::Vector{UInt32}, fast::Vector{UInt64}, sorted::Vector{Int64}, count::Vector{Int64},
                         tb::Int64, kind::Int64, dd::Vector{UInt64}, ee::Vector{Int64})
    @inbounds begin
        size = 1 << (tb % UInt8)
        j = 0
        while j < size
            tab[j + 1] = 0x00000000
            fast[j + 1] = 0x0000000000008000
            j += 1
        end
        code = 0
        idx = 0
        l = 1
        while l <= tb
            c = count[l + 1]
            while c > 0
                s = sorted[idx + 1]
                e = kind == 0 ? inflate_lit_entry(s, l) : kind == 1 ? inflate_dist_entry(s, l) : inflate_cl_entry(s, l)
                if code < 1 << (l % UInt8)
                    r = 0
                    k = 0
                    while k < l
                        r = (r << 0x01) | ((code >> (k % UInt8)) & 1)
                        k += 1
                    end
                    x, islen, cf, lenf, lim, add, mask = inflate_fconst(e, l)
                    j = r
                    i = 0
                    while j < size
                        if tab[j + 1] == 0x00000000
                            tab[j + 1] = e
                            fast[j + 1] = inflate_fval(islen, cf, lenf, lim, add, mask, x, i, dd, ee)
                        end
                        j += 1 << (l % UInt8)
                        i += 1
                    end
                end
                code += 1
                idx += 1
                c -= 1
            end
            code = code << 0x01
            l += 1
        end
    end
    return nothing
end

function inflate_litcode!(tab::Vector{UInt32}, fast::Vector{UInt64}, sorted::Vector{Int64}, count::Vector{Int64},
                          offs::Vector{Int64}, lens::Vector{Int64}, n::Int64, dyn::Bool, distab::Vector{UInt32})
    dd = Vector{UInt64}(undef, 256)
    ee = Vector{Int64}(undef, 256)
    inflate_dprep!(dd, ee, distab)
    room = inflate_counts!(count, lens, n)
    if dyn
        inflate_usable(room, lens, n) || return -1
    end
    inflate_sort!(sorted, offs, count, lens, n)
    inflate_littab!(tab, fast, sorted, count, LIT_BITS, 0, dd, ee)
    return 0
end

function inflate_tables!(buf::Vector{UInt8}, nin::Int64, bb0::UInt64, ip0::Int64, cnt0::Int64, kind::Int64,
                         littab::Vector{UInt32}, distab::Vector{UInt32}, litsorted::Vector{Int64},
                         litcount::Vector{Int64}, distsorted::Vector{Int64}, distcount::Vector{Int64},
                         fast::Vector{UInt64})
    lens = zeros(Int64, 320)
    litlens = zeros(Int64, 288)
    distlens = zeros(Int64, 32)
    offs = zeros(Int64, 16)
    bb = bb0
    ip = ip0
    cnt = cnt0
    nlit = 288
    ndist = 30
    if kind == 1
        inflate_fixed_lens!(litlens, distlens)
    else
        bb, ip, cnt, nlit, ndist, status = inflate_dynamic!(buf, nin, bb0, ip0, cnt0, lens)
        status < 0 && return (bb, ip, cnt, -1)
        inflate_copy_lens!(litlens, distlens, lens, nlit, ndist)
    end
    inflate_code!(distab, distsorted, distcount, offs, distlens, ndist, DIST_BITS, 1, kind == 2) < 0 &&
        return (bb, ip, cnt, -1)
    inflate_litcode!(littab, fast, litsorted, litcount, offs, litlens, nlit, kind == 2, distab) < 0 &&
        return (bb, ip, cnt, -1)
    return (bb, ip, cnt, 0)
end

@noinline function inflate_step!(buf::Vector{UInt8}, nin::Int64, bb0::UInt64, ip0::Int64, cnt0::Int64, op0::Int64,
                               hdr::Int64, littab::Vector{UInt32}, distab::Vector{UInt32}, litsorted::Vector{Int64},
                               litcount::Vector{Int64}, distsorted::Vector{Int64}, distcount::Vector{Int64})
    @inbounds begin
        bb = bb0
        cnt = cnt0
        op = op0
        e = inflate_litsym(bb, littab, litsorted, litcount)
        l = Int64(e & 0x0000001f)
        l == 0 && return (bb, cnt, op, -1)
        bb = bb >> (l % UInt8)
        cnt -= l
        if (e >> 0x08) & 0x000000ff == 0x00000000
            buf[op] = (e >> 0x10) % UInt8
            return (bb, cnt, op + 1, 0)
        end
        k = (e >> 0x08) & 0x00000003
        k == 0x00000002 && return (bb, cnt, op, 1)
        k == 0x00000003 && return (bb, cnt, op, -1)
        bb, used, len, dist, st = inflate_lendist(bb, e, distab, distsorted, distcount)
        cnt -= used
        st < 0 && return (bb, cnt, op, -1)
        dist > op - nin - 1 && return (bb, cnt, op, -1)
        inflate_copy!(buf, op, dist, len)
        return (bb, cnt, op + len, 0)
    end
end

@inline function inflate_copy_u!(buf::Vector{UInt8}, op::Int64, dist::Int64, len::Int64)
    if dist >= 8
        src = op - dist
        inflate_store!(buf, op, inflate_load(buf, src))
        inflate_store!(buf, op + 8, inflate_load(buf, src + 8))
        if len > 16
            o = op + 24
            stop = op + len + 8
            while o < stop
                inflate_store!(buf, o - 8, inflate_load(buf, o - 8 - dist))
                inflate_store!(buf, o, inflate_load(buf, o - dist))
                o += 16
            end
        end
    elseif dist == 1
        v = UInt64(@inbounds buf[op - 1]) * 0x0101010101010101
        o = op
        stop = op + len
        while o < stop
            inflate_store!(buf, o, v)
            v = (v << 0x08) | (v >> 0x38)
            o += 8
        end
    else
        v = inflate_load(buf, op - dist)
        o = op
        stop = op + len
        while o < stop
            inflate_store!(buf, o, v)
            o += dist
        end
    end
    return nothing
end

@inline function inflate_uent!(buf::Vector{UInt8}, nin::Int64, bb0::UInt64, ip::Int64, cnt0::Int64, op0::Int64,
                               e0::UInt64, hdr::Int64, fast::Vector{UInt64}, littab::Vector{UInt32},
                               distab::Vector{UInt32}, litsorted::Vector{Int64}, litcount::Vector{Int64},
                               distsorted::Vector{Int64}, distcount::Vector{Int64})
    t = e0 & 0x000000000000001f
    dist = Int64(e0 >> 0x28) + Int64((bb0 & ((0x0000000000000001 << (t % UInt8)) - 0x0000000000000001)) >>
                                     (((e0 >> 0x08) & 0x000000000000003f) % UInt8))
    len = Int64((e0 >> 0x19) & 0x00000000000001ff)
    @inbounds buf[op0] = (e0 >> 0x10) % UInt8
    op = op0 + Int64((e0 >> 0x18) & 0x0000000000000001)
    bb = bb0 >> ((e0 & 0x000000000000003f) % UInt8)
    cnt = cnt0 - Int64(t)
    @inbounds e = fast[Int64(bb & 0x00000000000007ff) + 1]
    dist > op - nin - 1 && return (bb, cnt, op, e, -1)
    @inbounds inflate_copy_u!(buf, op, dist, len)
    return (bb, cnt, op + len, e, 0)
end

@inline function inflate_lent!(buf::Vector{UInt8}, nin::Int64, bb0::UInt64, ip::Int64, cnt0::Int64, op0::Int64,
                               e0::UInt64, hdr::Int64, fast::Vector{UInt64}, littab::Vector{UInt32},
                               distab::Vector{UInt32}, litsorted::Vector{Int64}, litcount::Vector{Int64},
                               distsorted::Vector{Int64}, distcount::Vector{Int64})
    l = Int64(e0 & 0x000000000000001f)
    x = Int64((e0 >> 0x10) & 0x000000000000001f)
    @inbounds d = distab[Int64((bb0 >> (((l + x) & 63) % UInt8)) & 0x00000000000000ff) + 1]
    m = Int64(d & 0x0000001f)
    (m == 0 || (d >> 0x08) & 0x00000003 == 0x00000003) && return (bb0, cnt0, op0, e0, 1)
    y = Int64((d >> 0x0a) & 0x0000001f)
    len = Int64(e0 >> 0x28) + Int64((bb0 >> ((l & 63) % UInt8)) & ((0x0000000000000001 << ((x & 63) % UInt8)) - 0x0000000000000001))
    dist = Int64(d >> 0x10) +
           Int64((bb0 >> (((l + x + m) & 63) % UInt8)) & ((0x0000000000000001 << ((y & 63) % UInt8)) - 0x0000000000000001))
    t = l + x + m + y
    bb = bb0 >> ((t & 63) % UInt8)
    cnt = cnt0 - t
    @inbounds e = fast[Int64(bb & 0x00000000000007ff) + 1]
    dist > op0 - nin - 1 && return (bb, cnt, op0, e, -1)
    @inbounds inflate_copy_u!(buf, op0, dist, len)
    return (bb, cnt, op0 + len, e, 0)
end

@noinline function inflate_run!(buf::Vector{UInt8}, nin::Int64, bb0::UInt64, ip0::Int64, cnt0::Int64, op0::Int64,
                               hdr::Int64, fast::Vector{UInt64}, littab::Vector{UInt32}, distab::Vector{UInt32},
                               litsorted::Vector{Int64}, litcount::Vector{Int64}, distsorted::Vector{Int64},
                               distcount::Vector{Int64})
    bb = bb0
    ip = ip0
    cnt = cnt0
    op = op0
    ilim = nin - 48
    olim = length(buf) - 640
    bb = bb | (inflate_load(buf, ip) << ((cnt & 63) % UInt8))
    ip += (63 - cnt) >> 0x03
    cnt |= 56
    @inbounds e = fast[Int64(bb & 0x00000000000007ff) + 1]
    while true
        if (e >> 0x0f) & 0x0000000000000001 == 0x0000000000000000
            bb, cnt, op, e, st = inflate_uent!(buf, nin, bb, ip, cnt, op, e, hdr, fast, littab, distab, litsorted,
                                               litcount, distsorted, distcount)
            st < 0 && return (bb, ip, cnt, op, -1)
            if (e >> 0x0f) & 0x0000000000000001 == 0x0000000000000000
                bb, cnt, op, e, st = inflate_uent!(buf, nin, bb, ip, cnt, op, e, hdr, fast, littab, distab, litsorted,
                                                   litcount, distsorted, distcount)
                st < 0 && return (bb, ip, cnt, op, -1)
            end
        elseif (e >> 0x0e) & 0x0000000000000001 != 0x0000000000000000
            bb, cnt, op, e, st = inflate_lent!(buf, nin, bb, ip, cnt, op, e, hdr, fast, littab, distab, litsorted,
                                               litcount, distsorted, distcount)
            st < 0 && return (bb, ip, cnt, op, -1)
            st > 0 && return (bb, ip, cnt, op, 0)
        else
            return (bb, ip, cnt, op, 0)
        end
        bb = bb | (inflate_load(buf, ip) << ((cnt & 63) % UInt8))
        ip += (63 - cnt) >> 0x03
        cnt |= 56
        (ip > ilim || op > olim) && return (bb, ip, cnt, op, 1)
    end
end

function inflate_fast!(buf::Vector{UInt8}, nin::Int64, bb0::UInt64, ip0::Int64, cnt0::Int64, op0::Int64, hdr::Int64,
                       fast::Vector{UInt64}, littab::Vector{UInt32}, distab::Vector{UInt32}, litsorted::Vector{Int64},
                       litcount::Vector{Int64}, distsorted::Vector{Int64}, distcount::Vector{Int64})
    bb = bb0
    ip = ip0
    cnt = cnt0
    op = op0
    while ip <= nin - 48 && op <= length(buf) - 640
        if op - nin - 1 >= 1024
            bb, ip, cnt, op, st = inflate_run!(buf, nin, bb, ip, cnt, op, hdr, fast, littab, distab, litsorted, litcount,
                                               distsorted, distcount)
            st < 0 && return (bb, ip, cnt, op, -1)
            st == 1 && break
        else
            bb, ip, cnt = inflate_refill(buf, nin, bb, ip, cnt)
        end
        bb, cnt, op, st = inflate_step!(buf, nin, bb, ip, cnt, op, hdr, littab, distab, litsorted, litcount,
                                        distsorted, distcount)
        st == 1 && return (bb, ip, cnt, op, 0)
        st < 0 && return (bb, ip, cnt, op, -1)
    end
    return inflate_block!(buf, nin, bb, ip, cnt, op, hdr, littab, distab, litsorted, litcount, distsorted, distcount)
end

function inflate!(buf::Vector{UInt8}, nin::Int64)
    @modifies buf
    @requires 0 <= nin <= length(buf) < 2^56
    @ensures result == (0 <= inflate_valid_size(old(buf)[1:nin]) <= length(old(buf)) - nin ?
                        inflate_valid_size(old(buf)[1:nin]) : -1)
    @ensures result < 0 || (length(inflate_result(old(buf)[1:nin])) == result &&
                            all(k -> buf[nin + k] == inflate_result(old(buf)[1:nin])[k], 1:result))
    littab = Vector{UInt32}(undef, 1 << (LIT_BITS % UInt8))
    distab = Vector{UInt32}(undef, 1 << (DIST_BITS % UInt8))
    fast = Vector{UInt64}(undef, 2048)
    litcount = zeros(Int64, 16)
    distcount = zeros(Int64, 16)
    litsorted = zeros(Int64, 288)
    distsorted = zeros(Int64, 32)
    bb = UInt64(0)
    ip = 1
    cnt = 0
    op = nin + 1
    final = false
    while !final
        bb, ip, cnt = inflate_refill(buf, nin, bb, ip, cnt)
        hdr = 8 * (ip - 1) - cnt
        final = (bb & 0x1) == 0x1
        kind = Int64((bb >> 0x01) & 0x3)
        bb = bb >> 0x03
        cnt -= 3
        if kind == 0
            ip, op, status = inflate_stored!(buf, nin, ip, cnt, op)
            status < 0 && return -1
            bb = UInt64(0)
            cnt = 0
        elseif kind == 3
            return -1
        else
            bb, ip, cnt, status = inflate_tables!(buf, nin, bb, ip, cnt, kind, littab, distab, litsorted, litcount,
                                                  distsorted, distcount, fast)
            status < 0 && return -1
            bb, ip, cnt, op, status = inflate_fast!(buf, nin, bb, ip, cnt, op, hdr, fast, littab, distab, litsorted,
                                                    litcount, distsorted, distcount)
            status < 0 && return -1
        end
        ip - (cnt >> 0x03) > nin + 1 && return -1
    end
    8 * (ip - 1) - cnt > 8 * nin && return -1
    return op - nin - 1
end
