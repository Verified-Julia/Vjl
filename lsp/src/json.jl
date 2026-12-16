# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

module JSONText

export parse_json, json, JSONNull, null

struct JSONNull end
const null = JSONNull()

mutable struct Reader
    s::String
    i::Int
end

function skip_space(r::Reader)
    while r.i <= ncodeunits(r.s) && codeunit(r.s, r.i) in (0x20, 0x09, 0x0a, 0x0d)
        r.i += 1
    end
end

peek_byte(r::Reader) = r.i <= ncodeunits(r.s) ? codeunit(r.s, r.i) : 0x00

function expect_byte(r::Reader, b::UInt8)
    peek_byte(r) == b || error("JSON: expected '$(Char(b))' at byte $(r.i)")
    r.i += 1
end

function parse_json(s::AbstractString)
    r = Reader(String(s), 1)
    v = read_value(r)
    skip_space(r)
    r.i > ncodeunits(r.s) || error("JSON: trailing text at byte $(r.i)")
    return v
end

function read_value(r::Reader)
    skip_space(r)
    b = peek_byte(r)
    if b == UInt8('{')
        return read_object(r)
    elseif b == UInt8('[')
        return read_array(r)
    elseif b == UInt8('"')
        return read_string(r)
    elseif b == UInt8('t')
        read_word(r, "true")
        return true
    elseif b == UInt8('f')
        read_word(r, "false")
        return false
    elseif b == UInt8('n')
        read_word(r, "null")
        return nothing
    end
    return read_number(r)
end

function read_word(r::Reader, w::String)
    n = ncodeunits(w)
    r.i + n - 1 <= ncodeunits(r.s) && view(codeunits(r.s), r.i:r.i+n-1) == codeunits(w) ||
        error("JSON: expected $w at byte $(r.i)")
    r.i += n
end

function read_object(r::Reader)
    expect_byte(r, UInt8('{'))
    d = Dict{String,Any}()
    skip_space(r)
    peek_byte(r) == UInt8('}') && (r.i += 1; return d)
    while true
        skip_space(r)
        k = read_string(r)
        skip_space(r)
        expect_byte(r, UInt8(':'))
        d[k] = read_value(r)
        skip_space(r)
        b = peek_byte(r)
        r.i += 1
        b == UInt8('}') && return d
        b == UInt8(',') || error("JSON: expected ',' or '}' at byte $(r.i - 1)")
    end
end

function read_array(r::Reader)
    expect_byte(r, UInt8('['))
    a = Any[]
    skip_space(r)
    peek_byte(r) == UInt8(']') && (r.i += 1; return a)
    while true
        push!(a, read_value(r))
        skip_space(r)
        b = peek_byte(r)
        r.i += 1
        b == UInt8(']') && return a
        b == UInt8(',') || error("JSON: expected ',' or ']' at byte $(r.i - 1)")
    end
end

function hex4(r::Reader)
    r.i + 3 <= ncodeunits(r.s) || error("JSON: short \\u escape")
    v = parse(UInt16, String(codeunits(r.s)[r.i:r.i+3]); base = 16)
    r.i += 4
    return v
end

function read_string(r::Reader)
    expect_byte(r, UInt8('"'))
    io = IOBuffer()
    while true
        r.i <= ncodeunits(r.s) || error("JSON: unterminated string")
        b = codeunit(r.s, r.i)
        r.i += 1
        if b == UInt8('"')
            return String(take!(io))
        elseif b == UInt8('\\')
            e = codeunit(r.s, r.i)
            r.i += 1
            if e == UInt8('u')
                u = hex4(r)
                if 0xd800 <= u <= 0xdbff && peek_byte(r) == UInt8('\\') && r.i + 1 <= ncodeunits(r.s) &&
                   codeunit(r.s, r.i + 1) == UInt8('u')
                    r.i += 2
                    l = hex4(r)
                    print(io, Char(0x10000 + ((UInt32(u) - 0xd800) << 10) + (UInt32(l) - 0xdc00)))
                else
                    print(io, Char(u))
                end
            else
                c = e == UInt8('n') ? '\n' : e == UInt8('t') ? '\t' : e == UInt8('r') ? '\r' :
                    e == UInt8('b') ? '\b' : e == UInt8('f') ? '\f' : Char(e)
                print(io, c)
            end
        else
            write(io, b)
        end
    end
end

function read_number(r::Reader)
    start = r.i
    while r.i <= ncodeunits(r.s) && codeunit(r.s, r.i) in UInt8.(collect("+-0123456789.eE"))
        r.i += 1
    end
    text = String(codeunits(r.s)[start:r.i-1])
    isempty(text) && error("JSON: unexpected byte at $start")
    v = tryparse(Int, text)
    v === nothing || return v
    return parse(Float64, text)
end

json(x) = (io = IOBuffer(); write_json(io, x); String(take!(io)))

write_json(io::IO, ::Nothing) = print(io, "null")
write_json(io::IO, ::JSONNull) = print(io, "null")
write_json(io::IO, b::Bool) = print(io, b ? "true" : "false")
write_json(io::IO, n::Integer) = print(io, n)
write_json(io::IO, x::AbstractFloat) = isfinite(x) ? print(io, isinteger(x) && abs(x) < 1e15 ? Int(x) : x) : print(io, "null")
write_json(io::IO, s::Symbol) = write_json(io, string(s))

function write_json(io::IO, s::AbstractString)
    print(io, '"')
    for c in s
        if c == '"'
            print(io, "\\\"")
        elseif c == '\\'
            print(io, "\\\\")
        elseif c == '\n'
            print(io, "\\n")
        elseif c == '\r'
            print(io, "\\r")
        elseif c == '\t'
            print(io, "\\t")
        elseif c < ' ' || !isvalid(c)
            for u in transcode(UInt16, string(isvalid(c) ? c : '�'))
                print(io, "\\u", string(u; base = 16, pad = 4))
            end
        else
            print(io, c)
        end
    end
    print(io, '"')
end

function write_json(io::IO, d::AbstractDict)
    print(io, '{')
    first = true
    for (k, v) in d
        first || print(io, ',')
        first = false
        write_json(io, string(k))
        print(io, ':')
        write_json(io, v)
    end
    print(io, '}')
end

function write_json(io::IO, nt::NamedTuple)
    print(io, '{')
    first = true
    for (k, v) in pairs(nt)
        first || print(io, ',')
        first = false
        write_json(io, string(k))
        print(io, ':')
        write_json(io, v)
    end
    print(io, '}')
end

function write_json(io::IO, a::Union{AbstractVector,Tuple})
    print(io, '[')
    for (i, v) in enumerate(a)
        i > 1 && print(io, ',')
        write_json(io, v)
    end
    print(io, ']')
end

end
