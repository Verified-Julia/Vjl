# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

mutable struct Document
    uri::String
    path::String
    language::String
    version::Int
    text::String
    starts::Vector{Int}
end

function line_starts(text::String)
    starts = [1]
    for i in eachindex(codeunits(text))
        codeunit(text, i) == UInt8('\n') && push!(starts, i + 1)
    end
    return starts
end

Document(uri, language, version, text) = Document(uri, uri_path(uri), language, version, text, line_starts(text))

function set_text!(doc::Document, text::String)
    doc.text = text
    doc.starts = line_starts(text)
    return doc
end

const HEX = "0123456789ABCDEF"

function uri_path(uri::AbstractString)
    startswith(uri, "file://") || return String(uri)
    rest = uri[8:end]
    bytes = UInt8[]
    i = 1
    raw = codeunits(rest)
    while i <= length(raw)
        if raw[i] == UInt8('%') && i + 2 <= length(raw)
            push!(bytes, parse(UInt8, String(raw[i+1:i+2]); base = 16))
            i += 3
        else
            push!(bytes, raw[i])
            i += 1
        end
    end
    return String(bytes)
end

function path_uri(path::AbstractString)
    io = IOBuffer()
    print(io, "file://")
    for b in codeunits(abspath(path))
        if UInt8('a') <= b <= UInt8('z') || UInt8('A') <= b <= UInt8('Z') || UInt8('0') <= b <= UInt8('9') ||
           b in UInt8.(collect("/-_.~"))
            write(io, b)
        else
            print(io, '%', HEX[(b >> 4) + 1], HEX[(b & 0x0f) + 1])
        end
    end
    return String(take!(io))
end

line_count(doc::Document) = length(doc.starts)

function line_text(doc::Document, line::Int)
    1 <= line + 1 <= length(doc.starts) || return ""
    a = doc.starts[line+1]
    b = line + 2 <= length(doc.starts) ? doc.starts[line+2] - 1 : ncodeunits(doc.text) + 1
    s = String(codeunits(doc.text)[a:b-1])
    return rstrip(s, ['\n', '\r'])
end

function utf16_to_byte(s::AbstractString, character::Int)
    units = 0
    i = 1
    while i <= ncodeunits(s) && units < character
        c = s[i]
        units += UInt32(c) >= 0x10000 ? 2 : 1
        i = nextind(s, i)
    end
    return i
end

function byte_to_utf16(s::AbstractString, byte::Int)
    units = 0
    i = 1
    while i <= ncodeunits(s) && i < byte
        c = s[i]
        units += UInt32(c) >= 0x10000 ? 2 : 1
        i = nextind(s, i)
    end
    return units
end

utf16_length(s::AbstractString) = byte_to_utf16(s, ncodeunits(s) + 1)

function offset_at(doc::Document, line::Int, character::Int)
    line + 1 > length(doc.starts) && return ncodeunits(doc.text) + 1
    return doc.starts[line+1] + utf16_to_byte(line_text(doc, line), character) - 1
end

function position_at(doc::Document, offset::Int)
    line = searchsortedlast(doc.starts, offset)
    line = max(line, 1)
    text = line_text(doc, line - 1)
    return Dict{String,Any}("line" => line - 1, "character" => byte_to_utf16(text, offset - doc.starts[line] + 1))
end

lsp_position(line::Int, character::Int) = Dict{String,Any}("line" => line, "character" => character)
lsp_range(a, b) = Dict{String,Any}("start" => a, "end" => b)
range_of(doc::Document, first::Int, last::Int) = lsp_range(position_at(doc, first), position_at(doc, last + 1))

function line_range(doc::Document, line::Int)
    text = line_text(doc, line)
    indent = length(text) - length(lstrip(text))
    return lsp_range(lsp_position(line, byte_to_utf16(text, indent + 1)), lsp_position(line, utf16_length(text)))
end

function apply_change!(doc::Document, change)
    if !haskey(change, "range") || change["range"] === nothing
        return set_text!(doc, change["text"])
    end
    r = change["range"]
    a = offset_at(doc, r["start"]["line"], r["start"]["character"])
    b = offset_at(doc, r["end"]["line"], r["end"]["character"])
    bytes = codeunits(doc.text)
    set_text!(doc, String(bytes[1:a-1]) * change["text"] * String(bytes[b:end]))
end

identifier_char(c::Char) = isletter(c) || isdigit(c) || c == '_' || c == '!' || c == '\'' || c == '′' ||
                           c == '.' || (UInt32(c) > 0x7f && !isspace(c) && !(c in "«»()[]{},;:→←↔∧∨¬≤≥≠∀∃λ⟦⟧⟨⟩·"))

function word_at(doc::Document, line::Int, character::Int; dots::Bool = false, guillemets::Bool = false)
    text = line_text(doc, line)
    isempty(text) && return nothing
    if guillemets
        b = utf16_to_byte(text, character)
        open = findprev('«', text, min(b, lastindex(text)))
        if open !== nothing
            close = findnext('»', text, open)
            if close !== nothing && b <= close
                name = text[nextind(text, open):prevind(text, close)]
                return (; text = name, first = byte_to_utf16(text, open), last = byte_to_utf16(text, close) + 1)
            end
        end
    end
    chars = collect(text)
    units = 0
    k = 0
    for (j, c) in enumerate(chars)
        w = UInt32(c) >= 0x10000 ? 2 : 1
        if units + w > character
            k = j
            break
        end
        units += w
    end
    k == 0 && (k = length(chars))
    ok(c) = identifier_char(c) && (dots || c != '.')
    chars[k] in ('@', '#') && k < length(chars) && ok(chars[k+1]) && (k += 1)
    ok(chars[k]) || (k > 1 && ok(chars[k-1]) ? (k -= 1) : return nothing)
    a, b = k, k
    while a > 1 && ok(chars[a-1])
        a -= 1
    end
    while b < length(chars) && ok(chars[b+1])
        b += 1
    end
    a > 1 && (chars[a-1] == '@' || chars[a-1] == '#' && startswith(String(chars[a:b]), "vjl_")) && (a -= 1)
    word = String(chars[a:b])
    word = rstrip(word, '.')
    isempty(word) && return nothing
    first = sum((UInt32(c) >= 0x10000 ? 2 : 1 for c in chars[1:a-1]); init = 0)
    return (; text = String(word), first, last = first + utf16_length(word))
end
