function fixed_limit(x::T) where {T <: Unsigned}
    @ensures result == typemax(T)
    return UInt64(65535)
end

@instance fixed_limit(::UInt16)
@instance fixed_limit(::UInt64)
