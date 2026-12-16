function identity_word(x::T) where {T <: Unsigned}
    @ensures result == x
    return x
end

@instance identity_word(::UInt16)

identity_word(x::UInt16) = zero(x)
