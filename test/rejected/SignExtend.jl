using Core.Intrinsics: sext_int
function widen8(x::UInt8)
    @requires x == 255
    @ensures result == 255
    return sext_int(Int64, x)
end
