include(joinpath(@__DIR__, "..", "tactics", "LibraryKeywords.jl"))

const CASES = [(choose, (x, y, selected)) for x in Int64[typemin(Int64), 0, 7],
               y in Int64[-4, 0, typemax(Int64)], selected in (false, true)]
