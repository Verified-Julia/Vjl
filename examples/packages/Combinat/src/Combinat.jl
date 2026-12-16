module Combinat

using VJLContracts

export factorial_big, triangular, midpoint, first_index, count_below

include("specs.jl")
include("counting.jl")
include("search.jl")
include("Perms/Perms.jl")

end
