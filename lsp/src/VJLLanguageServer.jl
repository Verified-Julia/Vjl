# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

module VJLLanguageServer

using Sockets
using VJL

const ROOT = normpath(joinpath(@__DIR__, "..", ".."))

include("json.jl")
using .JSONText

include("protocol.jl")
include("text.jl")
include("syntax.jl")
include("docs.jl")
include("worker.jl")
include("package.jl")
include("analysis.jl")
include("server.jl")
include("evaluation.jl")
include("julia_side.jl")
include("lean_side.jl")
include("features.jl")

end
