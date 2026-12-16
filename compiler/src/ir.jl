# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct PrimOp
    tag::Symbol
    parameters::Tuple
end

primop(tag::Symbol, parameters...) = PrimOp(tag, parameters)
primop(op::PrimOp) = op
primop(::Nothing) = nothing

struct ModelType
    tag::Symbol
    parameters::Tuple
end

modeltype(tag::Symbol, parameters...) = ModelType(tag, parameters)

struct Variable
    index::Int
end

struct Literal{T}
    value::T
end

struct ReferenceValue
    index::Int
end

struct SymbolValue
    tag::Int
end

struct StructValue
    tag::Int
    fields::Tuple
end

struct UndefinedValue end

const UNDEFINED = Literal(UndefinedValue())

struct ArrayCountBound
    reserve::Int
    stride::Int
end

const Operand = Union{Variable,Literal}

abstract type Rhs end

struct ArgRhs <: Rhs
    operand::Operand
end

struct PrimRhs <: Rhs
    operation::PrimOp
    operands::Vector{Operand}
end

struct CallRhs <: Rhs
    callee::Int
    operands::Vector{Operand}
end

PrimRhs(op::PrimOp, operands::Operand...) = PrimRhs(op, Operand[operands...])
PrimRhs(tag::Symbol, operands::Operand...) = PrimRhs(primop(tag), operands...)

struct SetVariable
    target::Int
    rhs::Rhs
end

struct ReturnValue
    value::Operand
end

struct Fail end
struct Raise
    exception::Union{String,PrimOp}
    value::Union{Nothing,Operand}
end

Raise(exception) = Raise(exception, nothing)

struct Leave
    handlers::Int
end

struct Cut
    keep::Vector{Bool}
end

struct Label
    id::Int
end

struct StatementTarget
    index::Int
end

struct ProgramCounter
    index::Int
end

struct Jump{D}
    cond::Union{Nothing,Operand}
    target::D
end

struct Enter{D}
    target::D
end

struct CutMark
    index::Int
end

struct Unassign
    variable::Int
end

struct LoopHead
    keep::Vector{Bool}
end

struct VectorGrowth
    target::Int
    rhs::PrimRhs
end

mutable struct GrowthAnalysis
    allocations::Dict{Int,Bool}
    accesses::Dict{Int,Tuple{Symbol,Int}}
    calls::Dict{Int,NamedTuple}
    dynamic::BitSet
end

GrowthAnalysis() = GrowthAnalysis(Dict(), Dict(), Dict(), BitSet())

const StraightInstruction = Union{SetVariable,ReturnValue,Fail,Raise,Leave}
const PendingInstruction = Union{StraightInstruction,Label,Jump{Label},Jump{StatementTarget},Enter{StatementTarget},
                                 CutMark,Unassign,LoopHead,VectorGrowth}
const Instruction = Union{StraightInstruction,Jump{ProgramCounter},Enter{ProgramCounter},Cut}

struct SourceLocation
    stmt::Int
    line::Int
end

struct LocatedInstruction
    instruction::Instruction
    source::Union{Nothing,SourceLocation}
end

struct FormalArgument
    slot::Int
end

struct StableDef
    tag::Symbol
    operands::Vector{Union{Literal,FormalArgument,Variable}}
    reads::Bool
end

@enum Ending Continues Raises Fails
