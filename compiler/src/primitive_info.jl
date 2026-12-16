# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

Base.@kwdef struct PrimitiveInfo
    guard::Union{Nothing,Symbol} = nothing
    typed_guard::Bool = false
    heap_exception::Bool = false
    bounds_checked::Bool = false
    fresh::Bool = false
    growth_start::Symbol = :none
    storage::Symbol = :none
    julia_name::String = ""
    header::Symbol = :none
    stable_read::Bool = false
    growth::Symbol = :none
    keyed::Bool = false
end

tagged(tag; fields...) = tag => PrimitiveInfo(; fields...)

const PRIMITIVES = Dict{Symbol,PrimitiveInfo}(
    tagged(:div; guard = :guardDiv, typed_guard = true),
    tagged(:fld; guard = :guardFld, typed_guard = true),
    tagged(:toInt; guard = :guardToInt, typed_guard = true),
    tagged(:assertType; guard = :isa, typed_guard = true),
    tagged(:rem; guard = :guardNonzero),
    tagged(:mod; guard = :guardNonzero),
    tagged(:bigDiv; guard = :guardNonzero),
    tagged(:bigRem; guard = :guardNonzero),
    tagged(:bigFld; guard = :guardNonzero),
    tagged(:bigMod; guard = :guardNonzero),
    tagged(:bigPow; heap_exception = true),
    tagged(:floatSqrt; guard = :guardSqrt),
    tagged(:dict; keyed = true),
    tagged(:bit1; keyed = true),
    tagged(:bit2; keyed = true),
    tagged(:newMut; fresh = true),
    tagged(:newMutJunk; fresh = true),
    tagged(:newMutOfTuple; fresh = true),
    tagged(:getMut; heap_exception = true),
    tagged(:vecEmpty; fresh = true, growth_start = :empty),
    tagged(:vecEmptyVV; fresh = true, growth_start = :empty),
    tagged(:vecOf; fresh = true, growth_start = :filled),
    tagged(:vecFill; fresh = true, growth_start = :filled, heap_exception = true),
    tagged(:vecUndef; fresh = true, growth_start = :filled, heap_exception = true),
    tagged(:vecJunk; fresh = true, growth_start = :filled, heap_exception = true),
    tagged(:vecCopy; fresh = true, header = :read),
    tagged(:vecConcat; fresh = true),
    tagged(:vecReverse; fresh = true, header = :read, heap_exception = true),
    tagged(:vecSlice; fresh = true, header = :read, heap_exception = true, guard = :guardIndex, bounds_checked = true),
    tagged(:vecLength; header = :read, stable_read = true),
    tagged(:vecIsEmpty; header = :read, stable_read = true),
    tagged(:vecIndices; header = :read, stable_read = true),
    tagged(:vecSize; header = :read),
    tagged(:vecIter; header = :read, heap_exception = true),
    tagged(:vecGet; header = :read, guard = :guardIndex, bounds_checked = true),
    tagged(:vecFirst; header = :read, guard = :guardNonempty, bounds_checked = true),
    tagged(:vecLast; header = :read, guard = :guardNonempty, bounds_checked = true),
    tagged(:vecMaximum; guard = :guardNonempty),
    tagged(:vecMinimum; guard = :guardNonempty),
    tagged(:vecSet; header = :result, storage = :write, julia_name = "setindex!", guard = :guardIndex, bounds_checked = true),
    tagged(:vecSort; header = :result, storage = :write, julia_name = "sort!"),
    tagged(:vecReverseInPlace; header = :result, storage = :write, julia_name = "reverse!", heap_exception = true),
    tagged(:vecPush; header = :result, storage = :resize, julia_name = "push!", growth = :element),
    tagged(:vecAppend; header = :result, storage = :resize, julia_name = "append!", growth = :bulk),
    tagged(:vecClear; header = :result, storage = :resize, julia_name = "empty!"),
    tagged(:vecPop; header = :read, storage = :resize, julia_name = "pop!", guard = :guardNonempty))

const UNLISTED_PRIMITIVE = PrimitiveInfo()

info(tag::Symbol) = get(PRIMITIVES, tag, UNLISTED_PRIMITIVE)
info(op::PrimOp) = info(op.tag)

function primitive_guard(op::PrimOp)
    i = info(op)
    i.guard === nothing && return nothing
    return i.typed_guard ? primop(i.guard, only(op.parameters)) : primop(i.guard)
end

primitive_guard(::Nothing) = nothing

fresh_result(::Rhs) = false
fresh_result(r::PrimRhs) = info(r.operation).fresh
