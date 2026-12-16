# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const EXCEPTION_TAGS = IdDict{Any,Int}(
    ErrorException => 2, BoundsError => 9, DivideError() => 10, KeyError => 11, InexactError => 12,
    DomainError => 13, ArgumentError => 14, UndefRefError() => 15,
)

const MODELLED_EXCEPTIONS = ("ErrorException", "BoundsError", "DivideError", "KeyError", "InexactError",
                             "DomainError", "ArgumentError", "UndefRefError")

const EMPTY_ARRAY = "array must be non-empty"
const EMPTY_REDUCTION = "reducing over an empty collection is not allowed; consider supplying `init` to the reducer"
const MEMORY_SIZE = "invalid GenericMemory size: the number of elements is either negative or too large for system address width"

exception_struct(@nospecialize(T)) = T isa DataType && haskey(EXCEPTION_TAGS, T)

modelled_exception(@nospecialize(T)) =
    exception_struct(T) || (T isa DataType && Base.issingletontype(T) && haskey(EXCEPTION_TAGS, T.instance))

const OPAQUE_EXCEPTION = Literal(StructValue(5, ()))

exception_literal(T::DataType, fields::Literal...) = Literal(StructValue(EXCEPTION_TAGS[T], fields))
exception_value(T::DataType, fields::Operand...) = PrimRhs(primop(:struct, EXCEPTION_TAGS[T]), fields...)
message_error(T::DataType, msg::String) = exception_literal(T, Literal(msg))

function bounds_error!(lw, indices::Operand...)
    i = bind!(lw, PrimRhs(:tuple, indices...))
    return bind!(lw, exception_value(BoundsError, UNDEFINED, i))
end

function raised_value!(lw, op::PrimOp, ops)
    tag = op.tag
    tag in (:div, :fld, :rem, :mod, :bigDiv, :bigRem, :bigFld, :bigMod) && return literal(lw.ctx, DivideError())
    tag === :dict && op.parameters[1] === :get && return bind!(lw, exception_value(KeyError, ops[2]))
    tag === :toInt && return exception_literal(InexactError, UNDEFINED, UNDEFINED)
    tag === :floatSqrt && return bind!(lw, exception_value(DomainError, ops[1], UNDEFINED))
    tag in (:vecGet, :vecSlice) && return bounds_error!(lw, ops[2])
    tag === :vecSet && return bounds_error!(lw, ops[3])
    tag === :vecFirst && return bounds_error!(lw, Literal(Int64(1)))
    tag === :vecLast && return bounds_error!(lw, Literal(Int64(0)))
    tag === :vecPop && return message_error(ArgumentError, EMPTY_ARRAY)
    tag in (:vecMaximum, :vecMinimum) && return message_error(ArgumentError, EMPTY_REDUCTION)
    tag === :assertType && return OPAQUE_EXCEPTION
    unsupported("the exception raised by PrimTag.$tag")
end

function opaque_exception(exception)
    exception isa String && !(exception in MODELLED_EXCEPTIONS) ||
        error("the raised $exception needs its modelled value")
    return OPAQUE_EXCEPTION
end

function raised_statement_value!(lw, i, st)
    haskey(lw.rethrows, i) && return caught_value!(lw, i)
    x, message = thrown_operand(lw, st)
    x === nothing && return UNDEFINED
    i in lw.opaque_throws && return UNDEFINED
    rethrown(lw, st) && !(i in lw.scoped_rethrows) && return UNDEFINED
    known_when_raised(lw, i, x) || return UNDEFINED
    value = try
        operand(lw, x)
    catch e
        e isa Unsupported || rethrow()
        return UNDEFINED
    end
    return message ? bind!(lw, exception_value(ErrorException, value)) : value
end

function throw_class(lw, st)
    st isa Core.Const && (st = st.val)
    st isa Expr && st.head === :call || return "Exception"
    x = thrown(lw, st)
    T = if x === nothing
        f = lattice(lw, st.args[1])
        f isa Core.Const || return "Exception"
        ts = Any[widened(lw, a) for a in st.args[2:end]]
        Base.infer_exception_type(f.val, Tuple{ts...})
    else
        widened(lw, x)
    end
    T isa DataType && isconcretetype(T) || return "Exception"
    return string(nameof(T))
end

function caught_value!(lw, i)
    value = Variable(saved_exception(lw, lw.rethrows[i]))
    push!(lw.uses[i], value.index)
    return value
end

function thrown_operand(lw, st)
    x = thrown(lw, st)
    x === nothing || return x, false
    message = error_message(lw, st)
    return message, message !== nothing
end

known_when_raised(lw, i, @nospecialize(x)) =
    haskey(lw.builders, i) || !(x isa Union{Core.SSAValue,Core.SlotNumber}) ||
    (x isa Core.SSAValue && !lw.dead[x.id]) || representable_constant(lattice(lw, x))

representable_constant(@nospecialize(L)) = L isa Core.Const && representable(L.val)

function error_message(lw, @nospecialize(st))
    Meta.isexpr(st, :(=)) && (st = st.args[2])
    st isa Expr && st.head === :call && length(st.args) == 2 || return nothing
    f = called(lw, st.args[1])
    f !== nothing && something(f) === error && widened(lw, st.args[2]) === String || return nothing
    m = which(error, Tuple{String})
    m.module === Base && m.sig === Tuple{typeof(error), AbstractString} || return nothing
    return st.args[2]
end
