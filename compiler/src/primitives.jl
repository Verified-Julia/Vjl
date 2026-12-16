# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const INT_TYPES = IdDict{Any,String}(
    Int8 => "i8", Int16 => "i16", Int32 => "i32", Int64 => "i64", Int128 => "i128",
    UInt8 => "u8", UInt16 => "u16", UInt32 => "u32", UInt64 => "u64", UInt128 => "u128",
)

isfixed(T) = haskey(INT_TYPES, T)
isinteger_type(T) = isfixed(T) || T === BigInt

struct ScalarType
    model::ModelType
    lean::String
    view::String
    name::String
    junk::Bool
end

const SCALAR_TYPES = IdDict{Any,ScalarType}(
    BigInt => ScalarType(modeltype(:big), "Int", "View.big", "big", false),
    Bool => ScalarType(modeltype(:bool), "Bool", "View.bool", "bool", true),
    Nothing => ScalarType(modeltype(:nothing), "Unit", "View.nothing", "unit", false),
    Float64 => ScalarType(modeltype(:float), "Vjl.Binary64", "View.float", "f64", true),
    String => ScalarType(modeltype(:str), "Vjl.Str", "View.str", "str", false),
)

function scalar_type(@nospecialize(T))
    isfixed(T) && return ScalarType(modeltype(:int, T), "Int", "(View.int .$(INT_TYPES[T]))", INT_TYPES[T], true)
    return get(SCALAR_TYPES, T, nothing)
end

scalar_model(@nospecialize(T)) = (s = scalar_type(T); s === nothing ? nothing : s.model)
junk_model(@nospecialize(T)) = (s = scalar_type(T); s !== nothing && s.junk ? s.model : nothing)

dict_type(@nospecialize(T)) =
    T isa DataType && T <: Dict && isconcretetype(T) && isfixed(keytype(T)) && isfixed(valtype(T))

struct DictOperation
    kind::Symbol
    dictionary::DataType
end

function dict_operation(f, ats)
    dict_type(f) && isempty(ats) && return DictOperation(:empty, f)
    isempty(ats) && return nothing
    D = first(ats)
    dict_type(D) || return nothing
    K, V = keytype(D), valtype(D)
    f === length && length(ats) == 1 && return DictOperation(:size, D)
    f === haskey && ats[2:end] == [K] && return DictOperation(:has, D)
    f === getindex && ats[2:end] == [K] && return DictOperation(:get, D)
    f === get && ats[2:end] == [K, V] && return DictOperation(:getDefault, D)
    f === setindex! && ats[2:end] == [V, K] && return DictOperation(:put, D)
    return nothing
end

function dict_dispatch(D, operation)
    K = keytype(D)
    operation in (:empty, :size) && return
    for (f, types) in ((hash, (K,)), (hash, (K, UInt)), (isequal, (K, K)), (==, (K, K)),
                       (Base.hashindex, (K, Int)), (isempty, (D,)), (length, (D,)),
                       (Base.ht_keyindex, (D, K)))
        standard_method(f, types, which(f, Tuple{types...})) || unsupported("a dictionary operation redefines $f on $types")
    end
    if operation === :put
        f = Base.ht_keyindex2_shorthash!
        standard_method(f, (D, K), which(f, Tuple{D,K})) || unsupported("dictionary insertion redefines $f")
    end
end

matrix_element(T) = isfixed(T) || T === Bool || T === Float64
matrix_type(T) = T isa DataType && T <: Matrix && isconcretetype(T) && matrix_element(eltype(T))

struct MatrixOperation
    kind::Symbol
end

function matrix_operation(f, ats)
    if length(ats) == 3 && ats[2] === Int64 && ats[3] === Int64
        T = ats[1]
        f === reshape && (matrix_type(T) || T isa DataType && T <: Vector && matrix_element(eltype(T))) &&
            return MatrixOperation(:reshape)
        f === fill && matrix_element(T) && return MatrixOperation(:fill)
    end
    isempty(ats) && return nothing
    T = first(ats)
    matrix_type(T) || return nothing
    f === size && length(ats) == 1 && return MatrixOperation(:size)
    f === size && ats[2:end] == [Int64] && return MatrixOperation(:dimension)
    f === length && length(ats) == 1 && return MatrixOperation(:length)
    f === getindex && ats[2:end] in ([Int64], [Int64, Int64]) && return MatrixOperation(:get)
    f === setindex! && ats[2:end] in ([eltype(T), Int64], [eltype(T), Int64, Int64]) &&
        return MatrixOperation(:set)
    return nothing
end

function standard_method(f, ats, m::Method)
    mod = Base.moduleroot(parentmodule(m))
    mod in (Base, Core) && return true
    return f === vcat && nameof(mod) === :SparseArrays && pkgdir(mod) == joinpath(Sys.STDLIB, "SparseArrays") &&
        all(T -> isinteger_type(T) || (T <: Vector && isinteger_type(eltype(T))), ats)
end

primop(op::DictOperation) = primop(:dict, op.kind, keytype(op.dictionary), valtype(op.dictionary))

struct Primitive
    op::Union{Nothing,PrimOp}
    sel::Vector{Union{Int,Literal}}
    pure::Bool
    guard::Union{Nothing,PrimOp}
    allocation::Union{Nothing,Type}
end

Primitive(op, sel, pure; allocation = nothing) = Primitive(op, sel, pure, primitive_guard(op), allocation)

const LOAD_ORDERS = (:unordered, :monotonic, :acquire, :sequentially_consistent)

function field_read_args(T, i, ats, consts)
    n = length(ats)
    (n == 2 || n == 3 && ats[3] === Bool) && return true
    (n == 3 || n == 4 && ats[4] === Bool) && consts[3] !== nothing || return false
    order = something(consts[3])
    return Base.isfieldatomic(T, i) ? order in LOAD_ORDERS : order === :not_atomic
end

function field_store(T, i)
    isconst(T, i) && unsupported("a write to the const field $(fieldname(T, i)) of $T")
    Base.isfieldatomic(T, i) && unsupported("a write to the atomic field $(fieldname(T, i)) of $T without an ordering")
    return Primitive(primop(:setMut, i), Any[1, 3], false)
end

const FIXED_BINARY = IdDict{Any,Symbol}(
    (+) => :add, (-) => :sub, (*) => :mul, div => :div, rem => :rem, fld => :fld,
    mod => :mod, min => :min, max => :max,
)
const COMPARE = IdDict{Any,PrimOp}(
    (<) => primop(:lt), (<=) => primop(:le), (==) => primop(:eq), (!=) => primop(:ne),
    (>) => primop(:swap, primop(:lt)), (>=) => primop(:swap, primop(:le)),
)
const BIG_BINARY = IdDict{Any,Symbol}(
    (+) => :bigAdd, (-) => :bigSub, (*) => :bigMul, div => :bigDiv, rem => :bigRem,
    fld => :bigFld, mod => :bigMod,
)
const BIG_UNARY = IdDict{Any,Union{Nothing,Symbol}}((-) => :bigNeg, (+) => nothing, abs => :bigAbs)
const FLOAT_BINARY = IdDict{Any,PrimOp}(
    (+) => primop(:floatAdd), (-) => primop(:floatSub), (*) => primop(:floatMul), (/) => primop(:floatDiv),
    (<) => primop(:floatLt), (<=) => primop(:floatLe), (==) => primop(:floatEq), isequal => primop(:floatIsEqual),
    (!=) => primop(:floatNe), (>) => primop(:swap, primop(:floatLt)), (>=) => primop(:swap, primop(:floatLe)),
)
const FLOAT_UNARY = IdDict{Any,Union{Nothing,Symbol}}(
    (-) => :floatNeg, (+) => nothing, abs => :floatAbs, sqrt => :floatSqrt, isnan => :floatIsNaN,
    isfinite => :floatIsFinite, Base.decompose => :floatDecompose, Float64 => nothing, float => nothing,
)
const BOOL_OPERATIONS = IdDict{Any,Tuple{Int,Symbol}}((!) => (1, :not), (&) => (2, :and), (|) => (2, :or), (==) => (2, :boolEq))
const BOOL_INTRINSICS = IdDict{Any,Tuple{Int,Symbol}}(
    Core.Intrinsics.not_int => (1, :not), Core.Intrinsics.and_int => (2, :and), Core.Intrinsics.or_int => (2, :or),
    Core.Intrinsics.eq_int => (2, :boolEq),
)

boolean_operation(table, f, ats) =
    all(==(Bool), ats) && haskey(table, f) && first(table[f]) == length(ats) ? last(table[f]) : nothing

plain_struct(T) =
    modelled(T) === nothing && T isa DataType && isstructtype(T) && isconcretetype(T) && !(T <: Union{Tuple,Dict}) &&
    (parentmodule(T) !== Core || T <: NamedTuple || T === Core.Box) && T !== BigInt && !(T <: AbstractString)

const CURRENT_MODELS = Ref{Vector{Tuple{Any,Any}}}(Tuple{Any,Any}[])

modelled(T) = findfirst(m -> m[1] === T, CURRENT_MODELS[])

immutable_value(T) = modelled(T) !== nothing ||
    isinteger_type(T) || T === Bool || T === Nothing || T === Float64 || T === String ||
    (T isa DataType && T <: Tuple && isconcretetype(T)) || (plain_struct(T) && !ismutabletype(T))

inline_bits(@nospecialize(T)) =
    T isa DataType && modelled(T) === nothing && (T <: Tuple || plain_struct(T) && !ismutabletype(T)) &&
    Base.invoke_in_typeinf_world(isbitstype, T)

function junk_layout(@nospecialize(T), repr::ModelType)
    isfixed(T) && repr.tag === :int && return repr
    T === Float64 && repr.tag === :float && return repr
    T === Bool && unsupported("an uninitialised Bool inside an inline value can hold a byte other than 0 or 1")
    if repr.tag in (:tuple, :struct) && inline_bits(T) && length(last(repr.parameters)) == fieldcount(T)
        fields = last(repr.parameters)
        layout = Tuple(modeltype(:offset, Int(fieldoffset(T, i)), junk_layout(fieldtype(T, i), fields[i]))
                       for i in 1:fieldcount(T))
        repr.tag === :tuple && return modeltype(:tuple, layout)
        return modeltype(:struct, first(repr.parameters), layout)
    end
    unsupported("uninitialised bits of $T without a modelled value")
end

element_type(T) =
    immutable_value(T) || (T isa DataType && T <: Vector && isconcretetype(T) && element_type(eltype(T))) ||
    (plain_struct(T) && ismutabletype(T))

function vector_allocation(ctx, operation, @nospecialize(E))
    if operation === :vecEmpty && E isa DataType && E <: Vector
        return primop(:vecEmptyVV, array_element_type(ctx, eltype(E)))
    end
    return primop(operation, array_element_type(ctx, E))
end

function primitive(ctx, @nospecialize(f), ats::Vector{Any}, consts::Vector{Any})
    n = length(ats)
    P(tag, params...; sel = collect(Any, 1:n), pure = true, allocation = nothing) =
        Primitive(primop(tag, params...), sel, pure; allocation)
    constant(i) = consts[i] === nothing ? nothing : something(consts[i])

    if n == 2 && isfixed(ats[1]) && ats[1] === ats[2] && haskey(FIXED_BINARY, f)
        return P(FIXED_BINARY[f], ats[1])
    end
    if n == 1 && isfixed(ats[1])
        t = ats[1]
        f === (-) && return P(:neg, t)
        f === (+) && return P(nothing)
        f === abs && return P(:abs, t)
    end

    if n == 2 && all(isinteger_type, ats) && haskey(COMPARE, f)
        return P(COMPARE[f])
    end

    if n == 2 && all(isinteger_type, ats) && BigInt in ats && haskey(BIG_BINARY, f)
        return P(BIG_BINARY[f])
    end
    if n == 2 && ats[1] === BigInt && ats[2] === Int64
        f === (<<) && return P(:bigShl)
        f === (>>) && return P(:bigShr)
        f === (^) && return P(:bigPow)
    end
    n == 1 && ats[1] === BigInt && haskey(BIG_UNARY, f) && return P(BIG_UNARY[f])

    if n == 1 && isinteger_type(ats[1])
        (f === big || f === BigInt) && return P(:toBig)
        f isa Type && isfixed(f) && return f === ats[1] ? P(nothing) : P(:toInt, f)
    end
    if n == 2 && f === convert && constant(1) isa Type
        T = constant(1)
        ats[2] === T && return P(nothing; sel = Any[2])
        if isinteger_type(ats[2])
            T === BigInt && return P(:toBig; sel = Any[2])
            isfixed(T) && return P(:toInt, T; sel = Any[2])
        end
    end

    n == 2 && ats[1] === Float64 && ats[2] === Float64 && haskey(FLOAT_BINARY, f) && return P(FLOAT_BINARY[f])
    n == 1 && ats[1] === Float64 && haskey(FLOAT_UNARY, f) && return P(FLOAT_UNARY[f])
    if n == 1 && ats[1] === Int64 && (f === Float64 || f === float)
        return P(:floatOfInt)
    end
    if n == 2 && constant(1) === Float64 && ats[2] === UInt64 && (f === reinterpret || f === Core.Intrinsics.bitcast)
        return P(:floatFromBits; sel = Any[2])
    end

    n == 2 && ats[1] === String && ats[2] === String && f === (==) && return P(:strEq)
    n >= 1 && all(==(String), ats) && (f === (*) || f === string) && return P(:strConcat)
    n == 1 && ats[1] === String && f === length && return P(:strLength)

    (b = boolean_operation(BOOL_OPERATIONS, f, ats)) === nothing || return P(b)

    if n == 2 && f isa Colon && isfixed(ats[1]) && ats[1] === ats[2]
        return P(:unitRange, ats[1])
    end
    if n >= 1 && ats[1] isa DataType && ats[1] <: UnitRange && isfixed(eltype(ats[1]))
        t = eltype(ats[1])
        f === iterate && n == 1 && return P(:rangeFirst, t)
        f === iterate && n == 2 && ats[2] === eltype(ats[1]) && return P(:rangeNext, t)
        f === first && n == 1 && return P(:field, 1)
        f === last && n == 1 && return P(:field, 2)
        f === length && n == 1 && ats[1] === UnitRange{Int64} && return P(:rangeLength)
    end
    if n >= 1 && ats[1] === Base.OneTo{Int64}
        f === iterate && n == 1 && return P(:oneToFirst)
        f === iterate && n == 2 && ats[2] === Int64 && return P(:oneToNext)
        f === length && n == 1 && return P(:field, 1)
    end
    f === Base.OneTo && n == 1 && ats[1] === Int64 && return P(:oneTo)

    if f isa Type && f <: Vector && isconcretetype(f) && element_type(eltype(f))
        n == 0 && return P(vector_allocation(ctx, :vecEmpty, eltype(f)); pure = false)
        if n == 2 && ats[1] === UndefInitializer && ats[2] === Int64
            E = eltype(f)
            if Base.issingletontype(E)
                unique_value = literal(ctx, E.instance)
                return P(vector_allocation(ctx, :vecFill, E); sel = Any[unique_value, 2], pure = false, allocation = E)
            end
            junk = junk_model(E)
            junk === nothing || return P(:vecJunk, junk; sel = Any[2], pure = false, allocation = E)
            if Base.invoke_in_typeinf_world(Base.allocatedinline, E) &&
               (E isa Union || Base.invoke_in_typeinf_world(Base.datatype_pointerfree, E))
                inline_bits(E) || unsupported("Vector{$E}(undef, n) stores uninitialised inline bits without a modelled value")
                repr = array_element_type(ctx, E)
                junk = modeltype(:element, repr.parameters[1], junk_layout(E, repr.parameters[2]))
                return P(:vecJunk, junk; sel = Any[2], pure = false, allocation = E)
            end
            return P(vector_allocation(ctx, :vecUndef, E); sel = Any[2], pure = false, allocation = E)
        end
    end
    if f === getindex && n == 1 && constant(1) isa Type && element_type(constant(1))
        return P(vector_allocation(ctx, :vecEmpty, constant(1)); sel = Any[], pure = false)
    end
    if f === getindex && n >= 2 && constant(1) isa Type && element_type(constant(1)) &&
       all(==(constant(1)), ats[2:end])
        return P(vector_allocation(ctx, :vecOf, constant(1)); sel = collect(Any, 2:n), pure = false, allocation = constant(1))
    end
    if f === Base.vect && n >= 1 && all(==(ats[1]), ats) && element_type(ats[1])
        return P(vector_allocation(ctx, :vecOf, ats[1]); pure = false, allocation = ats[1])
    end
    if f === zeros && n == 2 && constant(1) isa Type && isinteger_type(constant(1)) && ats[2] === Int64
        T = constant(1)
        zero_arg = Literal(zero(T))
        return P(vector_allocation(ctx, :vecFill, T); sel = Any[zero_arg, 2], pure = false, allocation = T)
    end
    if f === fill && n == 2 && element_type(ats[1]) && ats[2] === Int64
        return P(vector_allocation(ctx, :vecFill, ats[1]); pure = false, allocation = ats[1])
    end
    if n >= 1 && ats[1] isa DataType && ats[1] <: Vector && element_type(eltype(ats[1]))
        E = eltype(ats[1])
        n == 1 && (f === length || f === lastindex) && return P(:vecLength; pure = false)
        n == 1 && f === isempty && return P(:vecIsEmpty; pure = false)
        n == 1 && f === first && return P(:vecFirst; pure = false)
        n == 1 && f === last && return P(:vecLast; pure = false)
        n == 1 && f === size && return P(:vecSize; pure = false)
        n == 1 && f === reverse && return P(:vecReverse; pure = false, allocation = E)
        n == 1 && f === reverse! && return P(:vecReverseInPlace; pure = false)
        n == 1 && f === empty! && return P(:vecClear; pure = false)
        n == 2 && f === append! && ats[2] === ats[1] && return P(:vecAppend; pure = false)
        n == 2 && f === vcat && ats[2] === ats[1] && return P(:vecConcat; pure = false, allocation = E)
        if isfixed(E)
            t = E
            n == 1 && f === sort! && return P(:vecSort, t; pure = false)
            n == 1 && f === sum && (E === Int64 || E === UInt64) && return P(:vecSum, t; pure = false)
            n == 1 && f === maximum && return P(:vecMaximum, t; pure = false)
            n == 1 && f === minimum && return P(:vecMinimum, t; pure = false)
        end
        n == 1 && f === sum && E === BigInt && return P(:vecBigSum; pure = false)
        n == 2 && f === (==) && ats[2] === ats[1] && isinteger_type(E) && return P(:vecEq; pure = false)
        n == 1 && f === eachindex && return P(:vecIndices; pure = false)
        n == 1 && f === copy && return P(:vecCopy; pure = false, allocation = E)
        n == 1 && f === pop! && return P(:vecPop; pure = false)
        n == 1 && f === iterate &&
            return P(:vecIter; sel = Any[1, Literal(Int64(1))], pure = false)
        n == 2 && f === iterate && ats[2] === Int64 && return P(:vecIter; pure = false)
        n == 2 && f === getindex && ats[2] === Int64 && return P(:vecGet; pure = false)
        n == 2 && f === getindex && ats[2] === UnitRange{Int64} && return P(:vecSlice; pure = false, allocation = E)
        n == 2 && f === push! && ats[2] === E && return P(:vecPush; pure = false)
        n == 3 && f === setindex! && ats[2] === E && ats[3] === Int64 &&
            return P(:vecSet; pure = false)
    end
    if n == 2 && f === in && isinteger_type(ats[1]) && ats[2] isa DataType && ats[2] <: Vector &&
       eltype(ats[2]) === ats[1]
        return P(:vecContains; pure = false)
    end

    if n >= 2 && ats[1] isa DataType && ats[1] <: Tuple && constant(2) isa Int
        i = constant(2)
        1 <= i <= fieldcount(ats[1]) || return nothing
        f === getindex && n == 2 && return P(:field, i; sel = Any[1])
        f === Base.indexed_iterate && return P(:indexedIterate, i; sel = Any[1])
    end

    if f === getproperty && n == 2 && constant(2) isa Symbol && exception_struct(ats[1]) &&
       hasfield(ats[1], constant(2)) && default_method(f, ats)
        return P(:definedField, Base.fieldindex(ats[1], constant(2)); sel = Any[1])
    end
    if f === getproperty && n == 2 && constant(2) isa Symbol && plain_struct(ats[1]) &&
       hasfield(ats[1], constant(2)) && default_method(f, ats)
        i = Base.fieldindex(ats[1], constant(2))
        return ismutabletype(ats[1]) ? P(:getMut, i; sel = Any[1], pure = false) :
               P(:field, i; sel = Any[1])
    end
    if f === setproperty! && n == 3 && constant(2) isa Symbol && plain_struct(ats[1]) &&
       ismutabletype(ats[1]) && hasfield(ats[1], constant(2)) && default_method(f, ats) &&
       ats[3] <: fieldtype(ats[1], constant(2))
        i = Base.fieldindex(ats[1], constant(2))
        return field_store(ats[1], i)
    end
    return nothing
end

default_method(f, ats) = parentmodule(which(f, Tuple{ats...})) === Base

function builtin(ctx, @nospecialize(f), ats::Vector{Any}, consts::Vector{Any}, @nospecialize(result))
    n = length(ats)
    P(tag, params...; sel = collect(Any, 1:n), pure = true) = Primitive(primop(tag, params...), sel, pure)
    constant(i) = consts[i] === nothing ? nothing : something(consts[i])
    f === Core.tuple && return P(:tuple)
    if (f === Core.getglobal || f === Core.getfield) && n >= 2 && ats[1] === Module && result isa Core.Const
        n == 2 && return :static
        n == 3 && f === Core.getfield && ats[3] === Bool && return :static
        if n == 3 || n == 4 && f === Core.getfield && ats[4] === Bool
            order = constant(3)
            (order in LOAD_ORDERS || f === Core.getfield && order === :not_atomic) && return :static
        end
        return nothing
    end
    f === (===) && n == 2 && ats[1] === BigInt && ats[2] === BigInt && return nothing
    f === (===) && n == 2 && ctx.exceptions && any(T -> typeintersect(T, Exception) !== Union{}, ats) &&
        !any(T -> T in (DivideError, UndefRefError), ats) && return nothing
    f === (===) && n == 2 && !isempty(CURRENT_MODELS[]) &&
        !all(T -> all(V -> isconcretetype(V) && modelled(V) === nothing, Base.uniontypes(T)), ats) && return nothing
    f === (===) && n == 2 && return P(:egal)
    if f === Core.getfield && n >= 2 && ats[1] isa DataType && isconcretetype(ats[1])
        T = ats[1]
        c = constant(2)
        i = c isa Symbol && hasfield(T, c) ? Base.fieldindex(T, c) : c isa Int ? c : 0
        1 <= i <= fieldcount(T) || return nothing
        field_read_args(T, i, ats, consts) || unsupported("the access order for field $(fieldname(T, i)) of $T")
        T <: Tuple && return P(:field, i; sel = Any[1])
        exception_struct(T) && return P(:definedField, i; sel = Any[1])
        plain_struct(T) || return nothing
        return ismutabletype(T) ? P(:getMut, i; sel = Any[1], pure = false) :
               P(:field, i; sel = Any[1])
    end
    if f === Core.isdefined && n == 2 && !(result isa Core.Const) && plain_struct(ats[1]) &&
       ismutabletype(ats[1])
        c = constant(2)
        i = c isa Symbol && hasfield(ats[1], c) ? Base.fieldindex(ats[1], c) : c isa Int ? c : 0
        1 <= i <= fieldcount(ats[1]) || return nothing
        return P(:isAssigned, i; sel = Any[1], pure = false)
    end
    if f === Core.setfield! && n == 3 && plain_struct(ats[1]) && ismutabletype(ats[1])
        c = constant(2)
        i = c isa Symbol && hasfield(ats[1], c) ? Base.fieldindex(ats[1], c) : c isa Int ? c : 0
        1 <= i <= fieldcount(ats[1]) && ats[3] <: fieldtype(ats[1], i) || return nothing
        return field_store(ats[1], i)
    end
    if f === Core.typeassert && n == 2 && constant(2) isa Type
        ats[1] <: constant(2) && return P(nothing; sel = Any[1])
        test = type_test(ctx, constant(2), ats[1])
        test isa TupleTest && return (:assert, test)
        test === nothing || return Primitive(primop(:assertType, test), Any[1], true)
    end
    if f === Core.isa && n == 2 && !(result isa Core.Const) && constant(2) isa Type
        test = type_test(ctx, constant(2), ats[1])
        test isa TupleTest && return (:isa, test)
        test === nothing || return P(:isa, test; sel = Any[1])
    end
    if (f === Core.apply_type || f === Core.typeof || f === Core.fieldtype || f === Core.isa ||
        f === Core.sizeof || f === Core.nfields || f === Core.isdefined) && result isa Core.Const
        return :static
    end
    f === (<:) && n == 2 && constant(1) isa Type && constant(2) isa Type &&
        result isa Core.Const && return :static
    if f isa Core.IntrinsicFunction
        representable_constant(result) && return :static

        if n == 2 && constant(1) isa Type && isfixed(constant(1)) && isfixed(ats[2])
            T = constant(1)
            A = ats[2]
            if (f === Core.Intrinsics.sext_int && A <: Signed && sizeof(T) > sizeof(A)) ||
               (f === Core.Intrinsics.zext_int && A <: Unsigned && sizeof(T) > sizeof(A)) ||
               (f === Core.Intrinsics.trunc_int && sizeof(T) < sizeof(A)) ||
               (f === Core.Intrinsics.bitcast && sizeof(T) == sizeof(A))
                return P(:wrapTo, T; sel = Any[2])
            end
        end
        if n == 2 && isfixed(ats[1]) && ats[1] === ats[2]
            t = ats[1]
            f === Core.Intrinsics.add_int && return P(:add, t)
            f === Core.Intrinsics.sub_int && return P(:sub, t)
            f === Core.Intrinsics.mul_int && return P(:mul, t)
            f === Core.Intrinsics.eq_int && return P(:eq)
            f === Core.Intrinsics.ne_int && return P(:ne)
            signed = ats[1] <: Signed
            (f === Core.Intrinsics.slt_int && signed || f === Core.Intrinsics.ult_int && !signed) &&
                return P(:lt)
            (f === Core.Intrinsics.sle_int && signed || f === Core.Intrinsics.ule_int && !signed) &&
                return P(:le)
        end
        if n == 1 && isfixed(ats[1]) && f === Core.Intrinsics.neg_int
            return P(:neg, ats[1])
        end
        if n == 2 && isfixed(ats[1]) && isfixed(ats[2])
            t = ats[1]
            same = ats[1] === ats[2]
            op = f === Core.Intrinsics.and_int && same ? :and : f === Core.Intrinsics.or_int && same ? :or :
                 f === Core.Intrinsics.xor_int && same ? :xor : f === Core.Intrinsics.shl_int ? :shl :
                 f === Core.Intrinsics.lshr_int ? :lshr :
                 f === Core.Intrinsics.ashr_int && ats[1] <: Signed ? :ashr : nothing
            op === nothing || return P(:bit2, op, t)
        end
        if n == 1 && isfixed(ats[1])
            t = ats[1]
            op = f === Core.Intrinsics.not_int ? :not : f === Core.Intrinsics.ctpop_int ? :ones :
                 f === Core.Intrinsics.cttz_int ? :trailing : f === Core.Intrinsics.ctlz_int ? :leading : nothing
            op === nothing || return P(:bit1, op, t)
        end
        (b = boolean_operation(BOOL_INTRINSICS, f, ats)) === nothing || return P(b)
    end
    return nothing
end

struct TupleTest
    n::Int
    fields::Vector{Any}
end

function type_test(ctx, @nospecialize(T), @nospecialize(S))
    alone(@nospecialize(U)) = all(V -> V === T || typeintersect(V, U) === Union{}, Base.uniontypes(S))
    modelled(T) === nothing || return nothing
    T isa Type && T <: Exception && Base.moduleroot(parentmodule(T)) in (Core, Base) && !modelled_exception(T) &&
        return nothing
    isempty(CURRENT_MODELS[]) || all(V -> isconcretetype(V) && modelled(V) === nothing, Base.uniontypes(S)) ||
        return nothing
    scalar = scalar_model(T)
    scalar === nothing || return scalar
    if T isa DataType && T <: Vector && isconcretetype(T) && element_type(eltype(T))
        return modeltype(:vec, array_element_type(ctx, eltype(T)))
    end
    if T isa DataType && T <: Tuple && isconcretetype(T)
        alone(NTuple{fieldcount(T),Any}) && return modeltype(:tuple, fieldcount(T))
        fields = Any[type_test(ctx, F, Any) for F in fieldtypes(T)]
        any(isnothing, fields) && return nothing
        return TupleTest(fieldcount(T), fields)
    end
    Base.issingletontype(T) && return modeltype(:sym, tag!(ctx, T.instance))
    exception_struct(T) && return modeltype(:struct, struct_tag!(ctx, T))
    plain_struct(T) && struct_key(T) !== T && !alone(struct_key(T)) && return nothing
    plain_struct(T) && return modeltype(ismutabletype(T) ? :mut : :struct, struct_tag!(ctx, T))
    return nothing
end

const DISPATCH_SCALARS = Any[Int64, Bool, Nothing, BigInt, Float64, String, Int8, Int16, Int32, Int128,
                             UInt8, UInt16, UInt32, UInt64, UInt128]

function candidates(ctx, @nospecialize(T), hints = Any[])
    elements = Any[DISPATCH_SCALARS; ctx.types]
    universe = Any[Base.uniontypes(T); elements; Any[Vector{E} for E in elements]; hints]
    found = Tuple{Any,Any}[]
    for U in sort!(unique(universe); by = U -> sprint(show, U))
        U <: T && isconcretetype(U) || continue
        test = try
            type_test(ctx, U, T)
        catch e
            e isa Unsupported || rethrow()
            nothing
        end
        test === nothing || push!(found, (U, test))
    end
    return found
end
