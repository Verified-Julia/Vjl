# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using SHA

const PRIMITIVE_SOURCE_COMMIT = "c1ac32ab73354bbe9bb767f91e0a2b857141fe70"
const PRIMITIVE_METHODS_FILE = joinpath(@__DIR__, "..", "primitive-methods.tsv")

@enum BuiltinLowering ReadGlobal WriteGlobal SelectValue BooleanXor ExtendBoolean SplatCall TestTuple AssertTuple

struct BuiltinExpansion{D}
    kind::BuiltinLowering
    caller::Int
    statement::Int
    first::D
    after::D
    output::Union{Nothing,SetVariable}
end

struct PendingBuiltin
    callee::Core.Builtin
    signature::Type
    inferred::Any
    operands::Tuple
    expansion::BuiltinExpansion{Label}
end

const EvidenceOperation = Union{PrimOp,Nothing,MatrixOperation,Symbol,Tuple{PrimOp,PrimOp},BuiltinExpansion{ProgramCounter}}

operation_text(op::PrimOp) = primitive_ir(op)
operation_text(::Nothing) = "identity"
operation_text(m::MatrixOperation) = "matrix $(m.kind)"
operation_text(e::BuiltinExpansion) = "expand $(e.kind)"
operation_text(op::Tuple) = join(operation_text.(op), " and ")
operation_text(kind::Symbol) = kind === :typedVectorCollection ? "typed vector collection" : error("unknown lowering $kind")

function operation_tags(op::PrimOp)
    if info(op).keyed
        return (Symbol(op.tag, ".", first(op.parameters)),)
    end
    nested = (tag for p in op.parameters if p isa PrimOp for tag in operation_tags(p))
    return (op.tag, nested...)
end

operation_tags(::Nothing) = (:id,)
operation_tags(::Union{MatrixOperation,Symbol,BuiltinExpansion}) = ()
operation_tags(ops::Tuple) = Tuple(tag for op in ops for tag in operation_tags(op))

struct SelectedOperand
    name::Union{Nothing,String}
    type::Any
    literal::Any
end

struct PrimitiveSelection
    role::Symbol
    callee::String
    signature::Any
    method::Method
    result::Any
    operands::Tuple
    operation::EvidenceOperation
end

function select_evidence!(lw, role, callee, signature, result, operands, operation; statement = lw.current)
    method = try
        which(signature)
    catch
        unsupported("no unique Julia method for $(sig_string(signature))")
    end
    callee_name = callee isa DataType ? string(callee.name.name) : string(callee)
    selection = PrimitiveSelection(role, callee_name, signature, method, CC.widenconst(result), operands, operation)
    lw.ctx.selections[(lw.fn.sig, statement, signature, operands, operation)] = selection
end

function operand_shape(args, names = Iterators.repeated(nothing))
    return Tuple(begin
        value = arg.c === nothing ? nothing : something(arg.c)
        literal = if name === nothing
            value isa Union{Type,Symbol} ? value : nothing
        else
            value isa Union{Bool,Integer,Symbol} ? value : nothing
        end
        SelectedOperand(name, arg.T, literal)
    end for (arg, name) in zip(args, names))
end

function operand_text(o::SelectedOperand)
    if o.name === nothing
        return o.literal === nothing ? string(o.type) : repr(o.literal)
    end
    binding = "$(o.name)::$(o.type)"
    return o.literal === nothing ? binding : "$binding = $(repr(o.literal))"
end

operand_text(operands::Tuple) = join(operand_text.(operands), ", ")

function primitive_source(method, role, hashes)
    if iszero(method.line) && method.module === Core
        return "Julia runtime", "0", string(Base.GIT_VERSION_INFO.commit)
    end
    root = realpath(joinpath(Sys.BINDIR, "..", "share", "julia"))
    path = Base.find_source_file(string(method.file))
    if path === nothing || !isfile(path)
        relocated = match(r"/share/julia/(stdlib/.*)$", string(method.file))
        relocated === nothing || (path = joinpath(root, relocated[1]))
    end
    role === :library && (path === nothing || !isfile(path)) && return string(method.file), string(method.line), "unavailable"
    path !== nothing && isfile(path) || unsupported("the source for $(method.sig) at $(method.file):$(method.line) is unavailable")
    path = realpath(path)
    source = if role === :library
        basename(path)
    else
        file = relpath(path, root)
        startswith(file, "..") && unsupported("the Julia source of $(method.sig) resolves outside the installed Julia tree")
        file
    end
    digest = get!(hashes, path) do
        open(io -> bytes2hex(sha256(io)), path)
    end
    return source, string(method.line), digest
end

struct PrimitiveEvidence
    columns::Vector{String}
    operation::EvidenceOperation
end

function expansion_text(ctx, e::BuiltinExpansion{ProgramCounter})
    fn = ctx.fns[e.caller+1]
    steps = ["$pc $(render_instruction(fn.code[pc+1].instruction))" for pc in e.first.index:e.after.index-1]
    result = e.output === nothing ? "no stored result" : "$(e.after.index) $(render_instruction(e.output))"
    return "$(operation_text(e)) in $(fn.name) statement $(e.statement) [$(join(steps, " | "))] => $result"
end

function selected_primitives(ctx; include_library = true, show_expansions = false)
    hashes = Dict{String,String}()
    rows = Dict{Vector{String},PrimitiveEvidence}()
    normalize(x) = replace(string(x), string(ctx.mod) => "Program", string(nameof(ctx.mod)) => "Program")
    for selection in values(ctx.selections)
        (; role, callee, signature, method, result, operands, operation) = selection
        !include_library && role === :library && continue
        source, line, digest = primitive_source(method, role, hashes)
        operation_column = show_expansions && operation isa BuiltinExpansion ?
                           expansion_text(ctx, operation) : operation_text(operation)
        columns = [string(role), normalize(callee), normalize(method.module), normalize(method.sig), source,
                   line, digest, normalize(signature), normalize(result),
                   normalize(Base.invokelatest(operand_text, operands)), operation_column]
        rows[columns] = PrimitiveEvidence(columns, operation)
    end
    return sort!(collect(values(rows)); by = e -> join(e.columns, '\t'))
end

primitive_evidence(ctx) = [e.columns for e in selected_primitives(ctx; show_expansions = true)]

function method_key(evidence::PrimitiveEvidence)
    op = evidence.operation
    tags = operation_tags(op)
    family = op === nothing || isempty(tags) ? operation_text(op) : join(tags, "+")
    return join([evidence.columns[2:7]; family], '\t')
end

function check_primitive_sources(ctx)
    Base.GIT_VERSION_INFO.commit == PRIMITIVE_SOURCE_COMMIT ||
        unsupported("primitive selection requires Julia source revision $PRIMITIVE_SOURCE_COMMIT")
    methods = Set(eachline(PRIMITIVE_METHODS_FILE))
    for evidence in selected_primitives(ctx; include_library = false)
        row = evidence.columns
        key = method_key(evidence)
        key in methods || unsupported("no reviewed primitive selection for $(row[8]) at $(row[5]):$(row[6]) with $(row[11])")
    end
end
