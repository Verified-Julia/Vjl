# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function lower_dict(lw, dict::DictOperation, args)
    operation, D = dict.kind, dict.dictionary
    op = primop(dict)
    if operation === :empty
        rows = bind!(lw, PrimRhs(op))
        return PrimRhs(primop(:newMut, struct_tag!(lw.ctx, D)), rows)
    end
    ops = [a.op() for a in args]
    d = first(ops)
    rows = bind!(lw, PrimRhs(primop(:getMut, 1), d))
    if operation === :put
        push!(lw.fn.storage.writes, StorageAccess(:write, Any, first(args).raw, "setindex!", lw.current))
        updated = bind!(lw, PrimRhs(op, rows, ops[3], ops[2]))
        bind!(lw, PrimRhs(primop(:setMut, 1), d, updated))
        return ArgRhs(d)
    end
    if operation === :get && lw.catchable
        present = bind!(lw, PrimRhs(primop(DictOperation(:has, D)), rows, ops[2]))
        guard!(lw, present, op; value = () -> raised_value!(lw, op, ops))
    end
    operation === :get && lw.ctx.exceptions && (op = recording_exception(lw, op))
    return PrimRhs(op, rows, ops[2:end]...)
end
