# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const FrequencyTicket = Tuple{Int64,Int64,BigInt,BigInt}
const FREQUENCY_TICKET_CAPACITY = 281508828294521375

@spec positive_rows(counts::Vector{Int64}) = count(c -> c > 0, counts)

@spec function likelihood(counts::Vector{Int64}, allocation::Vector{Int64}, rows::Int64)
    @decreases rows
    return rows <= 0 ? big(1) :
        likelihood(counts, allocation, rows - 1) * big(allocation[rows])^counts[rows]
end

@spec function dominates_allocations(counts::Vector{Int64}, rows::Int64, remaining::Int64,
                                     accumulated::BigInt, score::BigInt)
    @decreases rows
    return if rows <= 0
        remaining != 0 || accumulated <= score
    elseif counts[rows] == 0
        dominates_allocations(counts, rows - 1, remaining, accumulated, score)
    else
        all(a -> dominates_allocations(counts, rows - 1, remaining - a,
                                       accumulated * big(a)^counts[rows], score), 1:remaining)
    end
end

@spec supported_frequency(count::Int64, frequency::Int64) =
    count == 0 ? frequency == 0 : frequency >= 1

@spec support_feasible(counts::Vector{Int64}, allocation::Vector{Int64}, budget::Int64) =
    length(allocation) == length(counts) && sum(allocation) == budget &&
    all(i -> supported_frequency(counts[i], allocation[i]), eachindex(counts))

@spec kl_optimal(counts::Vector{Int64}, allocation::Vector{Int64}, budget::Int64) =
    support_feasible(counts, allocation, budget) &&
    dominates_allocations(counts, length(counts), budget, big(1),
                          likelihood(counts, allocation, length(counts)))

function frequency_normalisation(counts::Vector{Int64}, budget::Int64)
    @requires budget >= 1 && all(c -> c >= 0, counts) &&
              4 * (positive_rows(counts) - 1) <= FREQUENCY_TICKET_CAPACITY
    @ensures positive_rows(counts) == 0 || budget < positive_rows(counts) ?
             isempty(result) : kl_optimal(counts, result, budget)
    r, total = frequency_totals(counts)
    if r == 0 || budget < r
        return Int64[]
    end
    upper = frequency_upper(counts, total, r, budget)
    excess = frequency_excess(upper, budget)
    if excess == 0
        return upper
    end
    tickets = frequency_tickets(counts, total, r, budget)
    pivot = frequency_select(tickets, excess)
    return frequency_decrement(upper, tickets, pivot)
end

function frequency_totals(counts::Vector{Int64})
    r = 0
    total = big(0)
    i = 0
    while i < length(counts)
        i += 1
        c = counts[i]
        if c > 0
            r += 1
            total += c
        end
    end
    return (r, total)
end

function frequency_window(c::Int64, total::BigInt, r::Int64, budget::Int64)
    if c == 0
        return (0, 0)
    end
    lower = max(big(1), fld(c * (big(budget) - r + 2) - 1, total))
    upper = min(big(budget) - r + 1, fld(c * (big(budget) + r - 2), total) + 1)
    return (Int64(lower), Int64(upper))
end

function frequency_upper(counts::Vector{Int64}, total::BigInt, r::Int64, budget::Int64)
    allocation = copy(counts)
    i = 0
    while i < length(counts)
        i += 1
        allocation[i] = frequency_window(counts[i], total, r, budget)[2]
    end
    return allocation
end

function frequency_excess(upper::Vector{Int64}, budget::Int64)
    excess = -big(budget)
    i = 0
    while i < length(upper)
        i += 1
        excess += upper[i]
    end
    return Int64(excess)
end

function frequency_tickets(counts::Vector{Int64}, total::BigInt, r::Int64, budget::Int64)
    tickets = FrequencyTicket[]
    i = 0
    while i < length(counts)
        i += 1
        c = counts[i]
        lower, upper = frequency_window(c, total, r, budget)
        j = lower
        while j < upper
            j += 1
            push!(tickets, (i, j, big(j)^c, big(j - 1)^c))
        end
    end
    return tickets
end

function frequency_decrement(upper::Vector{Int64}, tickets::Vector{FrequencyTicket}, pivot::FrequencyTicket)
    allocation = copy(upper)
    i = 0
    while i < length(tickets)
        i += 1
        t = tickets[i]
        if !ticket_before(pivot, t)
            row = t[1]
            allocation[row] -= 1
        end
    end
    return allocation
end

function ticket_before(a::FrequencyTicket, b::FrequencyTicket)
    left = a[3] * b[4]
    right = b[3] * a[4]
    if left == right
        return a[1] < b[1] || (a[1] == b[1] && a[2] < b[2])
    end
    return left < right
end

function ticket_min(a::FrequencyTicket, b::FrequencyTicket)
    return ticket_before(a, b) ? a : b
end

function ticket_max(a::FrequencyTicket, b::FrequencyTicket)
    return ticket_before(a, b) ? b : a
end

function ticket_median5(a::FrequencyTicket, b::FrequencyTicket, c::FrequencyTicket,
                        d::FrequencyTicket, e::FrequencyTicket)
    x = ticket_max(ticket_min(a, b), ticket_min(c, d))
    y = ticket_min(ticket_max(a, b), ticket_max(c, d))
    return ticket_max(ticket_min(x, y), ticket_min(e, ticket_max(x, y)))
end

function ticket_medians(tickets::Vector{FrequencyTicket})
    medians = FrequencyTicket[]
    i = 0
    while i <= length(tickets) - 5
        push!(medians, ticket_median5(tickets[i + 1], tickets[i + 2], tickets[i + 3],
                                     tickets[i + 4], tickets[i + 5]))
        i += 5
    end
    return medians
end

function ticket_partition(tickets::Vector{FrequencyTicket}, pivot::FrequencyTicket, lower::Bool)
    part = FrequencyTicket[]
    i = 0
    while i < length(tickets)
        i += 1
        t = tickets[i]
        if lower ? ticket_before(t, pivot) : ticket_before(pivot, t)
            push!(part, t)
        end
    end
    return part
end

function frequency_pivot(tickets::Vector{FrequencyTicket})::FrequencyTicket
    if length(tickets) < 5
        return tickets[1]
    end
    medians = ticket_medians(tickets)
    return frequency_select(medians, div(length(medians) + 1, 2))
end

function frequency_select(tickets::Vector{FrequencyTicket}, rank::Int64)::FrequencyTicket
    pivot = frequency_pivot(tickets)
    lower = ticket_partition(tickets, pivot, true)
    if rank <= length(lower)
        return frequency_select(lower, rank)
    end
    upper = ticket_partition(tickets, pivot, false)
    last_equal = length(tickets) - length(upper)
    if rank > last_equal
        return frequency_select(upper, rank - last_equal)
    end
    return pivot
end
