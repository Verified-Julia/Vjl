function with_length(words::Vector{UInt64})
    return (words, length(words))
end

function count_words(words::Vector{UInt64})
    @ensures result == length(words)
    return with_length(words)[2]
end
