function first_element(xs::Vector)
    @requires !isempty(xs)
    @ensures result == xs[1]
    return xs[1]
end
