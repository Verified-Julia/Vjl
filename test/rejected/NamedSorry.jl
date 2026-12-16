function named_sorry(sorry::Int64)
    @requires sorry < 100
    @ensures result == sorry + 1
    return sorry
end
