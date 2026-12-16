function cmpabs(a::Int, b::Int)
  @requires typemin(Int) < a && typemin(Int) < b
  @ensures result == (abs(old(a)) > abs(old(b)) ? 1 : (abs(old(a)) == abs(old(b)) ? 0 : -1))
  a = abs(a)
  b = abs(b)
  if a > b
    return 1
  elseif a == b
    return 0
  else
    return -1
  end
end
