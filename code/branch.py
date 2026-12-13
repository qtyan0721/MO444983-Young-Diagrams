def trans(v):return tuple(sum(x>j for x in v) for j in range(v[0]))
