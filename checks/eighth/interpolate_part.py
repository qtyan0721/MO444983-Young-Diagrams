def partitions(n,m):
 if n==0:yield ()
 for a in range(1,min(n,m)+1):
  for d in partitions(n-a,a):yield (a,)+d
