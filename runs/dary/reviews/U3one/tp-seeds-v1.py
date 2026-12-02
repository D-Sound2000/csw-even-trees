"""Independently cover all bounded exceptions used by the adjacent-column ratio proof."""
from check_v1 import table

checks=0
for d in range(3,18):
    F=table(d); nrows=0
    for j in range(2,21):
        if not ((d<=10 and j>=d) or (j<d and j<=7)):continue
        for n in range(max(j+1,d*(j-1)),2*j*j):
            f,g=F(j,n),F(j+1,n)
            gap=n*(F(j+1,n+1)*f-F(j,n+1)*g)
            assert gap>=0,(d,j,n,gap)
            if n>=d*j-1:assert 2**j*gap>=f*g,(d,j,n,gap)
            nrows+=1
    checks+=nrows
    print(d,nrows)
print('all consequential residual cells',checks)
