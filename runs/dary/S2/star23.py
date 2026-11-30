def fg(d,n):
    f=n*(n-1)//2
    g=n*(n-1)*(n-2)//6-max(0,n-d)*(n-2)
    return [f,g]
def solve(data):
    dl,dh=data
    first=[None]*5
    neg=[0]*5
    count=0
    for d in range(dl,dh+1):
        for m in range(2,(3*d+1)//2):
            a,e=fg(d,m-1)
            b,f=fg(d,m)
            c,g=fg(d,m+1)
            k=b*b-a*c
            l=f*f-e*g
            v=2*b*f-a*g-e*c
            vals=[k,l,v,b*v-f*k,f*v-b*l]
            count+=1
            for z in range(5):
                if vals[z]<0:
                    neg[z]=neg[z]+1
                    if first[z]==None:
                        first[z]=[d,m,vals[z]]
    return [count,neg,first]
