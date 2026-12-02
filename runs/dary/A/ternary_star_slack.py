def phi(v):
    a,b,c=v
    return a*(b-c)**2+b*(a-c)**2+c*(a-b)**2
def slack(s,h,D):
    x=[s,s+h,s+D]
    n=sum(x)
    m,r=n//3,n%3
    y=[m]*(3-r)+[m+1]*r
    debt=0
    for i in range(3):
        debt+=abs(x[i]*(x[i]+1)-y[i]*(y[i]+1))
    return 2*(phi(x)-phi(y))-debt
def solve(data):
    bad=[]
    slopes=[]
    smallest=100000
    for D in range(2,data+1):
        for h in range(D+1):
            one=slack(1,h,D)
            two=slack(2,h,D)
            if one<0:
                bad.append([h,D,one,two])
            if two<one:
                slopes.append([h,D,one,two])
            smallest=min(smallest,one)
    return {"failed_at_s1":bad,"negative_slopes":slopes,"minimum":smallest}
