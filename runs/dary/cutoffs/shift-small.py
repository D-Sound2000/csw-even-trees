def wnum(i,d):
    return (i%d)*(d-i%d)

def solve(data):
    results=[]
    for d in [3,4]:
        last=9 if d==3 else 8
        for j in range(d+1,last+1):
            p,b=j//d,j%d
            z=(j+d-1)//d
            common=(d-1)*d**(z-1)
            sumL=0
            for i in [p]*(d-b)+[p+1]*b:
                sumL+=(i*i*(d-1)-wnum(i,d))*(d**(i-1)-1)*d**(z-i)
            den=(j*j*(d-1)-wnum(j,d))*d**(z-1)
            diff=(den-d*sumL)*(d+1)**(j-2)-den*2**(j-2)
            if diff<0:
                return {'failure':[d,j,diff]}
            results.append([d,j,diff])
        for j in range(last+1,last+1+d):
            z=(j+d-1)//d
            if 2*d**z*2**(j-2)>(d+1)**(j-2):
                return {'coarse_failure':[d,j]}
    return {'direct':results,'status':'pass'}
