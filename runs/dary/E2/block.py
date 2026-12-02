def solve(data):
    lo,hi=data
    N=(8*(hi+3)-1)//5
    f3=[0]*(N+1)
    f4=[0]*(N+1)
    f10=[0]*(N+1)
    f11=[0]*(N+1)
    f12=[0]*(N+1)
    for n in range(2,N+1):
        a=n//3
        c=(n+2)//3
        b=n-a-c
        f3[n]=f3[a]+f3[b]+f3[c]+a*b*c
        f4[n]=f4[a]+f4[b]+f4[c]+(n-3)*a*b*c//2
        aa,ab,ac=f3[a],f3[b],f3[c]
        ba,bb,bc=f4[a],f4[b],f4[c]
        f10[n]=f10[a]+f10[b]+f10[c]+ba*ab*ac+aa*bb*ac+aa*ab*bc
        f11[n]=f11[a]+f11[b]+f11[c]+aa*bb*bc+ba*ab*bc+ba*bb*ac
        f12[n]=f12[a]+f12[b]+f12[c]+ba*bb*bc
    bad=[]
    counts=[0,0,0]
    mins=[None,None,None]
    for s in range(lo,hi+1):
        xmax=(8*(s+3)-1)//5
        for x in range(s+2,xmax+1):
            pure3=f3[s+1]*f3[x-1]-f3[s]*f3[x]
            pure4=f4[s+1]*f4[x-1]-f4[s]*f4[x]
            mixed=f3[s+1]*f4[x-1]+f4[s+1]*f3[x-1]-f3[s]*f4[x]-f4[s]*f3[x]
            if min(pure3,pure4,mixed)<0 and len(bad)<4:
                bad.append(["coefficient",s,x,pure3,pure4,mixed])
            gains=[f4[s]*pure3+f3[s]*mixed,f3[s]*pure4+f4[s]*mixed,f4[s]*pure4]
            for i in range(3):
                if i==2 and (s<4 or 7*x>=8*(s+4)):
                    continue
                T=[f10,f11,f12][i]
                net=gains[i]+T[s+1]+T[x-1]-T[s]-T[x]
                counts[i]=counts[i]+1
                if mins[i] is None or net<mins[i][0]:
                    mins[i]=[net,s,x]
                if net<0 and len(bad)<4:
                    bad.append(["full",i,s,x,net])
    return {"s":[lo,hi],"counts":counts,"minimum_net":mins,"bad":bad}
