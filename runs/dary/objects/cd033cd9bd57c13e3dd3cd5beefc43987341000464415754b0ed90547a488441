def vals(i):
    return [i,i*(i-1)//2]

def sum_check(s,m,x,flip):
    a=flip
    b=1-flip
    end=x-1
    hs=vals(s)[a]
    he=vals(end)[a]
    hm=vals(m)[a]
    gs=vals(s)[b]
    ge=vals(end)[b]
    gm=vals(m)[b]
    lhs=0
    d=1
    signed_negative=0
    for t in range(s,end):
        h=vals(t)[a]
        h1=vals(t+1)[a]
        h2=vals(t+2)[a]
        g=vals(t)[b]
        g1=vals(t+1)[b]
        g2=vals(t+2)[b]
        kh=h1*h1-h*h2
        km=2*h1*g1-h*g2-g*h2
        den=hm*hs*he*h*h1
        coeff=gm*hs*he*h*h1+hm*gs*he*h*h1+hm*hs*ge*h*h1-hm*hs*he*g*h1-hm*hs*he*h*g1
        if coeff<0:
            signed_negative+=1
        top=hm*hs*he*(km*den+coeff*kh)
        bot=den*h*h1
        lhs=lhs*bot+top*d
        d=d*bot
    new=vals(s+1)
    old=vals(x)
    cross_new=hm*(new[b]*he+new[a]*ge)+gm*new[a]*he
    cross_old=hm*(gs*old[a]+hs*old[b])+gm*hs*old[a]
    return [lhs==(cross_new-cross_old)*d,signed_negative]

def solve(data):
    agree=0
    negative=0
    for row in data:
        for i in [0,1]:
            result=sum_check(row[0],row[1],row[2],i)
            if result[0]: agree+=1
            negative+=result[1]
    return {'verdict':'accept' if agree==2*len(data) else 'reject','identities':agree,'negative_signed_coefficients':negative}
