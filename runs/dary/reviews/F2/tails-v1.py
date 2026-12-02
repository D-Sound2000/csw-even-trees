def solve(data):
    if type(data) is not list or len(data)!=2 or type(data[0]) is not int or type(data[1]) is not int or data[0]!=5 or data[1]!=23:
        return ["invalid"]
    out=[]
    for p in range(5,24):
        # e=t/u; A=101/100 e (64+p)/64; B=e (p+1)/(1-(p+1)/(64p)).
        t=3*64+2*(p+1)
        u=64*(2*p-1)
        a_over=16*100*64*u
        a_rest=a_over-101*t*(64+p)
        b_over=32*u*(64*p-p-1)
        b_rest=b_over-64*p*t*(p+1)
        if 25*t>=9*u or min(a_rest,b_rest)<=0:
            return ["size",p]
        residual=2*a_rest**16-a_over**16
        if residual<=0 or 2**p*residual*b_rest**32 < a_over**16*b_over**32:
            return ["tail",p]
        out.append(p)
    # Commit the high-tail rational endpoints and exponential Taylor certificates.
    if (3*97+50*9+2*47)*1000 >= 186*47*96:
        return ["length"]
    if 186*101*(12+23) >= 550*100*12:
        return ["spread"]
    # exp(14/25) <= 1+v+v^2/2 + (v^3/6)/(1-v/4).
    if 5*(150*25**3*(100-14)+150*14*25**2*(100-14)+75*14**2*25*(100-14)+25*14**3*100) >= 9*150*25**3*(100-14):
        return ["exponential"]
    # E >= exp(144/3^21) from exp(u) <= (1-u)^-1.
    if 1000001*(3**21-144)<1000000*3**21:
        return ["compact inflation"]
    return ["pass",out]
