def solve(data):
    p=data[0]
    en=2*p+194
    ed=64*(2*p-1)
    an=en*101*(64+p)
    ad=ed*100*64
    num=(16*ad)**16
    den=(16*ad-an)**16
    bn=en*(p+1)*64*p
    bd=ed*(64*p-p-1)
    lhs=2**p*(2*den-num)*(32*bd-bn)**32
    rhs=num*(32*bd)**32
    return [p,an<16*ad,bn<32*bd,num<2*den,lhs>=rhs]
