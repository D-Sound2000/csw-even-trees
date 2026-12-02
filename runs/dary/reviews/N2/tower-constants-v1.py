def solve(data):
    if data != [9,27,81]:
        return {"valid":False}
    margins = []
    # Each row gives p, the upper bound on p/s, the required w-spread, and L/s.
    for p,an,ad,rn,rd,ln,ld in [[9,1,32,11,6,3,8],[27,1,4,15,8,1,5],[81,3,8,63,32,1,8]]:
        # R is 2(p+1)/(2p-1). For the tail its maximum and p/s's maximum are at 81.
        top = 2*p+2
        bottom = 2*p-1
        spread_margin = rn*(2*ad-an)*bottom - rd*3*(top*ad+(top-bottom)*an)
        length_margin = (2*ld-ln)*3*bottom*ad - 4*ld*top*(ad+an)
        if min(spread_margin,length_margin) < 0:
            return {"valid":True,"fail":[p,spread_margin,length_margin]}
        margins.append([p,spread_margin,length_margin])
    # Four separate rational slacks after clearing denominators.
    controls = [33**108-24*32**108,11*7*8*(13**3-3)-1000*16*81,
                (3**24)*7*8-1000*16*81*3,13*1000-3*(4*1000+12*13)]
    if min(controls) <= 0:
        return {"valid":True,"fail":"constant"}
    return {"valid":True,"regime_margins":margins,"other_controls_positive":True}
