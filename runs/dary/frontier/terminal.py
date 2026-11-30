def even_table(d, width, cap):
    table = [[0] * (width+1) for _ in range(cap+1)]
    for n in range(cap+1):
        table[n][0] = 1
        table[n][1] = n
        sizes = [n//d] * (d-n%d) + [(n//d)+1] * (n%d)
        for j in range(2,min(width,n)+1):
            p, b = j//d, j%d
            coefficients = [1] + [0] * b
            total = 0
            for a in sizes:
                total += table[a][j]
                low = table[a][p]
                high = table[a][p+1]
                for i in range(b,0,-1):
                    coefficients[i] = low*coefficients[i] + high*coefficients[i-1]
                coefficients[0] = coefficients[0] * low
            table[n][j] = total + coefficients[b]
    return table

def solve(data):
    d,t,q = data['d'],data['t'],data['q']
    cap = q+1+t
    tab = even_table(d,q+1,cap)
    pair_checks = 0
    for b in range(cap):
        f,g = tab[b][q],tab[b][q+1]
        f1,g1 = tab[b+1][q],tab[b+1][q+1]
        if min(f1-f,g1-g,f*g1-g*f1)<0:
            return {'failed':'monotone or TP2','b':b}
        for a in range(b+2,cap+1):
            h,l = tab[a][q],tab[a][q+1]
            h0,l0 = tab[a-1][q],tab[a-1][q+1]
            gains = [h0*f1-h*f,h0*g1+l0*f1-h*g-l*f,l0*g1-l*g]
            if min(gains)<0:
                return {'failed':'strong comparison','a':a,'b':b,'gains':gains}
            pair_checks += 1
    return {'d':d,'t':t,'q':q,'capacity':cap,'tp2_adjacent':cap,'pair_checks':pair_checks,'status':'pass'}
