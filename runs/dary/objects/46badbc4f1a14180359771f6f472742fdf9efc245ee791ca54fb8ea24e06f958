def product_coefficients(entries):
    terms=[1]
    for v,w in entries:
        grown=[0]*(len(terms)+1)
        for i in range(len(terms)):
            grown[i]=grown[i]+terms[i]*v
            grown[i+1]=grown[i+1]+terms[i]*w
        terms=grown
    return terms

def count(d,k,n,values):
    if k==0: return 1
    if k==1: return n
    if k>n: return 0
    if k==n: return 1
    key=(d,k,n)
    if key in values: return values[key]
    parts=[(n+i)//d for i in range(d)]
    p=k//d
    inputs=[]
    within=0
    for t in parts:
        inputs.append([count(d,p,t,values),count(d,p+1,t,values)])
        within+=count(d,k,t,values)
    answer=within+product_coefficients(inputs)[k%d]
    values[key]=answer
    return answer

def solve(data):
    if type(data) is not list or len(data)!=140:
        return ["invalid input"]
    values={}
    seen=set()
    tests=0
    for item in data:
        if type(item) is not list or len(item)!=3: return ["invalid input"]
        for v in item:
            if type(v) is not int: return ["invalid input"]
        p,s,x=item
        if p not in [3,4,5] or s<p or x<s+2 or (p,s,x) in seen:
            return ["invalid input"]
        seen.add((p,s,x))
        lo=[count(4,p,s,values),count(4,p+1,s,values)]
        hi=[count(4,p,x,values),count(4,p+1,x,values)]
        lop=[count(4,p,s+1,values),count(4,p+1,s+1,values)]
        him=[count(4,p,x-1,values),count(4,p+1,x-1,values)]
        losses=[count(4,4*p+b,x,values)-count(4,4*p+b,x-1,values)-count(4,4*p+b,s+1,values)+count(4,4*p+b,s,values) for b in range(4)]
        for v in range(3):
            middles=[hi]*v+[lo]*(2-v)
            old=product_coefficients([lo,hi]+middles)
            new=product_coefficients([lop,him]+middles)
            for b in range(4):
                if losses[b]<0 or (new[b]-old[b])*lo[0]**v<losses[b]*hi[0]**v:
                    return ["failure",p,s,x,v,b]
                tests+=1
    before=count(4,3,4,values)*count(4,4,6,values)
    after=count(4,3,5,values)*count(4,4,5,values)
    return ["verified",len(seen),tests,"single assignment before and after",before,after]
