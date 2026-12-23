# Port of gs_params / Params::packed to find (a silent, e wrong) with a+e<=f, all honest voting, that release_attributed cannot decode.
def div768(x):
    for w in range(max(x,1),0,-1):
        if 768 % w == 0: return w
def gs_params(n,d,min_agree,cap):
    if d==0: return None
    for s in range(1,cap+1):
        c=min_agree*s-1; l=c//d
        mono=sum(c-j*d+1 for j in range(l+1))
        if mono > n*s*(s+1)//2: return s
    return None
def packed(n):
    f=(n-1)//3; ell=div768(f//3+1); ells=div768(2*ell//3); return f,ell,ells
for n in [10,16,31,64,100,200,500,1000,2000]:
    f,ell,ells=packed(n)
    if ell==1: continue
    D=f+ells-1; k=D+1
    blocked=[]; fixable=0
    for a in range(0,f+1):
        for e in range(0,f-a+1):
            m=n-a
            if m<k: continue
            uniq = 2*e <= m-k
            ma=max(m-f,k)
            lst = e<=f and gs_params(m,D,ma,24) is not None and (m-e)>=ma
            if not uniq and not lst:
                # would a decoder using the true agreement (m-e) succeed?
                ok = gs_params(m,D,m-e,24) is not None
                blocked.append((a,e,ok))
    amin=min((b[0] for b in blocked),default=None); amax=max((b[0] for b in blocked),default=None)
    nfix=sum(1 for b in blocked if b[2])
    # worst: a silent, e=f-a wrong
    full=[b for b in blocked if b[0]+b[1]==f]
    print(f"n={n} f={f} ell={ell} ell_s={ells} D={D}: blocked (a,e) pairs={len(blocked)} decodable-with-true-agreement={nfix}; a range {amin}..{amax}; with a+e=f: {[(b[0],b[1]) for b in full][:6]}{'...' if len(full)>6 else ''} count {len(full)}")
