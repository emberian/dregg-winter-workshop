def div768(x):
    for w in range(max(x,1),0,-1):
        if 768 % w == 0: return w
def gs_s(n,d,min_agree,cap):
    for s in range(1,cap+1):
        c=min_agree*s-1; l=c//d
        if sum(c-j*d+1 for j in range(l+1)) > n*s*(s+1)//2: return s
    return None
def with_widths(n,ell,ells):
    if not (4<=n<=3328): return False
    f=(n-1)//3
    return ell>=1 and ells>=1 and 768%ell==0 and 768%ells==0 and (768//ells)%2==0 and ells<=ell and (ell==1 or 2*ell<=f+2) and n+ell<=3329 and (n-f)*(n-f) > n*(f+ells-1)
bad_default=[]; maxs=0
for n in range(4,3329):
    f=(n-1)//3; ell=div768(f//3+1); ells=div768(2*ell//3)
    if not with_widths(n,ell,ells): bad_default.append((n,ell,ells,'rejected')); continue
    if ells==1: continue
    s=gs_s(n,f+ells-1,n-f,24)
    if s is None: bad_default.append((n,ell,ells,'no multiplicity <= 24'))
    else: maxs=max(maxs,s)
print("defaults: problems", len(bad_default), bad_default[:10], "max multiplicity", maxs)
# admitted width pairs that the release decoder (cap 24) cannot decode with f wrong among n
divs=[w for w in range(1,769) if 768%w==0]
bad=[]; tot=0
for n in [10,16,31,64,100,200,500,1000,2000,3000]:
    f=(n-1)//3
    for ell in divs:
        for ells in divs:
            if ells>1 and with_widths(n,ell,ells):
                tot+=1
                if gs_s(n,f+ells-1,n-f,24) is None: bad.append((n,ell,ells))
print("admitted packed-storage width pairs", tot, "undecodable at cap 24 with all n votes, f wrong:", len(bad)); print(bad[:40])
