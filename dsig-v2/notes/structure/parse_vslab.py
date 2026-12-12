import re, sys, collections
shape=None; rows=collections.OrderedDict(); tot={}
def add(shape,name,d):
    r=rows.setdefault(shape,collections.OrderedDict()).setdefault(name,[0]*8)
    for i,v in enumerate(d): r[i]+=v
plk=0
for line in open(sys.argv[1]):
    m=re.match(r'=== vp (\S+)',line)
    if m: shape=m.group(1); plk=0; continue
    m=re.match(r'\[vslab\] (.*?)  claims (\d+) extmul (\d+) extscal (\d+) extsq (\d+) basemul (\d+) clmul (\d+) p12 (\d+)',line)
    if m:
        name=m.group(1); d=[int(x) for x in m.groups()[1:]]+[1]
        name=name.split('::')[-1].replace("<'_>",'')
        if name=='PointerLinkCo':
            plk+=1
            name={1:'PointerLinkCo arena',2:'PointerLinkCo exec(8)'}.get(plk,'PointerLinkCo wide exec')
        add(shape,name,d); continue
    m=re.match(r'verify ops: ExtMul=(\d+) ExtScalarMul=(\d+) ExtSquare=(\d+) BaseMul=(\d+) Clmul=(\d+) Permutation12=(\d+)',line)
    if m: tot[shape]=[int(x) for x in m.groups()]
for sh,r in rows.items():
    print(f'## {sh}')
    print(f'{"component":<26}{"runs":>5}{"claims":>7}{"ExtMul":>10}{"ExtScal":>9}{"BaseMul":>9}{"Clmul":>11}{"Perm12":>8}')
    s=[0]*8
    for n,d in r.items():
        print(f'{n:<26}{d[7]:>5}{d[0]:>7}{d[1]:>10}{d[2]:>9}{d[4]:>9}{d[5]:>11}{d[6]:>8}')
        for i in range(8): s[i]+=d[i]
    print(f'{"sum of the above":<26}{s[7]:>5}{s[0]:>7}{s[1]:>10}{s[2]:>9}{s[4]:>9}{s[5]:>11}{s[6]:>8}')
    t=tot[sh]
    print(f'{"whole verify":<26}{"":>5}{"":>7}{t[0]:>10}{t[1]:>9}{t[3]:>9}{t[4]:>11}{t[5]:>8}')
    print(f'{"outside":<26}{"":>5}{"":>7}{t[0]-s[1]:>10}{t[1]-s[2]:>9}{t[3]-s[4]:>9}{t[4]-s[5]:>11}{t[5]-s[6]:>8}')
