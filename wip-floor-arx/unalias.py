import re,sys
MOVED=['keccakFRounds_succ','keccakFRounds_congr','keccakFRounds','keccakF','rcF']
def fix(path):
    s=open(path).read(); o=s
    s=re.sub(r'PanZk\.Keccak\.Keccak256Slab\.('+'|'.join(MOVED)+r')\b', r'Dsig.Compiler.SlabKeccak.\1', s)
    s=re.sub(r'(?<![\w.])Keccak256Slab\.('+'|'.join(MOVED)+r')\b', r'Dsig.Compiler.SlabKeccak.\1', s)
    s=re.sub(r'PanZk\.Keccak\.KeccakCall\.keccakFCo\b', 'Dsig.Compiler.SlabCall.keccakFCo', s)
    s=re.sub(r'(?<![\w.])KeccakCall\.keccakFCo\b', 'Dsig.Compiler.SlabCall.keccakFCo', s)
    # selective opens
    def sel(ns, names, target):
        nonlocal_s=[s]
        out=[]; i=0; txt=nonlocal_s[0]
        pat='open '+ns+' ('
        while True:
            j=txt.find(pat,i)
            if j<0: out.append(txt[i:]); break
            k=txt.index(')',j)
            items=txt[j+len(pat):k].split()
            moved=[x for x in items if x in names]
            rest=[x for x in items if x not in names]
            out.append(txt[i:j])
            line=''
            if rest:
                line+=pat+' '.join(rest)+')'
            if moved:
                if line: line+='\n'
                line+='open '+target+' ('+' '.join(moved)+')'
            out.append(line)
            i=k+1
            if not line and i<len(txt) and txt[i]=='\n': i+=1
        return ''.join(out)
    s=sel('PanZk.Keccak.Keccak256Slab', MOVED, 'Dsig.Compiler.SlabKeccak')
    s=sel('PanZk.Keccak.KeccakCall', ['keccakFCo'], 'Dsig.Compiler.SlabCall')
    if s!=o:
        open(path,'w').write(s); print('changed',path)
for p in sys.argv[1:]: fix(p)
