import sys, os, glob, hashlib
bd, ad = sys.argv[1], sys.argv[2]
def load(d):
    out={}
    for f in glob.glob(d+'/*.raw')+glob.glob(d+'/*.sha'):
        thy=os.path.basename(f).rsplit('.',1)[0]
        for l in open(f):
            k=l.rstrip('\n').split('\t',2)
            h=k[2] if f.endswith('.sha') else hashlib.sha1(k[2].encode()).hexdigest()
            out[(thy,k[0],k[1])]=h
    return out
B=load(bd); A=load(ad)
same=moved=0; fail=[]
gt={ (n.split('.',1)[1],i):h for (thy,n,i),h in A.items() if thy=='Game_Tools.Game_Tools'}
movedl=[]
for (thy,n,i),h in sorted(B.items()):
    if A.get((thy,n,i))==h: same+=1
    elif (thy,n,i) not in A and gt.get((n.split('.',1)[1],i))==h: moved+=1; movedl.append(n)
    else: fail.append((thy,n,i,'changed' if (thy,n,i) in A else 'missing'))
new=[k for k in A if k not in B and k[0]!='Game_Tools.Game_Tools']
print("before facts:",len(B)," identical in place:",same," moved to Game_Tools with identical statement:",moved," FAILED:",len(fail))
print("moved:", ' '.join(sorted(set(movedl))))
for f in fail: print("FAIL",f)
print("new facts in pilot theories:",len(new)); [print("  NEW",k) for k in sorted(new)[:40]]
print("facts in Game_Tools:",len(gt))
