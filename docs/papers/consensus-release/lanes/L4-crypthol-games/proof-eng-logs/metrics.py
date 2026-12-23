import re, sys, os
# per-theory metrics: lines, non-blank non-comment-ish lines, steps with explicit lemma lists, unfolding, bind_commute
root = sys.argv[1]; files = sys.argv[2:]
def m(path):
    t = open(path).read(); L = t.split('\n')
    # proof steps carrying an explicit lemma list: any method call or 'using'/'unfolding' naming facts
    expl = len(re.findall(r'\b(?:simp|simp_all|auto|force|fastforce|clarsimp|blast|intro|rule|erule|subst|metis|smt)\b[^()\n]*?(?:add|only|intro|elim|dest|simp|split)[!?]?:', t))
    simp_add = len(re.findall(r'\b(?:simp|simp_all|auto|force|fastforce|clarsimp)\s+(?:simp\s+)?(?:add|only):|\bsimp(?:_all)?\s+(?:add|only):', t))
    unf = len(re.findall(r'\bunfolding\b', t))
    defs = len(re.findall(r'\b\w+_def\b', t))
    comm = len(re.findall(r'bind_commute_spmf', t))
    lem = len(re.findall(r'^\s*(?:lemma|theorem|corollary|proposition)\b', t, re.M))
    return len(L)-1, lem, simp_add, unf, defs, comm
print(f"{'theory':34s} {'lines':>6s} {'lemmas':>6s} {'simp-lists':>10s} {'unfolding':>9s} {'_def uses':>9s} {'commute':>7s}")
T=[0]*6
for f in files:
    r = m(os.path.join(root,f)); T=[a+b for a,b in zip(T,r)]
    print(f"{f:34s} {r[0]:6d} {r[1]:6d} {r[2]:10d} {r[3]:9d} {r[4]:9d} {r[5]:7d}")
print(f"{'total':34s} {T[0]:6d} {T[1]:6d} {T[2]:10d} {T[3]:9d} {T[4]:9d} {T[5]:7d}")
