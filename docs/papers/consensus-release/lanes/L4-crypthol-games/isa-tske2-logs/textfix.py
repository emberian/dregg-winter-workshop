import sys
base=sys.argv[1]
def rep(path, old, new):
    s=open(path).read()
    if old not in s:
        print("MISSING in", path, ":", old[:60]); return
    open(path,'w').write(s.replace(old,new,1))
rep(base+'/lattice/Lattice_Assumptions.thy',
'''  Not among the drafts of the survey: written for pqtr-tske by the TSKE proof lane, in the shape
  of A1 and A4, and to be reviewed against ENP24 (2024/959) Theorem 1 and section 6.
''',
'''  Paper statement: ENP24 (2024/959) Definition 3, MatrixHint-MLWE, with Q = 1: distinguish
  (A, [I A] s, M, z) from (A, u, M, z) where s is from D_sk, M from the challenge law, y from
  D_p and z = M s + y with s read as a vector of integers. The paper's s is the pair (s, e)
  here and its [I A] s is A s + e. 2023/623 Definition 7 (Hint-MLWE) is the case where M is
  multiplication by a ring element. The redraw below is in neither paper; the paper's game is
  \\<open>plain\\<close> in theory \\<open>Lattice_Hints\\<close>. Not among the drafts of the survey.
''')
rep(base+'/lattice/Lattice_Assumptions.thy',
'''  The redraw. The code's dealer checks its own projection''',
'''  The redraw (pqtr-tske before commit 8d88df8; since then the projection matrix is common to
  all dealers and drawn after they commit, a dealer cannot redraw, and the code's game is
  \\<open>Lattice_Hints.plain\\<close>; \\<open>redraw_vs_plain\\<close> there relates the two). The code's dealer checked its own projection''')
rep(base+'/lattice/Lattice_Assumptions.thy',
'''  ENP24 Lemma 2 (LNP22 Lemma 2.8/2.9 as restated in Nguyen's thesis): for a vector s of norm at''',
'''  Paper statement: ENP24 (2024/959) Lemma 2, "Large Norm Detection" (Lemma 3.2.5 of Nguyen's
  thesis; LNP22 Lemma 2.8/2.9): for a vector s of norm at''')
rep(base+'/tske/TSKE_Release.thy',
'''  Release security of threshold slot-key encryption, end to end: keys from the linear
  generation, Shamir degree 2f among 3f+1 validators, shares sent only after local decision.
''',
'''  Release security of threshold slot-key encryption against an ideal key generation: one key
  pair per slot whose distribution is that of the linear generation, shared by a trusted Shamir
  dealer at degree 2f among 3f+1 validators, with shares sent only after local decision.

  Not end to end. No theorem here says that the dealing of \\<open>TSKE_DKG\\<close> realises this
  functionality, and \\<open>generation_view_simulatable\\<close> and \\<open>generation_secrecy\\<close> are not used
  below: generation privacy is for a coalition fixed in advance, the game here corrupts
  adaptively (report-isa-tske-2.md, gap 1, says what a composition needs). The release rule is
  release after decision only: with per-round keys on, the code also sends shares in a layer on
  the precommit (bft.rs), and that path is not covered by these theorems.
''')
rep(base+'/tske/TSKE_Release.thy',
'''coefficient \\<open>wt ps a j\\<close>. In the code every coefficient is 1 (the key is the sum); the
  coefficients may depend on the publications and on the choice, which covers signs drawn from
  a beacon after the commitments.''',
'''coefficient \\<open>wt ps a j\\<close>. In the code the coefficients are signs (since commit 8d88df8; the
  choice of the sign vector is theory \\<open>TSKE_Signs\\<close>); they may depend on the publications and
  on the choice.''')
rep(base+'/tske/TSKE_Release.thy',
'''  \\<open>hint_adv hs D\\<close> is the advantage of D in telling a key pair of that generation from the same''',
'''  \\<open>hint_adv\\<close> is not a Hint-MLWE advantage: its distinguisher holds the decapsulation key, and
  the two theorems below are a triangle inequality that holds for every \\<open>hs\\<close>. The step to the
  Hint-MLWE game is at the level of IND-CPA, \\<open>TSKE_KEM.cpa_hint_mlwe\\<close>; the step from IND-CPA
  to IND-CCA (Fujisaki-Okamoto) is not formalized.

  \\<open>hint_adv hs D\\<close> is the advantage of D in telling a key pair of that generation from the same''')
rep(base+'/tske/TSKE_Generation.thy',
'''  projection mask y, and its public contribution is (A s + e, M (s, e) + y). The dealer redraws
  (M, y) until its own projection passes the norm check \\<open>ok\\<close>, as the code does;''',
'''  projection mask y, and its public contribution is (A s + e, M (s, e) + y). The dealer redraws
  (M, y) until its own projection passes the norm check \\<open>ok\\<close>, as the code did before commit
  8d88df8 (now there is no redraw: take \\<open>ok\\<close> always true, \\<open>Lattice_Hints.no_check_plain\\<close>);''')
