"""Generates the gate proofs of the honest witness in `WordWitness.lean`: the section from the doc
comment of `wGatesCore` to the doc comment of `wHonest_pub`, inside `section Honest`.

Usage: python3 lean/scripts/regiondescriptor/genhonest.py [--check]"""

from common import RD, finish, index_once, usage

CHECK = usage(__doc__)
p = RD / "WordWitness.lean"
s = p.read_text()
a=index_once(s, '/-- The gates of `w` other than the two public-row gates. -/')
b=index_once(s, 'end Honest', a)
old=s[a:b]
L=lambda w: [f'{w}{k}' for k in range(4)]
data = L('o')+L('t')+L('u')+['v0','v1']+L('x')+L('y')+L('z')+['c0','c1','e']+L('xb')+L('yb')+[f'a{k}' for k in range(8)]
F=[f'f_{c}' for c in data]
Fs=' '.join(F); Fc=', '.join(F)
SEL='qa qs ql qm qc kl kh qmu qmh qan qor qxo'
SELc=', '.join(SEL.split())
core_gates=['gBoolC0','gBoolC1','gBoolE','gAddLo','gAddHi','gSubLo','gSubHi','gLtuLo','gLtuHi','gLtuOLo','gLtuOHi',
 'gMulLo','gMulHi','gMulhL0','gMulhL1','gMulhH0','gMulhH1','gAndLo','gAndHi','gOrLo','gOrHi','gXorLo','gXorHi',
 'gMuxZ','gMuxTLo','gMuxTHi','gMuxOLo','gMuxOHi','gConstLo','gConstHi']
nonbool=core_gates[3:]
rf=' | '.join(['rfl']*len(nonbool))
facts='\n'.join(f'  have {f} := hZ "{f[2:]}" (by decide)' for f in F)
selunf='wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wqmul, wqmulh, wqand, wqor, wqxor'
def unf(extra=''):
    return f'''      simp only [wRowV, wxi, wyi, wzi, {selunf}, wV,
        WCircuit.eval{extra}] at FACTS {SEL}'''
mulfacts='''      obtain ⟨G1, G2⟩ := mul_row_facts _ _ (hb x) (hb y)
      simp only [mP0, mP1] at G1 G2
      have C1 := congrArg (fun n : Nat => (n : Int)) G1
      have C2 := congrArg (fun n : Nat => (n : Int)) G2
      simp only [Int.natCast_add, Int.natCast_mul] at C1 C2
      clear G1 G2
      simp only [hval] at f_o0 f_o1 f_o2 f_o3
'''
mulhfacts='''      simp only [Nat.mod_eq_of_lt (hb x), Nat.mod_eq_of_lt (hb y)] at hval
      obtain ⟨G1, G2, G3, G4⟩ := mulh_row_facts _ _ (hb x) (hb y)
      simp only [mP0, mP1, mP2, mP3] at G1 G2 G3 G4
      have C1 := congrArg (fun n : Nat => (n : Int)) G1
      have C2 := congrArg (fun n : Nat => (n : Int)) G2
      have C3 := congrArg (fun n : Nat => (n : Int)) G3
      have C4 := congrArg (fun n : Nat => (n : Int)) G4
      simp only [Int.natCast_add, Int.natCast_mul] at C1 C2 C3 C4
      clear G1 G2 G3 G4
      simp only [hval] at f_o0 f_o1 f_o2 f_o3
'''
bytefacts='''      obtain ⟨G1, G2, G3, G4, G5, G6⟩ := bit_row_facts _ _ (hb x) (hb y)
      have C1 := congrArg (fun n : Nat => (n : Int)) G1
      have C2 := congrArg (fun n : Nat => (n : Int)) G2
      have C3 := congrArg (fun n : Nat => (n : Int)) G3
      have C4 := congrArg (fun n : Nat => (n : Int)) G4
      have C5 := congrArg (fun n : Nat => (n : Int)) G5
      have C6 := congrArg (fun n : Nat => (n : Int)) G6
      simp only [Int.natCast_add, Int.natCast_mul] at C1 C2 C3 C4 C5 C6
      clear G1 G2 G3 G4 G5 G6
      simp only [hval] at f_o0 f_o1 f_o2 f_o3
'''
def lim(w,k): return ['%s %% 65536','%s / 65536 %% 65536','%s / 4294967296 %% 65536','%s / 281474976710656 %% 65536'][k]%w
X='(evalW pin c.gates).getD x 0'; Y='(evalW pin c.gates).getD y 0'
_unused='\n'.join(f'      have LB{k} := limb_bytes ({lim(X,k)}) ({lim(Y,k)})' for k in range(4)) + '\n' + \
  '\n'.join(f'      have LA{k} := and_lt_65536 ({lim(X,k)}) ({lim(Y,k)}) (by omega)' for k in range(4)) + '\n' + \
  f'      obtain ⟨WA, WO, WX⟩ := word_bit_limbs _ _ (hb x) (hb y)\n'
orfacts='\n'.join(f'      have LO{k} := or_add_and ({lim(X,k)}) ({lim(Y,k)})' for k in range(4))
xorfacts='\n'.join(f'      have LX{k} := add_eq_xor_and ({lim(X,k)}) ({lim(Y,k)})' for k in range(4))
binc = lambda op, extra: f'''    | {op} x y =>
{unf()}
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2, evalBOp, mulHi, W64] at hval
{extra}      wfin
'''
new=f'''/-- The gates of `w` other than the two public-row gates. -/
def wGatesCore : List EmitPolyGate :=
  [{', '.join(core_gates)}]

theorem wGatesW_eq : wGatesW = wGatesCore ++ [gPubLo, gPubHi] := rfl

theorem lo_limbs (v : Nat) :
    ((v % 65536 : Nat) : Int) + ((65536 : Nat) : Int) * ((v / 65536 % 65536 : Nat) : Int) =
      ((v % 4294967296 : Nat) : Int) := by
  omega
theorem hi_limbs (v : Nat) :
    ((v / 4294967296 % 65536 : Nat) : Int) + ((65536 : Nat) : Int) * ((v / 281474976710656 % 65536 : Nat) : Int) =
      ((v / 4294967296 % 4294967296 : Nat) : Int) := by
  omega

theorem bool_zero (n : Nat) (h : n ≤ 1) : (n : Int) * ((((1 : Nat) : Int) - n) * 1) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;> rfl

set_option hygiene false in
/-- Split on the gate and close the integer identity of each. -/
local macro "wfin" : tactic => `(tactic|
  (rcases hg with {rf} <;>
    simp only [{', '.join(nonbool)}, wGate, carryEq, mulP0, mulP1, mulP2, mulP3, andHalf,
      sumEq, lo2, evalZ, evalZAdd, evalZMul, {Fc},
      {SELc}, Int.mul_one, Int.add_zero, Int.natCast_zero, Int.zero_mul, lo_limbs, hi_limbs] <;>
    (clear {Fs} {SEL}; omega)))

set_option maxHeartbeats 4000000 in
/-- On the honest witness every gate of `w` other than the public-row gates is an integer identity. -/
theorem wHonest_core (hwf : WGatesWF c.gates) (r : Nat) (hr : r < wRows c) :
    ∀ g ∈ wGatesCore, evalZ (Z r) g.expr = 0 := by
  intro g hg
  have hZ := wHonest_Z c pin pub r hr
{facts}
  simp only [WRowV.cell] at {Fs}
  obtain ⟨qa, qs, ql, qm, qc, kl, kh, _⟩ := wSel c pub (witnessOfW c pin) r hr
  obtain ⟨qmu, qmh, qan, qor, qxo⟩ := wSel2 c pub (witnessOfW c pin) r hr
  have hb : ∀ i, (evalW pin c.gates).getD i 0 < 18446744073709551616 := evalW_lt pin c.gates
  simp only [wGatesCore, List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨fl0, fl1, fl2⟩ := wRowV_flags c.gates[r]? (wV c pin) (wV_lt c pin) r
  rcases hg with rfl | rfl | rfl | hg
  · simp only [gBoolC0, mkBoolGate, evalZ, evalZMul, f_c0]
    exact bool_zero _ fl0
  · simp only [gBoolC1, mkBoolGate, evalZ, evalZMul, f_c1]
    exact bool_zero _ fl1
  · simp only [gBoolE, mkBoolGate, evalZ, evalZMul, f_e]
    exact bool_zero _ fl2
  clear fl0 fl1 fl2
  rcases hgr : c.gates[r]? with _ | gt
  · rw [hgr] at {Fs} {SEL}
    simp only [wRowV, {selunf}] at {Fs} {SEL}
    wfin
  · obtain ⟨hr', hg'⟩ := List.getElem?_eq_some_iff.mp hgr
    have hw := hwf r hr'
    have hval := evalW_getD pin c.gates r hr'
    rw [hg'] at hw hval
    rw [hgr] at {Fs} {SEL}
    have hbr := hb r
    cases gt with
    | inp =>
      simp only [wRowV, {selunf}] at {Fs} {SEL}
      wfin
    | const k =>
{unf(', W32')}
      simp only [WGate.val, W64] at hval
      simp only [hval] at f_o0 f_o1 f_o2 f_o3
      have K := const_halves k
      wfin
    | add x y =>
{unf()}
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2, evalBOp, W64] at hval
      have S := sum_halves _ _ _ hval (hb x) (hb y)
      wfin
    | sub x y =>
{unf()}
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2, evalBOp, W64] at hval
      have S := sum_halves _ _ _ (sub_back _ _ _ (hb x) (hb y) hval) hbr (hb y)
      wfin
    | ltu x y =>
{unf()}
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2] at hval
      have hT : evalBOp .sub ((evalW pin c.gates).getD x 0) ((evalW pin c.gates).getD y 0) <
          18446744073709551616 := evalBOp_lt _ _ _
      have hTe : evalBOp .sub ((evalW pin c.gates).getD x 0) ((evalW pin c.gates).getD y 0) =
          ((evalW pin c.gates).getD x 0 % 18446744073709551616 +
            (18446744073709551616 - (evalW pin c.gates).getD y 0 % 18446744073709551616)) %
              18446744073709551616 := rfl
      have S := sum_halves _ _ _ (sub_back _ _ _ (hb x) (hb y) hTe) hT (hb y)
      have B := borrow_carry _ _ _ (hb x) (hb y) hTe
      have hbx := hb x
      have hby := hb y
      simp only [evalBOp, W64] at hval
      by_cases hlt : (evalW pin c.gates).getD x 0 % 18446744073709551616 <
          (evalW pin c.gates).getD y 0 % 18446744073709551616 <;>
        simp only [hlt, ↓reduceIte] at hval <;>
        generalize evalBOp .sub ((evalW pin c.gates).getD x 0) ((evalW pin c.gates).getD y 0) = T at * <;>
        clear hTe <;>
        wfin
{binc('mul', mulfacts)}{binc('mulh', mulhfacts)}{binc('and', bytefacts)}{binc('or', bytefacts)}{binc('xor', bytefacts)}    | mux z x y =>
{unf()}
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2.1, take_getD_w _ hw.2.2] at hval
      by_cases hz0 : (evalW pin c.gates).getD z 0 = 0
      · simp only [hz0, ↓reduceIte, ne_eq, not_true_eq_false] at f_e f_t0 f_t1 f_t2 f_t3 f_c0 f_z0 f_z1 f_z2 f_z3 hval
        simp only [hval] at f_o0 f_o1 f_o2 f_o3
        wfin
      · simp only [hz0, ↓reduceIte, ne_eq, not_false_eq_true] at f_e hval
        simp only [hval] at f_o0 f_o1 f_o2 f_o3
        have P := pred_halves _ hz0 (hb z)
        wfin

'''
new=new.replace('FACTS',Fs)
# keep remaining parts of old (wHonest_pub, wHonest_copy, complete) after wHonest_core
rest=old[index_once(old, '/-- On the honest witness the public-row gates hold'):]
s=s[:a]+new+rest+s[b:]
finish(p, s, CHECK)
