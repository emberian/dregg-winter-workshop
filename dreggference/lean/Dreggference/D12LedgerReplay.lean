-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.D12LedgerCircuit
import Dreggference.Evm.SlabSolve
import Dsig.Tooth

/-!
# Checking the traces behind a D12 history

The auction and credit in `D12LedgerCircuitRegression` need no proof. In
particular they give no witness for either of the proof-bearing branches of
`Verified`. Here the checker gets the trace and checks the actual circuit,
the public fields against the append, and the query log against that trace.
A verifier given only a succinct proof still needs extraction for that proof.
-/

namespace Dreggference.D12LedgerCircuit
open D12Ledger PanZk.Pool.Pool5Spend PanZk.Pool.PoolSpend PanZk.Pool.Pool5PayWord
open Evm.SlabSolve (checkB checkB_sat)
set_option autoImplicit false

/-- Data only. A rejected append, credit or auction needs no circuit trace. -/
inductive AppendTrace where
  | none
  | spend (k : Nat) (nf0 nf1 cm0 cm1 cm2 asset binding : List (BitVec 64))
      (debit : BitVec 64) (w : Nat → BitVec 64)
  | collect (maxSteps k : Nat) (nf payee refund binding : List (BitVec 64))
      (expiry mode : BitVec 64) (w : Nat → BitVec 64) (np nr : Note)

def checkAppend (Q : List SpongeQuery) (d : Nat) (scope : List (BitVec 64)) (os : List Opening)
    (s : State) : Op → AppendTrace → Bool
  | .credit .., .none | .auction .., .none => true
  | .spend _ _ burn asset debit [n0,n1,n2] _ _, .spend k nf0 nf1 cm0 cm1 cm2 a b out w =>
    decide (k ≤ s.leaves.length ∧ nf0.length = 4 ∧ nf1.length = 4 ∧ cm0.length = 4 ∧
      cm1.length = 4 ∧ cm2.length = 4 ∧ a.length = 4 ∧ b.length = 4 ∧
      burn = [enc nf0, enc nf1] ∧ asset = enc a ∧ debit = out.toNat ∧
      n0.cm = enc cm0 ∧ n1.cm = enc cm1 ∧ n2.cm = enc cm2) &&
    (spendQueries d scope w).all (fun q => decide (q ∈ Q)) &&
    checkB (pool5SpendCircuit d) (pool5Root d (pool (os.take k)) ++ scope ++ nf0 ++ nf1 ++
      cm0 ++ cm1 ++ cm2 ++ a ++ [out] ++ b) w
  | .collect _ _ channel outs _, .collect maxSteps k nf payee refund b expiry mode w np nr =>
    decide (maxSteps < 2 ^ 64 ∧ k ≤ s.leaves.length ∧ nf.length = 4 ∧ payee.length = 4 ∧
      refund.length = 4 ∧ b.length = 4 ∧ channel = enc nf ∧ np.cm = enc payee ∧ nr.cm = enc refund ∧
      outs = (if payee = zero4 then [] else [np]) ++ (if refund = zero4 then [] else [nr])) &&
    (collectQueries scope expiry w).all (fun q => decide (q ∈ Q)) &&
    checkB (pool5PayWordSettleCircuit d maxSteps) (pool5Root d (pool (os.take k)) ++ scope ++
      nf ++ payee ++ refund ++ [expiry, mode] ++ b) w
  | _, _ => false

theorem checkAppend_sound {Q d scope os s op tr} (ok : checkAppend Q d scope os s op tr = true) :
    Verified Q d scope os s op := by
  unfold checkAppend at ok
  split at ok
  · trivial
  · trivial
  · rename_i _ _ _ _ _ n0 n1 n2 _ _ k nf0 nf1 cm0 cm1 cm2 a b out w
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨hk,l0,l1,l2,l3,l4,la,lb,burn,asset,debit,e0,e1,e2⟩,log⟩,rows⟩ := ok
    exact ⟨k,nf0,nf1,cm0,cm1,cm2,a,b,out,w,n0,n1,n2,hk,l0,l1,l2,l3,l4,la,lb,
      checkB_sat _ _ _ rows, fun {_} => log _, burn,asset,debit,rfl,e0,e1,e2⟩
  · rename_i _ _ _ _ _ m k nf payee refund b expiry mode w np nr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨hm,hk,ln,lp,lr,lb,chan,hp,hr,outs⟩,log⟩,rows⟩ := ok
    exact ⟨m,k,nf,payee,refund,b,expiry,mode,w,np,nr,hm,hk,ln,lp,lr,lb,
      checkB_sat _ _ _ rows, fun {_} => log _, chan,hp,hr,outs⟩
  · cases ok

/-- Consume one trace slot per attempted operation. Only success advances
the state against which the next proof's prefix is checked. -/
def checkHistory (Q : List SpongeQuery) (d : Nat) (scope : List (BitVec 64)) (os : List Opening) :
    State → List Op → List AppendTrace → Bool
  | _, [], [] => true
  | s, op :: ops, tr :: trs =>
    match step s op with
    | .ok t => checkAppend Q d scope os s op tr && checkHistory Q d scope os t ops trs
    | .error _ => checkHistory Q d scope os s ops trs
  | _, _, _ => false

theorem checkHistory_sound {Q d scope os s ops trs}
    (ok : checkHistory Q d scope os s ops trs = true) : AllVerified Q d scope os s ops := by
  induction ops generalizing s trs with
  | nil => trivial
  | cons op ops ih =>
    cases trs with
    | nil => cases ok
    | cons tr trs =>
      rw [checkHistory] at ok
      rw [AllVerified]
      cases h : step s op <;> simp only [h, Bool.and_eq_true] at ok ⊢
      · exact ih ok
      · exact ⟨checkAppend_sound ok.1, ih ok.2⟩

/-- Both appends pass ledger admission. Neither can borrow the proof-free
branch of the history regression. -/
#tooth missing_debit_traces :
    let spend := Op.spend true true [1,2] 0 0 [⟨1,0,1,1⟩,⟨2,0,1,2⟩,⟨3,0,1,3⟩] 0 none
    let collect := Op.collect true true 3 [⟨4,0,1,4⟩] false
    step init spend = .ok (post init spend) ∧ step init collect = .ok (post init collect) ∧
    checkHistory [] pool5Depth zero4 [] init [spend] [.none] = false ∧
    checkHistory [] pool5Depth zero4 [] init [collect] [.none] = false :=
  by
    intro spend collect
    have hs : step init spend = .ok (post init spend) := rfl
    have hc : step init collect = .ok (post init collect) := rfl
    exact ⟨hs, hc, by rw [checkHistory, hs]; rfl, by rw [checkHistory, hc]; rfl⟩

#assert_std_axioms checkAppend_sound checkHistory_sound missing_debit_traces
end Dreggference.D12LedgerCircuit
