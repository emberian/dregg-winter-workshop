-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningRoundBudget
import Dsig.Spine.OpeningReplay
import Dsig.Spine.OpeningTerminal

/-!
# Accounting for the whole replay, including the query round

Run the strategy and then a verifier continuation in the same world.
Keep the strategy's original output and log for extraction. The extended
trace is only used to locate the round starts. A replay requires binding
to the extracted word and a fresh assigned input for *every* interactive
round, including the nonce draw and its deterministic continuation.
Neither the selected state function nor acceptance is part of recovery.
-/
namespace Dsig.Spine.OpeningFs.Query
open Dsig.Emit Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.BinPcsVerify Dsig.Spine.OpeningIop
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false

abbrev Continuation := Output → Strategy Output

def finish (C : Continuation) : Strategy Output → Strategy Output
  | .done o => C o
  | .fwd x k => .fwd x fun y => finish C (k y)
  | .inv y k => .inv y fun x => finish C (k x)

/-- The calls in the continuation are appended in chronological order. -/
theorem finish_run (C : Continuation) (A : Strategy Output) (p pinv : S → S) :
    let a := A.run p pinv
    let b := (C a.1).run p pinv
    (finish C A).run p pinv = (b.1, a.2 ++ b.2) := by
  induction A with
  | done => rfl
  | fwd x k ih => simp only [finish, Strategy.run, ih, List.cons_append]
  | inv y k ih => simp only [finish, Strategy.run, ih, List.cons_append]

private theorem done_within (o : Output) (n : Nat) : (Strategy.done o).Within n := by
  cases n <;> trivial

theorem finish_within (C : Continuation) (A : Strategy Output) (q v : Nat)
    (ha : A.Within q) (hc : ∀ o, (C o).Within v) :
    (finish C A).Within (q + v) := by
  induction A generalizing q with
  | done o =>
    -- Within is monotone even when the strategy stops early.
    suffices lift : ∀ (B : Strategy Output) (n : Nat), B.Within n → B.Within (q+n) from
      lift _ v (hc o)
    intro B
    induction B with
    | done a => exact fun _ _ => done_within a _
    | fwd x k ih | inv x k ih =>
      intro n hn
      cases n with
      | zero => exact False.elim hn
      | succ n => exact fun y => ih y n (hn y)
  | fwd x k ih | inv x k ih =>
    cases q with
    | zero => exact False.elim ha
    | succ q =>
      rw [Nat.succ_add]
      exact fun y => ih y q (ha y)

variable (r : Row) (route : Route) (p pinv : S → S)

/-- The match uses the input and earlier log, before learning the reply.
A terminal coin reads the whole squeeze under the actual permutation. -/
def marked (t : FieldTrial) (c : OpCoin) : Strategy Output → Log → Prop
  | .done _, _ => False
  | .fwd x k, l =>
    (¬ Seen l false x ∧ route l x = some t ∧ reply r t.pref.length p x = c) ∨
      marked t c (k (p x)) ((x,p x)::l)
  | .inv y k, l => marked t c (k (pinv y)) ((pinv y,y)::l)

private theorem marked_flip (St : StateFn) (t : FieldTrial) (c : OpCoin)
    (hf : FalseFor r t.x0 t.claims) (hi : t.pref.length < openRounds r)
    (hd : St t.x0 t.claims t.pref = false) (hl : St t.x0 t.claims (t.pref ++ [(t.msg,c)]) = true)
    (B : Strategy Output) (l : Log) (hm : marked r route p pinv t c B l) :
    charged r St route p pinv B l = true := by
  induction B generalizing l with
  | done => exact False.elim hm
  | inv x k ih => exact ih _ _ hm
  | fwd x k ih =>
    rw [charged, Bool.or_eq_true]
    rcases hm with ⟨fresh, selected, rfl⟩ | tail
    · left
      simp [start, fresh, selected, flip, hf, hi, hd, hl]
    · exact .inr (ih _ _ tail)

variable (A : Strategy Output) (C : Continuation)

def Recovered : Prop :=
  let out := (A.run p pinv).1
  let x0 := extracted r A p pinv
  let cs := coinsBoundP p (.turboShake r.target.digestBytes) r out.pf
    (@stmtTranscript (Duplex.Permutation.of p) r out)
  ∃ o tx, BindsTo r out.pf x0 o (cs.rs.take (totalFolds r)) cs.qIdx ∧
    readsSame r tx (fsTx p r out o) ∧
    ∀ u m c v, tx = u ++ (m,c) :: v →
      marked r route p pinv ⟨x0,out.claims,u,m⟩ c (finish C A) []

/-- Has this fresh input occurred at the indicated label? This reads
only the already revealed edges and the issued input at that step. -/
def issued (t : FieldTrial) (x : S) : Strategy Output → Log → Prop
  | .done _, _ => False
  | .fwd a k, l =>
    (¬ Seen l false a ∧ route l a = some t ∧ a = x) ∨
      issued t x (k (p a)) ((a,p a)::l)
  | .inv a k, l => issued t x (k (pinv a)) ((pinv a,a)::l)

theorem first_issued (t : FieldTrial) (x : S) (o : Output) :
    issued (fun _ _ => some t) p pinv t x (.fwd x (fun _ => .done o)) [] ∧
    ¬ issued (fun _ _ => some t) p pinv t x (.fwd x (fun _ => .done o)) [(x,p x)] := by
  simp [issued, Seen, key]

private theorem issued_marked (t : FieldTrial) (c : OpCoin) (x : S)
    (B : Strategy Output) (l : Log) (h : issued route p pinv t x B l)
    (eq : reply r t.pref.length p x = c) : marked r route p pinv t c B l := by
  induction B generalizing l with
  | done => exact False.elim h
  | inv a k ih => exact ih _ _ h
  | fwd a k ih =>
    rw [marked]
    rcases h with ⟨fresh, label, rfl⟩ | next
    · exact .inl ⟨fresh,label,eq⟩
    · exact .inr (ih _ _ next)

/-- For a shape-checked row with a binding opening, it suffices to
locate the field draws and the first permutation input at the nonce.
All the remaining query indices follow from the real verifier. -/
theorem recover_restricted (shape : r.shapeOk = true) (o : Oracles)
    (binding :
      let out := (A.run p pinv).1
      let cs := coinsBoundP p (.turboShake r.target.digestBytes) r out.pf
        (@stmtTranscript (Duplex.Permutation.of p) r out)
      BindsTo r out.pf (extracted r A p pinv) o (cs.rs.take (totalFolds r)) cs.qIdx)
    (starts :
      let out := (A.run p pinv).1
      let tx := restrictTx r (fsTx p r out o)
      ∀ i, i < openRounds r →
        let label : FieldTrial := ⟨extracted r A p pinv,out.claims,tx.take i,msgAt tx i⟩
        if i ≤ wordVars r then
          ∃ x, issued route p pinv label x (finish C A) [] ∧ fieldCoin r i (p x) = coinAt tx i
        else issued route p pinv label (terminalInput r out p) (finish C A) []) :
    Recovered r route p pinv A C := by
  let out := (A.run p pinv).1
  let cs := coinsBoundP p (.turboShake r.target.digestBytes) r out.pf
    (@stmtTranscript (Duplex.Permutation.of p) r out)
  let tx := restrictTx r (fsTx p r out o)
  have hrs : cs.rs.length = wordVars r :=
    (@length_coinsBound_rs (Duplex.Permutation.of p) (.turboShake r.target.digestBytes)
      r out.pf (@stmtTranscript (Duplex.Permutation.of p) r out)).trans (shape_facts r shape).1
  have view := restrict_reads r (fsTx p r out o)
  have len : tx.length = openRounds r := by
    rw [show tx.length = (fsTx p r out o).length from view.1]
    change (fsTxOf out.pf o cs).length = _
    rw [length_fsTxOf, hrs, openRounds]
  refine ⟨o, tx, binding, view, ?_⟩
  intro u m c v hu
  change tx = u ++ (m,c) :: v at hu
  have hi : u.length < openRounds r := by rw [← len, hu, List.length_append, List.length_cons]; omega
  have atU : tx.getD u.length noEntry = (m,c) := by
    rw [hu, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self]
    rfl
  have cm : coinAt tx u.length = c := congrArg Prod.snd atU
  have mm : msgAt tx u.length = m := congrArg Prod.fst atU
  have pre : tx.take u.length = u := by rw [hu, List.take_left]
  have hs := starts u.length hi
  change (if u.length ≤ wordVars r then
      ∃ x, issued route p pinv ⟨extracted r A p pinv,out.claims,tx.take u.length,msgAt tx u.length⟩
        x (finish C A) [] ∧ fieldCoin r u.length (p x) = coinAt tx u.length
    else issued route p pinv ⟨extracted r A p pinv,out.claims,tx.take u.length,msgAt tx u.length⟩
      (terminalInput r out p) (finish C A) []) at hs
  rw [pre, mm, cm] at hs
  split at hs
  · rename_i short
    obtain ⟨x,hx,hc⟩ := hs
    exact issued_marked r route p pinv _ _ x _ _ hx (by simp only [reply,short,↓reduceIte]; exact hc)
  · rename_i last
    have hl : u.length = 1 + cs.rs.length := by unfold openRounds at hi; omega
    have eq : coinAt tx u.length = coinAt (fsTx p r out o) u.length := by
      have hic : u.length < (fsTx p r out o).length := by
        rw [← view.1]
        change u.length < tx.length
        rw [len]
        exact hi
      simp only [tx, restrictTx, coinAt, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hic, Option.map_some, Option.getD_some]
    have lastCoinEq : terminal r p (terminalInput r out p) = c := by
      rw [← cm, eq, hl]
      exact (coinsBound_terminal r out p).symm.trans (coinAt_fsTxOf_last out.pf o cs).symm
    exact issued_marked r route p pinv _ _ _ _ _ hs (by simp only [reply,last,↓reduceIte]; exact lastCoinEq)

/-- Binding plus observed starts supplies the charged transition,
including when the state stays false through every field draw. -/
theorem recovered_flip (St : StateFn) (err : Nat → Frac) (hr : RbrPremises r St err)
    (shape : r.shapeOk = true) (bad : FsEvent r A p pinv)
    (recov : Recovered r route p pinv A C) :
    charged r St route p pinv (finish C A) [] = true := by
  obtain ⟨o, tx, bind, same, seen⟩ := recov
  let out := (A.run p pinv).1
  let x0 := extracted r A p pinv
  have hf : FalseFor r x0 out.claims := bad.2
  obtain ⟨len, acc⟩ := accepts_iopAccepts p r (shape_facts r shape).1 out x0 o bad.1 bind
  have ht := same.1.trans len
  have live := hr.2.1 x0 out.claims tx ht ((replay_accept r x0 out.claims _ _ same).trans acc)
  obtain ⟨u,m,c,v,hu,dead,on⟩ := flip_split _ tx (hr.1 x0 out.claims hf) live
  have hi : u.length < openRounds r := by
    rw [hu, List.length_append, List.length_cons] at ht
    omega
  exact marked_flip r route p pinv St ⟨x0,out.claims,u,m⟩ c hf hi dead on _ _ (seen u m c v hu)

/-- The original public envelope now pays for the final state transition
as well. The remaining probability is precisely the false acceptances
for which binding and location have not both been recovered. Set
`pre = prefixBudget A` for the public prefix allowance of the opening. -/
theorem fs_unrecovered_bound (St : StateFn) (err : Nat → Frac) (hr : RbrPremises r St err)
    (shape : r.shapeOk = true) (Q pre : Nat) (ha : A.Within Q)
    (hc : ∀ o, (C o).Within (verifierCalls r + pre))
    (hf : Fits route (finish C A) [] (Q + openRounds r)) :
    permFrac (FsEvent r A) ≤ fsBound r Q err pre +
      permFrac (fun p pinv => FsEvent r A p pinv ∧ ¬ Recovered r route p pinv A C) := by
  have h := finish_within C A Q _ ha hc
  rw [← Nat.add_assoc] at h
  apply Frac.le_trans _ (Frac.add_le_add (charged_fsBound r shape St err hr route Q _ _ h hf)
    (Frac.le_refl _))
  unfold permFrac
  apply fraction_union _ (orderings_pos _)
  intro σ he
  have dec (P : Prop) : (@decide P (Classical.propDecidable P) = true) = P :=
    @decide_eq_true_eq _ (Classical.propDecidable _)
  rw [dec] at he
  rw [Bool.or_eq_true, dec, dec]
  by_cases hrec : Recovered r route (ofOrdering σ) (ofOrderingInv σ) A C
  · exact .inl (recovered_flip r route _ _ A C St err hr shape he hrec)
  · exact .inr ⟨he,hrec⟩

/-- A zero-query output can acquire a terminal start in the continuation.
Reversing a prior inverse lookup instead would be a cache hit. -/
theorem verifier_start (o : Output) (t : FieldTrial) (x : S)
    (ht : t.pref.length = Dsig.Spine.BinPcsVerify.wordVars r + 1) :
    let B := finish (fun a => .fwd x (fun _ => .done a)) (.done o)
    let label : Route := fun _ _ => some t
    B.Within 1 ∧ Fits label B [] 1 ∧
    marked r label p pinv t (terminal r p x) B [] ∧
    ¬ marked r label p pinv t (terminal r p x) B [(x,p x)] := by
  simp [finish, Strategy.Within, Fits, cost, marked, Seen, key, reply, ht,
    show ¬ wordVars r + 1 ≤ wordVars r by omega]

/-- If the prover has already queried all starts, no continuation budget
or separate bound on attempts is required. The unmatched term includes
starts left for the verifier. -/
theorem strategy_bound (St : StateFn) (err : Nat → Frac) (hr : RbrPremises r St err)
    (shape : r.shapeOk = true) (Q : Nat) (ha : A.Within Q) :
    permFrac (FsEvent r A) ≤ fsBound r Q err 0 +
      permFrac (fun p pinv => FsEvent r A p pinv ∧ ¬ Recovered r route p pinv A Strategy.done) := by
  have h := finish_within Strategy.done A Q 0 ha (fun o => done_within o 0)
  exact fs_unrecovered_bound r route A Strategy.done St err hr shape Q 0 ha
    (fun o => done_within o (verifierCalls r + 0))
    (fits_within route (finish Strategy.done A) [] Q _ h (Nat.le_add_right _ _))

/-- With no calls on either side the terminal input is necessarily missing.
This holds independently of whether the verifier accepts. -/
theorem no_calls (o : Output) :
    ¬ Recovered r route p pinv (.done o) Strategy.done := by
  rintro ⟨oracles, tx, _, same, h⟩
  cases tx with
  | nil =>
    have len := same.1
    rw [fsTx, length_fsTxOf, List.length_nil] at len
    omega
  | cons a xs => exact h [] a.1 a.2 xs rfl

#assert_std_axioms strategy_bound no_calls
#assert_std_axioms first_issued recover_restricted
#assert_std_axioms finish_run finish_within recovered_flip fs_unrecovered_bound verifier_start
end Dsig.Spine.OpeningFs.Query
