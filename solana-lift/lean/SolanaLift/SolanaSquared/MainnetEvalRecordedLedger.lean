-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalSettledClaims
import Dsig.Piop.PiopSoundEval
import Dsig.Piop.PiopZkSound
import SolanaLift.Whole.CustodyEvidence
import SolanaLift.Whole.CustodyLedger
import SolanaLift.Whole.RecordedOpening

/-!
# From recorded verifier calls and a vault journal to one ledger batch

Use the opening of the same input, table and receipt as the run. The
journal supplies the public prefix and the exact post-cursor. The closing
arithmetic discrepancy stays separate from the counted sets. In particular
the general theorem takes binding, fixed cells and trace decoding as inputs.
The plain specialization constructs the ten fixed columns, proves binding
from a distance test on the first oracle and uses the clear run bounds.
-/

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Asm SolanaLift.Vault SolanaLift.LastProof SolanaLift.LastProof.OpeningRun
open SolanaLift.Vault.Clean (SettleInput wordsAt v3StateRoot v3ConsumedSeq)
open Dsig.LastProof.Ext Dsig.Piop
open Dsig.LastProof (cellAt bitE memWord)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SemVmLinks (Trace)
open PanZk.Zkvm.SolanaSquared (Action Config L2State)
open PanZk.Zkvm.SolanaSquared.Book
open Trjitt.Sbpf

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem settled_ledger_from_calls
    {ι M P : Type} {d : Deployment Ext ι M} {r : Past_} {vault receipt : Dg}
    {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64} {Q : Asked} {cfg : Config}
    {g m : GuestMem} {A : Nat → Nat} {D l : Nat}
    (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r vault receipt g m A D l)
    (calls : RecordedOpening R c p I state base)
    (binding : ∀ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracle p I 0) T →
      ∀ i, i < 2 ^ p.n → T i = c.table i)
    (cells : ∀ row b u, row < 2 ^ R.circuit.k → b < 5 → u < 64 →
      c.table (cellAt row (27 + b) u) = bitE (Cap.fixedCell R.circuit R.hashing row b u))
    (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
    {x : CustodyOpening.Site} {ms : List CustodyOpening.Member} {decode : (Nat → Nat) → Trace}
    (site : CustodyOpening.Installed x R) (ev : x.ListEvidence (R.circuit.streams (memWord c.table)) ms)
    (read : CustodyExtraction.Reads R (R.circuit.streams (memWord c.table)) Q x ms decode)
    (bc : BookCfg turbo Q cfg) {st : L2State} (good : Good st) (w : StateIn turbo Q st) (ri : RootIn turbo Q st)
    (under : rootIs (rootOf turbo st) (wordsAt (r.before vault) v3StateRoot))
    {before : Dg} {rs : List Record} {saved : Nat → Dg}
    (ch : Clean.Inbox.Chained st.inbox before rs saved g (A 1))
    (cur : AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = st.inbox)
    (boundary : Clean.Inbox.BoundaryRecord st.inbox saved g A)
    (queue : let own := Clean.Inbox.portion g A st.inbox rs
             ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf turbo own[j])) :
    let own := Clean.Inbox.portion g A st.inbox rs
    let S := R.circuit.streams (memWord c.table)
    collisionAt p (RecordedOpening.cap R p) I ∨ RecordedOpening.ArithmeticFault R p I ∨
    c.Unlucky R ∨ calls.Hit ∨ x.OpeningSmall S ms ∨ (∃ member ∈ ms, x.BatchSmall S member) ∨
      SettledRun R custodyBookWords c.stmt r vault receipt S ∧
      (frameOf c.stmt).words.map BitVec.toNat = c.stmt ∧
      SettledBy turbo Q (keccakPerm 12) (dgIn c.stmt 4) (dgIn c.stmt 0) (frameOf c.stmt) ∧
      (Broken turbo Q ∨ PrefixConflict turbo (frameOf c.stmt) st.inbox before own ∨
        ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
          SettledActions turbo Q (keccakPerm 12) cfg c.stmt (wordsAt (r.after vault) v3StateRoot) st own inst here ds es acts st' ∧
          AccountScan.num m (A 1 + (aData + v3ConsumedSeq)) = st'.inbox) := by
  rcases calls.evidence binding cells with collision | fault | ⟨e, _, _, broke⟩
  · exact .inl collision
  · exact .inr (.inl fault)
  obtain ⟨few, chain, count, cursor⟩ := settled_prefix (d := d) s (a.calls hr) e same ch cur boundary
  have ledger := settled_ledger_counted a hr req e room same bc good w ri under _ before few chain count queue site ev read
  refine .inr (.inr ?_)
  rcases ledger with unlucky | hit | opened | batch | ⟨run, words, book, result⟩
  · exact .inl unlucky
  · exact .inr (.inl (broke.mp hit))
  · exact .inr (.inr (.inl opened))
  · exact .inr (.inr (.inr (.inl batch)))
  refine .inr (.inr (.inr (.inr ⟨run, words, book, ?_⟩)))
  refine result.imp_right fun rest => rest.imp_right ?_
  rintro ⟨inst, here, ds, es, acts, st', witness⟩
  exact ⟨inst, here, ds, es, acts, st', witness, cursor.trans witness.effects.cursor.symm⟩

#assert_std_axioms settled_ledger_from_calls

namespace FirstWord
open Dsig.BinField Dsig.Piop.Twist Dsig.Piop.ZkSound
open Dsig.Crypto.DovetailBitLift (getD_eq_of_subCoeffs_zero)
open CommRingOps LawfulCommRing

/-- The first six bits select a column. The ten fixed columns, including
the low bit of the lane, come from the same source as the installed cap. -/
def table (R : Room Ext) (free : Nat → Ext) (i : Nat) : Ext :=
  if 27 ≤ i % 32 then
    natToRing (Cap.fixedEntry R.circuit R.hashing (i % 32 - 27 + 5 * (i / 32 % 2)) (i / 64))
  else free i

theorem cells (R : Room Ext) (free : Nat → Ext) (row b u : Nat) (hb : b < 5) (hu : u < 64) :
    table R free (cellAt row (27 + b) u) = bitE (Cap.fixedCell R.circuit R.hashing row b u) := by
  let i := cellAt row (27 + b) u
  let a := i % 32 - 27 + 5 * (i / 32 % 2)
  change (if 27 ≤ i % 32 then natToRing (Cap.fixedEntry R.circuit R.hashing a (i / 64))
    else free i) = _
  have h : 27 ≤ i % 32 ∧ i / 64 / 32 = row ∧ a % 5 = b ∧ a / 5 + 2 * (i / 64 % 32) = u := by
    unfold a i cellAt
    omega
  rw [ite_eq_left h.1, Cap.fixedEntry, h.2.1, h.2.2.1, h.2.2.2]
  cases Cap.fixedCell R.circuit R.hashing row b u
  · rfl
  · exact StepsShift.natToRing_one'

section Coefficients
variable {F : Type} [LawfulField F]

private theorem plus (a b : List F) (j : Nat) :
    (UniPoly.addCoeffs a b).getD j zero = add (a.getD j zero) (b.getD j zero) := by
  induction a generalizing b j with
  | nil => simp [UniPoly.addCoeffs, zero_add]
  | cons c a ih =>
    cases b with
    | nil => simp [UniPoly.addCoeffs, add_zero]
    | cons d b => cases j with
      | zero => rfl
      | succ j => exact ih b j

private theorem minus (a b : List F) (j : Nat) :
    (UniPoly.subCoeffs a b).getD j zero = sub (a.getD j zero) (b.getD j zero) := by
  induction a generalizing b j with
  | nil =>
    rw [UniPoly.subCoeffs, List.getD_nil, zero_sub]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases b[j]? <;> simp [neg_zero]
  | cons c a ih =>
    cases b with
    | nil => simp [UniPoly.subCoeffs, sub_zero]
    | cons d b => cases j with
      | zero => rfl
      | succ j => exact ih b j

private theorem spread_at (a : List F) (j : Nat) :
    (spread a).getD (2*j) zero = a.getD j zero ∧
    (spread a).getD (2*j+1) zero = zero := by
  induction j generalizing a with
  | zero => cases a with
    | nil => simp [spread]
    | cons c a => cases a <;> simp [spread]
  | succ j ih =>
    rw [Nat.mul_succ]
    cases a with
    | nil => simp [spread]
    | cons c a =>
      cases a with
      | nil => simp [spread]
      | cons d a =>
        rw [spread]
        exact ih (d :: a)

private theorem parts (v : Nat → F) (n j : Nat) :
    (polyOf v (n+1)).getD (2*j) zero = (polyOf (evenT v) n).getD j zero ∧
    (polyOf v (n+1)).getD (2*j+1) zero =
      sub ((polyOf (oddT v) n).getD j zero) ((polyOf (evenT v) n).getD j zero) := by
  rw [polyOf, plus, plus, (spread_at _ _).1, (spread_at _ _).2, zero_add]
  constructor
  · cases j with
    | zero => exact add_zero _
    | succ j => rw [Nat.mul_succ, List.getD_cons_succ, (spread_at _ _).2, add_zero]
  · rw [List.getD_cons_succ, (spread_at _ _).1, minus]

/-- Even coefficients recover the even half. Odd coefficients recover
the difference of the two halves, including trailing zeros. -/
private theorem recover (n : Nat) (v w : Nat → F)
    (same : ∀ j, (polyOf v n).getD j zero = (polyOf w n).getD j zero) :
    ∀ i, i < 2^n → v i = w i := by
  induction n generalizing v w with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    exact same 0
  | succ n ih =>
    have even := fun j => (parts v n j).1.symm.trans ((same (2*j)).trans (parts w n j).1)
    have odd : ∀ j, (polyOf (oddT v) n).getD j zero = (polyOf (oddT w) n).getD j zero := by
      intro j
      have diff := (parts v n j).2.symm.trans ((same (2*j+1)).trans (parts w n j).2)
      rw [even, sub_eq_add_neg, sub_eq_add_neg] at diff
      exact add_right_cancel diff
    intro i hi
    rw [Nat.pow_succ] at hi
    have lt : i / 2 < 2^n := by omega
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · exact (show i = 2 * (i / 2) by omega) ▸ ih _ _ even (i/2) lt
    · exact (show i = 2 * (i / 2) + 1 by omega) ▸ ih _ _ odd (i/2) lt

private theorem powPt_eq (y : F) (n : Nat) : Opening.powPt y n = powerPoint y n := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [Opening.powPt, powerPoint, ih]

theorem recover_rows [DecidableEq F] (k n : Nat) (v w : Nat → F) (ys : List F)
    (distinct : ys.Nodup) (enough : 2^n ≤ ys.length)
    (same : ∀ y ∈ ys, Opening.encRow v k n y = Opening.encRow w k n y) :
    ∀ i, i < 2^(k+n) → v i = w i := by
  have atCol (b : Nat) (hb : b < 2^k) :
      ∀ j, j < 2^n → v (b + 2^k*j) = w (b + 2^k*j) := by
    let V := fun j => v (b + 2^k*j)
    let W := fun j => w (b + 2^k*j)
    let p : UniPoly F := ⟨polyOf V n⟩
    let q : UniPoly F := ⟨polyOf W n⟩
    have len : (p.sub q).coeffs.length ≤ 2^n - 1 + 1 := by
      rw [Nat.sub_add_cancel (Nat.one_le_two_pow)]
      exact Nat.le_trans (UniPoly.subCoeffs_length_le _ _)
        (Nat.max_le.mpr ⟨polyOf_length n V, polyOf_length n W⟩)
    have positive := Nat.two_pow_pos n
    have eq : PolyZeroEq p q := by
      apply polyZeroEq_of_eval_zero_diff _ ys distinct len (by omega)
      intro y hy
      have e := congrArg (fun row => row[b]?) (same y hy)
      simp only [Opening.encRow, List.getElem?_map, List.getElem?_range hb,
        Option.map_some, Option.some.injEq, powPt_eq, mle_powerPoint] at e
      exact e
    exact recover n V W (getD_eq_of_subCoeffs_zero _ _ eq)
  intro i hi
  rw [Nat.pow_add, Nat.mul_comm] at hi
  have pos := Nat.two_pow_pos k
  have h := atCol (i % 2^k) (Nat.mod_lt _ pos) (i / 2^k) ((Nat.div_lt_iff_lt_mul pos).mpr hi)
  rwa [Nat.mod_add_div] at h

end Coefficients

noncomputable section
private local instance fieldExt : LawfulField Ext :=
  fieldOfFinite Opening.alphabet Opening.alphabet_nodup Opening.mem_alphabet
    (fun x => if x = zero then zero else npow x (Opening.alphabet.length - 2))
    (by simp) (fun x hx => ite_eq_right hx)

private theorem powers {D : Nat} (hd : D ≤ 27) {i j : Nat} (hi : i < 2^D) (hj : j < 2^D)
    (h : ringPow (OracleView.roots D) i = ringPow (OracleView.roots D) j) : i = j := by
  have order (n : Nat) : ringPow (OracleView.roots D) n = one ↔ 2^D ∣ n := by
    rw [OracleView.roots, ← StepsShift.natToRing_pow, ← StepsShift.natToRing_mod,
      ← StepsShift.natToRing_one', ← (emitted_root D hd).2]
    exact ⟨natToRing_inj _ _ (Nat.mod_lt _ (by decide)) (by decide), congrArg natToRing⟩
  have same (a b : Nat) (hb : b < 2^D) (lt : a < b)
      (eq : ringPow (OracleView.roots D) a = ringPow (OracleView.roots D) b) : False := by
    have e : ringPow (OracleView.roots D) (2^D - b + a) = one := by
      rw [Dsig.Piop.Verifier.ringPow_add_exp, eq, ← Dsig.Piop.Verifier.ringPow_add_exp,
        Nat.sub_add_cancel (Nat.le_of_lt hb)]
      exact (order _).mpr (Nat.dvd_refl _)
    have := Nat.le_of_dvd (by omega) ((order _).mp e)
    omega
  rcases Nat.lt_trichotomy i j with lt | eq | lt
  · exact (same i j hj lt h).elim
  · exact eq
  · exact (same j i hi lt h.symm).elim

private theorem intersection (xs : List Nat) (a b : Nat → Bool) :
    xs.countP a ≤ (xs.filter (fun x => a x && b x)).length + xs.countP (fun x => !(b x)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases ha : a x <;> cases hb : b x <;>
      simp only [List.countP_cons, List.filter_cons, ha, hb, Bool.false_and, Bool.true_and,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- For every shipped multiproof plan the Johnson threshold is larger
than twice the code dimension. This uses no rounding of square roots. -/
private theorem room_for_errors {p : Plan} (hp : MultiPlan p) :
    let r := p.rounds[0]!
    let dim := p.n - r.k
    r.D ≤ 27 ∧ r.k = 6 ∧ (2 * 2^dim)^2 * 2^(r.D - dim) ≤ 2^(2*r.D) := by
  have checks : [plan9, plan10, plan17, plan18].all (fun q =>
      let r := q.rounds[0]!
      let dim := q.n - r.k
      decide (r.D ≤ 27 ∧ r.k = 6 ∧ (2 * 2^dim)^2 * 2^(r.D - dim) ≤ 2^(2*r.D))) = true := by
    decide +kernel
  obtain ⟨q,hq,e⟩ := hp
  rw [e]
  exact of_decide_eq_true (List.all_eq_true.mp checks q hq)

private theorem many {a m dim D : Nat}
    (rate : (2 * 2^dim)^2 * 2^(D - dim) ≤ 2^(2*D))
    (close : (2*m+1)^2 * 2^(2*D) ≤ a^2 * (2*m)^2 * 2^(D-dim)) :
    2 * 2^dim < a := by
  apply Nat.lt_of_not_le
  intro h
  have small := Nat.le_trans (Nat.mul_le_mul_right (2^(D-dim)) (Nat.pow_le_pow_left h 2)) rate
  have bound := Nat.mul_le_mul_left ((2*m)^2) small
  rw [← Nat.mul_assoc, Nat.mul_comm ((2*m)^2) (a^2)] at bound
  have lt : (2*m)^2 < (2*m+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  exact Nat.not_lt_of_ge (Nat.le_trans close bound) (Nat.mul_lt_mul_of_pos_right lt (Nat.two_pow_pos _))

/-- Compare the actual first oracle to a codeword, allowing as many bad
rows as the dimension of one column. No quantification over close tables. -/
def Near (p : Plan) (f : Nat → List Ext) (W : Nat → Ext) : Prop :=
  let r := p.rounds[0]!
  let dim := p.n - r.k
  ((List.range (2^r.D)).countP fun x =>
    !(decide (f x = Opening.encRow W r.k dim (ringPow (OracleView.roots r.D) x)))) ≤ 2^dim

/-- Exact encoding of the committed rows implies the distance test. -/
theorem near_of_encoded {p : Plan} {f : Nat → List Ext} {W : Nat → Ext}
    (encoded : let r := p.rounds[0]!
               ∀ x, x < 2^r.D → f x = Opening.encRow W r.k (p.n - r.k) (ringPow (OracleView.roots r.D) x)) :
    Near p f W := by
  unfold Near
  dsimp only
  rw [List.countP_eq_length_filter, List.filter_eq_nil_iff.mpr]
  · exact Nat.zero_le _
  · intro x hx
    simp only [encoded x (List.mem_range.mp hx), decide_true, Bool.not_true, Bool.false_eq_true, not_false_eq_true]

theorem binding {p : Plan} {f : Nat → List Ext} {W : Nat → Ext} (hp : MultiPlan p)
    (near : Near p f W) (T : Nat → Ext) (close : Opening.Close p OracleView.roots (Opening.msOf p 0) f T) :
    ∀ i, i < 2^p.n → T i = W i := by
  let r := p.rounds[0]!
  let dim := p.n - r.k
  let pt := ringPow (OracleView.roots r.D)
  let agrees := fun (U : Nat → Ext) x => decide (f x = Opening.encRow U r.k dim (pt x))
  let xs := List.range (2^r.D)
  let both := xs.filter (fun x => agrees T x && agrees W x)
  obtain ⟨hd,hk,rate⟩ := room_for_errors hp
  have count : 2 * 2^dim < xs.countP (agrees T) := many rate close
  change xs.countP (fun x => !(agrees W x)) ≤ 2^dim at near
  have enough : 2^dim ≤ (both.map pt).length := by
    rw [List.length_map]
    have := intersection xs (agrees T) (agrees W)
    unfold both
    omega
  have distinct : (both.map pt).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    have nodup : both.Nodup := List.nodup_range.filter _
    exact nodup.imp_of_mem (fun {_ _} hi hj ne e => ne
      (powers hd (List.mem_range.mp (List.mem_filter.mp hi).1)
        (List.mem_range.mp (List.mem_filter.mp hj).1) e))
  have hr : r.k = 6 := hk
  have hn : r.k + dim = p.n := by unfold dim Plan.n; omega
  have h := recover_rows r.k dim T W _ distinct enough (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2
    exact (of_decide_eq_true a).symm.trans (of_decide_eq_true b))
  rwa [hn] at h

#assert_std_axioms cells recover_rows near_of_encoded binding
#print axioms binding
#print axioms cells
end
def pinned {P : Type} (R : Room Ext) (c : Check Ext P) : Check Ext P :=
  { c with table := table R c.table }

end FirstWord

/-- Keep all the original failure cases and the exact post-cursor. The
table has the circuit's fixed columns by construction. The ledger and the
decoded traces use the same set of compression queries. -/
theorem settled_ledger_from_calls_of_extraction
    {ι M P : Type} {d : Deployment Ext ι M} {r : Past_} {vault receipt : Dg}
    {R : Room Ext} (raw : Check Ext P) {p : Plan} {I state : Bytes} {base : UInt64} {Q : Asked} {cfg : Config}
    {g m : GuestMem} {A : Nat → Nat} {D l : Nat}
    (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r vault receipt g m A D l)
    (calls : RecordedOpening R (FirstWord.pinned R raw) p I state base)
    (near : FirstWord.Near p (oracle p I 0) (FirstWord.table R raw.table))
    (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
    {x : CustodyOpening.Site} {ms : List CustodyOpening.Member} (layout : CustodyExtraction.Plain.Layout)
    (site : CustodyOpening.Installed x R) (ev : x.ListEvidence (R.circuit.streams (memWord (FirstWord.table R raw.table))) ms)
    (valid : layout.valid R (R.circuit.streams (memWord (FirstWord.table R raw.table))) x = true)
    (extract : layout.ProofExtraction R (R.circuit.streams (memWord (FirstWord.table R raw.table))) x ms)
    (bc : BookCfg turbo (layout.queries Q x ms) cfg) {st : L2State} (good : Good st)
    (w : StateIn turbo (layout.queries Q x ms) st) (ri : RootIn turbo (layout.queries Q x ms) st)
    (under : rootIs (rootOf turbo st) (wordsAt (r.before vault) v3StateRoot))
    {before : Dg} {rs : List Record} {saved : Nat → Dg}
    (ch : Clean.Inbox.Chained st.inbox before rs saved g (A 1))
    (cur : AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = st.inbox)
    (boundary : Clean.Inbox.BoundaryRecord st.inbox saved g A)
    (queue : let own := Clean.Inbox.portion g A st.inbox rs
             ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf turbo own[j])) :
    let own := Clean.Inbox.portion g A st.inbox rs
    let S := R.circuit.streams (memWord (FirstWord.table R raw.table))
    let queries := layout.queries Q x ms
    collisionAt p (RecordedOpening.cap R p) I ∨ RecordedOpening.ArithmeticFault R p I ∨
    (FirstWord.pinned R raw).Unlucky R ∨ calls.Hit ∨ x.OpeningSmall S ms ∨ (∃ member ∈ ms, x.BatchSmall S member) ∨
      SettledRun R custodyBookWords raw.stmt r vault receipt S ∧
      (frameOf raw.stmt).words.map BitVec.toNat = raw.stmt ∧
      SettledBy turbo queries (keccakPerm 12) (dgIn raw.stmt 4) (dgIn raw.stmt 0) (frameOf raw.stmt) ∧
      (Broken turbo queries ∨ PrefixConflict turbo (frameOf raw.stmt) st.inbox before own ∨
        ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
          SettledActions turbo queries (keccakPerm 12) cfg raw.stmt (wordsAt (r.after vault) v3StateRoot) st own inst here ds es acts st' ∧
          AccountScan.num m (A 1 + (aData + v3ConsumedSeq)) = st'.inbox) := by
  exact settled_ledger_from_calls a hr req s calls (FirstWord.binding calls.image.plan near)
    (fun row b u _ hb hu => FirstWord.cells R raw.table row b u hb hu) room same site ev
    (CustodyExtraction.Plain.Layout.reads (Q := Q) valid extract) bc good w ri under ch cur boundary queue

#assert_std_axioms settled_ledger_from_calls_of_extraction
#print axioms settled_ledger_from_calls_of_extraction
end SolanaLift.SolanaSquared.Whole
