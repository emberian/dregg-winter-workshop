-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HonestCoresC
import PanZk.Zkvm.SignsOnce
import PanZk.Zkvm.NodeLogSigns
import PanZk.Zkvm.SolanaSquaredBook.HolderRecord
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-! # Soundness of Compiled Honest Voter, Committee WAL and Wallet Cores (`HonestCoresC`)

`PanZk.Zkvm.HonestCoresC` is the prelude-only scalar C module linked into `solana-squared-node` via
`lean-c-link`. The list proofs use `instModel` on bounded encoded inputs. Section 5
transports their results to each exported function and to any output sink with the same
reader. `Emits.buffer` checks the complete output, order flag and final token under the
two external operations' contracts. The Rust implementation of those operations and the
compiler remain outside the proof.

* `signsOnceDecideC_eq_model` & `modelSignsOnce_iff_write`:
  `hc_signs_once_decide` implements `PanZk.Zkvm.SignsOnce.write` at place `(run, height, round)`
  with monotonic compaction `floor` (`0 = Refuse`, `1 = Replay`, `2 = WriteThenSign`).
* `voterDecideC_eq_model` & `voterTrace_no_conflict`:
  `hc_voter_decide` implements the monotone-height finality `Voter` WAL guard, ensuring no two
  conflicting statements at the same number leave from genesis when restarts restore the last vote.
* `holderRecordDecideC_eq_model` & `modelHolderRecord_iff_write`:
  `hc_holder_record_decide` implements `PanZk.Zkvm.SignsOnce.write Signed.place` (`HolderRecord`).
* `holderPlanC_eq_planned`:
  `hc_holder_plan` implements `PanZk.Zkvm.SolanaSquared.Book.planned` (`Holder.lean`) across all
  64-bit nonces, choices, draws, and nonce journals (refusing `UInt64` next-generation overflow
  identically to `keys.rs::plan`).
-/

namespace PanZk.Zkvm.HonestCoresCSound

open PanZk.Zkvm.HonestCoresC
open PanZk.Zkvm.SignsOnce
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- The model's output token: the list of `UInt64` words pushed so far. -/
abbrev Out (_ : List Nat) : Type := List UInt64

/-- Model instance of `HonestCoresC.Ops`: word `i` reads `L.getD i.toNat 0`, `push` appends. -/
instance instModel (L : List Nat) : Ops (Out L) :=
  ⟨fun i => UInt64.ofNat (L.getD i.toNat 0), fun t w => t ++ [w]⟩

/-! ## Word Slice & `UInt64` Arithmetic Helpers -/

section helpers
variable {L : List Nat}

@[simp] theorem rd_def (w : UInt64) : rd (Out L) w = UInt64.ofNat (L.getD w.toNat 0) := rfl
@[simp] theorem push_def (t : Out L) (w : UInt64) : push t w = t ++ [w] := rfl
@[simp] theorem push4_def (t : Out L) (a b c d : UInt64) :
    push4 t a b c d = t ++ [a, b, c, d] := by
  simp [push4, List.append_assoc]

/-- `M` occurs inside `L` starting at index `p`. -/
def At (L : List Nat) (p : Nat) (M : List Nat) : Prop :=
  ∃ r, L.drop p = M ++ r ∧ p ≤ L.length

theorem At.of_eq (L : List Nat) : At L 0 L :=
  ⟨[], by simp, Nat.zero_le _⟩

theorem At.bound {p : Nat} {M : List Nat} (h : At L p M) : p + M.length ≤ L.length := by
  obtain ⟨r, hr, hp⟩ := h
  have := congrArg List.length hr
  simp at this; omega

theorem At.dropN {p : Nat} {M : List Nat} (h : At L p M) (k : Nat) (hk : k ≤ M.length) :
    At L (p + k) (M.drop k) := by
  have hb := h.bound
  obtain ⟨r, hr, _⟩ := h
  refine ⟨r, ?_, by omega⟩
  rw [← List.drop_drop, hr, List.drop_append_of_le_length hk]

theorem At.app {p : Nat} {A B : List Nat} (h : At L p (A ++ B)) : At L (p + A.length) B := by
  simpa using h.dropN A.length (by simp)

theorem At.pre {p : Nat} {A B : List Nat} (h : At L p (A ++ B)) : At L p A := by
  obtain ⟨r, hr, hp⟩ := h
  exact ⟨B ++ r, by simp [hr], hp⟩

theorem At.cons {p x : Nat} {M : List Nat} (h : At L p (x :: M)) : At L (p + 1) M :=
  h.app (A := [x])

theorem At.getD {p : Nat} {M : List Nat} (h : At L p M) (k : Nat) (hk : k < M.length) :
    L.getD (p + k) 0 = M.getD k 0 := by
  obtain ⟨r, hr, _⟩ := h.dropN k (by omega)
  have e : M.drop k = M[k] :: M.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [e] at hr
  have := congrArg (fun l => l[0]?) hr
  simp only [List.getElem?_drop, List.cons_append, List.getElem?_cons_zero, Nat.add_zero] at this
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, this]

theorem rdAt {p : Nat} {M : List Nat} (h : At L p M) (k : Nat)
    (hk : k < M.length) (w : UInt64) (hw : w.toNat = p + k) :
    rd (Out L) w = UInt64.ofNat (M.getD k 0) := by
  rw [rd_def, hw, h.getD k hk]

theorem tn_ofNat {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := by
  simp; omega

theorem tn_lit (n : Nat) (h : n < 2 ^ 64) : (no_index (OfNat.ofNat n : UInt64)).toNat = n :=
  tn_ofNat h

theorem tn_add {a b : UInt64} {A B : Nat} (ha : a.toNat = A) (hb : b.toNat = B)
    (h : A + B < 2 ^ 64) : (a + b).toNat = A + B := by
  rw [UInt64.toNat_add, ha, hb]
  exact Nat.mod_eq_of_lt h

theorem tn_mul {a b : UInt64} {A B : Nat} (ha : a.toNat = A) (hb : b.toNat = B)
    (h : A * B < 2 ^ 64) : (a * b).toNat = A * B := by
  rw [UInt64.toNat_mul, ha, hb]
  exact Nat.mod_eq_of_lt h

theorem tn_sub1 {n : UInt64} {N : Nat} (h : n.toNat = N + 1) : (n - 1).toNat = N := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

theorem ne0_of_succ {n : UInt64} {N : Nat} (h : n.toNat = N + 1) : ¬ n = 0 := by
  intro e; subst e; simp at h

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    UInt64.ofNat a = UInt64.ofNat b ↔ a = b := by
  constructor
  · intro e
    have := congrArg UInt64.toNat e
    rwa [tn_ofNat ha, tn_ofNat hb] at this
  · rintro rfl; rfl

theorem ofNat_beq_eq_decide {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (UInt64.ofNat a == UInt64.ofNat b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : UInt64.ofNat a ≠ UInt64.ofNat b := fun e => h ((ofNat_eq_iff ha hb).mp e)
    simp [beq_eq_false_iff_ne.mpr hne, h]

theorem ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    UInt64.ofNat a < UInt64.ofNat b ↔ a < b :=
  UInt64.ofNat_lt_iff_lt ha hb

theorem ofNat_le_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    UInt64.ofNat a ≤ UInt64.ofNat b ↔ a ≤ b := by
  rw [UInt64.le_iff_toNat_le, tn_ofNat ha, tn_ofNat hb]

end helpers

/-! ## Encoding 4-Word Digests (`Dg`) -/

/-- Encode a 4-word `Dg` (`BitVec 64 × 4`) as 4 natural numbers `< 2 ^ 64`. -/
def encDg (x : Dg) : List Nat :=
  [x.a.toNat, x.b.toNat, x.c.toNat, x.d.toNat]

@[simp] theorem encDg_length (x : Dg) : (encDg x).length = 4 := rfl

theorem eq4At_encDg {L : List Nat} (hL : L.length < 2 ^ 64)
    {P : Nat} {p : UInt64} (hp : p.toNat = P) (x y : Dg)
    (hAt : At L P (encDg x)) :
    eq4At (Out L) p
      (UInt64.ofNat y.a.toNat) (UInt64.ofNat y.b.toNat)
      (UInt64.ofNat y.c.toNat) (UInt64.ofNat y.d.toNat) = decide (x = y) := by
  have hb := hAt.bound
  simp only [encDg_length] at hb
  unfold eq4At
  rw [rdAt hAt 0 (by simp) p (by omega),
      rdAt hAt 1 (by simp) (p + 1) (tn_add hp (tn_lit 1 (by omega)) (by omega)),
      rdAt hAt 2 (by simp) (p + 2) (tn_add hp (tn_lit 2 (by omega)) (by omega)),
      rdAt hAt 3 (by simp) (p + 3) (tn_add hp (tn_lit 3 (by omega)) (by omega))]
  dsimp only [encDg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [ofNat_beq_eq_decide x.a.isLt y.a.isLt,
      ofNat_beq_eq_decide x.b.isLt y.b.isLt,
      ofNat_beq_eq_decide x.c.isLt y.c.isLt,
      ofNat_beq_eq_decide x.d.isLt y.d.isLt]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hNotAll : ¬ (x.a.toNat = y.a.toNat ∧ x.b.toNat = y.b.toNat ∧
        x.c.toNat = y.c.toNat ∧ x.d.toNat = y.d.toNat) := by
      rintro ⟨ha, hb', hc, hd⟩
      apply hxy
      exact Dg.ext (BitVec.eq_of_toNat_eq ha) (BitVec.eq_of_toNat_eq hb')
        (BitVec.eq_of_toNat_eq hc) (BitVec.eq_of_toNat_eq hd)
    by_cases ha : x.a.toNat = y.a.toNat <;>
    by_cases hb' : x.b.toNat = y.b.toNat <;>
    by_cases hc : x.c.toNat = y.c.toNat <;>
    by_cases hd : x.d.toNat = y.d.toNat <;>
    simp_all

/-! ## 1. Committee / Validator `(run, height, round)` `SignsOnce` Guard -/

/-- A `(run, height, round)` signing or key-release WAL entry carrying a 4-word digest. -/
structure WalEntry where
  run    : Nat
  height : Nat
  round  : Nat
  digest : Dg
  deriving DecidableEq, Repr

/-- The place of a committee/validator WAL entry: `(run, height, round)`. -/
def WalEntry.place (e : WalEntry) : Nat × Nat × Nat :=
  (e.run, e.height, e.round)

def encWalEntry (e : WalEntry) : List Nat :=
  [e.run, e.height, e.round] ++ encDg e.digest

@[simp] theorem encWalEntry_length (e : WalEntry) : (encWalEntry e).length = 7 := rfl

def encSignsOnce (floor : Nat) (cand : WalEntry) (recs : List WalEntry) : List Nat :=
  [floor] ++ encWalEntry cand ++ [recs.length] ++ recs.flatMap encWalEntry

/-- View `recs` as a `SignsOnce.Record` keyed by `WalEntry.place`. -/
def walRecordOf (recs : List WalEntry) : Record (Nat × Nat × Nat) WalEntry :=
  recs.map (fun e => (e.place, e))

/-- Pure specification of `hc_signs_once_decide` over `SignsOnce.said` and compaction `floor`. -/
def modelSignsOnce (floor : Nat) (cand : WalEntry) (recs : List WalEntry) : UInt64 :=
  if cand.height < floor then 0
  else match said (walRecordOf recs) cand.place with
    | none   => 2
    | some e => if e = cand then 1 else 0

/-- Exact equivalence between `modelSignsOnce` codes `(0, 1, 2)` and `SignsOnce.write`. -/
theorem modelSignsOnce_iff_write (floor : Nat) (cand : WalEntry) (recs : List WalEntry) :
    (modelSignsOnce floor cand recs = 0 ↔
      cand.height < floor ∨
      (floor ≤ cand.height ∧ (write WalEntry.place (walRecordOf recs) cand).2 = false)) ∧
    (modelSignsOnce floor cand recs = 1 ↔
      floor ≤ cand.height ∧
      said (walRecordOf recs) cand.place = some cand ∧
      write WalEntry.place (walRecordOf recs) cand = (walRecordOf recs, true)) ∧
    (modelSignsOnce floor cand recs = 2 ↔
      floor ≤ cand.height ∧
      said (walRecordOf recs) cand.place = none ∧
      write WalEntry.place (walRecordOf recs) cand =
        ((cand.place, cand) :: walRecordOf recs, true)) := by
  unfold modelSignsOnce write
  by_cases hlt : cand.height < floor
  · simp [hlt, show ¬ floor ≤ cand.height by omega]
  · have hge : floor ≤ cand.height := by omega
    simp only [hlt, ↓reduceIte, hge, true_and, false_or]
    cases hSaid : said (walRecordOf recs) cand.place with
    | none => simp
    | some e =>
      by_cases he : e = cand
      · subst he; simp
      · simp [he]

private theorem scanSignsOnce_eq {L : List Nat} (hL : L.length < 2 ^ 64)
    (cand : WalEntry) (hcRun : cand.run < 2 ^ 64) (hcH : cand.height < 2 ^ 64)
    (hcRnd : cand.round < 2 ^ 64) :
    ∀ (recs : List WalEntry) (n p : UInt64) (P : Nat),
      (∀ e ∈ recs, e.run < 2 ^ 64 ∧ e.height < 2 ^ 64 ∧ e.round < 2 ^ 64) →
      n.toNat = recs.length → p.toNat = P → At L P (recs.flatMap encWalEntry) →
      scanSignsOnce (Out L) n p
        (UInt64.ofNat cand.run) (UInt64.ofNat cand.height) (UInt64.ofNat cand.round)
        (UInt64.ofNat cand.digest.a.toNat) (UInt64.ofNat cand.digest.b.toNat)
        (UInt64.ofNat cand.digest.c.toNat) (UInt64.ofNat cand.digest.d.toNat) =
      match said (walRecordOf recs) cand.place with
      | none   => 2
      | some e => if e = cand then 1 else 0
  | [], n, _, _, _, hn, _, _ => by
    have hn0 : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [scanSignsOnce.eq_1, dite_eq_left hn0]
    rfl
  | e :: rest, n, p, P, hFits, hn, hp, hAt => by
    have hb := hAt.bound
    simp only [List.flatMap_cons, List.length_append, encWalEntry_length, List.length_cons] at hb hn
    have ⟨heRun, heH, heRnd⟩ := hFits e (.head _)
    have hAtCons : At L P (encWalEntry e ++ rest.flatMap encWalEntry) := by
      simpa only [List.flatMap_cons] using hAt
    have hHead : At L P (encWalEntry e) := hAtCons.pre
    have hTail : At L (P + 7) (rest.flatMap encWalEntry) := by
      simpa only [encWalEntry_length] using hAtCons.app (A := encWalEntry e)
    have hDg : At L (P + 3) (encDg e.digest) := by
      have : encWalEntry e = [e.run, e.height, e.round] ++ encDg e.digest := rfl
      rw [this] at hHead
      simpa only [List.length_cons, List.length_nil] using hHead.app (A := [e.run, e.height, e.round])
    rw [scanSignsOnce.eq_1, dite_eq_right (ne0_of_succ hn)]
    rw [rdAt hHead 0 (by simp) p (by omega),
        rdAt hHead 1 (by simp) (p + 1) (tn_add hp (tn_lit 1 (by omega)) (by omega)),
        rdAt hHead 2 (by simp) (p + 2) (tn_add hp (tn_lit 2 (by omega)) (by omega))]
    dsimp only [encWalEntry, List.cons_append, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    simp only [ofNat_beq_eq_decide heRun hcRun, ofNat_beq_eq_decide heH hcH, ofNat_beq_eq_decide heRnd hcRnd]
    have hPlaceDec :
        (decide (e.run = cand.run) && decide (e.height = cand.height) && decide (e.round = cand.round)) =
          decide (e.place = cand.place) := by
      unfold WalEntry.place
      by_cases h1 : e.run = cand.run <;>
      by_cases h2 : e.height = cand.height <;>
      by_cases h3 : e.round = cand.round <;>
      simp_all [Prod.mk.injEq]
    rw [hPlaceDec]
    unfold said
    simp only [walRecordOf, List.map_cons, List.find?_cons]
    have hBeqPl : (e.place == cand.place) = decide (e.place = cand.place) := by
      by_cases h : e.place = cand.place <;> simp [h]
    rw [hBeqPl]
    by_cases hPl : e.place = cand.place
    · simp only [hPl, decide_true, ↓reduceIte, Option.map_some]
      rw [eq4At_encDg hL (tn_add hp (tn_lit 3 (by omega)) (by omega)) e.digest cand.digest hDg]
      by_cases hD : e.digest = cand.digest
      · have hEq : e = cand := by
          cases e; cases cand
          unfold WalEntry.place at hPl
          injection hPl with h1 h23
          injection h23 with h2 h3
          subst h1 h2 h3; dsimp only at hD; subst hD; rfl
        simp [hD, hEq]
      · have hNe : e ≠ cand := fun h => hD (congrArg WalEntry.digest h)
        simp [hD, hNe]
    · simp only [hPl, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact scanSignsOnce_eq hL cand hcRun hcH hcRnd rest (n - 1) (p + 7) (P + 7)
        (fun x hx => hFits x (.tail _ hx)) (tn_sub1 hn)
        (tn_add hp (tn_lit 7 (by omega)) (by omega)) hTail

private theorem flatMap_encWalEntry_len :
    (recs : List WalEntry) → (recs.flatMap encWalEntry).length = 7 * recs.length
  | [] => rfl
  | e :: tl => by
    rw [List.flatMap_cons, List.length_append, encWalEntry_length,
        flatMap_encWalEntry_len tl, List.length_cons]
    omega

/-- List model of `hc_signs_once_decide`. The exported call is covered by `signsOnceDecideC_eq_model`. -/
theorem decideSignsOnce_eq_model (floor : Nat) (cand : WalEntry) (recs : List WalEntry)
    (hFloor : floor < 2 ^ 64)
    (hcRun : cand.run < 2 ^ 64) (hcH : cand.height < 2 ^ 64) (hcRnd : cand.round < 2 ^ 64)
    (hRecs : ∀ e ∈ recs, e.run < 2 ^ 64 ∧ e.height < 2 ^ 64 ∧ e.round < 2 ^ 64)
    (hLen : 9 + 7 * recs.length < 2 ^ 64) :
    decideSignsOnce (Out (encSignsOnce floor cand recs)) = modelSignsOnce floor cand recs := by
  let L := encSignsOnce floor cand recs
  have hLEq : L.length = 9 + 7 * recs.length := by
    dsimp only [L, encSignsOnce, encWalEntry, encDg]
    simp only [List.length_append, List.length_cons, List.length_nil, flatMap_encWalEntry_len]
  have hLLen : L.length < 2 ^ 64 := by omega
  have hAll : At L 0 L := At.of_eq L
  unfold decideSignsOnce modelSignsOnce
  rw [rdAt hAll 0 (by omega) 0 rfl,
      rdAt hAll 1 (by omega) 1 rfl,
      rdAt hAll 2 (by omega) 2 rfl,
      rdAt hAll 3 (by omega) 3 rfl,
      rdAt hAll 4 (by omega) 4 rfl,
      rdAt hAll 5 (by omega) 5 rfl,
      rdAt hAll 6 (by omega) 6 rfl,
      rdAt hAll 7 (by omega) 7 rfl,
      rdAt hAll 8 (by omega) 8 rfl]
  dsimp only [L, encSignsOnce, encWalEntry, encDg, List.cons_append, List.nil_append,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [ofNat_lt_iff hcH hFloor]
  by_cases hlt : cand.height < floor
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hAt9 : At L 9 (recs.flatMap encWalEntry) := by
      have hSplit : L = ([floor] ++ encWalEntry cand ++ [recs.length]) ++ recs.flatMap encWalEntry := by
        simp only [L, encSignsOnce, List.append_assoc]
      have h0 : At L 0 (([floor] ++ encWalEntry cand ++ [recs.length]) ++ recs.flatMap encWalEntry) :=
        hSplit ▸ hAll
      simpa only [List.length_append, List.length_cons, List.length_nil, encWalEntry_length,
        Nat.zero_add] using h0.app (A := [floor] ++ encWalEntry cand ++ [recs.length])
    exact scanSignsOnce_eq hLLen cand hcRun hcH hcRnd recs
      (UInt64.ofNat recs.length) 9 9 hRecs (tn_ofNat (by omega)) rfl hAt9

/-! ### What the log's guard answers with it

`Wal::record_witness_seal_once`, `record_flow_share_once` and `record_ggm_release_once` hand the compiled decision the record
at the place of the request, if the log has one, and give a record back only when its body is the one asked for. That is
`NodeLogSigns.answer`, about which `says_one_thing` is. -/

section guard
variable {σ β μ : Type} [DecidableEq σ] [DecidableEq β]

/-- A message as the compiled decision sees it: two words of its place beside the number, and four of its body. -/
def entryOf (K : NodeLogSigns.Kind σ β μ) (run round : σ → Nat) (dg : β → Dg) (m : μ) : WalEntry :=
  ⟨run (K.place m), K.number (K.place m), round (K.place m), dg (K.body m)⟩

/-- `record_*_once`, up to the write. -/
def recordOnce (K : NodeLogSigns.Kind σ β μ) (run round : σ → Nat) (dg : β → Dg) (s : NodeLogSigns.Memory σ μ) (m : μ) : NodeLogSigns.Answer μ :=
  let was := said s.has (K.place m)
  let w := modelSignsOnce s.floor.toNat (entryOf K run round dg m) (was.toList.map (entryOf K run round dg))
  if w = 2 then .fresh
  else if w = 1 then match was with
    | some x => if K.body x = K.body m then .again x else .refuse
    | none => .refuse
  else .refuse

/-- The guard looks up the exact place and checks the full body on replay, so
it agrees with `NodeLogSigns.answer` even when the word encodings are lossy. -/
theorem recordOnce_is_answer (K : NodeLogSigns.Kind σ β μ) (run round : σ → Nat) (dg : β → Dg) {s : NodeLogSigns.Memory σ μ}
    (g : NodeLogSigns.Good K s) (m : μ) : recordOnce K run round dg s m = NodeLogSigns.answer K s m := by
  unfold recordOnce NodeLogSigns.answer modelSignsOnce
  by_cases low : K.number (K.place m) < s.floor.toNat
  · simp [low, entryOf]
  cases q : said s.has (K.place m) with
  | none => simp [low, entryOf, walRecordOf, said]
  | some x =>
    have p : K.place m = K.place x := (g.2 _ (said_some q)).1
    by_cases b : K.body x = K.body m
    · simp [low, entryOf, walRecordOf, said, WalEntry.place, ← p, b]
    · by_cases d : dg (K.body x) = dg (K.body m) <;> simp [low, entryOf, walRecordOf, said, WalEntry.place, ← p, b, d]

end guard

/-! ## 2. Staker Finality `Voter` Monotone-Height Guard -/

def encVoter (last : Option (Nat × Dg)) (cand : Nat × Dg) : List Nat :=
  match last with
  | none          => [0, 0, 0, 0, 0, 0, cand.1] ++ encDg cand.2
  | some (ln, ld) => [1, ln] ++ encDg ld ++ [cand.1] ++ encDg cand.2

@[simp] theorem encVoter_length (last : Option (Nat × Dg)) (cand : Nat × Dg) :
    (encVoter last cand).length = 11 := by
  cases last <;> rfl

/-- Pure specification of `hc_voter_decide`. -/
def modelVoter (last : Option (Nat × Dg)) (cand : Nat × Dg) : UInt64 :=
  match last with
  | none          => 2
  | some (ln, ld) =>
    if cand.1 < ln then 0
    else if cand.1 = ln then (if ld = cand.2 then 1 else 0)
    else 2

/-- List model of `hc_voter_decide`. The exported call is covered by `voterDecideC_eq_model`. -/
theorem decideVoter_eq_model (last : Option (Nat × Dg)) (cand : Nat × Dg)
    (hLast : ∀ p, last = some p → p.1 < 2 ^ 64) (hCand : cand.1 < 2 ^ 64) :
    decideVoter (Out (encVoter last cand)) = modelVoter last cand := by
  let L := encVoter last cand
  have hL11 : L.length = 11 := encVoter_length last cand
  have hLLen : L.length < 2 ^ 64 := by omega
  have hAll : At L 0 L := At.of_eq L
  cases last with
  | none =>
    unfold decideVoter modelVoter
    rw [rdAt hAll 0 (by omega) 0 rfl]
    rfl
  | some p =>
    rcases p with ⟨ln, ld⟩
    have hln : ln < 2 ^ 64 := hLast (ln, ld) rfl
    unfold decideVoter modelVoter
    rw [rdAt hAll 0 (by omega) 0 rfl,
        rdAt hAll 1 (by omega) 1 rfl,
        rdAt hAll 6 (by omega) 6 rfl,
        rdAt hAll 7 (by omega) 7 rfl,
        rdAt hAll 8 (by omega) 8 rfl,
        rdAt hAll 9 (by omega) 9 rfl,
        rdAt hAll 10 (by omega) 10 rfl]
    dsimp only [L, encVoter, encDg, List.cons_append, List.nil_append,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have h1ne0 : (UInt64.ofNat 1 : UInt64) ≠ 0 := by decide
    simp only [h1ne0, ↓reduceIte, ofNat_lt_iff hCand hln, ofNat_eq_iff hCand hln]
    by_cases hlt : cand.1 < ln
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : cand.1 = ln
      · simp only [heq, ↓reduceIte]
        have hAt2 : At L 2 (encDg ld) := by
          have hSplit : L = [1, ln] ++ (encDg ld ++ ([cand.1] ++ encDg cand.2)) := by
            simp only [L, encVoter, List.append_assoc]
          have h0 : At L 0 ([1, ln] ++ (encDg ld ++ ([cand.1] ++ encDg cand.2))) := hSplit ▸ hAll
          exact (h0.app (A := [1, ln])).pre
        have hEq4 := eq4At_encDg hLLen (p := (2 : UInt64)) rfl ld cand.2 hAt2
        simp only [L] at hEq4
        simp only [hEq4]
        by_cases hD : ld = cand.2 <;> simp [hD]
      · simp [heq]

/-- State transition of an honest `Voter` driven by `modelVoter`: persists `cand` before signing
on `2`, replays on `1`, and refuses on `0`. -/
def voterStep (last : Option (Nat × Dg)) (cand : Nat × Dg) :
    Option (Nat × Dg) × Option (Nat × Dg) :=
  let code := modelVoter last cand
  if code = 2 then (some cand, some cand)
  else if code = 1 then (last, some cand)
  else (last, none)

/-- Run `voterStep` across a sequence of signing requests, collecting all signed statements. -/
def voterRun : Option (Nat × Dg) → List (Nat × Dg) → Option (Nat × Dg) × List (Nat × Dg)
  | last, [] => (last, [])
  | last, req :: rest =>
    let (last', emitted) := voterStep last req
    let (final, tailOut) := voterRun last' rest
    (final, match emitted with | some s => s :: tailOut | none => tailOut)

private theorem voterRun_above :
    ∀ (reqs : List (Nat × Dg)) (ln : Nat) (ld : Dg) (x : Nat × Dg),
      x ∈ (voterRun (some (ln, ld)) reqs).2 →
      (x.1 = ln ∧ x.2 = ld) ∨ ln < x.1
  | [], _, _, _, hx => nomatch hx
  | req :: rest, ln, ld, x, hx => by
    unfold voterRun voterStep modelVoter at hx
    dsimp only at hx
    have h1ne2 : ((1 : UInt64) = 2) = False := by decide
    have h0ne2 : ((0 : UInt64) = 2) = False := by decide
    have h0ne1 : ((0 : UInt64) = 1) = False := by decide
    by_cases hlt : req.1 < ln
    · simp only [hlt, ↓reduceIte, h0ne2, h0ne1] at hx
      exact voterRun_above rest ln ld x hx
    · simp only [hlt, ↓reduceIte] at hx
      by_cases heq : req.1 = ln
      · simp only [heq, ↓reduceIte] at hx
        by_cases hd : ld = req.2
        · simp only [hd, ↓reduceIte, h1ne2, List.mem_cons] at hx
          rcases hx with rfl | htl
          · exact Or.inl ⟨heq, hd.symm⟩
          · rw [hd]; exact voterRun_above rest ln req.2 x htl
        · simp only [hd, ↓reduceIte, h0ne2, h0ne1] at hx
          exact voterRun_above rest ln ld x hx
      · have hgt : ln < req.1 := by omega
        simp only [heq, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | htl
        · exact Or.inr hgt
        · rcases voterRun_above rest req.1 req.2 x htl with ⟨h1, _⟩ | h1
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)

/-- **Monotone `Voter` Equivocation-Freedom (`voterTrace_no_conflict`).**
Across any sequence of signing requests from genesis (`none`), no two statements emitted at the
same number ever conflict (`a.1 = b.1 → a.2 = b.2`). -/
theorem voterTrace_no_conflict (reqs : List (Nat × Dg)) :
    ∀ a ∈ (voterRun none reqs).2, ∀ b ∈ (voterRun none reqs).2, a.1 = b.1 → a.2 = b.2 := by
  have h1ne2 : ((1 : UInt64) = 2) = False := by decide
  have h0ne2 : ((0 : UInt64) = 2) = False := by decide
  have h0ne1 : ((0 : UInt64) = 1) = False := by decide
  have hAux : ∀ (rs : List (Nat × Dg)) (st : Option (Nat × Dg)),
      ∀ a ∈ (voterRun st rs).2, ∀ b ∈ (voterRun st rs).2, a.1 = b.1 → a.2 = b.2 := by
    intro rs
    induction rs with
    | nil => intros _ _ ha; nomatch ha
    | cons req rest ih =>
      intro st a ha b hb hEqNum
      cases st with
      | none =>
        unfold voterRun voterStep modelVoter at ha hb
        dsimp only at ha hb
        simp only [↓reduceIte, List.mem_cons] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · rfl
        · rcases voterRun_above rest a.1 a.2 b hb' with ⟨_, h2⟩ | hgt
          · exact h2.symm
          · omega
        · rcases voterRun_above rest b.1 b.2 a ha' with ⟨_, h2⟩ | hgt
          · exact h2
          · omega
        · exact ih (some req) a ha' b hb' hEqNum
      | some p =>
        rcases p with ⟨ln, ld⟩
        unfold voterRun voterStep modelVoter at ha hb
        dsimp only at ha hb
        by_cases hlt : req.1 < ln
        · simp only [hlt, ↓reduceIte, h0ne2, h0ne1] at ha hb
          exact ih (some (ln, ld)) a ha b hb hEqNum
        · simp only [hlt, ↓reduceIte] at ha hb
          by_cases heq : req.1 = ln
          · simp only [heq, ↓reduceIte] at ha hb
            by_cases hd : ld = req.2
            · simp only [hd, ↓reduceIte, h1ne2, List.mem_cons] at ha hb
              rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
              · rfl
              · rcases voterRun_above rest ln a.2 b hb' with ⟨_, h2⟩ | hgt
                · exact h2.symm
                · omega
              · rcases voterRun_above rest ln b.2 a ha' with ⟨_, h2⟩ | hgt
                · exact h2
                · omega
              · exact ih (some (ln, req.2)) a ha' b hb' hEqNum
            · simp only [hd, ↓reduceIte, h0ne2, h0ne1] at ha hb
              exact ih (some (ln, ld)) a ha b hb hEqNum
          · simp only [heq, ↓reduceIte, List.mem_cons] at ha hb
            rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
            · rfl
            · rcases voterRun_above rest a.1 a.2 b hb' with ⟨_, h2⟩ | hgt
              · exact h2.symm
              · omega
            · rcases voterRun_above rest b.1 b.2 a ha' with ⟨_, h2⟩ | hgt
              · exact h2
              · omega
            · exact ih (some req) a ha' b hb' hEqNum
  exact hAux reqs none

/-! ## 3. One-Time-Key `HolderRecord` (`(instance, nonce)` `SignsOnce`) Guard -/

def encSigned (x : Signed) : List Nat :=
  encDg x.inst ++ [x.nonce] ++ encDg x.msg

@[simp] theorem encSigned_length (x : Signed) : (encSigned x).length = 9 := rfl

def encHolderRecord (cand : Signed) (recs : List Signed) : List Nat :=
  encSigned cand ++ [recs.length] ++ recs.flatMap encSigned

def holderWalOf (recs : List Signed) : Record (Dg × Nat) Signed :=
  recs.map (fun x => (Signed.place x, x))

def modelHolderRecord (cand : Signed) (recs : List Signed) : UInt64 :=
  match said (holderWalOf recs) (Signed.place cand) with
  | none   => 2
  | some x => if x = cand then 1 else 0

theorem modelHolderRecord_iff_write (cand : Signed) (recs : List Signed) :
    (modelHolderRecord cand recs = 0 ↔
      (write Signed.place (holderWalOf recs) cand).2 = false) ∧
    (modelHolderRecord cand recs = 1 ↔
      said (holderWalOf recs) (Signed.place cand) = some cand ∧
      write Signed.place (holderWalOf recs) cand = (holderWalOf recs, true)) ∧
    (modelHolderRecord cand recs = 2 ↔
      said (holderWalOf recs) (Signed.place cand) = none ∧
      write Signed.place (holderWalOf recs) cand =
        ((Signed.place cand, cand) :: holderWalOf recs, true)) := by
  unfold modelHolderRecord write
  cases hSaid : said (holderWalOf recs) (Signed.place cand) with
  | none => simp
  | some x =>
    by_cases hx : x = cand
    · subst hx; simp
    · simp [hx]

private theorem scanHolderRecord_eq {L : List Nat} (hL : L.length < 2 ^ 64)
    (cand : Signed) (hcN : cand.nonce < 2 ^ 64) :
    ∀ (recs : List Signed) (n p : UInt64) (P : Nat),
      (∀ x ∈ recs, x.nonce < 2 ^ 64) →
      n.toNat = recs.length → p.toNat = P → At L P (recs.flatMap encSigned) →
      scanHolderRecord (Out L) n p
        (UInt64.ofNat cand.inst.a.toNat) (UInt64.ofNat cand.inst.b.toNat)
        (UInt64.ofNat cand.inst.c.toNat) (UInt64.ofNat cand.inst.d.toNat)
        (UInt64.ofNat cand.nonce)
        (UInt64.ofNat cand.msg.a.toNat) (UInt64.ofNat cand.msg.b.toNat)
        (UInt64.ofNat cand.msg.c.toNat) (UInt64.ofNat cand.msg.d.toNat) =
      modelHolderRecord cand recs
  | [], n, _, _, _, hn, _, _ => by
    have hn0 : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [scanHolderRecord.eq_1, dite_eq_left hn0]
    unfold modelHolderRecord holderWalOf said
    rfl
  | x :: rest, n, p, P, hNonces, hn, hp, hAt => by
    have hb := hAt.bound
    simp only [List.flatMap_cons, List.length_append, encSigned_length, List.length_cons] at hb hn
    have hxN : x.nonce < 2 ^ 64 := hNonces x (.head _)
    have hAtCons : At L P (encSigned x ++ rest.flatMap encSigned) := by
      simpa only [List.flatMap_cons] using hAt
    have hHead : At L P (encSigned x) := hAtCons.pre
    have hTail : At L (P + 9) (rest.flatMap encSigned) := by
      simpa only [encSigned_length] using hAtCons.app (A := encSigned x)
    have hInst : At L P (encDg x.inst) := by
      have : encSigned x = encDg x.inst ++ ([x.nonce] ++ encDg x.msg) := by
        simp only [encSigned, List.append_assoc]
      rw [this] at hHead
      exact hHead.pre
    have hMsg : At L (P + 5) (encDg x.msg) := by
      have : encSigned x = (encDg x.inst ++ [x.nonce]) ++ encDg x.msg := rfl
      rw [this] at hHead
      simpa only [List.length_append, encDg_length, List.length_cons, List.length_nil]
        using hHead.app (A := encDg x.inst ++ [x.nonce])
    rw [scanHolderRecord.eq_1, dite_eq_right (ne0_of_succ hn)]
    rw [eq4At_encDg hL hp x.inst cand.inst hInst]
    rw [rdAt hHead 4 (by simp) (p + 4) (tn_add hp (tn_lit 4 (by omega)) (by omega))]
    have hGet4 : (encSigned x).getD 4 0 = x.nonce := rfl
    rw [hGet4, ofNat_beq_eq_decide hxN hcN]
    have hPlaceDec :
        (decide (x.inst = cand.inst) && decide (x.nonce = cand.nonce)) =
          decide (Signed.place x = Signed.place cand) := by
      unfold Signed.place
      by_cases hi : x.inst = cand.inst <;>
      by_cases hn' : x.nonce = cand.nonce <;>
      simp_all [Prod.mk.injEq]
    rw [hPlaceDec]
    unfold modelHolderRecord said
    simp only [holderWalOf, List.map_cons, List.find?_cons]
    have hBeqPl : (Signed.place x == Signed.place cand) = decide (Signed.place x = Signed.place cand) := by
      by_cases h : Signed.place x = Signed.place cand <;> simp [h]
    rw [hBeqPl]
    by_cases hPl : Signed.place x = Signed.place cand
    · simp only [hPl, decide_true, ↓reduceIte, Option.map_some]
      rw [eq4At_encDg hL (tn_add hp (tn_lit 5 (by omega)) (by omega)) x.msg cand.msg hMsg]
      by_cases hM : x.msg = cand.msg
      · have hEq : x = cand := by
          cases x; cases cand
          unfold Signed.place at hPl
          injection hPl with h1 h2
          dsimp only at h1 h2 hM
          subst h1 h2 hM; rfl
        simp [hM, hEq]
      · have hNe : x ≠ cand := fun h => hM (congrArg Signed.msg h)
        simp [hM, hNe]
    · simp only [hPl, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact scanHolderRecord_eq hL cand hcN rest (n - 1) (p + 9) (P + 9)
        (fun y hy => hNonces y (.tail _ hy)) (tn_sub1 hn)
        (tn_add hp (tn_lit 9 (by omega)) (by omega)) hTail

private theorem flatMap_encSigned_len :
    (recs : List Signed) → (recs.flatMap encSigned).length = 9 * recs.length
  | [] => rfl
  | x :: tl => by
    rw [List.flatMap_cons, List.length_append, encSigned_length,
        flatMap_encSigned_len tl, List.length_cons]
    omega

/-- List model of `hc_holder_record_decide`. The exported call is covered by `holderRecordDecideC_eq_model`. -/
theorem decideHolderRecord_eq_model (cand : Signed) (recs : List Signed)
    (hcN : cand.nonce < 2 ^ 64) (hRecs : ∀ x ∈ recs, x.nonce < 2 ^ 64)
    (hLen : 10 + 9 * recs.length < 2 ^ 64) :
    decideHolderRecord (Out (encHolderRecord cand recs)) = modelHolderRecord cand recs := by
  let L := encHolderRecord cand recs
  have hLEq : L.length = 10 + 9 * recs.length := by
    dsimp only [L, encHolderRecord, encSigned, encDg]
    simp only [List.length_append, List.length_cons, List.length_nil, flatMap_encSigned_len]
  have hLLen : L.length < 2 ^ 64 := by omega
  have hAll : At L 0 L := At.of_eq L
  unfold decideHolderRecord
  rw [rdAt hAll 0 (by omega) 0 rfl,
      rdAt hAll 1 (by omega) 1 rfl,
      rdAt hAll 2 (by omega) 2 rfl,
      rdAt hAll 3 (by omega) 3 rfl,
      rdAt hAll 4 (by omega) 4 rfl,
      rdAt hAll 5 (by omega) 5 rfl,
      rdAt hAll 6 (by omega) 6 rfl,
      rdAt hAll 7 (by omega) 7 rfl,
      rdAt hAll 8 (by omega) 8 rfl,
      rdAt hAll 9 (by omega) 9 rfl]
  dsimp only [L, encHolderRecord, encSigned, encDg, List.cons_append, List.nil_append,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have hAt10 : At L 10 (recs.flatMap encSigned) := by
    have hSplit : L = (encSigned cand ++ [recs.length]) ++ recs.flatMap encSigned := by
      simp only [L, encHolderRecord, List.append_assoc]
    have h0 : At L 0 ((encSigned cand ++ [recs.length]) ++ recs.flatMap encSigned) :=
      hSplit ▸ hAll
    simpa only [List.length_append, encSigned_length, List.length_cons, List.length_nil,
      Nat.zero_add] using h0.app (A := encSigned cand ++ [recs.length])
  exact scanHolderRecord_eq hLLen cand hcN recs
    (UInt64.ofNat recs.length) 10 10 hRecs (tn_ofNat (by omega)) rfl hAt10

/-! ## 4. One-Time-Key Generation & Rotation Planner (`Holder.planned`) -/

def encHolderPlan (now : Nat) (signed : Option (List Nat)) (choice draw : Nat) : List Nat :=
  let l := signed.getD []
  [now, choice, draw, if signed.isSome then 1 else 0, l.length] ++ l

private theorem u64_div_1024 (a : Nat) (ha : a < 2 ^ 64) :
    UInt64.ofNat a / 1024 = UInt64.ofNat (a / 1024) := by
  rw [show (1024 : UInt64) = UInt64.ofNat 1024 from rfl,
      UInt64.ofNat_div ha (by omega)]

private theorem u64_mod_1024 (a : Nat) (ha : a < 2 ^ 64) :
    UInt64.ofNat a % 1024 = UInt64.ofNat (a % 1024) := by
  rw [show (1024 : UInt64) = UInt64.ofNat 1024 from rfl,
      UInt64.ofNat_mod ha (by omega)]

private theorem u64_mod_256 (a : Nat) (ha : a < 2 ^ 64) :
    UInt64.ofNat a % 256 = UInt64.ofNat (a % 256) := by
  rw [show (256 : UInt64) = UInt64.ofNat 256 from rfl,
      UInt64.ofNat_mod ha (by omega)]

/-- Below the last generation, all nonces of this one and of the next are 64-bit. -/
private theorem gen_fits {g : Nat} (h : g < 18014398509481983) : g * 1024 < 2 ^ 64 ∧ (g + 1) * 1024 < 2 ^ 64 ∧
    ∀ r, r < 1024 → (g + 1) * 1024 + r < 2 ^ 64 := by
  have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [e]
  refine ⟨by omega, by omega, fun r hr => by omega⟩

private theorem afterLeg_lt_u64 (g : Nat) :
    ∀ (l : List Nat), (∀ s ∈ l, s < 2 ^ 64) → afterLeg g l < 2 ^ 64
  | [], _ => by simp [afterLeg]
  | s :: tl, hS => by
    have hs := hS s (.head _)
    have ih := afterLeg_lt_u64 g tl (fun x hx => hS x (.tail _ hx))
    unfold afterLeg
    split
    · rename_i hc
      have hmod : s % 1024 < 1007 := by
        simpa [keyDepth, changePlaces, legKeys] using hc.2
      have hs1 : s + 1 < 2 ^ 64 := by omega
      omega
    · exact ih

private theorem scanAfterLeg_eq {L : List Nat} (hL : L.length < 2 ^ 64)
    (g : Nat) (hg : g < 2 ^ 64) :
    ∀ (l : List Nat) (n p acc : UInt64) (P A : Nat),
      (∀ s ∈ l, s < 2 ^ 64) → A < 2 ^ 64 →
      n.toNat = l.length → p.toNat = P → acc = UInt64.ofNat A →
      At L P l →
      scanAfterLeg (Out L) n p (UInt64.ofNat g) acc =
        UInt64.ofNat (max A (afterLeg g l))
  | [], n, _, acc, _, A, _, _, hn, _, hAcc, _ => by
    have hn0 : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [scanAfterLeg.eq_1, dite_eq_left hn0, hAcc]
    simp [afterLeg]
  | s :: tl, n, p, acc, P, A, hS, hA, hn, hp, hAcc, hAt => by
    have hb := hAt.bound
    simp only [List.length_cons] at hb hn
    have hs : s < 2 ^ 64 := hS s (.head _)
    rw [scanAfterLeg.eq_1, dite_eq_right (ne0_of_succ hn)]
    rw [rdAt hAt 0 (by simp) p (by omega)]
    dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    rw [u64_div_1024 s hs, u64_mod_1024 s hs,
        ofNat_beq_eq_decide (by omega) hg]
    have hLt1007 : (UInt64.ofNat (s % 1024) < (1007 : UInt64)) ↔ s % 1024 < 1007 :=
      ofNat_lt_iff (b := 1007) (by omega) (by decide)
    have hCond :
        (decide (s / 1024 = g) && decide (UInt64.ofNat (s % 1024) < 1007)) =
          decide (s / 1024 = g ∧ s % 1024 < 1007) := by
      simp [hLt1007]
    change scanAfterLeg (Out L) (n - 1) (p + 1) (UInt64.ofNat g)
      (if (decide (s / 1024 = g) && decide (UInt64.ofNat (s % 1024) < 1007)) = true then
         let s1 := UInt64.ofNat s + 1
         if acc < s1 then s1 else acc
       else acc) = UInt64.ofNat (max A (afterLeg g (s :: tl)))
    rw [hCond]
    have hConst : (2 ^ keyDepth : Nat) = 1024 ∧ changePlaces = 1007 := by decide
    dsimp only [afterLeg]
    rw [hConst.1, hConst.2]
    by_cases hc : s / 1024 = g ∧ s % 1024 < 1007
    · simp only [hc, and_self, decide_true, ↓reduceIte]
      have hs1_lt : s + 1 < 2 ^ 64 := by omega
      have hs1_eq : UInt64.ofNat s + 1 = UInt64.ofNat (s + 1) := by
        apply UInt64.toNat_inj.1
        rw [tn_add (tn_ofNat hs) (tn_lit 1 (by omega)) hs1_lt, tn_ofNat hs1_lt]
      rw [hs1_eq, hAcc]
      have hMaxEq :
          (if UInt64.ofNat A < UInt64.ofNat (s + 1) then UInt64.ofNat (s + 1) else UInt64.ofNat A) =
            UInt64.ofNat (max A (s + 1)) := by
        by_cases hlt : A < s + 1
        · rw [ite_eq_left ((ofNat_lt_iff hA hs1_lt).mpr hlt),
              show max A (s + 1) = s + 1 by omega]
        · rw [ite_eq_right (fun h => hlt ((ofNat_lt_iff hA hs1_lt).mp h)),
              show max A (s + 1) = A by omega]
      rw [hMaxEq]
      rw [scanAfterLeg_eq hL g hg tl (n - 1) (p + 1) (UInt64.ofNat (max A (s + 1))) (P + 1)
        (max A (s + 1)) (fun x hx => hS x (.tail _ hx)) (by omega)
        (tn_sub1 hn) (tn_add hp (tn_lit 1 (by omega)) (by omega)) rfl hAt.cons]
      exact congrArg UInt64.ofNat (by omega)
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact scanAfterLeg_eq hL g hg tl (n - 1) (p + 1) acc (P + 1) A
        (fun x hx => hS x (.tail _ hx)) hA
        (tn_sub1 hn) (tn_add hp (tn_lit 1 (by omega)) (by omega)) hAcc hAt.cons

private theorem scanAnyGe_eq {L : List Nat} (hL : L.length < 2 ^ 64)
    (target : Nat) (ht : target < 2 ^ 64) :
    ∀ (l : List Nat) (n p : UInt64) (P : Nat),
      (∀ s ∈ l, s < 2 ^ 64) →
      n.toNat = l.length → p.toNat = P → At L P l →
      scanAnyGe (Out L) n p (UInt64.ofNat target) = l.any (fun s => decide (target ≤ s))
  | [], n, _, _, _, hn, _, _ => by
    have hn0 : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [scanAnyGe.eq_1, dite_eq_left hn0]; rfl
  | s :: tl, n, p, P, hS, hn, hp, hAt => by
    have hb := hAt.bound
    simp only [List.length_cons] at hb hn
    have hs : s < 2 ^ 64 := hS s (.head _)
    rw [scanAnyGe.eq_1, dite_eq_right (ne0_of_succ hn)]
    rw [rdAt hAt 0 (by simp) p (by omega)]
    have hGet0 : (s :: tl).getD 0 0 = s := rfl
    rw [hGet0]
    dsimp only [List.any_cons]
    by_cases hle : target ≤ s
    · rw [ite_eq_left ((ofNat_le_iff ht hs).mpr hle)]
      simp [hle]
    · rw [ite_eq_right (fun h => hle ((ofNat_le_iff ht hs).mp h))]
      simp [hle, scanAnyGe_eq hL target ht tl (n - 1) (p + 1) (P + 1)
        (fun x hx => hS x (.tail _ hx)) (tn_sub1 hn)
        (tn_add hp (tn_lit 1 (by omega)) (by omega)) hAt.cons]

private theorem scanNoChanging_eq {L : List Nat} (hL : L.length < 2 ^ 64)
    (now g : Nat) (hNow : now < 2 ^ 64) (hg : g < 2 ^ 64) :
    ∀ (l : List Nat) (n p : UInt64) (P : Nat),
      (∀ s ∈ l, s < 2 ^ 64) →
      n.toNat = l.length → p.toNat = P → At L P l →
      (scanNoChanging (Out L) n p (UInt64.ofNat now) (UInt64.ofNat g) = true ↔
        (∀ s ∈ l, now ≤ s → s / 2 ^ keyDepth = g → s % 2 ^ keyDepth < changePlaces))
  | [], n, _, _, _, hn, _, _ => by
    have hn0 : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [scanNoChanging.eq_1, dite_eq_left hn0]
    simp
  | s :: tl, n, p, P, hS, hn, hp, hAt => by
    have hb := hAt.bound
    simp only [List.length_cons] at hb hn
    have hs : s < 2 ^ 64 := hS s (.head _)
    rw [scanNoChanging.eq_1, dite_eq_right (ne0_of_succ hn)]
    rw [rdAt hAt 0 (by simp) p (by omega)]
    have hGet0 : (s :: tl).getD 0 0 = s := rfl
    rw [hGet0]
    dsimp only
    rw [u64_div_1024 s hs, u64_mod_1024 s hs]
    have hLe : decide (UInt64.ofNat now ≤ UInt64.ofNat s) = decide (now ≤ s) :=
      decide_eq_decide.mpr (ofNat_le_iff hNow hs)
    have hDiv : (UInt64.ofNat (s / 1024) == UInt64.ofNat g) = decide (s / 1024 = g) :=
      ofNat_beq_eq_decide (by omega) hg
    have hMod : decide (UInt64.ofNat (s % 1024) < (1007 : UInt64)) = decide (s % 1024 < 1007) :=
      decide_eq_decide.mpr (ofNat_lt_iff (b := 1007) (by omega) (by decide))
    have hConst : (2 ^ keyDepth : Nat) = 1024 ∧ changePlaces = 1007 := by decide
    have ih := scanNoChanging_eq hL now g hNow hg tl (n - 1) (p + 1) (P + 1)
      (fun x hx => hS x (.tail _ hx)) (tn_sub1 hn)
      (tn_add hp (tn_lit 1 (by omega)) (by omega)) hAt.cons
    rw [hConst.1, hConst.2] at ih ⊢
    change (if (decide (UInt64.ofNat now ≤ UInt64.ofNat s) &&
                (UInt64.ofNat (s / 1024) == UInt64.ofNat g) &&
                !decide (UInt64.ofNat (s % 1024) < 1007)) = true
            then false
            else scanNoChanging (Out L) (n - 1) (p + 1) (UInt64.ofNat now) (UInt64.ofNat g)) = true ↔ _
    rw [hLe, hDiv, hMod]
    by_cases hBad : now ≤ s ∧ s / 1024 = g ∧ ¬ (s % 1024 < 1007)
    · rcases hBad with ⟨h1, h2, h3⟩
      simp only [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3,
        Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hAll
      exact h3 (hAll s (.head _) h1 h2)
    · have hCondFalse :
          (decide (now ≤ s) && decide (s / 1024 = g) && !decide (s % 1024 < 1007)) = false := by
        rw [Bool.eq_false_iff]
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact hBad ⟨h.1.1, h.1.2, h.2⟩
      rw [hCondFalse]
      simp only [Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, forall_eq_or_imp]
      constructor
      · intro hTl
        refine ⟨fun h1 h2 => ?_, hTl⟩
        by_cases h3 : s % 1024 < 1007
        · exact h3
        · exfalso; exact hBad ⟨h1, h2, h3⟩
      · exact And.right

/-- Exact expected 4-word output of `hc_holder_plan` from `Holder.planned`. -/
def expectedHolderPlanWords (now : Nat) (signed : Option (List Nat)) (choice draw : Nat) :
    List UInt64 :=
  match planned now signed choice draw with
  | some (none, next) =>
    [1, 0, 0, UInt64.ofNat next]
  | some (some change, leg) =>
    if now / 1024 < 18014398509481983 then
      [1, 1, UInt64.ofNat change, UInt64.ofNat leg]
    else
      [0, 0, 0, 0]
  | none =>
    [0, 0, 0, 0]

/-- List model of `hc_holder_plan`. The exported call is covered by `holderPlanC_eq_planned`.
For all 64-bit `now`, `choice`, `draw`, and nonce list `signed`, `runHolderPlan` pushes the exact
4-word encoding of `PanZk.Zkvm.SolanaSquared.Book.planned now signed choice draw` (returning
`[0, 0, 0, 0]` iff `planned = none` or the plan rotates keys and `(now / 1024 + 1) * 1024 ≥ 2^64`). -/
theorem runHolderPlan_eq_planned (now : Nat) (signed : Option (List Nat)) (choice draw : Nat)
    (t : Out (encHolderPlan now signed choice draw))
    (hNow : now < 2 ^ 64) (hChoice : choice < 2 ^ 64) (hDraw : draw < 2 ^ 64)
    (hSigned : ∀ s ∈ signed.getD [], s < 2 ^ 64)
    (hLen : 5 + (signed.getD []).length < 2 ^ 64) :
    runHolderPlan (T := Out (encHolderPlan now signed choice draw)) t =
      t ++ expectedHolderPlanWords now signed choice draw := by
  let L := encHolderPlan now signed choice draw
  have hLEq : L.length = 5 + (signed.getD []).length := by
    dsimp only [L, encHolderPlan]
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hLLen : L.length < 2 ^ 64 := by omega
  have hAll : At L 0 L := At.of_eq L
  have hAt5 : At L 5 (signed.getD []) := by
    have hSplit : L = [now, choice, draw, if signed.isSome then 1 else 0, (signed.getD []).length] ++ signed.getD [] := rfl
    have h0 : At L 0 ([now, choice, draw, if signed.isSome then 1 else 0, (signed.getD []).length] ++ signed.getD []) :=
      hSplit ▸ hAll
    simpa only [List.length_cons, List.length_nil, Nat.zero_add]
      using h0.app (A := [now, choice, draw, if signed.isSome then 1 else 0, (signed.getD []).length])
  have hAfterAllIff : ∀ (xs : List Nat), (now ≤ afterAll xs) ↔ (now = 0 ∨ ∃ s ∈ xs, now - 1 ≤ s) := by
    intro xs
    induction xs with
    | nil => simp [afterAll]
    | cons s tl ih =>
      simp only [afterAll, List.mem_cons]
      constructor
      · intro hle
        by_cases h0 : now = 0
        · exact Or.inl h0
        · right
          by_cases hs : now ≤ s + 1
          · exact ⟨s, Or.inl rfl, by omega⟩
          · have htl : now ≤ afterAll tl := by omega
            rcases ih.mp htl with h0' | ⟨y, hy, hyle⟩
            · exact absurd h0' h0
            · exact ⟨y, Or.inr hy, hyle⟩
      · rintro (rfl | ⟨y, rfl | hy, hyle⟩)
        · exact Nat.zero_le _
        · omega
        · have := ih.mpr (Or.inr ⟨y, hy, hyle⟩); omega
  unfold runHolderPlan expectedHolderPlanWords planned
  rw [rdAt hAll 0 (by omega) 0 rfl,
      rdAt hAll 1 (by omega) 1 rfl,
      rdAt hAll 2 (by omega) 2 rfl,
      rdAt hAll 3 (by omega) 3 rfl,
      rdAt hAll 4 (by omega) 4 rfl]
  dsimp only [L, encHolderPlan, List.cons_append, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have hConst : (2 ^ keyDepth : Nat) = 1024 ∧ legKeys = 1022 ∧ changePlaces = 1007 ∧
      changeFrom = 768 ∧ jump = 256 := by decide
  rw [u64_div_1024 now hNow]
  have hg : now / 1024 < 2 ^ 64 := by omega
  rw [scanAfterLeg_eq hLLen (now / 1024) hg (signed.getD [])
        (UInt64.ofNat (signed.getD []).length) 5 0 5 0
        hSigned (by omega) (tn_ofNat (by omega)) rfl rfl hAt5]
  simp only [Nat.zero_max]
  have hALegLt : afterLeg (now / 1024) (signed.getD []) < 2 ^ 64 :=
    afterLeg_lt_u64 (now / 1024) (signed.getD []) hSigned
  have hNextEq :
      (if UInt64.ofNat (afterLeg (now / 1024) (signed.getD [])) < UInt64.ofNat now
       then UInt64.ofNat now
       else UInt64.ofNat (afterLeg (now / 1024) (signed.getD []))) =
        UInt64.ofNat (max (afterLeg (now / 1024) (signed.getD [])) now) := by
    by_cases hlt : afterLeg (now / 1024) (signed.getD []) < now
    · rw [ite_eq_left ((ofNat_lt_iff hALegLt hNow).mpr hlt),
          show max (afterLeg (now / 1024) (signed.getD [])) now = now by omega]
    · rw [ite_eq_right (fun h => hlt ((ofNat_lt_iff hALegLt hNow).mp h)),
          show max (afterLeg (now / 1024) (signed.getD [])) now =
            afterLeg (now / 1024) (signed.getD []) by omega]
  rw [hNextEq]
  have hMaxLt : max (afterLeg (now / 1024) (signed.getD [])) now < 2 ^ 64 := by omega
  rw [u64_mod_1024 (max (afterLeg (now / 1024) (signed.getD [])) now) hMaxLt]
  have hHasList : (!(UInt64.ofNat (if signed.isSome then 1 else 0) == 0)) = signed.isSome := by
    cases signed <;> rfl
  have hKnownRhs :
      ((UInt64.ofNat now == 0) ||
        scanAnyGe (Out L) (UInt64.ofNat (signed.getD []).length) 5 (UInt64.ofNat now - 1)) =
        decide (now ≤ afterAll (signed.getD [])) := by
    by_cases h0 : now = 0
    · subst h0; simp [Nat.zero_le]
    · have h0Beq : (UInt64.ofNat now == 0) = false := by
        rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl,
            ofNat_beq_eq_decide hNow (by omega)]
        simp [h0]
      have hSub1 : UInt64.ofNat now - 1 = UInt64.ofNat (now - 1) := by
        apply UInt64.toNat_inj.1
        have hSucc : (UInt64.ofNat now).toNat = (now - 1) + 1 := by
          rw [tn_ofNat hNow]; omega
        rw [tn_sub1 hSucc, tn_ofNat (by omega)]
      rw [h0Beq, Bool.false_or, hSub1,
          scanAnyGe_eq hLLen (now - 1) (by omega) (signed.getD [])
            (UInt64.ofNat (signed.getD []).length) 5 5
            hSigned (tn_ofNat (by omega)) rfl hAt5]
      by_cases hAfter : now ≤ afterAll (signed.getD [])
      · simp only [hAfter, decide_true]
        rcases (hAfterAllIff (signed.getD [])).mp hAfter with hEq0 | ⟨s, hsMem, hsGe⟩
        · exact absurd hEq0 h0
        · exact List.any_eq_true.mpr ⟨s, hsMem, decide_eq_true hsGe⟩
      · simp only [hAfter, decide_false, Bool.eq_false_iff]
        intro hAny
        obtain ⟨s, hsMem, hsDec⟩ := List.any_eq_true.mp hAny
        exact hAfter ((hAfterAllIff (signed.getD [])).mpr (Or.inr ⟨s, hsMem, of_decide_eq_true hsDec⟩))
  have hNoChgIff := scanNoChanging_eq hLLen now (now / 1024) hNow hg (signed.getD [])
    (UInt64.ofNat (signed.getD []).length) 5 5 hSigned (tn_ofNat (by omega)) rfl hAt5
  rw [hConst.1, hConst.2.2.1] at hNoChgIff
  have hNoChgBool :
      scanNoChanging (Out L) (UInt64.ofNat (signed.getD []).length) 5
        (UInt64.ofNat now) (UInt64.ofNat (now / 1024)) =
        decide (∀ n ∈ signed.getD [], now ≤ n → n / 1024 = now / 1024 → n % 1024 < 1007) := by
    by_cases hp : (∀ n ∈ signed.getD [], now ≤ n → n / 1024 = now / 1024 → n % 1024 < 1007)
    · rw [decide_eq_true hp]
      exact hNoChgIff.mpr hp
    · rw [decide_eq_false hp]
      cases hB : scanNoChanging (Out L) (UInt64.ofNat (signed.getD []).length) 5
          (UInt64.ofNat now) (UInt64.ofNat (now / 1024))
      · rfl
      · exact absurd (hNoChgIff.mp hB) hp
  have hNextFrom :
      decide (UInt64.ofNat (max (afterLeg (now / 1024) (signed.getD [])) now % 1024) < (768 : UInt64)) =
        decide (max (afterLeg (now / 1024) (signed.getD [])) now % 1024 < 768) :=
    decide_eq_decide.mpr (ofNat_lt_iff (b := 768) (by omega) (by decide))
  rw [hHasList, hKnownRhs, hNoChgBool]
  simp only [hConst.1, hConst.2.1, hConst.2.2.1, hConst.2.2.2.1]
  change (if ((signed.isSome && decide (now ≤ afterAll (signed.getD [])) &&
              decide (∀ n ∈ signed.getD [], now ≤ n → n / 1024 = now / 1024 → n % 1024 < 1007)) &&
              decide (UInt64.ofNat (max (afterLeg (now / 1024) (signed.getD [])) now % 1024) < 768)) = true
          then _ else _) = _
  rw [hNextFrom]
  by_cases hBranch1 :
      signed.isSome = true ∧
      now ≤ afterAll (signed.getD []) ∧
      (∀ n ∈ signed.getD [], now ≤ n → n / 1024 = now / 1024 → n % 1024 < 1007) ∧
      max (afterLeg (now / 1024) (signed.getD [])) now % 1024 < 768
  · rw [ite_eq_left (c := (signed.isSome && decide (now ≤ afterAll (signed.getD [])) &&
        decide (∀ n ∈ signed.getD [], now ≤ n → n / 1024 = now / 1024 → n % 1024 < 1007) &&
        decide (max (afterLeg (now / 1024) (signed.getD [])) now % 1024 < 768)) = true)]
    · rw [ite_eq_left hBranch1, push4_def]
    · rcases hBranch1 with ⟨hB1, hB2, hB3, hB4⟩
      rw [hB1, decide_eq_true hB2, decide_eq_true hB3, decide_eq_true hB4]; rfl
  · have hCond1F :
        (signed.isSome && decide (now ≤ afterAll (signed.getD [])) &&
          decide (∀ n ∈ signed.getD [], now ≤ n → n / 1024 = now / 1024 → n % 1024 < 1007) &&
          decide (max (afterLeg (now / 1024) (signed.getD [])) now % 1024 < 768)) = false := by
      cases hB : signed.isSome && decide (now ≤ afterAll (signed.getD [])) &&
          decide (∀ n ∈ signed.getD [], now ≤ n → n / 1024 = now / 1024 → n % 1024 < 1007) &&
          decide (max (afterLeg (now / 1024) (signed.getD [])) now % 1024 < 768)
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
        exact absurd ⟨hB.1.1.1, hB.1.1.2, hB.1.2, hB.2⟩ hBranch1
    rw [hCond1F, ite_eq_right (show ¬ (false = true) by decide), ite_eq_right hBranch1]
    have hCh16 : decide (UInt64.ofNat choice < (16 : UInt64)) = decide (choice < 16) :=
      decide_eq_decide.mpr (ofNat_lt_iff (b := 16) hChoice (by decide))
    have hGMax : decide (UInt64.ofNat (now / 1024) < (18014398509481983 : UInt64)) =
        decide (now / 1024 < 18014398509481983) :=
      decide_eq_decide.mpr (ofNat_lt_iff (b := 18014398509481983) hg (by decide))
    change (if (decide (UInt64.ofNat choice < 16) &&
                decide (UInt64.ofNat (now / 1024) < 18014398509481983)) = true
            then _ else _) = _
    rw [hCh16, hGMax]
    by_cases hPre2 : choice < 16 ∧ now / 1024 < 18014398509481983
    · rcases hPre2 with ⟨hChLt, hGLt⟩
      rw [decide_eq_true hChLt, decide_eq_true hGLt]
      simp only [Bool.and_self, ↓reduceIte]
      have hChgLt : now / 1024 * 1024 + (1022 - choice) < 2 ^ 64 := by omega
      have hChgU64 :
          UInt64.ofNat (now / 1024) * 1024 + (1022 - UInt64.ofNat choice) =
            UInt64.ofNat (now / 1024 * 1024 + (1022 - choice)) := by
        apply UInt64.toNat_inj.1
        have hMul : (UInt64.ofNat (now / 1024) * 1024).toNat = now / 1024 * 1024 :=
          tn_mul (tn_ofNat hg) (tn_lit 1024 (by decide)) (gen_fits hGLt).1
        have hSub : ((1022 : UInt64) - UInt64.ofNat choice).toNat = 1022 - choice := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [tn_ofNat hChoice, tn_lit 1022 (by omega)]; omega))]
          rw [tn_lit 1022 (by omega), tn_ofNat hChoice]
        rw [tn_add hMul hSub hChgLt, tn_ofNat hChgLt]
      have hg1Lt : now / 1024 + 1 < 2 ^ 64 := by omega
      have hg1U64 : UInt64.ofNat (now / 1024) + 1 = UInt64.ofNat (now / 1024 + 1) := by
        apply UInt64.toNat_inj.1
        rw [tn_add (tn_ofNat hg) (tn_lit 1 (by omega)) hg1Lt, tn_ofNat hg1Lt]
      rw [hChgU64, hg1U64]
      rw [scanAfterLeg_eq hLLen (now / 1024 + 1) hg1Lt (signed.getD [])
            (UInt64.ofNat (signed.getD []).length) 5 0 5 0
            hSigned (by omega) (tn_ofNat (by omega)) rfl rfl hAt5]
      simp only [Nat.zero_max]
      have hANextLt : afterLeg (now / 1024 + 1) (signed.getD []) < 2 ^ 64 :=
        afterLeg_lt_u64 (now / 1024 + 1) (signed.getD []) hSigned
      have hLegLt : legIn (now / 1024 + 1) (signed.getD []) draw < 2 ^ 64 := by
        unfold legIn
        rw [hConst.1, hConst.2.2.2.2]
        split
        · exact (gen_fits hGLt).2.2 _ (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
        · exact hANextLt
      have hLegU64 :
          (if UInt64.ofNat (afterLeg (now / 1024 + 1) (signed.getD [])) == 0 then
             UInt64.ofNat (now / 1024 + 1) * 1024 + UInt64.ofNat draw % 256
           else UInt64.ofNat (afterLeg (now / 1024 + 1) (signed.getD []))) =
            UInt64.ofNat (legIn (now / 1024 + 1) (signed.getD []) draw) := by
        unfold legIn
        rw [hConst.1, hConst.2.2.2.2]
        rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl,
            ofNat_beq_eq_decide hANextLt (by omega)]
        by_cases hZ : afterLeg (now / 1024 + 1) (signed.getD []) = 0
        · simp only [hZ, decide_true, ↓reduceIte]
          rw [u64_mod_256 draw hDraw]
          apply UInt64.toNat_inj.1
          have hMul : (UInt64.ofNat (now / 1024 + 1) * 1024).toNat = (now / 1024 + 1) * 1024 :=
            tn_mul (tn_ofNat hg1Lt) (tn_lit 1024 (by decide)) (gen_fits hGLt).2.1
          have hR : draw % 256 < 256 := Nat.mod_lt _ (by decide)
          have hSum := (gen_fits hGLt).2.2 (draw % 256) (Nat.lt_trans hR (by decide))
          rw [tn_add hMul (tn_ofNat (Nat.lt_trans hR (by decide))) hSum, tn_ofNat hSum]
        · simp [hZ]
      rw [hLegU64]
      rw [u64_div_1024 _ hLegLt, u64_mod_1024 _ hLegLt]
      have hC1 : decide (UInt64.ofNat now ≤ UInt64.ofNat (now / 1024 * 1024 + (1022 - choice))) =
          decide (now ≤ now / 1024 * 1024 + (1022 - choice)) :=
        decide_eq_decide.mpr (ofNat_le_iff hNow hChgLt)
      have hC2 : (UInt64.ofNat (legIn (now / 1024 + 1) (signed.getD []) draw / 1024) ==
            UInt64.ofNat (now / 1024 + 1)) =
          decide (legIn (now / 1024 + 1) (signed.getD []) draw / 1024 = now / 1024 + 1) :=
        ofNat_beq_eq_decide (by omega) hg1Lt
      have hC3 : decide (UInt64.ofNat (legIn (now / 1024 + 1) (signed.getD []) draw % 1024) < (1007 : UInt64)) =
          decide (legIn (now / 1024 + 1) (signed.getD []) draw % 1024 < 1007) :=
        decide_eq_decide.mpr (ofNat_lt_iff (b := 1007) (by omega) (by decide))
      change (if (decide (UInt64.ofNat now ≤ UInt64.ofNat (now / 1024 * 1024 + (1022 - choice))) &&
                  (UInt64.ofNat (legIn (now / 1024 + 1) (signed.getD []) draw / 1024) ==
                    UInt64.ofNat (now / 1024 + 1)) &&
                  decide (UInt64.ofNat (legIn (now / 1024 + 1) (signed.getD []) draw % 1024) < 1007)) = true
              then _ else _) = _
      rw [hC1, hC2, hC3]
      by_cases hOk :
          now ≤ now / 1024 * 1024 + (1022 - choice) ∧
          legIn (now / 1024 + 1) (signed.getD []) draw / 1024 = now / 1024 + 1 ∧
          legIn (now / 1024 + 1) (signed.getD []) draw % 1024 < 1007
      · rcases hOk with ⟨h1, h2, h3⟩
        rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3]
        simp only [Bool.and_self, ↓reduceIte]
        have hP : choice < 16 ∧ now ≤ now / 1024 * 1024 + (1022 - choice) ∧
            legIn (now / 1024 + 1) (signed.getD []) draw / 1024 = now / 1024 + 1 ∧
            legIn (now / 1024 + 1) (signed.getD []) draw % 1024 < 1007 := ⟨hChLt, h1, h2, h3⟩
        rw [ite_eq_left hP]
        dsimp only
        rw [ite_eq_left hGLt, push4_def]
      · have hOkF :
            (decide (now ≤ now / 1024 * 1024 + (1022 - choice)) &&
             decide (legIn (now / 1024 + 1) (signed.getD []) draw / 1024 = now / 1024 + 1) &&
             decide (legIn (now / 1024 + 1) (signed.getD []) draw % 1024 < 1007)) = false := by
          by_cases h1 : now ≤ now / 1024 * 1024 + (1022 - choice) <;>
          by_cases h2 : legIn (now / 1024 + 1) (signed.getD []) draw / 1024 = now / 1024 + 1 <;>
          by_cases h3 : legIn (now / 1024 + 1) (signed.getD []) draw % 1024 < 1007 <;>
          simp_all
        have hP : ¬ (choice < 16 ∧ now ≤ now / 1024 * 1024 + (1022 - choice) ∧
            legIn (now / 1024 + 1) (signed.getD []) draw / 1024 = now / 1024 + 1 ∧
            legIn (now / 1024 + 1) (signed.getD []) draw % 1024 < 1007) := fun hp => hOk hp.2
        rw [hOkF, ite_eq_right (show ¬ (false = true) by decide), ite_eq_right hP, push4_def]
    · have hPre2F :
          (decide (choice < 16) && decide (now / 1024 < 18014398509481983)) = false := by
        by_cases h1 : choice < 16 <;>
        by_cases h2 : now / 1024 < 18014398509481983 <;>
        simp_all
      rw [hPre2F, ite_eq_right (show ¬ (false = true) by decide), push4_def]
      by_cases hPlan2 :
          choice < 16 ∧
          now ≤ now / 1024 * 1024 + (1022 - choice) ∧
          legIn (now / 1024 + 1) (signed.getD []) draw / 1024 = now / 1024 + 1 ∧
          legIn (now / 1024 + 1) (signed.getD []) draw % 1024 < 1007
      · have hNotG : ¬ (now / 1024 < 18014398509481983) := fun hg' => hPre2 ⟨hPlan2.1, hg'⟩
        rw [ite_eq_left hPlan2]
        dsimp only
        rw [ite_eq_right hNotG]
      · rw [ite_eq_right hPlan2]

/-! ## 5. The exported calls

A token alone cannot distinguish two different words pushed at the same position. Prove
the exact sequence of pushes for **every** sink with the indicated reader. This includes
the actual token sink, the list model and a sink that records the arguments to `hc_push`
while threading its return values and checking `in_order` as in `honest_cores.rs`.
The two external operations remain the Rust interface. -/

abbrev Core := (T : Type) → [Ops T] → T → T

def signsCore : Core := fun T _ t => push (T := T) t (decideSignsOnce T)
def voterCore : Core := fun T _ t => push (T := T) t (decideVoter T)
def recordCore : Core := fun T _ t => push (T := T) t (decideHolderRecord T)
def planCore : Core := fun T _ t => runHolderPlan (T := T) t

/-- Agreement with the input slice, including zero for out-of-range reads. -/
def Reads (T : Type) [Ops T] (L : List Nat) : Prop := ∀ i, rd T i = rd (Out L) i

/-- Specialization to the exported symbol and its complete effect on *any* output sink. -/
structure Emits (core : Core) (symbol : UInt64 → UInt64 → UInt64)
    (L : List Nat) (words : List UInt64) : Prop where
  exported : ∀ cx t, symbol cx t = core (Tk cx) t
  pushes : ∀ (T : Type) [Ops T], Reads T L → ∀ t, core T t = words.foldl (push (T := T)) t

section scans
variable {T : Type} [Ops T] {L : List Nat}

/-- Every recursive read has the same value for both sinks, including in the
second generation scan where the accumulator depends on earlier input words. -/
private theorem sameScans (read : Reads T L) (n : UInt64) :
    scanSignsOnce T n = scanSignsOnce (Out L) n ∧
    scanHolderRecord T n = scanHolderRecord (Out L) n ∧
    scanAfterLeg T n = scanAfterLeg (Out L) n ∧
    scanAnyGe T n = scanAnyGe (Out L) n ∧
    scanNoChanging T n = scanNoChanging (Out L) n := by
  by_cases h : n = 0
  · subst n
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext p r j k a b c d
      rw [scanSignsOnce.eq_1 (T := T), scanSignsOnce.eq_1 (T := Out L), dite_eq_left rfl, dite_eq_left rfl]
    · funext p i j k l m a b c d
      rw [scanHolderRecord.eq_1 (T := T), scanHolderRecord.eq_1 (T := Out L), dite_eq_left rfl, dite_eq_left rfl]
    · funext p g a
      rw [scanAfterLeg.eq_1 (T := T), scanAfterLeg.eq_1 (T := Out L), dite_eq_left rfl, dite_eq_left rfl]
    · funext p t
      rw [scanAnyGe.eq_1 (T := T), scanAnyGe.eq_1 (T := Out L), dite_eq_left rfl, dite_eq_left rfl]
    · funext p w g
      rw [scanNoChanging.eq_1 (T := T), scanNoChanging.eq_1 (T := Out L), dite_eq_left rfl, dite_eq_left rfl]
  obtain ⟨hs, hr, hl, ha, hn⟩ := sameScans read (n - 1)
  unfold Reads at read
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext p r j k a b c d
    rw [scanSignsOnce.eq_1 (T := T), scanSignsOnce.eq_1 (T := Out L)]
    simp only [dite_eq_right h, eq4At, read, hs] <;> rfl
  · funext p i j k l m a b c d
    rw [scanHolderRecord.eq_1 (T := T), scanHolderRecord.eq_1 (T := Out L)]
    simp only [dite_eq_right h, eq4At, read, hr] <;> rfl
  · funext p g a
    rw [scanAfterLeg.eq_1 (T := T), scanAfterLeg.eq_1 (T := Out L)]
    simp only [dite_eq_right h, read, hl]
  · funext p t
    rw [scanAnyGe.eq_1 (T := T), scanAnyGe.eq_1 (T := Out L)]
    simp only [dite_eq_right h, read, ha]
  · funext p w g
    rw [scanNoChanging.eq_1 (T := T), scanNoChanging.eq_1 (T := Out L)]
    simp only [dite_eq_right h, read, hn]
termination_by n.toNat
decreasing_by exact sub_one_lt h

end scans

/-- The compiled committee call emits the WAL decision as its one and only word. -/
theorem signsOnceDecideC_eq_model (floor : Nat) (cand : WalEntry) (recs : List WalEntry)
    (hFloor : floor < 2 ^ 64)
    (hcRun : cand.run < 2 ^ 64) (hcH : cand.height < 2 ^ 64) (hcRnd : cand.round < 2 ^ 64)
    (hRecs : ∀ e ∈ recs, e.run < 2 ^ 64 ∧ e.height < 2 ^ 64 ∧ e.round < 2 ^ 64)
    (hLen : 9 + 7 * recs.length < 2 ^ 64) :
    Emits signsCore signsOnceDecideC (encSignsOnce floor cand recs) [modelSignsOnce floor cand recs] := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro T ops read t
  rw [← decideSignsOnce_eq_model floor cand recs hFloor hcRun hcH hcRnd hRecs hLen]
  have hs := fun n => (sameScans read n).1
  unfold Reads at read
  simp only [signsCore, decideSignsOnce, read, hs, List.foldl_cons, List.foldl_nil]

/-- The compiled voter call emits the decision for this candidate and durable vote. -/
theorem voterDecideC_eq_model (last : Option (Nat × Dg)) (cand : Nat × Dg)
    (hLast : ∀ p, last = some p → p.1 < 2 ^ 64) (hCand : cand.1 < 2 ^ 64) :
    Emits voterCore voterDecideC (encVoter last cand) [modelVoter last cand] := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro T ops read t
  rw [← decideVoter_eq_model last cand hLast hCand]
  unfold Reads at read
  simp only [voterCore, decideVoter, eq4At, read, List.foldl_cons, List.foldl_nil] <;> rfl

/-- The compiled one-time-key guard emits precisely the journal decision. -/
theorem holderRecordDecideC_eq_model (cand : Signed) (recs : List Signed)
    (hcN : cand.nonce < 2 ^ 64) (hRecs : ∀ x ∈ recs, x.nonce < 2 ^ 64)
    (hLen : 10 + 9 * recs.length < 2 ^ 64) :
    Emits recordCore holderRecordDecideC (encHolderRecord cand recs) [modelHolderRecord cand recs] := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro T ops read t
  rw [← decideHolderRecord_eq_model cand recs hcN hRecs hLen]
  have hr := fun n => (sameScans read n).2.1
  unfold Reads at read
  simp only [recordCore, decideHolderRecord, read, hr, List.foldl_cons, List.foldl_nil]

/-- The compiled planner emits the four words of the plan in order, including
the all-zero refusal on overflow of a required key rotation. -/
theorem holderPlanC_eq_planned (now : Nat) (signed : Option (List Nat)) (choice draw : Nat)
    (hNow : now < 2 ^ 64) (hChoice : choice < 2 ^ 64) (hDraw : draw < 2 ^ 64)
    (hSigned : ∀ s ∈ signed.getD [], s < 2 ^ 64)
    (hLen : 5 + (signed.getD []).length < 2 ^ 64) :
    Emits planCore holderPlanC (encHolderPlan now signed choice draw)
      (expectedHolderPlanWords now signed choice draw) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro T ops read t
  have h := runHolderPlan_eq_planned now signed choice draw [] hNow hChoice hDraw hSigned hLen
  rw [List.nil_append] at h
  rw [← h]
  have hl := fun n => (sameScans read n).2.2.1
  have ha := fun n => (sameScans read n).2.2.2.1
  have hn := fun n => (sameScans read n).2.2.2.2
  unfold Reads at read
  simp only [planCore, runHolderPlan, read, hl, ha, hn]
  repeat' first | rfl | split

/-- The output, token and order flag at the Rust boundary. A push records the actual
word argument and passes the external return value to the next push. -/
structure Buffer where
  words : List UInt64
  token : UInt64
  inOrder : Bool
  deriving DecidableEq

def Buffer.send (put : UInt64 → UInt64 → UInt64) (b : Buffer) (w : UInt64) : Buffer :=
  ⟨b.words ++ [w], put b.token w, b.inOrder && (b.token.toNat == b.words.length)⟩

def observedOps (cx : UInt64) : Ops Buffer := ⟨cWord cx, Buffer.send (cPush cx)⟩

/-- The length returned by one in-order external append when its successor fits. -/
def Advances (put : UInt64 → UInt64 → UInt64) : Prop :=
  ∀ t w, t.toNat + 1 < 2 ^ 64 → (put t w).toNat = t.toNat + 1

/-- Read a packed array of machine words with the slice's zero fallback.
The functional sink records the payload and increments the token at each push. -/
def packedOps (L : List Nat) : Ops Buffer :=
  let input := (L.map UInt64.ofNat).toArray
  ⟨fun i => input[i.toNat]?.getD 0, Buffer.send (fun t _ => t + 1)⟩

/-- Packing the input once agrees at every index with conversion after lookup. -/
theorem packed_reads (L : List Nat) : @Reads Buffer (packedOps L) L := by
  intro i
  change ((L.map UInt64.ofNat).toArray[i.toNat]?).getD 0 = UInt64.ofNat (L.getD i.toNat 0)
  rw [List.getElem?_toArray, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases L[i.toNat]? <;> rfl

/-- The Rust contract returns the size of the extended output slice at its
current token. Every representable in-order token is the length of such a slice. -/
theorem advances_of_append {put : UInt64 → UInt64 → UInt64}
    (append : ∀ (out : List UInt64) w, out.length + 1 < 2 ^ 64 →
      put (UInt64.ofNat out.length) w = UInt64.ofNat (out ++ [w]).length) :
    Advances put := by
  intro t w room
  have a := append (List.replicate t.toNat 0) w (by simpa using room)
  simp only [List.length_replicate, UInt64.ofNat_toNat, List.length_append,
    List.length_cons, List.length_nil] at a
  rw [a, tn_ofNat room]

/-- The functional counter implements that contract without word wraparound. -/
theorem counter_advances : Advances (fun t _ => t + 1) := by
  apply advances_of_append
  intro out w room
  simp only [List.length_append, List.length_cons, List.length_nil]
  exact UInt64.toNat_inj.1 ((tn_add (tn_ofNat (by omega)) (tn_lit 1 (by decide)) room).trans
    (tn_ofNat room).symm)

private theorem Buffer.send_all {put : UInt64 → UInt64 → UInt64} (step : Advances put)
    (ws : List UInt64) (b : Buffer) (order : b.inOrder = true)
    (start : b.token.toNat = b.words.length) (room : b.words.length + ws.length < 2 ^ 64) :
    ws.foldl (Buffer.send put) b = ⟨b.words ++ ws, ws.foldl put b.token, true⟩ ∧
    (ws.foldl put b.token).toNat = b.words.length + ws.length := by
  induction ws generalizing b with
  | nil =>
    cases b
    simp_all
  | cons w ws ih =>
    simp only [List.length_cons] at room
    have ok : (b.send put w).inOrder = true := by simp [send, order, start]
    have len : (b.send put w).token.toNat = (b.send put w).words.length := by
      simp [send, step b.token w (by omega), start]
    have cap : (b.send put w).words.length + ws.length < 2 ^ 64 := by
      simp [send]; omega
    simpa only [send, List.foldl_cons, List.append_assoc, List.singleton_append,
      List.length_append, List.length_cons, List.length_nil, Nat.add_assoc, Nat.add_comm 1]
      using ih (b.send put w) ok len cap

/-- The exported token is the fold of the opaque pushes even before assuming their
length behavior. This identity ties the instrumented execution to the exported call. -/
theorem Emits.token {core : Core} {symbol : UInt64 → UInt64 → UInt64}
    {L : List Nat} {ws : List UInt64} (h : Emits core symbol L ws)
    (cx t : UInt64) (read : ∀ i, cWord cx i = UInt64.ofNat (L.getD i.toNat 0)) :
    symbol cx t = ws.foldl (cPush cx) t :=
  (h.exported cx t).trans (h.pushes (Tk cx) read t)

/-- Starting with any well-sized output prefix, the observed call keeps the prefix,
appends exactly the specified words, passes each token in order, and returns the new
length. In particular, Rust's empty-buffer invocation starts at token zero. -/
theorem Emits.buffer {core : Core} {symbol : UInt64 → UInt64 → UInt64}
    {L : List Nat} {ws : List UInt64} (h : Emits core symbol L ws)
    (cx t : UInt64) (before : List UInt64) (start : t.toNat = before.length)
    (room : before.length + ws.length < 2 ^ 64)
    (read : ∀ i, cWord cx i = UInt64.ofNat (L.getD i.toNat 0)) (step : Advances (cPush cx)) :
    @core Buffer (observedOps cx) ⟨before, t, true⟩ =
      ⟨before ++ ws, symbol cx t, true⟩ ∧
    (symbol cx t).toNat = before.length + ws.length := by
  rw [@h.pushes Buffer (observedOps cx) read, h.token cx t read]
  exact Buffer.send_all step ws ⟨before, t, true⟩ rfl start room

/-- Execute from any prefix using the packed slice and the concrete counting sink.
Both primitive laws are discharged here, leaving only the output capacity bound. -/
theorem Emits.packed {core : Core} {symbol : UInt64 → UInt64 → UInt64}
    {L : List Nat} {ws : List UInt64} (h : Emits core symbol L ws)
    (before : List UInt64) (room : before.length + ws.length < 2 ^ 64) :
    @core Buffer (packedOps L) ⟨before, UInt64.ofNat before.length, true⟩ =
      ⟨before ++ ws, UInt64.ofNat (before.length + ws.length), true⟩ := by
  rw [@h.pushes Buffer (packedOps L) (packed_reads L)]
  obtain ⟨written, len⟩ := Buffer.send_all counter_advances ws
    ⟨before, UInt64.ofNat before.length, true⟩ rfl (tn_ofNat (by omega)) room
  exact written.trans (congrArg (fun t => Buffer.mk (before ++ ws) t true)
    (UInt64.toNat_inj.1 (len.trans (tn_ofNat room).symm)))

/-- Even a permutation that would preserve the final token fails the planner's
output specification. A stale initial token also fails the Rust order check. -/
#tooth tooth_buffer_detects_wrong_word_and_stale_token :
    let L := encHolderPlan 0 none 0 42
    let ops := packedOps L
    @planCore Buffer ops ⟨[17], 1, true⟩ = ⟨[17, 1, 1, 1022, 1066], 5, true⟩ ∧
    ¬ Emits planCore holderPlanC L [1, 1, 1066, 1022] ∧
    (@planCore Buffer ops ⟨[17], 0, true⟩).inOrder = false := by
  let L := encHolderPlan 0 none 0 42
  let ops := packedOps L
  have read := packed_reads L
  have h := holderPlanC_eq_planned 0 none 0 42 (by decide) (by decide) (by decide)
    (by simp) (by decide)
  have good : @planCore Buffer ops ⟨[17], 1, true⟩ = ⟨[17, 1, 1, 1022, 1066], 5, true⟩ := by
    exact h.packed [17] (by decide)
  refine ⟨good, ?_, ?_⟩
  · intro bad
    have mixed := @bad.pushes Buffer ops read ⟨[17], 1, true⟩
    rw [good] at mixed
    revert mixed
    decide
  · change (@planCore Buffer ops ⟨[17], 0, true⟩).inOrder = false
    rw [@h.pushes Buffer ops read]
    decide

/-! ## 6. Non-Vacuity & Negative Refusal `#tooth` Probes -/

/-- **Refusal `#tooth` (`tooth_signsOnce_refuses_equivocation_and_below_floor`).**
1. A fresh `(run = 0, height = 7, round = 0)` request above `floor = 3` returns `2` (`WriteThenSign`);
2. Repeating the identical digest at `(0, 7, 0)` returns `1` (`Replay`);
3. Offering a conflicting digest at `(0, 7, 0)` returns `0` (`Refuse`);
4. Offering any height `< floor = 3` returns `0` (`Refuse`). -/
#tooth tooth_signsOnce_refuses_equivocation_and_below_floor :
    let dA : Dg := ⟨11#64, 22#64, 33#64, 44#64⟩
    let dB : Dg := ⟨99#64, 22#64, 33#64, 44#64⟩
    let recA : WalEntry := ⟨0, 7, 0, dA⟩
    let conflictB : WalEntry := ⟨0, 7, 0, dB⟩
    let belowFloor : WalEntry := ⟨0, 2, 0, dA⟩
    decideSignsOnce (Out (encSignsOnce 3 recA [])) = 2 ∧
    decideSignsOnce (Out (encSignsOnce 3 recA [recA])) = 1 ∧
    decideSignsOnce (Out (encSignsOnce 3 conflictB [recA])) = 0 ∧
    decideSignsOnce (Out (encSignsOnce 3 belowFloor [])) = 0 := by
  dsimp only
  rw [decideSignsOnce_eq_model 3 _ [] (by decide) (by decide) (by decide) (by decide) (by simp) (by decide),
      decideSignsOnce_eq_model 3 _ [_] (by decide) (by decide) (by decide) (by decide) (by simp) (by decide),
      decideSignsOnce_eq_model 3 _ [_] (by decide) (by decide) (by decide) (by decide) (by simp) (by decide),
      decideSignsOnce_eq_model 3 _ [] (by decide) (by decide) (by decide) (by decide) (by simp) (by decide)]
  decide

/-- **Refusal `#tooth` (`tooth_voter_refuses_lower_and_conflicting_number`).** -/
#tooth tooth_voter_refuses_lower_and_conflicting_number :
    let d1 : Dg := ⟨1#64, 2#64, 3#64, 4#64⟩
    let d2 : Dg := ⟨5#64, 6#64, 7#64, 8#64⟩
    decideVoter (Out (encVoter none (10, d1))) = 2 ∧
    decideVoter (Out (encVoter (some (10, d1)) (10, d1))) = 1 ∧
    decideVoter (Out (encVoter (some (10, d1)) (10, d2))) = 0 ∧
    decideVoter (Out (encVoter (some (10, d1)) (9, d1))) = 0 ∧
    decideVoter (Out (encVoter (some (10, d1)) (11, d2))) = 2 := by
  decide

/-- **Refusal `#tooth` (`tooth_holderPlan_missing_list_forces_key_rotation`).**
Without a nonce journal (`signed = none`), even at `now = 0`, `runHolderPlan` refuses to reuse
generation `0` and emits a key-rotation plan `[1, 1, 1022, 1024 + 42]` into generation `1`. -/
#tooth tooth_holderPlan_missing_list_forces_key_rotation :
    runHolderPlan (T := Out (encHolderPlan 0 none 0 42)) ([] : Out (encHolderPlan 0 none 0 42)) =
      [1, 1, 1022, 1066] ∧
    runHolderPlan (T := Out (encHolderPlan 0 (some []) 0 42)) ([] : Out (encHolderPlan 0 (some []) 0 42)) =
      [1, 0, 0, 0] := by
  rw [runHolderPlan_eq_planned 0 none 0 42 [] (by omega) (by omega) (by omega) (by simp) (by simp),
      runHolderPlan_eq_planned 0 (some []) 0 42 [] (by omega) (by omega) (by omega) (by simp) (by simp)]
  decide

end PanZk.Zkvm.HonestCoresCSound

#assert_std_axioms
  PanZk.Zkvm.HonestCoresCSound.eq4At_encDg
  PanZk.Zkvm.HonestCoresCSound.modelSignsOnce_iff_write
  PanZk.Zkvm.HonestCoresCSound.decideSignsOnce_eq_model
  PanZk.Zkvm.HonestCoresCSound.recordOnce_is_answer
  PanZk.Zkvm.HonestCoresCSound.decideVoter_eq_model
  PanZk.Zkvm.HonestCoresCSound.voterTrace_no_conflict
  PanZk.Zkvm.HonestCoresCSound.modelHolderRecord_iff_write
  PanZk.Zkvm.HonestCoresCSound.decideHolderRecord_eq_model
  PanZk.Zkvm.HonestCoresCSound.runHolderPlan_eq_planned
  PanZk.Zkvm.HonestCoresCSound.tooth_signsOnce_refuses_equivocation_and_below_floor
  PanZk.Zkvm.HonestCoresCSound.tooth_voter_refuses_lower_and_conflicting_number
  PanZk.Zkvm.HonestCoresCSound.tooth_holderPlan_missing_list_forces_key_rotation
  PanZk.Zkvm.HonestCoresCSound.signsOnceDecideC_eq_model
  PanZk.Zkvm.HonestCoresCSound.voterDecideC_eq_model
  PanZk.Zkvm.HonestCoresCSound.holderRecordDecideC_eq_model
  PanZk.Zkvm.HonestCoresCSound.holderPlanC_eq_planned
  PanZk.Zkvm.HonestCoresCSound.Emits.token
  PanZk.Zkvm.HonestCoresCSound.Emits.buffer
  PanZk.Zkvm.HonestCoresCSound.tooth_buffer_detects_wrong_word_and_stale_token
  PanZk.Zkvm.HonestCoresCSound.packed_reads
  PanZk.Zkvm.HonestCoresCSound.advances_of_append
  PanZk.Zkvm.HonestCoresCSound.counter_advances
  PanZk.Zkvm.HonestCoresCSound.Emits.packed
