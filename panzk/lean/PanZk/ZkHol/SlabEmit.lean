import PanZk.ZkHol.SlabArena
import PanZk.ZkHol.SlabMemo
import PanZk.ZkHol.SlabStep

/-!
# The zkHOL checker circuit: end-to-end soundness and `SLBC` emission

`zkHolSlabCircuit_sat_implies_deriv`: any word trace satisfying the `SlabCircuit` of a public
shape `sh` derives the shape's public target sequent from its public axioms in the HOL proof
system, `Deriv (pubAxs sh) (pubHyps sh) (pubConcl sh)`. The statement mentions nothing private:
the axioms, hypotheses and conclusion are decoded from the public rows of `sh` alone.

The proof decodes the trace into a proof DAG (`decDag`), shows the reference checker accepts it
(`checkDag_dec`: arena rows, distinct views, environments, memo rows, binder rows, steps), applies
`zkHolDag_sound_implies_deriv`, and moves the target and axioms from private handles to public
rows (`dec_commute`: the public rows are embedded arena rows, and decoding commutes with the
embedding).

`emitMain` reads a shape (`ZHSH` v1 bytes, `decodeShape`) and writes the circuit's `SLBC` v1
bytes (`encodeSlabCircuitSlbc`).
-/

namespace PanZk.ZkHol.Slab

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-! ## The reference checker accepts the decoded DAG -/

theorem checkDag_dec {sh : ZkHolShape} {w : Nat → BitVec 64} (P : Parts sh w) :
    checkDag (decDag sh w) = true := by
  unfold checkDag
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · unfold baseOk
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨arenaOk_dec P, tablesOk_dec P⟩, envsOk_dec P⟩,
      memoAllOk_dec P (arenaOk_dec P) (tablesOk_dec P)⟩, absCovered_dec P⟩
  · rw [List.all_eq_true]
    intro k hk
    have hk' : k < nS sh := by
      have := List.mem_range.mp hk
      simpa [decDag] using this
    rw [decDag_step_get hk']
    exact stepOk_dec P hk'

/-! ## Decoding commutes with an embedding of arenas -/

/-- A view with its child handles mapped through `E`. -/
def mapV (E : Nat → Nat) : View → View
  | .tyop1 n x => .tyop1 n (E x)
  | .tyop2 n x y => .tyop2 n (E x) (E y)
  | .const n ty => .const n (E ty)
  | .fvar n ty => .fvar n (E ty)
  | .bvar i ty => .bvar i (E ty)
  | .app f x ty => .app (E f) (E x) (E ty)
  | .abs b body ty => .abs (E b) (E body) (E ty)
  | .hcons hd tl => .hcons (E hd) (E tl)
  | v => v

/-- The children of a view are below `i`. -/
def childLt (i : Nat) : View → Prop
  | .tyop1 _ x => x < i
  | .tyop2 _ x y => x < i ∧ y < i
  | .const _ ty => ty < i
  | .fvar _ ty => ty < i
  | .bvar _ ty => ty < i
  | .app f x ty => f < i ∧ x < i ∧ ty < i
  | .abs b body ty => b < i ∧ body < i ∧ ty < i
  | .hcons hd tl => hd < i ∧ tl < i
  | _ => True

section
variable {ar : List Node} {tb : Tables}

theorem decTy_nonTy {h : Nat} (hv : (viewAt ar h).isTy = false) : decTy ar tb h = junkTy := by
  rw [decTy.eq_def]
  split <;> simp_all [View.isTy]

theorem decTm_nonTm {h : Nat} (hv : (viewAt ar h).isTm = false) : decTm ar tb h = junkTm := by
  rw [decTm.eq_def]
  split <;> simp_all [View.isTm]

end

theorem dec_commute {ar pa : List Node} {tb : Tables} {E : Nat → Nat} {n : Nat}
    (hA : arenaOk ar tb = true)
    (hV : ∀ i, i < n → viewAt ar (E i) = mapV E (viewAt pa i) ∧ childLt i (viewAt pa i)) :
    ∀ i, i < n → decTy ar tb (E i) = decTy pa tb i ∧ decTm ar tb (E i) = decTm pa tb i ∧
      decL ar tb (E i) = decL pa tb i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    obtain ⟨hv, hc⟩ := hV i hi
    have ihx : ∀ x, x < i → decTy ar tb (E x) = decTy pa tb x ∧ decTm ar tb (E x) = decTm pa tb x ∧
        decL ar tb (E x) = decL pa tb x := fun x hx => ih x hx (by omega)
    cases hp : viewAt pa i with
    | tyvar s =>
      rw [hp] at hv hc
      simp only [mapV] at hv
      refine ⟨by rw [decTy_tyvar hv, decTy_tyvar hp], ?_, ?_⟩
      · rw [decTm_nonTm (by rw [hv]; rfl), decTm_nonTm (by rw [hp]; rfl)]
      · rw [decL_other (by rw [hv]; rfl), decL_other (by rw [hp]; rfl)]
    | tyop0 m =>
      rw [hp] at hv hc
      simp only [mapV] at hv
      refine ⟨by rw [decTy_tyop0 hv, decTy_tyop0 hp], ?_, ?_⟩
      · rw [decTm_nonTm (by rw [hv]; rfl), decTm_nonTm (by rw [hp]; rfl)]
      · rw [decL_other (by rw [hv]; rfl), decL_other (by rw [hp]; rfl)]
    | tyop1 m x =>
      rw [hp] at hv hc
      simp only [mapV, childLt] at hv hc
      refine ⟨?_, ?_, ?_⟩
      · rw [decTy_tyop1_ok hA hv, decTy_tyop1 hp hc, (ihx x hc).1]
      · rw [decTm_nonTm (by rw [hv]; rfl), decTm_nonTm (by rw [hp]; rfl)]
      · rw [decL_other (by rw [hv]; rfl), decL_other (by rw [hp]; rfl)]
    | tyop2 m x y =>
      rw [hp] at hv hc
      simp only [mapV, childLt] at hv hc
      refine ⟨?_, ?_, ?_⟩
      · rw [decTy_tyop2_ok hA hv, decTy_tyop2 hp hc.1 hc.2, (ihx x hc.1).1, (ihx y hc.2).1]
      · rw [decTm_nonTm (by rw [hv]; rfl), decTm_nonTm (by rw [hp]; rfl)]
      · rw [decL_other (by rw [hv]; rfl), decL_other (by rw [hp]; rfl)]
    | const m ty =>
      rw [hp] at hv hc
      simp only [mapV, childLt] at hv hc
      refine ⟨?_, ?_, ?_⟩
      · rw [decTy_nonTy (by rw [hv]; rfl), decTy_nonTy (by rw [hp]; rfl)]
      · rw [decTm_const hv, decTm_const hp, (ihx ty hc).1]
      · rw [decL_other (by rw [hv]; rfl), decL_other (by rw [hp]; rfl)]
    | fvar m ty =>
      rw [hp] at hv hc
      simp only [mapV, childLt] at hv hc
      refine ⟨?_, ?_, ?_⟩
      · rw [decTy_nonTy (by rw [hv]; rfl), decTy_nonTy (by rw [hp]; rfl)]
      · rw [decTm_fvar hv, decTm_fvar hp, (ihx ty hc).1]
      · rw [decL_other (by rw [hv]; rfl), decL_other (by rw [hp]; rfl)]
    | bvar m ty =>
      rw [hp] at hv hc
      simp only [mapV, childLt] at hv hc
      refine ⟨?_, ?_, ?_⟩
      · rw [decTy_nonTy (by rw [hv]; rfl), decTy_nonTy (by rw [hp]; rfl)]
      · rw [decTm_bvar hv, decTm_bvar hp, (ihx ty hc).1]
      · rw [decL_other (by rw [hv]; rfl), decL_other (by rw [hp]; rfl)]
    | app f x ty =>
      rw [hp] at hv hc
      simp only [mapV, childLt] at hv hc
      refine ⟨?_, ?_, ?_⟩
      · rw [decTy_nonTy (by rw [hv]; rfl), decTy_nonTy (by rw [hp]; rfl)]
      · rw [decTm_app_ok hA hv, decTm_app hp hc.1 hc.2.1, (ihx f hc.1).2.1, (ihx x hc.2.1).2.1,
          (ihx ty hc.2.2).1]
      · rw [decL_other (by rw [hv]; rfl), decL_other (by rw [hp]; rfl)]
    | abs b body ty =>
      rw [hp] at hv hc
      simp only [mapV, childLt] at hv hc
      refine ⟨?_, ?_, ?_⟩
      · rw [decTy_nonTy (by rw [hv]; rfl), decTy_nonTy (by rw [hp]; rfl)]
      · rw [decTm_abs_ok hA hv, decTm_abs hp hc.2.1, (ihx b hc.1).1, (ihx body hc.2.1).2.1,
          (ihx ty hc.2.2).1]
      · rw [decL_other (by rw [hv]; rfl), decL_other (by rw [hp]; rfl)]
    | hnil =>
      rw [hp] at hv hc
      simp only [mapV] at hv
      refine ⟨?_, ?_, ?_⟩
      · rw [decTy_nonTy (by rw [hv]; rfl), decTy_nonTy (by rw [hp]; rfl)]
      · rw [decTm_nonTm (by rw [hv]; rfl), decTm_nonTm (by rw [hp]; rfl)]
      · rw [decL_hnil hv, decL_hnil hp]
    | hcons hd tl =>
      rw [hp] at hv hc
      simp only [mapV, childLt] at hv hc
      refine ⟨?_, ?_, ?_⟩
      · rw [decTy_nonTy (by rw [hv]; rfl), decTy_nonTy (by rw [hp]; rfl)]
      · rw [decTm_nonTm (by rw [hv]; rfl), decTm_nonTm (by rw [hp]; rfl)]
      · rw [decL_hcons_ok hA hv, decL_hcons hp hc.2, (ihx hd hc.1).2.1, (ihx tl hc.2).2.2]
    | bad =>
      rw [hp] at hv
      simp only [mapV] at hv
      refine ⟨?_, ?_, ?_⟩
      · rw [decTy_nonTy (by rw [hv]; rfl), decTy_nonTy (by rw [hp]; rfl)]
      · rw [decTm_nonTm (by rw [hv]; rfl), decTm_nonTm (by rw [hp]; rfl)]
      · rw [decL_other (by rw [hv]; rfl), decL_other (by rw [hp]; rfl)]

/-! ## The public rows are embedded arena rows -/

section Pub
variable {sh : ZkHolShape} {w : Nat → BitVec 64}

theorem fieldChk_lit {t pos i : Nat} {fld : PubField} {got : HV} (hk : fieldKind t pos = 1)
    (hc : Holds (tablesOf sh) w (fieldChk sh t pos fld got i)) (hg : got.val w < 2 ^ 32) :
    got.val w = fld.n % 2 ^ 32 := by
  unfold fieldChk at hc
  rw [hk] at hc
  cases fld with
  | lit n =>
    simp only [holds_cons, holds_nil, and_true, Chk.Sem, HV.val_cst] at hc
    simp only [PubField.n]
    rw [hc] at hg ⊢
    exact (Nat.mod_eq_of_lt hg).symm
  | row x => simp [Holds, Chk.Sem] at hc

theorem fieldChk_row {t pos i : Nat} {fld : PubField} {got : HV} (hk : fieldKind t pos = 2)
    (hc : Holds (tablesOf sh) w (fieldChk sh t pos fld got i)) :
    got.val w = (emb sh (fld.n % 2 ^ 32)).val w ∧ fld.n % 2 ^ 32 < i := by
  cases fld with
  | lit n => simp [fieldChk, hk, Holds, Chk.Sem] at hc
  | row x =>
    simp only [fieldChk, hk] at hc
    simp only [PubField.n]
    by_cases hx : x < i ∧ x < 2 ^ 32
    · simp only [hx.1, hx.2, and_self, ite_true, holds_cons, holds_nil, and_true, Chk.Sem] at hc
      rw [Nat.mod_eq_of_lt hx.2]
      exact ⟨hc, hx.1⟩
    · simp only [hx, ite_false] at hc
      simp [Holds, Chk.Sem] at hc

theorem pubAr_view {i : Nat} (hi : i < nP sh) :
    viewAt (pubAr sh) i = viewOf ((sh.pub.getD i default).tag % 256)
      ((sh.pub.getD i default).a.n % 2 ^ 32) ((sh.pub.getD i default).b.n % 2 ^ 32)
      ((sh.pub.getD i default).c.n % 2 ^ 32) := by
  have hg : (pubAr sh)[i]? = some ⟨UInt8.ofNat (sh.pub.getD i default).tag, 0,
      UInt32.ofNat (sh.pub.getD i default).a.n, UInt32.ofNat (sh.pub.getD i default).b.n,
      UInt32.ofNat (sh.pub.getD i default).c.n⟩ := by
    unfold nP at hi
    simp [pubAr, List.getD_eq_getElem?_getD, hi]
  simp only [viewAt, hg, node_view, UInt8.toNat_ofNat', UInt32.toNat_ofNat']

theorem pub_view (P : Parts sh w) {i : Nat} (hi : i < nP sh) :
    viewAt (decAr sh w) ((emb sh i).val w) =
        mapV (fun x => (emb sh x).val w) (viewAt (pubAr sh) i) ∧
      childLt i (viewAt (pubAr sh) i) := by
  have hc := P.pub i hi
  rw [pubAr_view hi]
  unfold pubChks at hc
  generalize sh.pub.getD i default = r at hc ⊢
  generalize oBlkP sh + 2 * i = v at hc
  obtain ⟨t, a, b, c⟩ := r
  simp only at hc ⊢
  split at hc
  · next ht =>
    simp only [holds_append] at hc
    obtain ⟨⟨⟨H, ha⟩, hb⟩, hcc⟩ := hc
    obtain ⟨_, hv, _⟩ := rdT_sound P.padN ht H
    rw [hv, Nat.mod_eq_of_lt (show t < 256 by omega)]
    have hA := HV.val_f_lt w v 32 32
    have hB := HV.val_f_lt w (v + 1) 0 32
    have hC := HV.val_f_lt w (v + 1) 32 32
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨
        t = 9 ∨ t = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [fieldChk_lit rfl ha hA]; exact ⟨rfl, trivial⟩
    · rw [fieldChk_lit rfl ha hA]; exact ⟨rfl, trivial⟩
    · obtain ⟨e2, l2⟩ := fieldChk_row rfl hb
      rw [fieldChk_lit rfl ha hA, e2]; exact ⟨rfl, l2⟩
    · obtain ⟨e2, l2⟩ := fieldChk_row rfl hb
      obtain ⟨e3, l3⟩ := fieldChk_row rfl hcc
      rw [fieldChk_lit rfl ha hA, e2, e3]; exact ⟨rfl, l2, l3⟩
    · obtain ⟨e2, l2⟩ := fieldChk_row rfl hb
      rw [fieldChk_lit rfl ha hA, e2]; exact ⟨rfl, l2⟩
    · obtain ⟨e2, l2⟩ := fieldChk_row rfl hb
      rw [fieldChk_lit rfl ha hA, e2]; exact ⟨rfl, l2⟩
    · obtain ⟨e2, l2⟩ := fieldChk_row rfl hb
      rw [fieldChk_lit rfl ha hA, e2]; exact ⟨rfl, l2⟩
    · obtain ⟨e1, l1⟩ := fieldChk_row rfl ha
      obtain ⟨e2, l2⟩ := fieldChk_row rfl hb
      obtain ⟨e3, l3⟩ := fieldChk_row rfl hcc
      rw [e1, e2, e3]; exact ⟨rfl, l1, l2, l3⟩
    · obtain ⟨e1, l1⟩ := fieldChk_row rfl ha
      obtain ⟨e2, l2⟩ := fieldChk_row rfl hb
      obtain ⟨e3, l3⟩ := fieldChk_row rfl hcc
      rw [e1, e2, e3]; exact ⟨rfl, l1, l2, l3⟩
    · exact ⟨rfl, trivial⟩
    · obtain ⟨e1, l1⟩ := fieldChk_row rfl ha
      obtain ⟨e2, l2⟩ := fieldChk_row rfl hb
      rw [e1, e2]; exact ⟨rfl, l1, l2⟩
  · simp [Holds, Chk.Sem] at hc

theorem pub_commute (P : Parts sh w) :
    ∀ i, i < nP sh →
      decTy (decAr sh w) (pubTb sh) ((emb sh i).val w) = decTy (pubAr sh) (pubTb sh) i ∧
      decTm (decAr sh w) (pubTb sh) ((emb sh i).val w) = decTm (pubAr sh) (pubTb sh) i ∧
      decL (decAr sh w) (pubTb sh) ((emb sh i).val w) = decL (pubAr sh) (pubTb sh) i :=
  dec_commute (E := fun x => (emb sh x).val w) (arenaOk_dec P) (fun _ hi => pub_view P hi)

end Pub

/-! ## End-to-end soundness -/

/-- **Circuit soundness.** A word trace satisfying the zkHOL circuit of a public shape derives
the shape's public target sequent from its public axioms in the HOL proof system. -/
theorem zkHolSlabCircuit_sat_implies_deriv (sh : ZkHolShape) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hSat : (zkHolSlabCircuit sh).Sat pubIo w) :
    Deriv (pubAxs sh) (pubHyps sh) (pubConcl sh) := by
  have P := sat_parts hSat
  have hchk := checkDag_dec P
  have hcom := pub_commute P
  have hax := P.ax
  unfold axiomsOk at hax
  rw [List.all_eq_true] at hax
  have hAx : axsOf (decDag sh w) = pubAxs sh := by
    unfold axsOf pubAxs
    simp only [decDag, List.map_map]
    apply List.map_congr_left
    intro p hp
    have hb := hax p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [Function.comp_apply, Prod.mk.injEq]
    exact ⟨(hcom p.1 hb.1).2.2, (hcom p.2 hb.2).2.1⟩
  have htg := P.target
  unfold targetChks pubHyps pubConcl at *
  generalize sh.target = tgt at htg ⊢
  obtain ⟨tk, th, tc⟩ := tgt
  simp only at htg ⊢
  split at htg
  · next hb =>
    simp only [holds_cons, holds_nil, and_true, Chk.Sem] at htg
    have d := zkHolDag_sound_implies_deriv hchk tk (decStep sh w tk) (decDag_step_get hb.1)
    have hh : (decStep sh w tk).hyps = (emb sh th).val w := htg.1
    have hc : (decStep sh w tk).concl = (emb sh tc).val w := htg.2
    rw [hAx, hh, hc] at d
    have e1 := (hcom th hb.2.1).2.2
    have e2 := (hcom tc hb.2.2).2.1
    simp only [decDag, decW] at d
    unfold pubTb at e1 e2
    rw [e1, e2] at d
    exact d
  · simp [Holds, Chk.Sem] at htg

/-- The public sequent holds in every model of a closed class whose members satisfy the public
axioms. -/
theorem zkHolSlabCircuit_sat_implies_true (sh : ZkHolShape) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hSat : (zkHolSlabCircuit sh).Sat pubIo w) (C : MClass)
    (hax : ∀ M, C.mem M → ∀ hs c, (hs, c) ∈ pubAxs sh → SeqTrue M hs c) :
    ∀ M, C.mem M → SeqTrue M (pubHyps sh) (pubConcl sh) :=
  deriv_sound C hax (zkHolSlabCircuit_sat_implies_deriv sh pubIo w hSat)

/-- With no public axioms, the public sequent holds in every standard model. -/
theorem zkHolSlabCircuit_sat_implies_true_pure (sh : ZkHolShape) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hSat : (zkHolSlabCircuit sh).Sat pubIo w) (hax : sh.axioms = [])
    (M : Model) : SeqTrue M (pubHyps sh) (pubConcl sh) := by
  have d := zkHolSlabCircuit_sat_implies_deriv sh pubIo w hSat
  have : pubAxs sh = [] := by simp [pubAxs, hax]
  rw [this] at d
  exact deriv_sound_pure d M

/-! ## `ZHSH` v1 shape codec and `SLBC` emission

All integers are `u32` little endian. Layout: magic `"ZHSH"`, version `1`; names (count, then
per name its component count and each component as length + UTF-8 bytes); strings (count, then
length + UTF-8 bytes each); `arenaLogK`, `memoLogK`, `stepLogK`; rows (count, then `tag br`);
memo rows (count, then `kind stag br env found`); steps (count, then `rule ax`); type and term
environment lengths (count, then lengths); public rows (count, then `tag` and three fields as
`kind value`, kind `0` literal, `1` row); axioms (count, then `hyps concl`); target
(`step hyps concl`).
-/

abbrev Dec := StateT Nat (Except String)

def rdU32 (b : ByteArray) : Dec Nat := do
  let p ← get
  if p + 4 ≤ b.size then
    set (p + 4)
    return b[p]!.toNat + 256 * b[p + 1]!.toNat + 65536 * b[p + 2]!.toNat +
      16777216 * b[p + 3]!.toNat
  else throw "shape: truncated"

def rdStr (b : ByteArray) : Dec String := do
  let n ← rdU32 b
  let p ← get
  if p + n ≤ b.size then
    set (p + n)
    match String.fromUTF8? (b.extract p (p + n)) with
    | some s => return s
    | none => throw "shape: bad UTF-8"
  else throw "shape: truncated"

def rdList {α : Type} (b : ByteArray) (f : Dec α) : Dec (List α) := do
  let n ← rdU32 b
  (List.range n).mapM fun _ => f

def rdField (b : ByteArray) : Dec PubField := do
  let k ← rdU32 b
  let v ← rdU32 b
  match k with
  | 0 => return .lit v
  | 1 => return .row v
  | _ => throw "shape: bad field kind"

def rdShape (b : ByteArray) : Dec ZkHolShape := do
  let m ← rdU32 b
  if m != 0x4853485A then throw "shape: bad magic"
  let ver ← rdU32 b
  if ver != 1 then throw "shape: bad version"
  let names ← rdList b (do return OTName.mk (← rdList b (rdStr b)))
  let strs ← rdList b (rdStr b)
  let arenaLogK ← rdU32 b
  let memoLogK ← rdU32 b
  let stepLogK ← rdU32 b
  let rows ← rdList b (do return ((← rdU32 b), (← rdU32 b)))
  let memo ← rdList b (do
    return ⟨← rdU32 b, ← rdU32 b, ← rdU32 b, ← rdU32 b, ← rdU32 b⟩)
  let steps ← rdList b (do return ((← rdU32 b), (← rdU32 b)))
  let tyEnvLens ← rdList b (rdU32 b)
  let fvEnvLens ← rdList b (rdU32 b)
  let pub ← rdList b (do return ⟨← rdU32 b, ← rdField b, ← rdField b, ← rdField b⟩)
  let axioms ← rdList b (do return ((← rdU32 b), (← rdU32 b)))
  let tk ← rdU32 b
  let th ← rdU32 b
  let tc ← rdU32 b
  if (← get) != b.size then throw "shape: trailing bytes"
  return ⟨names, strs, arenaLogK, memoLogK, stepLogK, rows, memo, steps, tyEnvLens, fvEnvLens,
    pub, axioms, (tk, th, tc)⟩

def decodeShape (b : ByteArray) : Except String ZkHolShape :=
  (rdShape b).run' 0

/-- Read a `ZHSH` shape and write the `SLBC` bytes of its circuit. -/
def emitMain (args : List String) : IO UInt32 := do
  match args with
  | [inp, out] =>
    let b ← IO.FS.readBinFile inp
    match decodeShape b with
    | .error e =>
      IO.eprintln e
      return 1
    | .ok sh =>
      let c := zkHolSlabCircuit sh
      IO.FS.writeBinFile out (encodeSlabCircuitSlbc c)
      IO.println s!"zkhol slbc: words {c.numWords} and-rows {c.andRows.length} reads {c.shoutReads.length}"
      return 0
  | _ =>
    IO.eprintln "usage: SHAPE.zhsh OUT.slbc"
    return 2

end PanZk.ZkHol.Slab
