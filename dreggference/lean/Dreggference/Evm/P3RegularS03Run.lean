-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3RegularS03Matrix
import Dreggference.Evm.P3RoundShiftsRun
import Dreggference.Evm.P3RoundInputs
import Dreggference.Evm.P3OrdinaryEvm

/-!
# The S03 round evaluator returns the round gates' two closed forms

`P3NativeRegular.prog` (deployed by `P3LocalLink` as `regular`) reads the gate point `u`, the
table point `v` and `γ` from the call data and returns two packed words. `regular_frame`: for the
bytes `EvmProg.compile` gives for it, run by `Jaune.Frame.run` from the first byte on an empty
stack, a normal return outputs exactly `krConstClosed s03Cells` and `krMatrixClosed s03Cells` at
the call data's point, the round gates' shares of the S03 program's constant and weight extension
(`P3S03Rounds.close_closed`). Partial correctness: any exceptional halt or revert is allowed.

The run, stage by stage (`evaluate_spec`): `readPoints_spec` puts the points at `0x400`, `γ` at
`0x9a0` and `γ²` at `0x9c0`; three `eqs_spec` the lane and round weights; the constant block
(`constantPart_off`); the port agreements (`ports_full`, `ports_all`); two more `eqs_spec` and the
cells' agreements (`roundSums_run`); the shift table (`shifts_spec`); the lanes' stencil
(`lanes_run`, `laneSum_lanesW`, `lanesW_closed`); and the closing block (`close_matrix`). Each
`Ln` block is run through `ln_spec` on the field elements memory holds (`vals`), and each stage
keeps the words the later ones read (`Keeps`).

The hypothesis `Calldata` is the call-data layout of the calling verifier, the same as for the
ordinary evaluator (`P3OrdinaryEvm.s03_frame`); `hc`, `hCode` say the frame runs the compiled
program.
-/

namespace Dreggference.Evm.P3RegularS03Run
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken IsRevertOrHalt revertErr_halts)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt rep_inj)
open Dreggference.Evm.P3WideLine (Fx Ln Fx.eval Ln.run Good Agree ln_spec good_iff)
open Dreggference.Evm.P3OrdinaryTape
open scoped Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3OrdinaryProg (Returns returns_haltOk returns_error return_two)
open Dsig.Piop CommRingOps LawfulCommRing
set_option autoImplicit false

/-! ## Memory as field elements -/

open Classical in
/-- The field element a packed word holds (zero for a word that holds none). -/
noncomputable def dec (n : Nat) : F := if h : ∃ x : F, rep x = n then Classical.choose h else zero

theorem dec_rep (x : F) : dec (rep x) = x := by
  have h : ∃ y : F, rep y = rep x := ⟨x, rfl⟩
  unfold dec
  rw [dif_pos h]
  exact rep_inj (Classical.choose_spec h)

/-- The field elements memory holds, word by word. -/
noncomputable def vals (G : Nat → UInt8) (a : Nat) : F := dec (val G a)

theorem vals_of {G : Nat → UInt8} {a : Nat} {x : F} (h : val G a = rep x) : vals G a = x := by
  unfold vals; rw [h, dec_rep]

/-- The words `base + 32 e`, `e < n`, hold `f e`. -/
def Words (G : Nat → UInt8) (base n : Nat) (f : Nat → F) : Prop :=
  ∀ e, e < n → val G (base + 32 * e) = rep (f e)

/-- Every word from 96 on that satisfies `out` is kept. -/
def Keeps (G G' : Nat → UInt8) (out : Nat → Prop) : Prop := ∀ a, 96 ≤ a → out a → val G' a = val G a

theorem Words.keep {G G' : Nat → UInt8} {base n : Nat} {f : Nat → F} {out : Nat → Prop} (h : Words G base n f)
    (hk : Keeps G G' out) (hb : 96 ≤ base) (ho : ∀ e, e < n → out (base + 32 * e)) : Words G' base n f :=
  fun e he => (hk _ (by omega) (ho e he)).trans (h e he)

theorem one_keep {G G' : Nat → UInt8} {a : Nat} {x : F} {out : Nat → Prop} (h : val G a = rep x)
    (hk : Keeps G G' out) (ha : 96 ≤ a) (ho : out a) : val G' a = rep x := (hk a ha ho).trans h

theorem ex_words {G : Nat → UInt8} {base n : Nat} {f : Nat → F} (h : Words G base n f) :
    ∀ a ∈ (List.range n).map (fun e => base + 32 * e), ∃ x, val G a = rep x := fun a ha => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  exact ⟨_, h e (List.mem_range.1 he)⟩

theorem ex_app {P : Nat → Prop} {l1 l2 : List Nat} (h1 : ∀ a ∈ l1, P a) (h2 : ∀ a ∈ l2, P a) :
    ∀ a ∈ l1 ++ l2, P a := fun a ha => (List.mem_append.1 ha).elim (h1 a) (h2 a)

theorem ex_one {G : Nat → UInt8} {a : Nat} {x : F} (h : val G a = rep x) : ∀ b ∈ [a], ∃ y, val G b = rep y :=
  fun b hb => by rw [List.mem_singleton.1 hb]; exact ⟨x, h⟩

theorem vals_words {G : Nat → UInt8} {base n : Nat} {f : Nat → F} (h : Words G base n f) {e : Nat} (he : e < n) :
    vals G (base + 32 * e) = f e := vals_of (h e he)

theorem getD_td (l : List F) (o n i : Nat) (hi : i < n) : ((l.drop o).take n).getD i zero = l.getD (o + i) zero := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos hi]

/-! ## Stages -/

section Stages
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem hoare_lift {Q : (Nat → UInt8) → Prop} {Post : Frame.State → Prop} {stmt : EvmStmt}
    (h : ∀ G, Q G → EvmHoare fns ctx rank hidden (Line w G []) Post R stmt) :
    EvmHoare fns ctx rank hidden (fun s => ∃ G, Line w G [] s ∧ Q G) Post R stmt :=
  fun s ⟨G, hs, hq⟩ => h G hq s hs

variable (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
include hR hE hfn hrank

/-- An equality table, with the words it keeps. -/
theorem eqs_at {src dst n : Nat} {pts : List F} {M : Nat → UInt8} (hlen : pts.length = n) (h1 : 0xc60 ≤ dst)
    (h2 : dst + 32 * 2 ^ n < 2 ^ 64) (h3 : 96 ≤ src) (h4 : src + 32 * n ≤ 0xc00) (h5 : src + 32 * n ≤ dst)
    (hpts : ∀ i, i < n → val M (src + 32 * i) = rep (pts.getD i zero)) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun s => ∃ G, Line w G [] s ∧ Words G dst (2 ^ n) (tab pts) ∧
        Keeps M G fun a => (a + 32 ≤ 0xc00 ∨ 0xc60 ≤ a) ∧ (a + 32 ≤ dst ∨ dst + 32 * 2 ^ n ≤ a)) R
      (P3EqTable.eqs src dst n) :=
  hoare_weaken (fun _ h => h) (fun _ ⟨G, ht, hw, hk⟩ => ⟨G, ht, hw, fun a ha ho =>
      val_congr fun k k1 k2 => hk k (by omega) (by omega) (by omega)⟩) (fun _ h => h)
    (P3EqTable.eqs_spec src dst n pts M hR hE hfn hrank ⟨hlen, h1, h2, ⟨h3, .inl h4, .inl h5, by omega⟩, hpts⟩)

omit hE in
/-- A block run on the field elements memory holds, with the words it keeps. -/
theorem ln_at (L : Ln) (S : List Nat) {G : Nat → UInt8} (hS : ∀ a ∈ S, Good a = true) (hok : L.ok S = true)
    (hA : ∀ a ∈ S, ∃ x, val G a = rep x) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ (∀ a ∈ L.out S, val G' a = rep (Ln.run L (vals G) a)) ∧
        Keeps G G' fun a => ∀ b ∈ L.writes, a + 32 ≤ b ∨ b + 32 ≤ a) R L.stmt :=
  hoare_weaken (fun _ h => h) (fun _ ⟨G', ht, ha, hf⟩ => ⟨G', ht, ha, fun a h96 ho =>
      val_congr fun k k1 k2 => hf k (by omega) fun b hb => by rcases ho b hb with h | h <;> omega⟩)
    (fun _ h => h)
    (ln_spec hR hfn hrank L S hS hok fun a ha => by obtain ⟨x, hx⟩ := hA a ha; rw [hx, vals_of hx])

omit hE hfn hrank in
/-- A `require` whose condition pushes a word continues on the same memory. -/
theorem require_any (hRev : ∀ o, IsRevertOrHalt o → R o) {F0 : Nat → UInt8} {x : EvmStmt} {msg : String}
    (hx : EvmHoare fns ctx rank hidden (Line w F0 []) (fun t => ∃ v, Line w F0 [v] t) R x) :
    EvmHoare fns ctx rank hidden (Line w F0 []) (Line w F0 []) R (EvmDsl.require x msg) := by
  refine hoare_seq (M := Branch (Line w F0 []) (fun _ => True))
    (hoare_weaken (fun _ h => h) (fun t ⟨v, ht⟩ => ?_) (fun _ h => h) hx)
    (hoare_if hR (line_stable w F0 []) (Tactics.hoare_skip fun _ h => h)
      (hoare_weaken (P := fun _ => True) (fun _ _ => trivial) (fun _ h => h.elim) hRev
        (revertErr_halts fns ctx rank hidden _)))
  exact P3OrdinaryRun.branch_of_line (Ib := Line w F0 []) (Q := fun _ => True) (fun _ u hu => hu)
    (fun _ _ _ => trivial) ht

end Stages

/-! ## The evaluator -/

section Eval
variable (u p : List F) (g : F)

/-- The points after `readPoints`: the gate point at `0x400`, the table point at `0x6c0`, `γ` at
`0x9a0` and `γ²` at `0x9c0`. -/
structure Pts (G : Nat → UInt8) : Prop where
  u : Words G 0x400 22 fun i => u.getD i zero
  p : Words G 0x6c0 22 fun i => p.getD i zero
  gam : val G 0x9a0 = rep g
  g2 : val G 0x9c0 = rep (mul g g)

/-- After the round sums: the cells' two agreements, and the words the later stages read. -/
structure AfterRounds (G : Nat → UInt8) : Prop where
  sr : val G 0xa40 = rep (total (s03Cells.map fun x => mul (tab (u.drop 11) x.1) (tab (p.drop 11) x.1)))
  nr : val G 0xa60 = rep (total (s03Cells.map fun x => mul (tab (u.drop 11) x.1) (tab (p.drop 11) x.2.1)))
  pts : Pts u p g G
  ul : Words G 0x1000 32 (tab ((u.drop 6).take 5))
  vl : Words G 0x1400 32 (tab ((p.drop 6).take 5))
  off : val G 0xac0 = rep (krConstClosed s03Cells (u.take 6) ((u.drop 6).take 5) (u.drop 11) g)

variable {u p g}

theorem Pts.keep {G G' : Nat → UInt8} {out : Nat → Prop} (h : Pts u p g G) (hk : Keeps G G' out)
    (ho : ∀ a, 0x400 ≤ a → a + 32 ≤ 0x9e0 → out a) : Pts u p g G' :=
  ⟨h.u.keep hk (by decide) fun e he => ho _ (by omega) (by omega),
    h.p.keep hk (by decide) fun e he => ho _ (by omega) (by omega),
    one_keep h.gam hk (by decide) (ho _ (by decide) (by decide)),
    one_keep h.g2 hk (by decide) (ho _ (by decide) (by decide))⟩

theorem src_words {G : Nat → UInt8} {base N : Nat} {f : Nat → F} (h : Words G base N f) (o n : Nat)
    (hon : o + n ≤ N) (l : List F) (hl : ∀ i, i < n → l.getD i zero = f (o + i)) :
    ∀ i, i < n → val G (base + 32 * o + 32 * i) = rep (l.getD i zero) := fun i hi => by
  rw [hl i hi, show base + 32 * o + 32 * i = base + 32 * (o + i) by omega]
  exact h _ (by omega)

theorem getD_take6 (l : List F) (i : Nat) (hi : i < 6) : (l.take 6).getD i zero = l.getD i zero := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hi]

theorem drop16 (l : List F) (hl : l.length = 22) (G : Nat → UInt8) (base : Nat)
    (h : Words G base 22 fun i => l.getD i zero) :
    ((List.range 6).map fun i => vals G (base + 32 * (16 + i))) = l.drop 16 :=
  (P3RegularS03.map_at (vals G) base l hl (fun i hi => vals_words h hi) 16 6 (by decide)).trans
    (List.take_of_length_le (by simp [hl]))

/-- The lanes block's stencil sum depends only on the words it reads. -/
theorem laneSum_congr (L W C L' W' C' : Nat → F) (g' : F) (hL : ∀ k, k < 25 → L k = L' k)
    (hW : ∀ k, k < 25 → W k = W' k) (hC : ∀ s, s < 64 → C s = C' s) (t : Nat × Nat × Nat)
    (ht : t.1 < 25 ∧ t.2.1 < 25 ∧ t.2.2 < 64) :
    P3RoundLanes.laneSum L W C (P3RoundLanes.colSum W) g' t =
      P3RoundLanes.laneSum L' W' C' (P3RoundLanes.colSum W') g' t := by
  obtain ⟨h1, h2, h3⟩ := ht
  have hc : ∀ j, j < 5 → P3RoundLanes.colSum W j = P3RoundLanes.colSum W' j := fun j hj =>
    total_map_congr fun y hy => hW _ (by have := List.mem_range.1 hy; omega)
  unfold P3RoundLanes.laneSum
  rw [hL _ (P3RoundLanes.prev_lt 1 _ h1), hL _ (P3RoundLanes.prev_lt 2 _ h1), hL _ h1, hW _ h2,
    hc _ (Nat.mod_lt _ (by decide)), hc _ (Nat.mod_lt _ (by decide)), hC _ h3, hC _ (Nat.mod_lt _ (by decide))]

/-- The lanes block's region. -/
def lanesL : Ln := P3EqTable.lanes 0x1000 0x1400 0x3400 0x2c00 0x9a0 0xaa0 0xa80

theorem lanes_apart : P3RoundLanes.Apart 0x1000 0x1400 0x3400 0x2c00 0x9a0 0xaa0 0xa80 := by
  constructor <;> (try simp only [P3RoundLanes.Scr]) <;> decide

def S4 : List Nat := (List.range 22).map (fun e => 0x400 + 32 * e) ++ (List.range 32).map (fun e => 0x1000 + 32 * e) ++
  (List.range 32).map (fun e => 0x1800 + 32 * e) ++ [0x9c0]
def S5 : List Nat := (List.range 22).map (fun e => 0x400 + 32 * e) ++ (List.range 22).map (fun e => 0x6c0 + 32 * e)
def S8 : List Nat := S5 ++ (List.range 8).map (fun e => 0x1800 + 32 * e) ++ (List.range 8).map (fun e => 0x1c00 + 32 * e) ++
  [0xa00] ++ [0xa20]
def S10 : List Nat := (List.range 32).map (fun e => 0x1000 + 32 * e) ++ (List.range 32).map (fun e => 0x1400 + 32 * e) ++
  (List.range 64).map (fun e => 0x2c00 + 32 * e) ++ [0x9a0]
def S11 : List Nat := [0xaa0] ++ [0xa40] ++ [0xa60] ++ [0x9c0] ++ [0xa80] ++ [0x2c00]

theorem good4 : ∀ a ∈ S4, Good a = true := by decide +kernel
theorem good5 : ∀ a ∈ S5, Good a = true := by decide +kernel
theorem good8 : ∀ a ∈ S8, Good a = true := by decide +kernel
theorem good10 : ∀ a ∈ S10, Good a = true := by decide +kernel
theorem good11 : ∀ a ∈ S11, Good a = true := by decide +kernel

theorem ok4 : P3NativeRegular.constantPart.ok S4 = true := by decide +kernel
theorem ok5 : P3NativeRegular.ports.ok S5 = true := by decide +kernel
theorem ok8 : P3NativeRegular.roundSums.ok S8 = true := by decide +kernel
theorem ok10 : lanesL.ok S10 = true := by decide +kernel
theorem ok11 : P3NativeRegular.close.ok S11 = true := by decide +kernel

theorem out4 : 0xac0 ∈ P3NativeRegular.constantPart.out S4 := by decide +kernel
theorem out5 : 0xa00 ∈ P3NativeRegular.ports.out S5 ∧ 0xa20 ∈ P3NativeRegular.ports.out S5 := by decide +kernel
theorem out8 : 0xa40 ∈ P3NativeRegular.roundSums.out S8 ∧ 0xa60 ∈ P3NativeRegular.roundSums.out S8 := by
  decide +kernel
theorem out10 : 0xaa0 ∈ lanesL.out S10 ∧ 0xa80 ∈ lanesL.out S10 := by decide +kernel
theorem out11 : 0xc40 ∈ P3NativeRegular.close.out S11 := by decide +kernel

theorem writes4 : ∀ b ∈ P3NativeRegular.constantPart.writes,
    (0x2000 ≤ b ∧ b < 0x2100) ∨ (0xc00 ≤ b ∧ b < 0xd20) ∨ b = 0xac0 := by decide +kernel
theorem writes5 : ∀ b ∈ P3NativeRegular.ports.writes, (0xc00 ≤ b ∧ b < 0xcc0) ∨ b = 0xa00 ∨ b = 0xa20 := by
  decide +kernel
theorem writes8 : ∀ b ∈ P3NativeRegular.roundSums.writes, (0xc00 ≤ b ∧ b < 0xcc0) ∨ b = 0xa40 ∨ b = 0xa60 := by
  decide +kernel
theorem writes10 : ∀ b ∈ lanesL.writes,
    (0x3400 ≤ b ∧ b < 0x34a0) ∨ b = 0xc00 ∨ b = 0xc20 ∨ b = 0xc40 ∨ b = 0xaa0 ∨ b = 0xa80 := by
  decide +kernel
theorem writes11 : ∀ b ∈ P3NativeRegular.close.writes, 0xc00 ≤ b ∧ b < 0xc60 := by decide +kernel

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}
variable (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
include hR hE hfn hrank

/-- **The evaluator's stages.** From memory holding the gate point, the table point, `γ` and `γ²`
where `readPoints` puts them, `evaluatePoint` leaves the round gates' constant at `0xac0` and their
matrix reading at `0xc40`, both in closed form; or halts exceptionally. -/
theorem evaluate_spec (hu : u.length = 22) (hp : p.length = 22) {M : Nat → UInt8} (h0 : Pts u p g M) :
    EvmHoare fns ctx rank hidden (Line w M [])
      (fun s => ∃ G, Line w G [] s ∧
        val G 0xac0 = rep (krConstClosed s03Cells (u.take 6) ((u.drop 6).take 5) (u.drop 11) g) ∧
        val G 0xc40 = rep (krMatrixClosed s03Cells (u.take 6) (p.take 6) ((u.drop 6).take 5) (u.drop 11)
          ((p.drop 6).take 5) (p.drop 11) g)) R
      P3NativeRegular.evaluatePoint := by
  show EvmHoare _ _ _ _ _ _ _ (.seq (P3EqTable.eqs (0x400 + 32 * 6) 0x1000 5)
    (.seq (P3EqTable.eqs (0x6c0 + 32 * 6) 0x1400 5) (.seq (P3EqTable.eqs (0x400 + 32 * 11) 0x1800 5)
      (.seq P3NativeRegular.constantPart.stmt (.seq P3NativeRegular.ports.stmt
        (.seq (.seq (P3EqTable.eqs (0x400 + 32 * 13) 0x1800 3)
            (.seq (P3EqTable.eqs (0x6c0 + 32 * 13) 0x1c00 3) P3NativeRegular.roundSums.stmt))
          (.seq (P3EqTable.shifts 0x400 0x6c0 0x2400 0x2c00) (.seq lanesL.stmt P3NativeRegular.close.stmt))))))))
  have l5 : ∀ (l : List F) (o : Nat), l.length = 22 → o + 5 ≤ 22 → ((l.drop o).take 5).length = 5 :=
    fun l o hl h => by simp [hl]; omega
  have l3 : ∀ (l : List F) (o : Nat), l.length = 22 → o + 3 ≤ 22 → ((l.drop o).take 3).length = 3 :=
    fun l o hl h => by simp [hl]; omega
  -- the lane and round weights
  refine hoare_seq (eqs_at hR hE hfn hrank (src := 0x400 + 32 * 6) (dst := 0x1000) (n := 5)
    (pts := (u.drop 6).take 5) (l5 u 6 hu (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (src_words h0.u 6 5 (by decide) _ fun i hi => getD_td u 6 5 i hi)) (hoare_lift fun G1 ⟨ul1, k1⟩ => ?_)
  have p1 := h0.keep k1 fun a h1 h2 => ⟨.inl (by omega), .inl (by omega)⟩
  refine hoare_seq (eqs_at hR hE hfn hrank (src := 0x6c0 + 32 * 6) (dst := 0x1400) (n := 5)
    (pts := (p.drop 6).take 5) (l5 p 6 hp (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (src_words p1.p 6 5 (by decide) _ fun i hi => getD_td p 6 5 i hi)) (hoare_lift fun G2 ⟨vl2, k2⟩ => ?_)
  have p2 := p1.keep k2 fun a h1 h2 => ⟨.inl (by omega), .inl (by omega)⟩
  have ul2 := ul1.keep k2 (by decide) fun e he => ⟨.inr (by omega), .inl (by omega)⟩
  refine hoare_seq (eqs_at hR hE hfn hrank (src := 0x400 + 32 * 11) (dst := 0x1800) (n := 5)
    (pts := (u.drop 11).take 5) (l5 u 11 hu (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (src_words p2.u 11 5 (by decide) _ fun i hi => getD_td u 11 5 i hi)) (hoare_lift fun G3 ⟨ut3, k3⟩ => ?_)
  have p3 := p2.keep k3 fun a h1 h2 => ⟨.inl (by omega), .inl (by omega)⟩
  have ul3 := ul2.keep k3 (by decide) fun e he => ⟨.inr (by omega), .inl (by omega)⟩
  have vl3 := vl2.keep k3 (by decide) fun e he => ⟨.inr (by omega), .inl (by omega)⟩
  -- the constant
  refine hoare_seq (ln_at hR hfn hrank P3NativeRegular.constantPart S4 good4 ok4
    (ex_app (ex_app (ex_app (ex_words p3.u) (ex_words ul3)) (ex_words ut3)) (ex_one p3.g2)))
    (hoare_lift fun G4 ⟨o4, k4⟩ => ?_)
  have off4 : val G4 0xac0 = rep (krConstClosed s03Cells (u.take 6) ((u.drop 6).take 5) (u.drop 11) g) := by
    rw [o4 _ out4, P3RegularS03.constantPart_off (vals G3) u hu g (fun i hi => vals_words p3.u hi)
      (fun j hj => vals_words ul3 (show j < 2 ^ 5 by omega)) (fun i hi => vals_words ut3 (show i < 2 ^ 5 by omega))
      (vals_of p3.g2)]
  have w4 : ∀ a, ((0x400 ≤ a ∧ a + 32 ≤ 0x9e0) ∨ (0xd40 ≤ a ∧ a + 32 ≤ 0x2000)) →
      ∀ b ∈ P3NativeRegular.constantPart.writes, a + 32 ≤ b ∨ b + 32 ≤ a := fun a ha b hb => by
    have := writes4 b hb; omega
  have p4 := p3.keep k4 fun a h1 h2 => w4 a (.inl ⟨h1, h2⟩)
  have ul4 := ul3.keep k4 (by decide) fun e he => w4 _ (.inr ⟨by omega, by omega⟩)
  have vl4 := vl3.keep k4 (by decide) fun e he => w4 _ (.inr ⟨by omega, by omega⟩)
  -- the port agreements
  refine hoare_seq (ln_at hR hfn hrank P3NativeRegular.ports S5 good5 ok5 (ex_app (ex_words p4.u) (ex_words p4.p)))
    (hoare_lift fun G5 ⟨o5, k5⟩ => ?_)
  have hX : ((List.range 6).map fun i => vals G4 (P3RegularS03.xA i)) = u.drop 16 := drop16 u hu G4 0x400 p4.u
  have hY : ((List.range 6).map fun i => vals G4 (P3RegularS03.yA i)) = p.drop 16 := drop16 p hp G4 0x6c0 p4.p
  have fp5 : val G5 0xa00 = rep (P3RegularS03.portSum (u.drop 16) (p.drop 16) 42) := by
    rw [o5 _ out5.1, P3RegularS03.ports_full, hX, hY]
  have ap5 : val G5 0xa20 = rep (P3RegularS03.portSum (u.drop 16) (p.drop 16) 48) := by
    rw [o5 _ out5.2, P3RegularS03.ports_all, hX, hY]
  have w5 : ∀ a, ((0x400 ≤ a ∧ a + 32 ≤ 0x9e0) ∨ a = 0xac0 ∨ (0xd40 ≤ a)) →
      ∀ b ∈ P3NativeRegular.ports.writes, a + 32 ≤ b ∨ b + 32 ≤ a := fun a ha b hb => by
    have := writes5 b hb; omega
  have p5 := p4.keep k5 fun a h1 h2 => w5 a (.inl ⟨h1, h2⟩)
  have ul5 := ul4.keep k5 (by decide) fun e he => w5 _ (.inr (.inr (by omega)))
  have vl5 := vl4.keep k5 (by decide) fun e he => w5 _ (.inr (.inr (by omega)))
  have off5 := one_keep off4 k5 (by decide) (w5 _ (.inr (.inl rfl)))
  -- the cells' agreements
  refine hoare_seq (M := fun s => ∃ G, Line w G [] s ∧ AfterRounds u p g G) (hoare_seq (eqs_at hR hE hfn hrank (src := 0x400 + 32 * 13) (dst := 0x1800) (n := 3)
    (pts := (u.drop 13).take 3) (l3 u 13 hu (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (src_words p5.u 13 3 (by decide) _ fun i hi => getD_td u 13 3 i hi)) (hoare_lift fun G6 ⟨ut6, k6⟩ => ?_))
    (hoare_lift fun G8 h8 => ?_)
  · have e6 : ∀ a, 96 ≤ a → a + 32 ≤ 0xc00 → (a + 32 ≤ 0xc00 ∨ 0xc60 ≤ a) ∧ (a + 32 ≤ 0x1800 ∨ 0x1800 + 32 * 2 ^ 3 ≤ a) :=
      fun a _ h => ⟨.inl h, .inl (by omega)⟩
    have p6 := p5.keep k6 fun a h1 h2 => e6 a (by omega) (by omega)
    have ul6 := ul5.keep k6 (by decide) fun e he => ⟨.inr (by omega), .inl (by omega)⟩
    have vl6 := vl5.keep k6 (by decide) fun e he => ⟨.inr (by omega), .inl (by omega)⟩
    have off6 := one_keep off5 k6 (by decide) (e6 _ (by decide) (by decide))
    have fp6 := one_keep fp5 k6 (by decide) (e6 _ (by decide) (by decide))
    have ap6 := one_keep ap5 k6 (by decide) (e6 _ (by decide) (by decide))
    refine hoare_seq (eqs_at hR hE hfn hrank (src := 0x6c0 + 32 * 13) (dst := 0x1c00) (n := 3)
      (pts := (p.drop 13).take 3) (l3 p 13 hp (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (src_words p6.p 13 3 (by decide) _ fun i hi => getD_td p 13 3 i hi)) (hoare_lift fun G7 ⟨vt7, k7⟩ => ?_)
    have e7 : ∀ a, 96 ≤ a → (a + 32 ≤ 0xc00 ∨ (0xc60 ≤ a ∧ a + 32 ≤ 0x1c00)) →
        (a + 32 ≤ 0xc00 ∨ 0xc60 ≤ a) ∧ (a + 32 ≤ 0x1c00 ∨ 0x1c00 + 32 * 2 ^ 3 ≤ a) := fun a _ h => by omega
    have p7 := p6.keep k7 fun a h1 h2 => e7 a (by omega) (.inl (by omega))
    have ul7 := ul6.keep k7 (by decide) fun e he => e7 _ (by omega) (.inr ⟨by omega, by omega⟩)
    have vl7 := vl6.keep k7 (by decide) fun e he => e7 _ (by omega) (.inr ⟨by omega, by omega⟩)
    have ut7 := ut6.keep k7 (by decide) fun e he => e7 _ (by omega) (.inr ⟨by omega, by omega⟩)
    have off7 := one_keep off6 k7 (by decide) (e7 _ (by decide) (by decide))
    have fp7 := one_keep fp6 k7 (by decide) (e7 _ (by decide) (by decide))
    have ap7 := one_keep ap6 k7 (by decide) (e7 _ (by decide) (by decide))
    refine hoare_weaken (fun _ h => h) (fun t ⟨G8, ht, o8, k8⟩ => ⟨G8, ht, ?_⟩) (fun _ h => h)
      (ln_at hR hfn hrank P3NativeRegular.roundSums S8 good8 ok8
        (ex_app (ex_app (ex_app (ex_app (ex_app (ex_words p7.u) (ex_words p7.p)) (ex_words ut7)) (ex_words vt7))
          (ex_one fp7)) (ex_one ap7)))
    have rs := P3RegularS03.roundSums_run (vals G7) u p hu hp (fun i hi => vals_words p7.u hi)
      (fun i hi => vals_words p7.p hi) (fun i hi => vals_words ut7 (show i < 2 ^ 3 by omega))
      (fun i hi => vals_words vt7 (show i < 2 ^ 3 by omega)) (vals_of fp7) (vals_of ap7)
    have w8 : ∀ a, ((0x400 ≤ a ∧ a + 32 ≤ 0x9e0) ∨ a = 0xac0 ∨ (0xd40 ≤ a)) →
        ∀ b ∈ P3NativeRegular.roundSums.writes, a + 32 ≤ b ∨ b + 32 ≤ a := fun a ha b hb => by
      have := writes8 b hb; omega
    exact ⟨by rw [o8 _ out8.1, rs.1], by rw [o8 _ out8.2, rs.2], p7.keep k8 fun a h1 h2 => w8 a (.inl ⟨h1, h2⟩),
      ul7.keep k8 (by decide) fun e he => w8 _ (.inr (.inr (by omega))),
      vl7.keep k8 (by decide) fun e he => w8 _ (.inr (.inr (by omega))),
      one_keep off7 k8 (by decide) (w8 _ (.inr (.inl rfl)))⟩
  obtain ⟨sr8, nr8, p8, ul8, vl8, off8⟩ := h8
  -- the shift table
  refine hoare_seq (P3RoundShifts.shifts_spec hR hE hfn hrank (u := 0x400) (v := 0x6c0) (scratch := 0x2400)
    (corr := 0x2c00) ⟨by decide, by decide, by decide, by decide, by decide⟩ (U := u.take 6) (V := p.take 6)
    (by simp [hu]) (by simp [hp]) (M := G8) (fun i hi => by rw [getD_take6 u i hi]; exact p8.u i (by omega))
    (fun i hi => by rw [getD_take6 p i hi]; exact p8.p i (by omega))) (hoare_lift fun G9 ⟨cr9, k9'⟩ => ?_)
  have k9 : Keeps G8 G9 fun a => (a + 32 ≤ 0xc00 ∨ 0xce0 ≤ a) ∧ (a + 32 ≤ 0x2400 ∨ 0x2800 ≤ a) ∧
      (a + 32 ≤ 0x2c00 ∨ 0x3400 ≤ a) := fun a h96 ho =>
    val_congr fun k k1 k2 => k9' k (by omega) (by omega) (by omega) (by omega)
  have p9 := p8.keep k9 fun a h1 h2 => ⟨.inl (by omega), .inl (by omega), .inl (by omega)⟩
  have ul9 := ul8.keep k9 (by decide) fun e he => ⟨.inr (by omega), .inl (by omega), .inl (by omega)⟩
  have vl9 := vl8.keep k9 (by decide) fun e he => ⟨.inr (by omega), .inl (by omega), .inl (by omega)⟩
  have off9 := one_keep off8 k9 (by decide) ⟨.inl (by decide), .inl (by decide), .inl (by decide)⟩
  have sr9 := one_keep sr8 k9 (by decide) ⟨.inl (by decide), .inl (by decide), .inl (by decide)⟩
  have nr9 := one_keep nr8 k9 (by decide) ⟨.inl (by decide), .inl (by decide), .inl (by decide)⟩
  -- the lanes' stencil
  refine hoare_seq (ln_at hR hfn hrank lanesL S10 good10 ok10
    (ex_app (ex_app (ex_app (ex_words ul9) (ex_words vl9)) (ex_words cr9)) (ex_one p9.gam)))
    (hoare_lift fun G10 ⟨o10, k10⟩ => ?_)
  have hU : (u.take 6).length = 6 := by simp [hu]
  have ln := P3RoundLanes.lanes_run lanes_apart (vals G9)
  have lin10 : val G10 0xaa0 = rep (krSame (u.take 6) (p.take 6) ((u.drop 6).take 5) ((p.drop 6).take 5) g) := by
    rw [o10 _ out10.1, show Ln.run lanesL (vals G9) 0xaa0 = _ from ln.1, vals_of p9.gam,
      total_map_congr fun t ht => laneSum_congr _ _ _ (tab ((u.drop 6).take 5)) (tab ((p.drop 6).take 5))
        (P3RoundShifts.corrC (u.take 6) (p.take 6)) g (fun k hk => vals_words ul9 (show k < 2 ^ 5 by omega))
        (fun k hk => vals_words vl9 (show k < 2 ^ 5 by omega)) (fun s hs => vals_words cr9 hs) t
        (P3RoundLanes.piTable_lt t ht),
      P3RoundLanes.laneSum_lanesW, P3RoundLanes.lanesW_closed _ _ _ _ hU]
  have sl10 : val G10 0xa80 =
      rep (total ((List.range 25).map fun j => mul (tab ((u.drop 6).take 5) j) (tab ((p.drop 6).take 5) j))) := by
    rw [o10 _ out10.2, show Ln.run lanesL (vals G9) 0xa80 = _ from ln.2,
      P3RoundLanes.same_total (fun k => vals G9 (0x1000 + 32 * k)) (fun k => vals G9 (0x1400 + 32 * k))]
    congr 1
    exact total_map_congr fun j hj => by
      have := List.mem_range.1 hj
      rw [vals_words ul9 (show j < 2 ^ 5 by omega), vals_words vl9 (show j < 2 ^ 5 by omega)]
  have w10 : ∀ a, ((0x400 ≤ a ∧ a + 32 ≤ 0x9e0) ∨ a = 0xac0 ∨ a = 0xa40 ∨ a = 0xa60 ∨
      (0xc60 ≤ a ∧ a + 32 ≤ 0x3400)) → ∀ b ∈ lanesL.writes, a + 32 ≤ b ∨ b + 32 ≤ a := fun a ha b hb => by
    have := writes10 b hb; omega
  have p10 := p9.keep k10 fun a h1 h2 => w10 a (.inl ⟨h1, h2⟩)
  have off10 := one_keep off9 k10 (by decide) (w10 _ (.inr (.inl rfl)))
  have sr10 := one_keep sr9 k10 (by decide) (w10 _ (.inr (.inr (.inl rfl))))
  have nr10 := one_keep nr9 k10 (by decide) (w10 _ (.inr (.inr (.inr (.inl rfl)))))
  have cr10 := one_keep (cr9 0 (by decide)) k10 (by decide) (w10 _ (.inr (.inr (.inr (.inr ⟨by decide, by decide⟩)))))
  -- the closing word
  refine hoare_weaken (fun _ h => h) (fun t ⟨G11, ht, o11, k11⟩ => ⟨G11, ht, ?_, ?_⟩) (fun _ h => h)
    (ln_at hR hfn hrank P3NativeRegular.close S11 good11 ok11
      (ex_app (ex_app (ex_app (ex_app (ex_app (ex_one lin10) (ex_one sr10)) (ex_one nr10)) (ex_one p10.g2))
        (ex_one sl10)) (ex_one cr10)))
  · exact one_keep off10 k11 (by decide) fun b hb => by have := writes11 b hb; omega
  · rw [o11 _ out11, P3RegularS03.close_matrix (vals G10) s03Cells (u.take 6) (p.take 6) ((u.drop 6).take 5)
      (u.drop 11) ((p.drop 6).take 5) (p.drop 11) g (vals_of lin10) (vals_of sr10) (vals_of nr10) (vals_of p10.g2)
      (vals_of sl10) ((vals_of cr10).trans (P3RegularS03.opCorr_id _ _ hU).symm)]

end Eval


/-! ## The program -/

/-- What the regular evaluator returns at the gate point `u`, the table point `v` and `γ`: the
round gates' constant and matrix reading, packed. -/
def regularOut (u v : List F) (g : F) : Bytes :=
  word (rep (krConstClosed s03Cells (u.take 6) ((u.drop 6).take 5) (u.drop 11) g)) ++
    word (rep (krMatrixClosed s03Cells (u.take 6) ((v.take 22).take 6) ((u.drop 6).take 5) (u.drop 11)
      (((v.take 22).drop 6).take 5) ((v.take 22).drop 11) g))

section Prog
variable {ctx : CallContext}

theorem getD_u (u v : List F) (g : F) (hu : u.length = 22) (i : Nat) (hi : i < 22) :
    (u ++ v ++ [g]).getD i zero = u.getD i zero := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [hu]; omega), List.getElem?_append_left (by omega)]

theorem getD_v (u v : List F) (g : F) (hu : u.length = 22) (hv : v.length = 23) (i : Nat) (hi : i < 22) :
    (u ++ v ++ [g]).getD (22 + i) zero = (v.take 22).getD i zero := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [hu, hv]; omega), List.getElem?_append_right (by omega), hu,
    show 22 + i - 22 = i by omega, List.getElem?_take, if_pos hi]

theorem getD_g (u v : List F) (g : F) (hu : u.length = 22) (hv : v.length = 23) :
    (u ++ v ++ [g]).getD 45 zero = g := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [hu, hv])]
  simp [hu, hv]

/-- **The regular evaluator returns the round gates' closed forms.** From an empty stack,
`P3NativeRegular.prog`, with the call data laid out as `Calldata` (the gate point, the table point
and `γ` from byte 0, 24 bytes each), returns `regularOut u v g`, or halts exceptionally or
reverts. -/
theorem regular_spec (u v : List F) (g : F) (pub : List (BitVec 64)) (hu : u.length = 22)
    (hv : v.length = 23) (hcd : P3OrdinaryEvm.Calldata ctx.calldata (u ++ v ++ [g]) pub) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (fun s => s.machine.stack = []) (fun _ => False)
      (Returns (regularOut u v g)) P3NativeRegular.prog.main := by
  have hR := returns_haltOk (regularOut u v g)
  have hE := returns_error (regularOut u v g)
  have hRev := P3OrdinaryEvm.returns_revert (regularOut u v g)
  have hfn : P3Wide.fns[0]? = some P3Wide.productFn := rfl
  have hrank : 0 < P3Wide.fns.size := by decide
  have hlen : (u ++ v ++ [g]).length = 46 := by simp [hu, hv]
  intro s hs
  refine (show EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (Line s.world (mb s.machine.memory) []) (fun _ => False)
    (Returns (regularOut u v g))
    (.seq (EvmDsl.require (EvmDsl.eAnd (EvmDsl.eIsZero EvmDsl.eCallvalue)
        (EvmDsl.eEq EvmDsl.eCalldataSize (EvmDsl.pushNat 1456))) "InvalidRegularWiring()")
      (.seq (P3EqTable.readPoints 0x3800 46 0x400 (0x400 + 32 * (46 - 1)))
        (.seq P3NativeRegular.evaluatePoint
          (EvmDsl.returnWords [EvmDsl.eMload (EvmDsl.pushNat 0xac0), EvmDsl.eMload (EvmDsl.pushNat 0xc40)]))))
    from ?_) s ⟨rfl, rfl, by rw [hs]; rfl⟩
  -- the call checks
  have hc : EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (Line s.world (mb s.machine.memory) [])
      (fun t => ∃ c, Line s.world (mb s.machine.memory) [c] t) (Returns (regularOut u v g))
      (EvmDsl.eAnd (EvmDsl.eIsZero EvmDsl.eCallvalue) (EvmDsl.eEq EvmDsl.eCalldataSize (EvmDsl.pushNat 1456))) := by
    show EvmHoare _ _ _ _ _ _ _ (.seq (EvmDsl.eEq EvmDsl.eCalldataSize (EvmDsl.pushNat 1456))
      (.seq (.seq EvmDsl.eCallvalue (.prim (.coreOp 0x15))) (.prim (.coreOp 0x16))))
    refine hoare_seq (P3OrdinaryFetch.line_bin_ctx hR (fun st => P3OrdinaryFetch.line_calldatasize hR st)
      (fun a c st => P3OrdinaryFetch.pcore_bin _ _ 0x14 (.inl rfl) a c st) []) (hoare_ex fun v1 => ?_)
    refine hoare_seq (M := fun t => ∃ z, Line s.world (mb s.machine.memory) [z, v1] t)
      (hoare_seq (P3OrdinaryFetch.line_callvalue hR [v1]) (hoare_ex fun c => hoare_weaken (fun _ h => h)
        (fun t h => ⟨_, h⟩) (fun _ h => h)
        (prun_sound hR (.prim (.coreOp 0x15)) (σ := (mb s.machine.memory, [if c = 0 then 1 else 0, v1])) rfl)))
      (hoare_ex fun z => ?_)
    obtain ⟨r, hr⟩ := P3OrdinaryFetch.pcore_bin ctx.calldata (mb s.machine.memory) 0x16 (.inr rfl) z v1 []
    exact hoare_weaken (fun _ h => h) (fun t h => ⟨r, h⟩) (fun _ h => h)
      (prun_sound hR (.prim (.coreOp 0x16)) (σ := (mb s.machine.memory, [r])) hr)
  refine hoare_seq (require_any hR hRev hc) ?_
  -- the points
  refine hoare_seq (M := fun t => ∃ G, Line s.world G [] t ∧ Pts u (v.take 22) g G)
    (hoare_weaken (fun _ h => h) (fun t ⟨G, ht, hpts, hg2, _, _⟩ => ⟨G, ht, ?_⟩) (fun _ h => h)
      (P3RoundInputs.readPoints_spec hR hE hfn hrank (table := 0x3800) (n := 46) (u := 0x400)
        (xs := fun i => (u ++ v ++ [g]).getD i zero) (F0 := mb s.machine.memory)
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
        (fun i hi => hcd.1 i (by rw [hlen]; exact hi)))) ?_
  rotate_left
  · refine ⟨fun e he => ?_, fun e he => ?_, ?_, ?_⟩
    · rw [hpts e (by omega), getD_u u v g hu e he]
    · have := hpts (22 + e) (by omega)
      rwa [show 0x400 + 32 * (22 + e) = 0x6c0 + 32 * e by omega, getD_v u v g hu hv e he] at this
    · have := hpts 45 (by decide)
      rwa [getD_g u v g hu hv] at this
    · rw [show (0x9c0 : Nat) = 0x400 + 32 * 46 from rfl, hg2]
      show rep (mul ((u ++ v ++ [g]).getD 45 zero) ((u ++ v ++ [g]).getD 45 zero)) = _
      rw [getD_g u v g hu hv]
  -- the stages and the return
  refine hoare_lift fun G hP => hoare_seq (evaluate_spec hR hE hfn hrank hu (by simp [hv]) hP)
    (hoare_lift fun G' ⟨hc, hm⟩ => ?_)
  refine hoare_weaken (fun _ h => h) (fun _ h => h) (fun o h => ?_) (return_two G' 0xac0 0xc40)
  rw [show (0xac0 : Nat) % 2 ^ 256 = 0xac0 from rfl, show (0xc40 : Nat) % 2 ^ 256 = 0xc40 from rfl,
    val_upd_apart _ _ (word_length _) (by decide), hc, hm] at h
  exact h

#assert_std_axioms evaluate_spec regular_spec

/-- **The S03 regular evaluator on the deployed bytes.** For the bytes `code` that
`EvmProg.compile` gives for `P3NativeRegular.prog` (what `P3LocalLink` deploys as `regular`), a
Jaune frame running `code` from the first byte on an empty stack, with the call data laid out as
`Calldata`, returns exactly `regularOut u v g` if it returns normally: the packed words of
`krConstClosed s03Cells` and `krMatrixClosed s03Cells` at the call data's point, the round gates'
shares of the S03 closing values (`P3S03Rounds.close_closed`). -/
theorem regular_frame (u v : List F) (g : F) (pub : List (BitVec 64)) (hu : u.length = 22) (hv : v.length = 23)
    (hcd : P3OrdinaryEvm.Calldata ctx.calldata (u ++ v ++ [g]) pub) (code : ByteArray)
    (hc : P3NativeRegular.prog.compile = .ok code) (hCode : ctx.code = code) (s : Frame.State)
    (hEmpty : s.machine.stack = []) :
    Returns (regularOut u v g) (Frame.run ⟨0, ctx, s⟩) :=
  Tactics.hoare_to_jaune_run hc hCode (P3OrdinaryEvm.returns_obs _) (fun _ h => h.elim)
    (regular_spec u v g pub hu hv hcd) s hEmpty hEmpty

#assert_std_axioms regular_frame

end Prog

end Dreggference.Evm.P3RegularS03Run
