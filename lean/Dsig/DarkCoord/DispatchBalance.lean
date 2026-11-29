import Dsig.DarkCoord.R1csGadgets
import Dsig.DarkCoord.R1csCircuit

/-! # `Dsig.DarkCoord.DispatchBalance` — the dark-dispatch aggregate balance relation

The relation `Balance` of `crates/dsig-dark-coord/src/dark_dispatch.rs`, as a Lean generator
`balanceR n` over `n` provider ports, and what a satisfying assignment means
(`balanceR_sound`, `BalanceSpec`).

Public wires (`balancePublicIds n`, values supplied by the loader in this order):
* `0..3`: the `u32` limbs `(lo, hi)` of `epoch[0]`, `epoch[1]`;
* `4..9`: the public demand per (period, bus) cell, `k = 2 t + bus`;
* `10`: the public gap cap (`epsilon + revenue - n · T · SHIFT` as a field element);
* `11 + 6 i + l`: limb `l` of the expected port digest of provider `i`.

Per provider `i`, the private opening of its port: six 3-bit injection cells, the 14 high bits of
the packed injection word, a 16-bit cost, a 23-bit lower bound and four salt words as eight limbs.
The rows seal the port words `(packed, cost, lower, salt…)` under header
`(PORT_TAG, epoch[0], epoch[1], i)` and equate the six digest limbs with the public ones; after all
providers, each cell sum equals the public demand and `gap - (Σ cost - Σ lower)` is a 52-bit value.

`balanceR_sound`: every satisfying assignment has openings with these properties. The
`hi` limb of each packed port word is the constant `0` (the words are below `2^32`), which the
Rust relation enforced with three extra wires per port.
-/

namespace Dsig.DarkCoord.Dispatch

open Dsig.Piop
open Dsig.DarkCoord
open Dsig.DarkCoord.R1csBuilder
open Dsig.Emit

set_option autoImplicit false

def portTag : Nat := 0x554302

/-! ## 1. The generator -/

/-- `Σ_j 8^j c_j` over the recompositions of the cells (Horner form). -/
def packCells : List (List R1csLin × R1csLin) → R1csLin
  | [] => R1csLin.zero
  | c :: cs => linAdd c.2 (linScale (Fp61.ofNat 8) (packCells cs))

/-- `k` cells of three bits each. -/
def cellsR : Nat → TB → List (List R1csLin × R1csLin) × TB
  | 0, b => ([], b)
  | k + 1, b =>
    let u := unpackBits 3 b
    let r := cellsR k u.2
    (u.1 :: r.1, r.2)

/-- The header limb pairs `(PORT_TAG, epoch[0], epoch[1], slot)`. -/
def portHeaderR (epoch : List R1csLin) (slot : Nat) : List (R1csLin × R1csLin) :=
  [(R1csLin.constNat portTag, R1csLin.zero),
   (epoch.getD 0 R1csLin.zero, epoch.getD 1 R1csLin.zero),
   (epoch.getD 2 R1csLin.zero, epoch.getD 3 R1csLin.zero),
   (R1csLin.constNat slot, R1csLin.zero)]

/-- Eight salt limbs as four limb pairs. -/
def saltPairs : List R1csLin → List (R1csLin × R1csLin)
  | a :: b :: rest => (a, b) :: saltPairs rest
  | _ => []

/-- One provider port: its opening, its seal, and the eight running sums (six cells, cost,
    lower) advanced by its values. -/
def portR (epoch : List R1csLin) (slot : Nat) (digest : List R1csLin) (accs : List R1csLin)
    (b : TB) : List R1csLin × TB :=
  let cells := cellsR 6 b
  let rem := unpackBits 14 cells.2
  let cost := unpackBits 16 rem.2
  let lower := unpackBits 23 cost.2
  let salts := allocBases 8 lower.2
  let packed := linAdd (packCells cells.1) (linScale (Fp61.ofNat (2 ^ 18)) rem.1.2)
  let body := [(packed, R1csLin.zero), (cost.1.2, R1csLin.zero), (lower.1.2, R1csLin.zero)] ++
    saltPairs salts.1
  let sealed := sealWordsR (portHeaderR epoch slot) body digest salts.2
  let adds := cells.1.map (·.2) ++ [cost.1.2, lower.1.2]
  ((List.range 8).map fun k => linAdd (Guardrail.at_ linOps accs k) (Guardrail.at_ linOps adds k),
   sealed)

def epochWires : List R1csLin := (List.range 4).map R1csLin.wire

def digestWires (i : Nat) : List R1csLin := (List.range 6).map fun l => R1csLin.wire (11 + 6 * i + l)

/-- The ports of the providers in `slots`. -/
def portsR : List Nat → List R1csLin → TB → List R1csLin × TB
  | [], accs, b => (accs, b)
  | i :: is, accs, b =>
    let r := portR epochWires i (digestWires i) accs b
    portsR is r.1 r.2

/-- The six demand equations and the gap range check. -/
def balanceTailR (accs : List R1csLin) (b : TB) : TB :=
  let b := (List.range 6).foldl (fun b k =>
    linEq (Guardrail.at_ linOps accs k) (R1csLin.wire (4 + k)) b) b
  let slack := unpackBits 52 b
  linEq (linSub (R1csLin.wire 10)
    (linSub (Guardrail.at_ linOps accs 6) (Guardrail.at_ linOps accs 7))) slack.1.2 slack.2

def balanceNumPublic (n : Nat) : Nat := 11 + 6 * n

/-- The balance relation over `n` providers. -/
def balanceB (n : Nat) : TB :=
  let pub := allocBases (balanceNumPublic n) TB.empty
  let ports := portsR (List.range n) ((List.range 8).map fun _ => R1csLin.zero) pub.2
  balanceTailR ports.1 ports.2

def balancePublicIds (n : Nat) : List Nat := List.range (balanceNumPublic n)

def balanceCircuit (n : Nat) : R1csCircuit :=
  { name := "dark-dispatch/balance/v1".toByteArray.data.toList
    tape := finish (balanceB n) 0 n
    publicIds := balancePublicIds n }

/-! ## 2. What a satisfying assignment means -/

/-- The private opening of one provider port. -/
structure PortOpen where
  cells : List Nat
  rem : Nat
  cost : Nat
  lower : Nat
  salts : List Nat

def hornerNat (base : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => c + base * hornerNat base cs

/-- The packed injection word: six 3-bit cells, then the high bits from bit 18. -/
def PortOpen.packed (o : PortOpen) : Nat := hornerNat 8 o.cells + 2 ^ 18 * o.rem

def saltPairsNat : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: saltPairsNat rest
  | _ => []

/-- The sealed port words: `(packed, cost, lower, salt[0..4])`, high limbs `0` for the first
    three. -/
def PortOpen.body (o : PortOpen) : List (Nat × Nat) :=
  [(o.packed, 0), (o.cost, 0), (o.lower, 0)] ++ saltPairsNat o.salts

/-- The header words `(PORT_TAG, epoch[0], epoch[1], slot)` as limb pairs (`slot` as a residue). -/
def portHeaderNat (epoch : List Nat) (slot : Nat) : List (Nat × Nat) :=
  [(portTag, 0), (epoch.getD 0 0, epoch.getD 1 0), (epoch.getD 2 0, epoch.getD 3 0),
   (slot % p61, 0)]

/-- The opening is in range and seals to the public digest limbs of provider `i`. -/
def PortOk (w : Nat → Fp61) (i : Nat) (o : PortOpen) : Prop :=
  o.cells.length = 6 ∧ (∀ c ∈ o.cells, c < 8) ∧ o.rem < 2 ^ 14 ∧ o.cost < 2 ^ 16 ∧
  o.lower < 2 ^ 23 ∧ o.salts.length = 8 ∧
  ∀ l < 6, (w (11 + 6 * i + l)).val =
    Guardrail.at_ Guardrail.natOps
      (sealWordsNat (portHeaderNat ((List.range 4).map fun k => (w k).val) i) o.body) l

/-- The eight values a port adds to the running sums. -/
def PortOpen.adds (o : PortOpen) : List Nat := o.cells ++ [o.cost, o.lower]

def sumAt (opens : List PortOpen) (k : Nat) : Nat := (opens.map fun o => o.adds.getD k 0).sum

/-- **The balance statement.** There are openings of the `n` ports, each in range and sealing to
    its public digest, whose injection cells sum to the public demand, and such that
    `gap - (Σ cost - Σ lower)` is below `2^52`. -/
def BalanceSpec (n : Nat) (w : Nat → Fp61) : Prop :=
  ∃ opens : List PortOpen, opens.length = n ∧
    (∀ (i : Nat) (o : PortOpen), opens[i]? = some o → PortOk w i o) ∧
    (∀ k < 6, w (4 + k) = Fp61.ofNat (sumAt opens k)) ∧
    ∃ slack < 2 ^ 52, CommRingOps.sub (w 10)
      (CommRingOps.sub (Fp61.ofNat (sumAt opens 6)) (Fp61.ofNat (sumAt opens 7))) =
        Fp61.ofNat slack

/-! ## 3. Soundness -/

theorem keeps_cellsR : ∀ (k : Nat) (b : TB), Keeps b (cellsR k b).2
  | 0, b => Keeps.refl b
  | k + 1, b => (keeps_unpackBits 3 b).trans (keeps_cellsR k _)

theorem cellsR_sound {w : Nat → Fp61} :
    ∀ (k : Nat) (b : TB), Holds w (cellsR k b).2 →
      (cellsR k b).1.length = k ∧
      ∀ c ∈ (cellsR k b).1, bitsNat w c.1 < 8 ∧
        evalR1csLin c.2 w = Fp61.ofNat (bitsNat w c.1)
  | 0, _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | k + 1, b, h => by
    obtain ⟨hl, hc⟩ := cellsR_sound k (unpackBits 3 b).2 h
    have hU := unpackBits_sound (Holds.of_keeps (keeps_cellsR k _) h)
    refine ⟨by simp only [cellsR, List.length_cons, hl], ?_⟩
    intro c hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨hU.2.2.1, hU.2.2.2⟩
    · exact hc c hm'

theorem evalR1csLin_packCells {w : Nat → Fp61} :
    ∀ cs : List (List R1csLin × R1csLin),
      (∀ c ∈ cs, evalR1csLin c.2 w = Fp61.ofNat (bitsNat w c.1)) →
      evalR1csLin (packCells cs) w = Fp61.ofNat (hornerNat 8 (cs.map fun c => bitsNat w c.1))
  | [], _ => evalR1csLin_zero w
  | c :: cs, h => by
    simp only [packCells, List.map, hornerNat, evalR1csLin_linAdd, evalR1csLin_linScale,
      h c List.mem_cons_self, evalR1csLin_packCells cs (fun d hd => h d (List.mem_cons_of_mem c hd))]
    apply Fp61.ext
    simp only [CommRingOps.add, CommRingOps.mul, Fp61.add_val, Fp61.mul_val, Fp61.ofNat]
    rw [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_add_mod]

theorem hornerNat_lt8 : ∀ cs : List Nat, (∀ c ∈ cs, c < 8) → hornerNat 8 cs < 8 ^ cs.length
  | [], _ => by simp [hornerNat]
  | c :: cs, h => by
    have h1 := h c List.mem_cons_self
    have h2 := hornerNat_lt8 cs (fun d hd => h d (List.mem_cons_of_mem c hd))
    simp only [hornerNat, List.length_cons, Nat.pow_succ]
    have : 8 * hornerNat 8 cs + 8 ≤ 8 * 8 ^ cs.length := by omega
    rw [Nat.mul_comm (8 ^ cs.length) 8]
    omega

theorem saltPairs_map (f : R1csLin → Nat) :
    ∀ l : List R1csLin, (saltPairs l).map (fun p => (f p.1, f p.2)) = saltPairsNat (l.map f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [saltPairs, saltPairsNat, List.map, saltPairs_map f rest]

theorem keeps_portR (epoch : List R1csLin) (slot : Nat) (digest accs : List R1csLin) (b : TB) :
    Keeps b (portR epoch slot digest accs b).2 :=
  (keeps_cellsR 6 b).trans ((keeps_unpackBits 14 _).trans ((keeps_unpackBits 16 _).trans
    ((keeps_unpackBits 23 _).trans ((keeps_allocBases_ 8 _).trans (keeps_sealWordsR _ _ _ _)))))
where
  keeps_allocBases_ : ∀ (n : Nat) (b : TB), Keeps b (allocBases n b).2
    | 0, b => Keeps.refl b
    | n + 1, b => (keeps_allocBase b).trans (keeps_allocBases_ n _)

theorem allocBases_length : ∀ (n : Nat) (b : TB), (allocBases n b).1.length = n
  | 0, _ => rfl
  | n + 1, b => by simp only [allocBases, List.length_cons, allocBases_length n]

/-- What `unpackBits_sound` gives, as one predicate on the result. -/
def UnpackOk (w : Nat → Fp61) (n : Nat) (r : List R1csLin × R1csLin) : Prop :=
  r.1.length = n ∧ (∀ x ∈ r.1, IsBit w x) ∧ bitsNat w r.1 < 2 ^ n ∧
    evalR1csLin r.2 w = Fp61.ofNat (bitsNat w r.1)

theorem portHeader_eval (w : Nat → Fp61) (slot : Nat) :
    (portHeaderR epochWires slot).map (fun p => ((evalR1csLin p.1 w).val, (evalR1csLin p.2 w).val)) =
      portHeaderNat ((List.range 4).map fun k => (w k).val) slot := by
  have hT : (Fp61.ofNat portTag).val = portTag := by decide
  have h0 : (Fp61.ofNat 0).val = 0 := rfl
  simp only [portHeaderR, portHeaderNat, epochWires, List.map, evalR1csLin_constNat,
    evalR1csLin_zero, hT, h0, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.getD_cons_zero, List.getD_cons_succ, evalR1csLin_wire]
  rfl

/-- One port: an opening exists, it is in range and seals to `digest`, and the sums advance by
    its values. -/
theorem portR_sound {w : Nat → Fp61} (slot : Nat) (accs : List R1csLin) (b : TB)
    (h : Holds w (portR epochWires slot (digestWires slot) accs b).2) :
    ∃ o : PortOpen, PortOk w slot o ∧
      ∀ k < 8, evalR1csLin (Guardrail.at_ linOps (portR epochWires slot (digestWires slot) accs b).1 k) w =
        CommRingOps.add (evalR1csLin (Guardrail.at_ linOps accs k) w) (Fp61.ofNat (o.adds.getD k 0)) := by
  let cells := cellsR 6 b
  let rem := unpackBits 14 cells.2
  let cost := unpackBits 16 rem.2
  let lower := unpackBits 23 cost.2
  let salts := allocBases 8 lower.2
  let packed := linAdd (packCells cells.1) (linScale (Fp61.ofNat (2 ^ 18)) rem.1.2)
  let body := [(packed, R1csLin.zero), (cost.1.2, R1csLin.zero), (lower.1.2, R1csLin.zero)] ++
    saltPairs salts.1
  let adds := cells.1.map (·.2) ++ [cost.1.2, lower.1.2]
  have hSeal : Holds w (sealWordsR (portHeaderR epochWires slot) body (digestWires slot) salts.2) := h
  have hS : Holds w salts.2 := Holds.of_keeps (keeps_sealWordsR _ _ _ _) hSeal
  have hL : Holds w lower.2 := Holds.of_keeps (keeps_portR.keeps_allocBases_ 8 _) hS
  have hCo : Holds w cost.2 := Holds.of_keeps (keeps_unpackBits 23 _) hL
  have hR : Holds w rem.2 := Holds.of_keeps (keeps_unpackBits 16 _) hCo
  have hC : Holds w cells.2 := Holds.of_keeps (keeps_unpackBits 14 _) hR
  have hCs : cells.1.length = 6 ∧ ∀ c ∈ cells.1, bitsNat w c.1 < 8 ∧
      evalR1csLin c.2 w = Fp61.ofNat (bitsNat w c.1) := cellsR_sound 6 b hC
  have hRu : UnpackOk w 14 rem.1 := unpackBits_sound hR
  have hCu : UnpackOk w 16 cost.1 := unpackBits_sound hCo
  have hLu : UnpackOk w 23 lower.1 := unpackBits_sound hL
  let o : PortOpen :=
    { cells := cells.1.map fun c => bitsNat w c.1
      rem := bitsNat w rem.1.1
      cost := bitsNat w cost.1.1
      lower := bitsNat w lower.1.1
      salts := salts.1.map fun x => (evalR1csLin x w).val }
  have hCells8 : ∀ c ∈ o.cells, c < 8 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact (hCs.2 d hd).1
  have hPk : evalR1csLin packed w = Fp61.ofNat o.packed := by
    show evalR1csLin (linAdd (packCells cells.1) (linScale (Fp61.ofNat (2 ^ 18)) rem.1.2)) w = _
    rw [evalR1csLin_linAdd, evalR1csLin_linScale,
      evalR1csLin_packCells cells.1 (fun c hc => (hCs.2 c hc).2), hRu.2.2.2]
    apply Fp61.ext
    simp only [PortOpen.packed, o, CommRingOps.add, CommRingOps.mul, Fp61.add_val, Fp61.mul_val,
      Fp61.ofNat]
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.add_mod_mod, Nat.mod_add_mod]
  have hCellsLen : o.cells.length = 6 := by simp only [o, List.length_map, hCs.1]
  have hHorn := hornerNat_lt8 o.cells hCells8
  rw [hCellsLen] at hHorn
  have hPkLt : o.packed < p61 := by
    have h1 : hornerNat 8 o.cells < 262144 := by simpa using hHorn
    have h2 : o.rem < 16384 := by simpa using hRu.2.2.1
    simp only [PortOpen.packed, p61_val]
    omega
  have hCoLt : o.cost < p61 := by
    have := hCu.2.2.1; show bitsNat w cost.1.1 < p61; rw [p61_val]; omega
  have hLoLt : o.lower < p61 := by
    have := hLu.2.2.1; show bitsNat w lower.1.1 < p61; rw [p61_val]; omega
  refine ⟨o, ⟨hCellsLen, hCells8, hRu.2.2.1, hCu.2.2.1, hLu.2.2.1,
    by simp only [o, List.length_map]; exact allocBases_length 8 _, ?_⟩, ?_⟩
  · intro l hl
    have hSnd := sealWordsR_sound (w := w) (portHeaderR epochWires slot) body (digestWires slot)
      salts.2 hSeal l hl
    have hDig : Guardrail.at_ linOps (digestWires slot) l = R1csLin.wire (11 + 6 * slot + l) := by
      simp only [digestWires, Guardrail.at_, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hl, Option.map_some, Option.getD_some]
    rw [hDig, evalR1csLin_wire] at hSnd
    have h0 : (evalR1csLin R1csLin.zero w).val = 0 := by rw [evalR1csLin_zero]; rfl
    have hBd : body.map (fun p => ((evalR1csLin p.1 w).val, (evalR1csLin p.2 w).val)) = o.body := by
      show ([(packed, R1csLin.zero), (cost.1.2, R1csLin.zero), (lower.1.2, R1csLin.zero)] ++
        saltPairs salts.1).map _ = _
      rw [List.map_append, saltPairs_map (fun x => (evalR1csLin x w).val)]
      simp only [List.map, hPk, h0, ofNat_val_of_lt hPkLt, hCu.2.2.2, hLu.2.2.2]
      rw [ofNat_val_of_lt hCoLt, ofNat_val_of_lt hLoLt]
      rfl
    rw [hSnd, portHeader_eval, hBd]
  · intro k hk
    have hOut : (portR epochWires slot (digestWires slot) accs b).1 =
        (List.range 8).map fun k => linAdd (Guardrail.at_ linOps accs k) (Guardrail.at_ linOps adds k) := rfl
    have hAt : Guardrail.at_ linOps ((List.range 8).map fun k =>
        linAdd (Guardrail.at_ linOps accs k) (Guardrail.at_ linOps adds k)) k =
        linAdd (Guardrail.at_ linOps accs k) (Guardrail.at_ linOps adds k) := by
      simp only [Guardrail.at_, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hk, Option.map_some, Option.getD_some]
    have hAddsEv : adds.map (fun l => evalR1csLin l w) = o.adds.map Fp61.ofNat := by
      show (cells.1.map (·.2) ++ [cost.1.2, lower.1.2]).map _ = _
      simp only [List.map_append, List.map_map, PortOpen.adds, o, List.map, hCu.2.2.2, hLu.2.2.2]
      congr 1
      apply List.map_congr_left
      intro c hc
      exact (hCs.2 c hc).2
    have hE : evalR1csLin (Guardrail.at_ linOps adds k) w = Fp61.ofNat (o.adds.getD k 0) := by
      rw [← at_map_of_zero (O := linOps) (O' := fpOps) (f := fun l => evalR1csLin l w)
        (evalR1csLin_zero w) adds k, hAddsEv,
        at_map_of_zero (O := Guardrail.natOps) (O' := fpOps) (f := Fp61.ofNat) rfl o.adds k]
      rfl
    rw [hOut, hAt, evalR1csLin_linAdd, hE]

theorem keeps_portsR : ∀ (is : List Nat) (accs : List R1csLin) (b : TB), Keeps b (portsR is accs b).2
  | [], _, b => Keeps.refl b
  | _ :: is, _, b => (keeps_portR _ _ _ _ b).trans (keeps_portsR is _ _)

theorem portsR_sound {w : Nat → Fp61} :
    ∀ (is : List Nat) (accs : List R1csLin) (b : TB), Holds w (portsR is accs b).2 →
      ∃ opens : List PortOpen, opens.length = is.length ∧
        (∀ (j : Nat) (o : PortOpen), opens[j]? = some o → PortOk w (is.getD j 0) o) ∧
        ∀ k < 8, evalR1csLin (Guardrail.at_ linOps (portsR is accs b).1 k) w =
          CommRingOps.add (evalR1csLin (Guardrail.at_ linOps accs k) w) (Fp61.ofNat (sumAt opens k))
  | [], accs, b, _ => by
    refine ⟨[], rfl, fun _ _ h => by simp at h, fun k _ => ?_⟩
    simp only [portsR, sumAt, List.map, List.sum_nil]
    rw [show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl, LawfulCommRing.add_zero]
  | i :: is, accs, b, h => by
    let r := portR epochWires i (digestWires i) accs b
    have hRest : Holds w (portsR is r.1 r.2).2 := h
    obtain ⟨opens, hLen, hOk, hSum⟩ := portsR_sound is r.1 r.2 hRest
    obtain ⟨o, hO, hAdd⟩ := portR_sound i accs b (Holds.of_keeps (keeps_portsR is _ _) hRest)
    refine ⟨o :: opens, by simp only [List.length_cons, hLen], ?_, ?_⟩
    · intro j o' hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        exact hO
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        exact hOk j o' hj
    · intro k hk
      show evalR1csLin (Guardrail.at_ linOps (portsR is r.1 r.2).1 k) w = _
      rw [hSum k hk, hAdd k hk, LawfulCommRing.add_assoc, ← Fp61.ofNat_add_ring]
      simp only [sumAt, List.map_cons, List.sum_cons]

theorem keeps_linEqsFold (f g : Nat → R1csLin) :
    ∀ (ls : List Nat) (b : TB), Keeps b (ls.foldl (fun b k => linEq (f k) (g k) b) b)
  | [], b => Keeps.refl b
  | _ :: ls, b => (keeps_linEq _ _ b).trans (keeps_linEqsFold f g ls _)

theorem linEqsFold_sound {w : Nat → Fp61} (f g : Nat → R1csLin) :
    ∀ (ls : List Nat) (b : TB), Holds w (ls.foldl (fun b k => linEq (f k) (g k) b) b) →
      ∀ k ∈ ls, evalR1csLin (f k) w = evalR1csLin (g k) w
  | [], _, _ => fun _ h => nomatch h
  | l :: ls, b, hH => by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact linEq_sound (Holds.of_keeps (keeps_linEqsFold f g ls _) hH)
    · exact linEqsFold_sound f g ls _ hH k hk'

theorem at_zeros (k : Nat) :
    Guardrail.at_ linOps ((List.range 8).map fun _ => R1csLin.zero) k = R1csLin.zero := by
  simp only [Guardrail.at_, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (List.range 8)[k]? <;> rfl

theorem getD_range {n j : Nat} (h : j < n) : (List.range n).getD j 0 = j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range h, Option.getD_some]

/-- **Soundness of the balance tape**: every assignment satisfying `balanceCircuit n` satisfies
    `BalanceSpec n`. -/
theorem balanceR_sound (n : Nat) (w : Nat → Fp61)
    (h : evalR1csTape (balanceCircuit n).tape w = true) : BalanceSpec n w := by
  have hH : Holds w (balanceB n) := holds_of_finish h
  let pub := allocBases (balanceNumPublic n) TB.empty
  let ports := portsR (List.range n) ((List.range 8).map fun _ => R1csLin.zero) pub.2
  let eqs := (List.range 6).foldl (fun b k =>
    linEq (Guardrail.at_ linOps ports.1 k) (R1csLin.wire (4 + k)) b) ports.2
  let slack := unpackBits 52 eqs
  have hTail : Holds w (linEq (linSub (R1csLin.wire 10)
      (linSub (Guardrail.at_ linOps ports.1 6) (Guardrail.at_ linOps ports.1 7))) slack.1.2 slack.2) :=
    hH
  have hSl : Holds w slack.2 := Holds.of_keeps (keeps_linEq _ _ _) hTail
  have hEqs : Holds w eqs := Holds.of_keeps (keeps_unpackBits 52 _) hSl
  have hPorts : Holds w ports.2 := Holds.of_keeps (keeps_linEqsFold _ _ _ _) hEqs
  obtain ⟨opens, hLen, hOk, hSum⟩ := portsR_sound (List.range n) _ pub.2 hPorts
  have hFin : ∀ k < 8, evalR1csLin (Guardrail.at_ linOps ports.1 k) w =
      Fp61.ofNat (sumAt opens k) := by
    intro k hk
    rw [hSum k hk, at_zeros, evalR1csLin_zero,
      show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl, LawfulCommRing.zero_add]
  have hU : UnpackOk w 52 slack.1 := unpackBits_sound hSl
  have hGap := linEq_sound hTail
  refine ⟨opens, by rw [hLen, List.length_range], ?_, ?_, ?_⟩
  · intro i o hi
    have hiLt : i < n := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      rw [hLen, List.length_range] at this
      exact this
    have := hOk i o hi
    rwa [getD_range hiLt] at this
  · intro k hk
    have hE := linEqsFold_sound (w := w) (fun k => Guardrail.at_ linOps ports.1 k)
      (fun k => R1csLin.wire (4 + k)) (List.range 6) ports.2 hEqs k (List.mem_range.mpr hk)
    simp only [evalR1csLin_wire] at hE
    rw [← hE, hFin k (by omega)]
  · refine ⟨bitsNat w slack.1.1, hU.2.2.1, ?_⟩
    rw [evalR1csLin_linSub, evalR1csLin_wire, evalR1csLin_linSub, hFin 6 (by decide),
      hFin 7 (by decide), hU.2.2.2] at hGap
    exact hGap

end Dsig.DarkCoord.Dispatch
