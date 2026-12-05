import Dsig.DarkCoord.R1csGadgets
import Dsig.DarkCoord.R1csCircuit
import Dsig.DarkCoord.R1csSubst

/-! # `Dsig.DarkCoord.DispatchBalance` — the dark-dispatch aggregate balance relation

The relation `Balance` of `crates/dsig-dark-coord/src/dark_dispatch.rs`, as a Lean generator
`balanceR n` over `n` provider ports, and what a satisfying assignment means
(`balanceR_sound`, `BalanceSpec`; `balanceInst_sound` for the tape the loader proves against, the
template with its parameters fixed to `BalanceStmt.params`).

Parameters (the first `balanceNumParams n` wires; the loader fixes them to the statement's
values with `R1csSubst.instTape`):
* `0..5`: the public demand per (period, bus) cell, `k = 2 t + bus`;
* `6`: the public gap cap (`epsilon + revenue - n · T · SHIFT` as a field element);
* `7 + 6 i + l`: limb `l` of the expected port digest of provider `i`;
* `7 + 6 n + 16 i + j`: lane `j` of the permuted header state of provider `i`'s port seal
  (`PORT_TAG`, epoch, `i`; seven body words).

Per provider `i`, the private opening of its port: six 3-bit injection cells, the 14 high bits of
the packed injection word, a 16-bit cost, a 23-bit lower bound and four salt words as eight limbs.
The rows seal the port words `(packed, cost, lower, salt…)` from the header state of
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

/-- Eight salt limbs as four limb pairs. -/
def saltPairs : List R1csLin → List (R1csLin × R1csLin)
  | a :: b :: rest => (a, b) :: saltPairs rest
  | _ => []

/-- One provider port: its opening, its seal, and the eight running sums (six cells, cost,
    lower) advanced by its values. -/
def portR (state digest : List R1csLin) (accs : List R1csLin) (b : TB) : List R1csLin × TB :=
  let cells := cellsR 6 b
  let rem := unpackBits 14 cells.2
  let cost := unpackBits 16 rem.2
  let lower := unpackBits 23 cost.2
  let salts := allocBases 8 lower.2
  let packed := linAdd (packCells cells.1) (linScale (Fp61.ofNat (2 ^ 18)) rem.1.2)
  let body := [(packed, R1csLin.zero), (cost.1.2, R1csLin.zero), (lower.1.2, R1csLin.zero)] ++
    saltPairs salts.1
  let sealed := sealFromR state (pairsFlat body) digest salts.2
  let adds := cells.1.map (·.2) ++ [cost.1.2, lower.1.2]
  ((List.range 8).map fun k => linAdd (Guardrail.at_ linOps accs k) (Guardrail.at_ linOps adds k),
   sealed)

def digestWires (i : Nat) : List R1csLin := (List.range 6).map fun l => R1csLin.wire (7 + 6 * i + l)

/-- Wires `start .. start + n` as forms (parameter blocks). -/
def paramWires (start n : Nat) : List R1csLin := (List.range n).map fun l => R1csLin.wire (start + l)

/-- The header-state parameters of provider `i` of `n`. -/
def stateWires (n i : Nat) : List R1csLin := paramWires (7 + 6 * n + 16 * i) 16

/-- The ports of the providers in `slots`. -/
def portsR (n : Nat) : List Nat → List R1csLin → TB → List R1csLin × TB
  | [], accs, b => (accs, b)
  | i :: is, accs, b =>
    let r := portR (stateWires n i) (digestWires i) accs b
    portsR n is r.1 r.2

/-- The six demand equations and the gap range check. -/
def balanceTailR (accs : List R1csLin) (b : TB) : TB :=
  let b := (List.range 6).foldl (fun b k =>
    linEq (Guardrail.at_ linOps accs k) (R1csLin.wire k) b) b
  let slack := unpackBits 52 b
  linEq (linSub (R1csLin.wire 6)
    (linSub (Guardrail.at_ linOps accs 6) (Guardrail.at_ linOps accs 7))) slack.1.2 slack.2

def balanceNumParams (n : Nat) : Nat := 7 + 22 * n

/-- The balance relation over `n` providers. -/
def balanceB (n : Nat) : TB :=
  let pub := allocBases (balanceNumParams n) TB.empty
  let ports := portsR n (List.range n) ((List.range 8).map fun _ => R1csLin.zero) pub.2
  balanceTailR ports.1 ports.2

def balanceCircuit (n : Nat) : R1csCircuit :=
  { name := "dark-dispatch/balance/v1".toByteArray.data.toList
    tape := finish (balanceB n) 0 n
    numParams := balanceNumParams n }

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

/-- The opening is in range and seals, under the header of `epoch` and slot `i`, to the digest
    limbs of provider `i`. -/
def PortOk (w : Nat → Fp61) (epoch : List Nat) (i : Nat) (o : PortOpen) : Prop :=
  o.cells.length = 6 ∧ (∀ c ∈ o.cells, c < 8) ∧ o.rem < 2 ^ 14 ∧ o.cost < 2 ^ 16 ∧
  o.lower < 2 ^ 23 ∧ o.salts.length = 8 ∧
  ∀ l < 6, (w (7 + 6 * i + l)).val =
    Guardrail.at_ Guardrail.natOps (sealWordsNat (portHeaderNat epoch i) o.body) l

/-- The eight values a port adds to the running sums. -/
def PortOpen.adds (o : PortOpen) : List Nat := o.cells ++ [o.cost, o.lower]

def sumAt (opens : List PortOpen) (k : Nat) : Nat := (opens.map fun o => o.adds.getD k 0).sum

/-- **The balance statement.** There are openings of the `n` ports, each in range and sealing to
    its public digest, whose injection cells sum to the public demand, and such that
    `gap - (Σ cost - Σ lower)` is below `2^52`. -/
def BalanceSpec (n : Nat) (epoch : List Nat) (w : Nat → Fp61) : Prop :=
  ∃ opens : List PortOpen, opens.length = n ∧
    (∀ (i : Nat) (o : PortOpen), opens[i]? = some o → PortOk w epoch i o) ∧
    (∀ k < 6, w k = Fp61.ofNat (sumAt opens k)) ∧
    ∃ slack < 2 ^ 52, CommRingOps.sub (w 6)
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

theorem keeps_portR (state digest accs : List R1csLin) (b : TB) :
    Keeps b (portR state digest accs b).2 :=
  (keeps_cellsR 6 b).trans ((keeps_unpackBits 14 _).trans ((keeps_unpackBits 16 _).trans
    ((keeps_unpackBits 23 _).trans ((keeps_allocBases_ 8 _).trans (keeps_sealFromR _ _ _ _)))))
where
  keeps_allocBases_ : ∀ (n : Nat) (b : TB), Keeps b (allocBases n b).2
    | 0, b => Keeps.refl b
    | n + 1, b => (keeps_allocBase b).trans (keeps_allocBases_ n _)

theorem allocBases_length : ∀ (n : Nat) (b : TB), (allocBases n b).1.length = n
  | 0, _ => rfl
  | n + 1, b => by simp only [allocBases, List.length_cons, allocBases_length n]

theorem saltPairs_length : ∀ l : List R1csLin, (saltPairs l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [saltPairs]
  | _ :: _ :: rest => by
    simp only [saltPairs, List.length_cons, saltPairs_length rest]
    omega

/-- What `unpackBits_sound` gives, as one predicate on the result. -/
def UnpackOk (w : Nat → Fp61) (n : Nat) (r : List R1csLin × R1csLin) : Prop :=
  r.1.length = n ∧ (∀ x ∈ r.1, IsBit w x) ∧ bitsNat w r.1 < 2 ^ n ∧
    evalR1csLin r.2 w = Fp61.ofNat (bitsNat w r.1)

theorem paramWires_at {start n l : Nat} (hl : l < n) :
    Guardrail.at_ linOps (paramWires start n) l = R1csLin.wire (start + l) := by
  simp only [paramWires, Guardrail.at_, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hl, Option.map_some, Option.getD_some]

theorem stateOk_of_params {w : Nat → Fp61} {start : Nat} {H : List Nat} (hH : H.length = 16)
    (hLt : ∀ x ∈ H, x < p61)
    (hw : ∀ j < 16, w (start + j) = Fp61.ofNat (H.getD j 0)) :
    (paramWires start 16).map (fun x => (evalR1csLin x w).val) = H := by
  apply List.ext_getElem (by simp only [paramWires, List.length_map, List.length_range, hH])
  intro j h1 h2
  have hj : j < 16 := by rw [hH] at h2; exact h2
  simp only [paramWires, List.getElem_map, List.getElem_range, evalR1csLin_wire]
  rw [hw j hj]
  have hx : H.getD j 0 = H[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  rw [hx]
  exact ofNat_val_of_lt (hLt _ (List.getElem_mem h2))

theorem fullRounds_length {α : Type} (O : Guardrail.PermOps α) (tag : String) (rc : Nat → Nat → Nat) :
    ∀ (l : List Nat) (s : List α), l ≠ [] → (l.foldl (Guardrail.fullRound O tag rc) s).length = 16
  | [], _, h => absurd rfl h
  | [r], s, _ => by simp [Guardrail.fullRound, Guardrail.matExternal]
  | r :: r' :: rs, s, _ => by
    rw [List.foldl_cons]
    exact fullRounds_length O tag rc (r' :: rs) _ (List.cons_ne_nil _ _)

theorem permuteNat_length (s : List Nat) : (Guardrail.permuteNat s).length = 16 := by
  unfold Guardrail.permuteNat Guardrail.permute
  exact fullRounds_length _ _ _ _ _ (by decide)

theorem headerStateNat_length (hdr : List (Nat × Nat)) (len : Nat) :
    (headerStateNat hdr len).length = 16 := permuteNat_length _

/-- The header-state parameters of provider `i` hold the permuted header state of its port seal
    under `epoch`. -/
def StatesOk (w : Nat → Fp61) (n : Nat) (epoch : List Nat) (i : Nat) : Prop :=
  (stateWires n i).map (fun x => (evalR1csLin x w).val) = headerStateNat (portHeaderNat epoch i) 7

/-- One port: an opening exists, it is in range and seals to `digest`, and the sums advance by
    its values. -/
theorem portR_sound {w : Nat → Fp61} {n : Nat} {epoch : List Nat} (slot : Nat) (accs : List R1csLin)
    (b : TB) (hSt : StatesOk w n epoch slot)
    (h : Holds w (portR (stateWires n slot) (digestWires slot) accs b).2) :
    ∃ o : PortOpen, PortOk w epoch slot o ∧
      ∀ k < 8, evalR1csLin (Guardrail.at_ linOps (portR (stateWires n slot) (digestWires slot) accs b).1 k) w =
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
  have hSeal : Holds w (sealFromR (stateWires n slot) (pairsFlat body) (digestWires slot) salts.2) := h
  have hS : Holds w salts.2 := Holds.of_keeps (keeps_sealFromR _ _ _ _) hSeal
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
    have hBodyLen : body.length = 7 := by
      show ([(packed, R1csLin.zero), (cost.1.2, R1csLin.zero), (lower.1.2, R1csLin.zero)] ++
        saltPairs salts.1).length = 7
      rw [List.length_append, saltPairs_length, allocBases_length]; rfl
    have hSnd := sealFromR_words (w := w) (stateWires n slot) (portHeaderNat epoch slot) body
      (digestWires slot) salts.2 (by rw [hBodyLen]; exact hSt) hSeal l hl
    have hDig : Guardrail.at_ linOps (digestWires slot) l = R1csLin.wire (7 + 6 * slot + l) := by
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
    rw [hSnd, hBd]
  · intro k hk
    have hOut : (portR (stateWires n slot) (digestWires slot) accs b).1 =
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

theorem keeps_portsR (n : Nat) : ∀ (is : List Nat) (accs : List R1csLin) (b : TB),
    Keeps b (portsR n is accs b).2
  | [], _, b => Keeps.refl b
  | _ :: is, _, b => (keeps_portR _ _ _ b).trans (keeps_portsR n is _ _)

theorem portsR_sound {w : Nat → Fp61} {n : Nat} {epoch : List Nat} :
    ∀ (is : List Nat) (accs : List R1csLin) (b : TB), (∀ i ∈ is, StatesOk w n epoch i) →
      Holds w (portsR n is accs b).2 →
      ∃ opens : List PortOpen, opens.length = is.length ∧
        (∀ (j : Nat) (o : PortOpen), opens[j]? = some o → PortOk w epoch (is.getD j 0) o) ∧
        ∀ k < 8, evalR1csLin (Guardrail.at_ linOps (portsR n is accs b).1 k) w =
          CommRingOps.add (evalR1csLin (Guardrail.at_ linOps accs k) w) (Fp61.ofNat (sumAt opens k))
  | [], accs, b, _, _ => by
    refine ⟨[], rfl, fun _ _ h => by simp at h, fun k _ => ?_⟩
    simp only [portsR, sumAt, List.map, List.sum_nil]
    rw [show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl, LawfulCommRing.add_zero]
  | i :: is, accs, b, hSt, h => by
    let r := portR (stateWires n i) (digestWires i) accs b
    have hRest : Holds w (portsR n is r.1 r.2).2 := h
    obtain ⟨opens, hLen, hOk, hSum⟩ :=
      portsR_sound is r.1 r.2 (fun j hj => hSt j (List.mem_cons_of_mem i hj)) hRest
    obtain ⟨o, hO, hAdd⟩ := portR_sound i accs b (hSt i (List.mem_cons_self ..))
      (Holds.of_keeps (keeps_portsR n is _ _) hRest)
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
      show evalR1csLin (Guardrail.at_ linOps (portsR n is r.1 r.2).1 k) w = _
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
theorem balanceR_sound (n : Nat) (epoch : List Nat) (w : Nat → Fp61)
    (hSt : ∀ i < n, StatesOk w n epoch i)
    (h : evalR1csTape (balanceCircuit n).tape w = true) : BalanceSpec n epoch w := by
  have hH : Holds w (balanceB n) := holds_of_finish h
  let pub := allocBases (balanceNumParams n) TB.empty
  let ports := portsR n (List.range n) ((List.range 8).map fun _ => R1csLin.zero) pub.2
  let eqs := (List.range 6).foldl (fun b k =>
    linEq (Guardrail.at_ linOps ports.1 k) (R1csLin.wire k) b) ports.2
  let slack := unpackBits 52 eqs
  have hTail : Holds w (linEq (linSub (R1csLin.wire 6)
      (linSub (Guardrail.at_ linOps ports.1 6) (Guardrail.at_ linOps ports.1 7))) slack.1.2 slack.2) :=
    hH
  have hSl : Holds w slack.2 := Holds.of_keeps (keeps_linEq _ _ _) hTail
  have hEqs : Holds w eqs := Holds.of_keeps (keeps_unpackBits 52 _) hSl
  have hPorts : Holds w ports.2 := Holds.of_keeps (keeps_linEqsFold _ _ _ _) hEqs
  obtain ⟨opens, hLen, hOk, hSum⟩ := portsR_sound (List.range n) _ pub.2
    (fun i hi => hSt i (List.mem_range.mp hi)) hPorts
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
      (fun k => R1csLin.wire k) (List.range 6) ports.2 hEqs k (List.mem_range.mpr hk)
    simp only [evalR1csLin_wire] at hE
    rw [← hE, hFin k (by omega)]
  · refine ⟨bitsNat w slack.1.1, hU.2.2.1, ?_⟩
    rw [evalR1csLin_linSub, evalR1csLin_wire, evalR1csLin_linSub, hFin 6 (by decide),
      hFin 7 (by decide), hU.2.2.2] at hGap
    exact hGap

/-! ## 3. The instantiated circuit -/

/-- A balance statement over `n` providers: the epoch as four `u32` limbs, the demand per cell
    `k = 2 t + bus`, the gap cap as a field element, and the six limbs of each port digest. -/
structure BalanceStmt where
  epoch : List Nat
  demand : List Nat
  gap : Fp61
  digests : List (List Nat)

/-- The parameter values the loader fixes (`balanceCircuit n`'s parameter layout). -/
def BalanceStmt.params (s : BalanceStmt) (n : Nat) : List Fp61 :=
  s.demand.map Fp61.ofNat ++ [s.gap] ++ s.digests.flatMap (List.map Fp61.ofNat) ++
    (List.range n).flatMap fun i => (headerStateNat (portHeaderNat s.epoch i) 7).map Fp61.ofNat

def BalanceStmt.WF (s : BalanceStmt) (n : Nat) : Prop :=
  s.epoch.length = 4 ∧ (∀ x ∈ s.epoch, x < 2 ^ 32) ∧ s.demand.length = 6 ∧ (∀ x ∈ s.demand, x < p61) ∧
  s.digests.length = n ∧ ∀ d ∈ s.digests, d.length = 6 ∧ ∀ x ∈ d, x < p61

theorem getD_lt_of_all {l : List Nat} (h : ∀ x ∈ l, x < p61) (i : Nat) : l.getD i 0 < p61 := by
  rw [List.getD_eq_getElem?_getD]
  cases hh : l[i]? with
  | none => simp only [Option.getD_none]; rw [p61_val]; omega
  | some x => exact h x (List.mem_of_getElem? hh)

theorem portHeader_lt (epoch : List Nat) (hE : ∀ x ∈ epoch, x < 2 ^ 32) (i : Nat) :
    ∀ x ∈ pairsFlat (portHeaderNat epoch i), x < p61 := by
  have h32 : (2 : Nat) ^ 32 < p61 := pow_le_p61 (by decide)
  have hg : ∀ k, epoch.getD k 0 < p61 := fun k =>
    getD_lt_of_all (fun x hx => Nat.lt_trans (hE x hx) h32) k
  have h0 : (0 : Nat) < p61 := by rw [p61_val]; omega
  intro x hx
  simp only [portHeaderNat, pairsFlat, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold portTag; rw [p61_val]; omega
  · exact h0
  · exact hg 0
  · exact hg 1
  · exact hg 2
  · exact hg 3
  · exact Nat.mod_lt _ h0
  · exact h0

/-- **Soundness of the instantiated balance circuit.** For a well-formed statement over `n`
    providers, every assignment satisfying `balanceCircuit n` with its parameters fixed to
    `s.params n` satisfies `BalanceSpec n s.epoch`, whose demand, gap and digest wires are the
    statement's. -/
theorem balanceInst_sound (n : Nat) (s : BalanceStmt) (hs : s.WF n) (w : Nat → Fp61)
    (h : evalR1csTape (instTape (s.params n) (balanceCircuit n).tape) w = true) :
    BalanceSpec n s.epoch (paramEnv (s.params n) w) ∧
    (∀ k < 6, paramEnv (s.params n) w k = Fp61.ofNat (s.demand.getD k 0)) ∧
    paramEnv (s.params n) w 6 = s.gap ∧
    (∀ i < n, ∀ l < 6, (paramEnv (s.params n) w (7 + 6 * i + l)).val = (s.digests.getD i []).getD l 0) := by
  rw [evalR1csTape_instTape] at h
  obtain ⟨_, hEl, hDl, hDlt, hGl, hG⟩ := hs
  have lA : (s.demand.map Fp61.ofNat ++ [s.gap]).length = 7 := by simp [hDl]
  have hFm : ∀ d ∈ s.digests, (d.map Fp61.ofNat).length = 6 := fun d hd => by
    rw [List.length_map]; exact (hG d hd).1
  have lB : (s.digests.flatMap (List.map Fp61.ofNat)).length = 6 * n := by
    rw [length_flatMap_uniform _ 6 _ hFm, hGl]
  have hHm : ∀ i ∈ List.range n, ((headerStateNat (portHeaderNat s.epoch i) 7).map Fp61.ofNat).length = 16 :=
    fun i _ => by rw [List.length_map, headerStateNat_length]
  have hEnvLt : ∀ i < 7 + 22 * n, paramEnv (s.params n) w i = (s.params n).getD i (Fp61.ofNat 0) := by
    intro i hi
    apply paramEnv_lt
    simp only [BalanceStmt.params, List.length_append, List.length_map, List.length_singleton, hDl]
    rw [length_flatMap_uniform _ 6 _ hFm, hGl, length_flatMap_uniform _ 16 _ hHm, List.length_range]
    omega
  have eD : ∀ k < 6, paramEnv (s.params n) w k = Fp61.ofNat (s.demand.getD k 0) := by
    intro k hk
    rw [hEnvLt k (by omega), BalanceStmt.params, getD_append_left' (by simp [hDl, lB] <;> omega),
      getD_append_left' (by simp [hDl] <;> omega), getD_append_left' (by simp [hDl] <;> omega),
      getD_map_ofNat (by rw [hDl]; exact hk)]
  have eG : paramEnv (s.params n) w 6 = s.gap := by
    rw [hEnvLt 6 (by omega), BalanceStmt.params, getD_append_left' (by simp [hDl, lB] <;> omega),
      getD_append_left' (by simp [hDl] <;> omega), getD_append_right' (by simp [hDl]),
      List.length_map, hDl]
    rfl
  have eP : ∀ i < n, ∀ l < 6, paramEnv (s.params n) w (7 + 6 * i + l) =
      Fp61.ofNat ((s.digests.getD i []).getD l 0) := by
    intro i hi l hl
    have hiL : i < s.digests.length := by rw [hGl]; exact hi
    have hMem : s.digests.getD i [] ∈ s.digests := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
      exact List.getElem_mem hiL
    rw [hEnvLt _ (by omega), BalanceStmt.params, getD_append_left' (by simp [hDl, lB] <;> omega),
      getD_append_right' (by simp [hDl] <;> omega), lA, show 7 + 6 * i + l - 7 = 6 * i + l by omega,
      getD_flatMap_uniform _ 6 _ [] _ hFm i hiL l hl,
      getD_map_ofNat (by rw [(hG _ hMem).1]; exact hl)]
  have eS : ∀ i < n, ∀ j < 16, paramEnv (s.params n) w (7 + 6 * n + 16 * i + j) =
      Fp61.ofNat ((headerStateNat (portHeaderNat s.epoch i) 7).getD j 0) := by
    intro i hi j hj
    rw [hEnvLt _ (by omega), BalanceStmt.params, getD_append_right' (by simp [hDl, lB] <;> omega),
      List.length_append, lA, lB, show 7 + 6 * n + 16 * i + j - (7 + 6 * n) = 16 * i + j by omega,
      getD_flatMap_uniform _ 16 _ 0 _ hHm i (by rw [List.length_range]; exact hi) j hj,
      show (List.range n).getD i 0 = i by
        rw [List.getD_eq_getElem?_getD, List.getElem?_range hi, Option.getD_some],
      getD_map_ofNat (by rw [headerStateNat_length]; exact hj)]
  have hSt : ∀ i < n, StatesOk (paramEnv (s.params n) w) n s.epoch i := by
    intro i hi
    exact stateOk_of_params (headerStateNat_length _ _)
      (headerStateNat_lt _ _ (portHeader_lt s.epoch hEl i)) (fun j hj => eS i hi j hj)
  refine ⟨balanceR_sound n s.epoch _ hSt h, eD, eG, ?_⟩
  intro i hi l hl
  have hiL : i < s.digests.length := by rw [hGl]; exact hi
  have hMem : s.digests.getD i [] ∈ s.digests := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
    exact List.getElem_mem hiL
  rw [eP i hi l hl]
  exact ofNat_val_of_lt (getD_lt_of_all (hG _ hMem).2 l)

end Dsig.DarkCoord.Dispatch
