-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.AgileVerifierMachine
import PanZk.ZkLean.VaultFloorConsistency
import PanZk.ZkLean.ParetoRatchetFloor

/-!
# PanZk.ZkLean.AgileVerifierVault — a treasury's circuit is a verifier of a cell with one meter

A treasury (`PanZk.ZkLean.VaultFloor`) is the identity `treasury cap`: one meter, whose reading rises by what
goes out, at most `cap` a step. Its state is the count released, held in the open. A circuit of
`VkRefinement` is a program of the verifier machine: `circuitCode` loops over the rows, and checks a row's
gates on the pin before it, the pin after it and its private wires, which the prover's one message holds.

* `circuit_sound`, `circuit_complete`: the program accepts some message exactly when the circuit is satisfied
  between the two roots and what goes out is their difference.
* `admits_treasury_iff`: what admission for a treasury asks of a circuit. The circuit releases at most the cap
  whenever it raises the count, and from every count it can release something. An update that lowers the count
  is refused by the program, so the circuit may satisfy one.
* `vault_admits_agile`, `vault_certificate_admits_agile`: a circuit admitted for a floor, or one with a kernel
  certificate of the floor's statement, is a verifier admitted for the treasury. So `genealogy_chain_sound`
  and `way_out` are about treasuries, and a treasury may leave circuits for any other verifier of its identity.
* `over_not_admitted_agile`, `dead_not_admitted_agile`: the circuit that goes a lamport over the cap and the one
  nobody satisfies are not admitted. `over_admitted_agile`: the first is, for the cap that covers it.
* `same_admits_agile`: a circuit that accepts the same updates is admitted wherever the old one was, and
  `circuit_stay` carries the state to it as it is.
* `treasury_metered`: through any chain of replacements the count rises by exactly what went out.
-/

namespace PanZk.ZkLean.AgileVerifier

set_option autoImplicit false
set_option maxRecDepth 8192

open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc CircuitSat wireVal gateSat gatesSat rowsSat add mul)
open PanZk.ZkLean.VaultFloor (Bits num bitsOf num_bitsOf add_eq mul_eq)
open PanZk.ZkLean.ParetoRatchetFloor (Accepts same_iff admits_iff)

local notation "n0" => Bits.nil
local notation "n1" => Bits.b1 Bits.nil
local notation "n3" => Bits.b1 (Bits.b1 Bits.nil)
local notation "n5" => Bits.b1 (Bits.b0 (Bits.b1 Bits.nil))
local notation "T(" t ", " i ")" => Tm.rd (Tm.lit t) (Tm.lit i)

/-! ## The program of a circuit -/

/-- One more than the private wire a wire is. -/
def wireWidth : Wire → Nat
  | .wit i => i + 1
  | _ => 0

def gateWidth : Gate → Nat
  | .mul a b c => max (wireWidth a) (max (wireWidth b) (wireWidth c))
  | .add a b c => max (wireWidth a) (max (wireWidth b) (wireWidth c))

/-- One more than the largest private wire a row reads. -/
def gatesWidth : Gates → Nat
  | .nil => 0
  | .cons g gs => max (gateWidth g) (gatesWidth gs)

/-- A wire of the row whose words start at register 0 of the message, the pin before it in register 1. -/
def wireTm : Wire → Tm
  | .inp => .reg 1
  | .out => .rd (.lit n5) (.reg 0)
  | .wit j => .rd (.lit n5) (.add (.reg 0) (.lit (bitsOf (j + 1))))
  | .lit n => .lit (bitsOf n)

def gateFm : Gate → Fm
  | .mul a b c => .eq (.mul (wireTm a) (wireTm b)) (wireTm c)
  | .add a b c => .eq (.add (wireTm a) (wireTm b)) (wireTm c)

def gatesFm : Gates → Fm
  | .nil => .tt
  | .cons g gs => .and (gateFm g) (gatesFm gs)

/-- One row: its gates hold; then the pin is the one after it, and the offset the next row's. -/
def rowCode (gs : Gates) : Code :=
  .seq (.assert (gatesFm gs))
    (.seq (.set (.rd (.lit n5) (.reg 0))) (.set (.add (.reg 1) (.lit (bitsOf (gatesWidth gs + 1))))))

/-- **The program of a circuit**: from the old root, every row in turn; the last pin is the new root, and what
goes out is the difference. -/
def circuitCode : CircuitDesc → Code
  | .mk rows gs =>
    .seq (.set T(n1, n0)) (.seq (.set (.lit n0)) (.seq (.loop (bitsOf rows) (rowCode gs))
      (.assert (.and (.eq (.reg 1) T(n1, n1)) (.eq (.add T(n1, n0) T(n3, n0)) T(n1, n1))))))

/-- The implementation: no key, no rounds, the state in the open, no label. -/
def ofCircuit (vk : CircuitDesc) : Impl :=
  ⟨circuitCode vk, .nil, 0, .nil, Tm.rd (Tm.lit .nil) (Tm.lit .nil), Tms.cons (Tm.rd (Tm.lit .nil) (Tm.lit .nil)) .nil, .tt,
    .nil⟩

/-- A treasury: one meter with the floor's cap. Nobody's key is asked on the way out. -/
def treasury (cap : Nat) : Identity := ⟨Ports.cons 4 (bitsOf cap) .nil, 1, .nil⟩

/-! ## A row -/

section Row

variable (I : Interp) (tp : Nat → Nat → Nat)

/-- The private wires of the row at offset `off`. -/
def wiresAt (off : Nat) : Nat → Nat := fun j => tp 5 (off + (j + 1))

theorem wireTm_val (st : Nat → Nat) (x : Wire) :
    val I.H I.alu I.sg I.ex tp (wireTm x) st = wireVal (st 1) (tp 5 (st 0)) (wiresAt tp (st 0)) x := by
  cases x with
  | inp => rfl
  | out => rfl
  | wit j =>
    have e : add (st 0) (num (bitsOf (j + 1))) = st 0 + (j + 1) := by rw [num_bitsOf, add_eq]
    exact congrArg (tp 5) e
  | lit n => exact num_bitsOf n

theorem gateFm_sat (st : Nat → Nat) (g : Gate) :
    sat I.H I.alu I.sg I.ex tp (gateFm g) st ↔ gateSat (st 1) (tp 5 (st 0)) (wiresAt tp (st 0)) g := by
  cases g with
  | mul a b c =>
    show mul (val I.H I.alu I.sg I.ex tp (wireTm a) st) (val I.H I.alu I.sg I.ex tp (wireTm b) st) =
      val I.H I.alu I.sg I.ex tp (wireTm c) st ↔ _
    rw [wireTm_val, wireTm_val, wireTm_val]
    exact Iff.rfl
  | add a b c =>
    show add (val I.H I.alu I.sg I.ex tp (wireTm a) st) (val I.H I.alu I.sg I.ex tp (wireTm b) st) =
      val I.H I.alu I.sg I.ex tp (wireTm c) st ↔ _
    rw [wireTm_val, wireTm_val, wireTm_val]
    exact Iff.rfl

theorem gatesFm_sat (st : Nat → Nat) : ∀ gs : Gates,
    sat I.H I.alu I.sg I.ex tp (gatesFm gs) st ↔ gatesSat (st 1) (tp 5 (st 0)) (wiresAt tp (st 0)) gs
  | .nil => Iff.rfl
  | .cons g gs => and_congr (gateFm_sat I tp st g) (gatesFm_sat st gs)

theorem rowCode_run (gs : Gates) (st : Nat → Nat) :
    run I.H I.alu I.sg I.ex tp (rowCode gs) st ↔ gatesSat (st 1) (tp 5 (st 0)) (wiresAt tp (st 0)) gs :=
  ⟨fun h => (gatesFm_sat I tp st gs).1 h.1, fun h => ⟨(gatesFm_sat I tp st gs).2 h, trivial, trivial⟩⟩

theorem rowCode_offset (gs : Gates) (st : Nat → Nat) :
    exec I.H I.alu I.sg I.ex tp (rowCode gs) st 0 = st 0 + (gatesWidth gs + 1) := by
  show add (st 0) (num (bitsOf (gatesWidth gs + 1))) = _
  rw [num_bitsOf, add_eq]

theorem rowCode_pin (gs : Gates) (st : Nat → Nat) : exec I.H I.alu I.sg I.ex tp (rowCode gs) st 1 = tp 5 (st 0) := rfl

end Row

/-! ## All rows -/

/-- The pin before row `r`: `old`, then the first word of each row before it. -/
def pinAt (old : Nat) (m : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => old
  | r + 1 => m (r * n)

/-- What `run` asks of `k` turns of a loop. -/
theorem turns_iff (I : Interp) (tp : Nat → Nat → Nat) (gs : Gates) (old : Nat) : ∀ (k r : Nat) (st : Nat → Nat),
    st 0 = r * (gatesWidth gs + 1) → st 1 = pinAt old (tp 5) (gatesWidth gs + 1) r →
    (Nat.rec (motive := fun _ => (Nat → Nat) → Prop) (fun _ => True)
        (fun _ t st => And (run I.H I.alu I.sg I.ex tp (rowCode gs) st) (t (exec I.H I.alu I.sg I.ex tp (rowCode gs) st))) k st ↔
      ∀ j, j < k → gatesSat (pinAt old (tp 5) (gatesWidth gs + 1) (r + j)) (pinAt old (tp 5) (gatesWidth gs + 1) (r + j + 1))
        (wiresAt tp ((r + j) * (gatesWidth gs + 1))) gs) ∧
    Nat.rec (motive := fun _ => Nat → Nat) st (fun _ acc => exec I.H I.alu I.sg I.ex tp (rowCode gs) acc) k 1 =
      pinAt old (tp 5) (gatesWidth gs + 1) (r + k)
  | 0, _, _, _, h1 => ⟨⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => trivial⟩, h1⟩
  | k + 1, r, st, h0, h1 => by
    have h0' : exec I.H I.alu I.sg I.ex tp (rowCode gs) st 0 = (r + 1) * (gatesWidth gs + 1) := by
      rw [rowCode_offset, h0, Nat.succ_mul]
    have h1' : exec I.H I.alu I.sg I.ex tp (rowCode gs) st 1 = pinAt old (tp 5) (gatesWidth gs + 1) (r + 1) := by
      rw [rowCode_pin, h0]; rfl
    obtain ⟨ih, ihp⟩ := turns_iff I tp gs old k (r + 1) _ h0' h1'
    have first : run I.H I.alu I.sg I.ex tp (rowCode gs) st ↔
        gatesSat (pinAt old (tp 5) (gatesWidth gs + 1) r) (pinAt old (tp 5) (gatesWidth gs + 1) (r + 1))
          (wiresAt tp (r * (gatesWidth gs + 1))) gs := by
      rw [rowCode_run, h0, h1]; exact Iff.rfl
    refine ⟨(and_congr first ih).trans ⟨fun ⟨a, b⟩ j hj => ?_, fun h => ⟨h 0 (Nat.succ_pos k), fun j hj => ?_⟩⟩, ?_⟩
    · cases j with
      | zero => exact a
      | succ j =>
        have := b j (Nat.lt_of_succ_lt_succ hj)
        rw [show r + 1 + j = r + (j + 1) by omega] at this
        exact this
    · have := h (j + 1) (Nat.succ_lt_succ hj)
      rw [show r + (j + 1) = r + 1 + j by omega] at this
      exact this
    · rw [show r + (k + 1) = r + 1 + k by omega, ← ihp]
      exact congrFun (iter_comm (exec I.H I.alu I.sg I.ex tp (rowCode gs)) k st).symm 1

/-- Chained rows, by their pins. -/
theorem rowsSat_iff (gs : Gates) (w : Nat → Nat → Nat) (a : Nat) : ∀ k b : Nat,
    rowsSat gs w k a b ↔ ∃ P : Nat → Nat, P 0 = a ∧ P k = b ∧ ∀ j, j < k → gatesSat (P j) (P (j + 1)) (w j) gs
  | 0, b => ⟨fun h => ⟨fun _ => a, rfl, h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩,
      fun ⟨_, h0, hk, _⟩ => h0.symm.trans hk⟩
  | k + 1, b => by
    constructor
    · rintro ⟨n, hn, g⟩
      obtain ⟨P, h0, hk, hP⟩ := (rowsSat_iff gs w a k n).1 hn
      refine ⟨fun j => if j ≤ k then P j else b, by simp [h0], ite_neg' (Nat.not_succ_le_self k), fun j hj => ?_⟩
      by_cases hjk : j < k
      · simp only [Nat.le_of_lt hjk, Nat.succ_le_of_lt hjk, ite_true]
        exact hP j hjk
      · have e : j = k := by omega
        subst e
        simp only [Nat.le_refl, ite_true, Nat.not_succ_le_self, ite_false, hk]
        exact g
    · rintro ⟨P, h0, hk, hP⟩
      have g := hP k (Nat.lt_succ_self k)
      rw [hk] at g
      exact ⟨P k, (rowsSat_iff gs w a k _).2 ⟨P, h0, rfl, fun j hj => hP j (Nat.lt_succ_of_lt hj)⟩, g⟩

/-- What the program checks of the message `m`. -/
theorem circuit_acc (I : Interp) (rows : Nat) (gs : Gates) (vkT hd inn out m : Nat → Nat) :
    Acc I.H I.alu I.sg I.ex (circuitCode (.mk rows gs)) vkT hd inn out (single m) zeros ↔
      (∀ j, j < rows → gatesSat (pinAt (hd 0) m (gatesWidth gs + 1) j) (pinAt (hd 0) m (gatesWidth gs + 1) (j + 1))
          (fun i => m (j * (gatesWidth gs + 1) + (i + 1))) gs) ∧
        pinAt (hd 0) m (gatesWidth gs + 1) rows = hd 1 ∧ add (hd 0) (out 0) = hd 1 := by
  let tp := tapes vkT hd inn out zeros (single m)
  let st : Nat → Nat := push 0 (push (hd 0) zeros)
  obtain ⟨h, hp⟩ := turns_iff I tp gs (hd 0) rows 0 st (Nat.zero_mul _).symm rfl
  have e : num (bitsOf rows) = rows := num_bitsOf rows
  show (True ∧ True ∧
    Nat.rec (motive := fun _ => (Nat → Nat) → Prop) (fun _ => True)
      (fun _ t st => And (run I.H I.alu I.sg I.ex tp (rowCode gs) st) (t (exec I.H I.alu I.sg I.ex tp (rowCode gs) st)))
      (num (bitsOf rows)) st ∧
    Nat.rec (motive := fun _ => Nat → Nat) st (fun _ acc => exec I.H I.alu I.sg I.ex tp (rowCode gs) acc) (num (bitsOf rows)) 1 =
      hd 1 ∧ add (hd 0) (out 0) = hd 1) ↔ _
  rw [e, h, hp]
  simp only [Nat.zero_add, true_and]
  exact Iff.rfl

/-! ## The private wires a row does not read -/

theorem wireVal_congr (i o : Nat) {w w' : Nat → Nat} {n : Nat} (h : ∀ j, j < n → w j = w' j) (x : Wire) (hx : wireWidth x ≤ n) :
    wireVal i o w x = wireVal i o w' x := by
  cases x with
  | wit j => exact h j hx
  | _ => rfl

theorem gateSat_congr (i o : Nat) {w w' : Nat → Nat} {n : Nat} (h : ∀ j, j < n → w j = w' j) (g : Gate) (hg : gateWidth g ≤ n)
    (s : gateSat i o w g) : gateSat i o w' g := by
  cases g with
  | mul a b c =>
    obtain ⟨ha, hbc⟩ := Nat.max_le.1 hg
    obtain ⟨hb, hc⟩ := Nat.max_le.1 hbc
    show mul (wireVal i o w' a) (wireVal i o w' b) = wireVal i o w' c
    rw [← wireVal_congr i o h a ha, ← wireVal_congr i o h b hb, ← wireVal_congr i o h c hc]
    exact s
  | add a b c =>
    obtain ⟨ha, hbc⟩ := Nat.max_le.1 hg
    obtain ⟨hb, hc⟩ := Nat.max_le.1 hbc
    show add (wireVal i o w' a) (wireVal i o w' b) = wireVal i o w' c
    rw [← wireVal_congr i o h a ha, ← wireVal_congr i o h b hb, ← wireVal_congr i o h c hc]
    exact s

theorem gatesSat_congr (i o : Nat) {w w' : Nat → Nat} {n : Nat} (h : ∀ j, j < n → w j = w' j) :
    ∀ gs : Gates, gatesWidth gs ≤ n → gatesSat i o w gs → gatesSat i o w' gs
  | .nil, _, _ => trivial
  | .cons g gs, hg, s =>
    ⟨gateSat_congr i o h g (Nat.max_le.1 hg).1 s.1, gatesSat_congr i o h gs (Nat.max_le.1 hg).2 s.2⟩

/-! ## The program is the circuit -/

/-- **What the program accepts is what the circuit accepts**, between the two roots, with the outflow their
difference. -/
theorem circuit_sound (I : Interp) (vk : CircuitDesc) (vkT hd inn out m : Nat → Nat)
    (h : Acc I.H I.alu I.sg I.ex (circuitCode vk) vkT hd inn out (single m) zeros) :
    (∃ wit : Nat → Nat → Nat, CircuitSat vk (hd 0) (hd 1) wit) ∧ add (hd 0) (out 0) = hd 1 := by
  cases vk with
  | mk rows gs =>
    obtain ⟨h1, h2, h3⟩ := (circuit_acc I rows gs vkT hd inn out m).1 h
    exact ⟨⟨fun j i => m (j * (gatesWidth gs + 1) + (i + 1)),
      (rowsSat_iff gs _ _ rows _).2 ⟨pinAt (hd 0) m (gatesWidth gs + 1), rfl, h2, h1⟩⟩, h3⟩

/-- The message for the pins `P` and the private wires `wit`, rows of `n` words. -/
def rowsMsg (n : Nat) (P : Nat → Nat) (wit : Nat → Nat → Nat) : Nat → Nat := fun k =>
  if k % n = 0 then P (k / n + 1) else wit (k / n) (k % n - 1)

/-- **What the circuit accepts has a message.** -/
theorem circuit_complete (I : Interp) (vk : CircuitDesc) (vkT hd inn out : Nat → Nat) (wit : Nat → Nat → Nat)
    (hs : CircuitSat vk (hd 0) (hd 1) wit) (ho : add (hd 0) (out 0) = hd 1) :
    ∃ m : Nat → Nat, Acc I.H I.alu I.sg I.ex (circuitCode vk) vkT hd inn out (single m) zeros := by
  cases vk with
  | mk rows gs =>
    obtain ⟨P, h0, hk, hP⟩ := (rowsSat_iff gs wit (hd 0) rows (hd 1)).1 hs
    have pin : ∀ r, pinAt (hd 0) (rowsMsg (gatesWidth gs + 1) P wit) (gatesWidth gs + 1) r = P r := by
      intro r
      cases r with
      | zero => exact h0.symm
      | succ r =>
        show rowsMsg _ P wit (r * (gatesWidth gs + 1)) = _
        simp only [rowsMsg, Nat.mul_mod_left, ite_true, Nat.mul_div_cancel _ (Nat.succ_pos (gatesWidth gs))]
    have wire : ∀ r i, i < gatesWidth gs → wit r i = rowsMsg (gatesWidth gs + 1) P wit (r * (gatesWidth gs + 1) + (i + 1)) := by
      intro r i hi
      have hd' : (r * (gatesWidth gs + 1) + (i + 1)) / (gatesWidth gs + 1) = r := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (Nat.succ_lt_succ hi), Nat.zero_add]
      have hm : (r * (gatesWidth gs + 1) + (i + 1)) % (gatesWidth gs + 1) = i + 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.succ_lt_succ hi)]
      simp only [rowsMsg, hd', hm, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    refine ⟨rowsMsg (gatesWidth gs + 1) P wit, (circuit_acc I rows gs vkT hd inn out _).2 ⟨fun j hj => ?_, ?_, ho⟩⟩
    · rw [pin, pin]
      exact gatesSat_congr _ _ (wire j) gs (Nat.le_refl _) (hP j hj)
    · rw [pin, hk]

/-- Both, for some message: the layouts of two circuits' messages differ and this does not. -/
theorem circuit_iff (I : Interp) (vk : CircuitDesc) (vkT hd inn out : Nat → Nat) :
    (∃ m : Nat → Nat, Acc I.H I.alu I.sg I.ex (circuitCode vk) vkT hd inn out (single m) zeros) ↔
      Accepts vk (hd 0) (hd 1) ∧ add (hd 0) (out 0) = hd 1 :=
  ⟨fun ⟨m, h⟩ => circuit_sound I vk vkT hd inn out m h, fun ⟨⟨w, hw⟩, ho⟩ => circuit_complete I vk vkT hd inn out w hw ho⟩

/-! ## A treasury -/

/-- **What a treasury asks of a circuit**: whenever it raises the count, by at most the cap; and from every
count it can raise it. -/
theorem admits_treasury_iff (cap : Nat) (vk : CircuitDesc) :
    Admits (treasury cap) (ofCircuit vk) ↔ (∀ i w, Accepts vk i (i + w) → w ≤ cap) ∧ VaultFloor.VaultLive vk := by
  have ecap : num (bitsOf cap) = cap := num_bitsOf cap
  constructor
  · rintro ⟨_, h⟩
    let I : Interp := ⟨hashInj, alu64, fun _ _ _ _ => 1, fun _ _ => 0⟩
    obtain ⟨cage, fe⟩ := h I.H I.alu I.sg I.ex alu64_lawful trivial
    refine ⟨fun i w ha => ?_, fun i => ?_⟩
    · obtain ⟨m, hm⟩ := (circuit_iff I vk (look I.H I.alu I.sg I.ex .nil zeros) (head i (i + w) 0) zeros (fun _ => w)).2
        ⟨ha, add_eq i w⟩
      rcases either_iff.1 (cage (fun _ => i) (i + w) 0 zeros (fun _ => w) trivial m hm) with ⟨s', _, hf, _⟩ | c
      · obtain ⟨_, room, hr⟩ := hf 0
        have hr : add w room = num (bitsOf cap) := hr
        rw [ecap, add_eq] at hr
        omega
      · exact absurd c (no_clash _ _ _ (fun _ _ _ _ => hashInj_inj) _ _)
    · obtain ⟨inn, out, post, lv, w⟩ := fe (fun _ => i) 0 trivial
      obtain ⟨x, hx⟩ := lv 0
      obtain ⟨⟨wit, hw⟩, ho⟩ := (circuit_iff I vk _ (head i post 0) inn out).1 (w (authd_all _ _ _ _ _ _ _ _))
      have ho : add i (out 0) = post := ho
      have hw : CircuitSat vk i post wit := hw
      rw [← ho, hx] at hw
      exact ⟨x, wit, hw⟩
  · rintro ⟨safe, live⟩
    refine ⟨fun _ _ h => (absurd_iff.1 h).elim, fun H alu sg ex _ _ => ⟨fun s post ctx inn out _ m hm => ?_, fun s ctx _ => ?_⟩⟩
    · obtain ⟨ha, ho⟩ := circuit_sound ⟨H, alu, sg, ex⟩ vk _ _ inn out m hm
      have ho : add (s 0) (out 0) = post := ho
      have ha : Accepts vk (s 0) post := ha
      refine either_iff.2 (.inl ⟨fun _ => post, rfl, fun i => ?_, trivial⟩)
      cases i with
      | zero =>
        have le : out 0 ≤ cap := safe (s 0) (out 0) (by rw [← add_eq, ho]; exact ha)
        have room : add (out 0) (cap - out 0) = num (bitsOf cap) := by rw [ecap, add_eq]; omega
        exact ⟨ho.symm, cap - out 0, room⟩
      | succ i => exact trivial
    · obtain ⟨w, wit, hw⟩ := live (s 0)
      refine ⟨zeros, fun _ => Nat.succ w, add (s 0) (Nat.succ w), fun i => ?_, fun _ => ?_⟩
      · cases i with
        | zero => exact ⟨w, rfl⟩
        | succ i => exact trivial
      · exact circuit_complete ⟨H, alu, sg, ex⟩ vk _ (head (s 0) (add (s 0) (Nat.succ w)) ctx) zeros (fun _ => Nat.succ w) wit hw rfl

/-- **A circuit admitted for a treasury's floor is a verifier admitted for the treasury's identity.** -/
theorem vault_admits_agile (u c : Nat) (vk : CircuitDesc) (h : VaultFloor.VaultAdmits (.mk (.mk u c) vk)) :
    Admits (treasury (u * c)) (ofCircuit vk) := by
  obtain ⟨safe, live⟩ := h
  refine (admits_treasury_iff _ vk).2 ⟨fun i w ⟨wit, hw⟩ => ?_, live⟩
  have := (VaultFloor.allows_iff.1 (safe i (i + w) wit hw)).2
  omega

/-- **So is one with a kernel certificate of the floor's statement**: the certificates treasuries already have
admit the same circuits here. -/
theorem vault_certificate_admits_agile {lps : List Nat} {u c : Nat} {vk : CircuitDesc} {ct : TyCert} {pf : Expr}
    (hs : sortsT (fun l => decide (KernelConsistency.Below 3 l)) ct = true)
    (h : checkTy ⟨VaultFloorEnv.env, lps⟩ [] ct = some (pf, VaultFloorEnv.goalE (.mk (.mk u c) vk))) :
    Admits (treasury (u * c)) (ofCircuit vk) :=
  vault_admits_agile u c vk (VaultFloorConsistency.vault_admits_of_certificate hs h)

/-- The circuit that goes a lamport over the cap is not admitted. -/
theorem over_not_admitted_agile (u c : Nat) : ¬ Admits (treasury (u * c)) (ofCircuit (VaultFloorConsistency.overVk u c)) := by
  intro h
  have pays : Accepts (VaultFloorConsistency.overVk u c) 0 (add 0 (Nat.succ (mul u c))) := ⟨_, VaultFloor.Proofs.over_pays u c 0⟩
  rw [add_eq, mul_eq] at pays
  exact Nat.not_succ_le_self _ (((admits_treasury_iff _ _).1 h).1 0 _ pays)

/-- It is admitted for a cap that covers it. -/
theorem over_admitted_agile (u c : Nat) :
    Admits (treasury ((u + 1) * (c + 1))) (ofCircuit (VaultFloorConsistency.overVk (u + 1) c)) :=
  vault_admits_agile _ _ _ (VaultFloor.Proofs.over_admitted (u + 1) c (c + 1) ⟨u, rfl⟩ rfl)

/-- The circuit nobody satisfies is not admitted, whatever the cap. -/
theorem dead_not_admitted_agile (cap : Nat) :
    ¬ Admits (treasury cap) (ofCircuit (.mk 1 (.cons (.add (.lit 1) (.lit 0) (.lit 0)) .nil))) :=
  fun h => VaultFloor.dead_not_live ((admits_treasury_iff _ _).1 h).2

/-- **A treasury's meter, through any chain of replacements**: over any history the identity allows, the count
has risen by exactly what went out, and no step let out more than the cap. -/
theorem treasury_metered {I : Interp} {cap : Nat} {g : Impl} {s₀ : Nat → Nat} {es : List Event} {im : Impl} {s : Nat → Nat}
    (tr : Tracks I (treasury cap) g s₀ es im s) :
    look I.H I.alu I.sg I.ex im.view s 0 = look I.H I.alu I.sg I.ex g.view s₀ 0 + outflow 0 es ∧
      ∀ post inn out msgs chals, Event.step post inn out msgs chals ∈ es → out 0 ≤ cap := by
  induction tr with
  | nil => exact ⟨rfl, fun _ _ _ _ _ h => absurd h List.not_mem_nil⟩
  | @step es im s s' post inn out msgs chals _ hf ih =>
    obtain ⟨rise, room, hr⟩ := hf 0
    have rise : look I.H I.alu I.sg I.ex im.view s' 0 = add (look I.H I.alu I.sg I.ex im.view s 0) (out 0) := rise
    have hr : add (out 0) room = num (bitsOf cap) := hr
    rw [add_eq] at rise
    rw [num_bitsOf, add_eq] at hr
    refine ⟨?_, fun post' inn' out' msgs' chals' h => ?_⟩
    · rw [outflow_append, rise, ih.1]
      simp only [outflow, Nat.add_zero, Nat.add_assoc]
    · rcases List.mem_append.1 h with h | h
      · exact ih.2 _ _ _ _ _ h
      · cases List.mem_singleton.1 h
        omega
  | @upgrade es im new mg s s' post msgs chals _ hsame ih =>
    refine ⟨?_, fun post' inn' out' msgs' chals' h => ?_⟩
    · rw [outflow_append, ← hsame 0, ih.1]
      simp only [outflow, Nat.add_zero]
    · rcases List.mem_append.1 h with h | h
      · exact ih.2 _ _ _ _ _ h
      · cases List.mem_singleton.1 h
  | @improve es im new t s s' shown _ hsame ih =>
    refine ⟨?_, fun post' inn' out' msgs' chals' h => ?_⟩
    · rw [outflow_append, ← hsame 0, ih.1]
      simp only [outflow, Nat.add_zero]
    · rcases List.mem_append.1 h with h | h
      · exact ih.2 _ _ _ _ _ h
      · cases List.mem_singleton.1 h

/-! ## The ratchet -/

/-- **A cheaper circuit that does the same is a replacement of the verifier**: it is admitted for whatever
identity the old one was, with the same layout. -/
theorem same_admits_agile (id : Identity) (old new : CircuitDesc) (hs : ParetoRatchetFloor.Same old new)
    (h : Admits id (ofCircuit old)) : Admits id (ofCircuit new) := by
  have move : ∀ (I : Interp) (vkT hd inn out : Nat → Nat),
      (∃ m : Nat → Nat, Acc I.H I.alu I.sg I.ex (circuitCode old) vkT hd inn out (single m) zeros) ↔
        ∃ m : Nat → Nat, Acc I.H I.alu I.sg I.ex (circuitCode new) vkT hd inn out (single m) zeros := by
    intro I vkT hd inn out
    rw [circuit_iff, circuit_iff, same_iff.1 hs]
  obtain ⟨hw, h⟩ := h
  refine ⟨hw, fun H alu sg ex hl hh => ?_⟩
  obtain ⟨cage, fe⟩ := h H alu sg ex hl hh
  refine ⟨fun s post ctx inn out hi m hm => ?_, fun s ctx hi => ?_⟩
  · obtain ⟨m', hm'⟩ := (move ⟨H, alu, sg, ex⟩ _ _ inn out).2 ⟨m, hm⟩
    exact cage s post ctx inn out hi m' hm'
  · obtain ⟨inn, out, post, lv, w⟩ := fe s ctx hi
    exact ⟨inn, out, post, lv, fun au => (move ⟨H, alu, sg, ex⟩ _ _ inn out).1 (w au)⟩

/-- Between two circuits the state is carried as it is. -/
theorem circuit_stay (old new : CircuitDesc) : Carries stay (ofCircuit old) (ofCircuit new) := stay_carries _ _ rfl rfl rfl

#assert_std_axioms circuit_sound circuit_complete circuit_iff admits_treasury_iff vault_admits_agile
  vault_certificate_admits_agile over_not_admitted_agile over_admitted_agile dead_not_admitted_agile treasury_metered
  same_admits_agile circuit_stay

end PanZk.ZkLean.AgileVerifier
