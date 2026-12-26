-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Walk
import SolanaLift.Vault.Permute
import PanZk.Zkvm.SemVmHiddenSponge

/-!
# The vault program's compression is the ledger's

`roundF`, `permuteF` and `compress` of `Vault/Permute` against the model's `keccakRoundBV`, `keccakPRounds` and `turbo`.

A round is one run of instructions, and it is executed once on expressions (`Term`): a register and a word of the block each hold an expression in the 56 words that the
block began with (`symStep`), and `symRun_ok` says that a run of the machine's instructions leaves what the expressions say. What the 25 lanes then hold is compared
with `roundTerm`, the round written as a formula (`round_table`).
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.HiddenSponge
open Dsig.Compiler.SlabKeccak (keccakRoundBV keccakRoundBV_congr rhoPiLimb thetaLimb colParity rhoOff)
open Dsig.Emit.MlDsa (piSrc)

set_option autoImplicit false

/-! ## Instructions on expressions -/

/-- An expression in the words of the block. -/
inductive Term where
  | slot (i : Nat)
  | lit (v : UInt64)
  | bin (op : Bop) (a b : Term)
  deriving DecidableEq

def Term.val (f : Nat → UInt64) : Term → UInt64
  | .slot i => f i
  | .lit v => v
  | .bin op a b => op.val (a.val f) (b.val f)

/-- What the registers hold, as far as it is known, and the words of the block. -/
structure RegSym where
  regs : List (Option Term)
  mem : List Term

def RegSym.get (s : RegSym) (r : Reg) : Option Term := s.regs[r.toNat]?.join
def RegSym.set (s : RegSym) (r : Reg) (t : Term) : RegSym := { s with regs := s.regs.set r.toNat (some t) }

/-- The word of the block at offset `o` from a register that holds the block's address. -/
def place (t : Option Term) (o : Int16) : Option Nat := match t with
  | some (.lit v) => if v = .ofNat lanes ∧ off o = .ofNat (8 * ((off o).toNat / 8)) then some ((off o).toNat / 8) else none
  | _ => none

def bopOf : AluOp → Option Bop
  | .and => some .and | .or => some .or | .xor => some .xor | .lsh => some .lsh | .rsh => some .rsh
  | _ => none

/-- One instruction. The word after the 55 that a round may write is read only. -/
def symStep (i : Insn) (s : RegSym) : Option RegSym := match i with
  | .alu64Imm op d i => if op = .mov then some (s.set d (.lit (sext32To64 i))) else
      (bopOf op).bind fun b => (s.get d).map fun x => s.set d (.bin b x (.lit (sext32To64 i)))
  | .alu64Reg op d r => if op = .mov then (s.get r).map (s.set d) else
      (bopOf op).bind fun b => (s.get d).bind fun x => (s.get r).map fun y => s.set d (.bin b x y)
  | .lddw d v => some (s.set d (.lit v))
  | .ldx .b8 d r o => (place (s.get r) o).bind fun i => s.mem[i]?.map (s.set d)
  | .stx .b8 d r o => (place (s.get d) o).bind fun i => if i < 55 then (s.get r).map fun t => { s with mem := s.mem.set i t } else none
  | _ => none

def symRun : List Insn → RegSym → Option RegSym
  | [], s => some s
  | i :: is, s => (symStep i s).bind (symRun is)

/-- Word `i` of the block at `lanes`. -/
def cell (g : GuestMem) (i : Nat) : UInt64 := (wd g (lanes + 8 * i)).getD 0

/-- The registers and the block are as the expressions say. -/
structure Good (f : Nat → UInt64) (s : RegSym) (m : Regs × GuestMem) : Prop where
  reg : ∀ r t, s.get r = some t → m.1 r = t.val f
  mem : ∀ i t, s.mem[i]? = some t → cell m.2 i = t.val f
  few : s.mem.length = 56

theorem Good.set {f : Nat → UInt64} {s : RegSym} {m : Regs × GuestMem} (G : Good f s m) {d : Reg} {t : Term} {v : UInt64} (h : v = t.val f) :
    Good f (s.set d t) (m.1.set d v, m.2) := by
  refine ⟨fun r u e => ?_, G.mem, G.few⟩
  simp only [RegSym.get, RegSym.set, List.getElem?_set] at e
  show (if r = d then v else m.1 r) = _
  by_cases q : r = d
  · subst q
    rw [ite_eq_left rfl]
    split at e
    · split at e
      · cases e; exact h
      · cases e
    · contradiction
  · rw [ite_eq_right (fun x => q (UInt8.toNat_inj.mp x.symm))] at e
    rw [ite_eq_right q]; exact G.reg r u e

theorem place_ok {f : Nat → UInt64} {s : RegSym} {m : Regs × GuestMem} (G : Good f s m) {r : Reg} {o : Int16} {i : Nat} (h : place (s.get r) o = some i) :
    m.1 r + off o = .ofNat (lanes + 8 * i) := by
  unfold place at h
  split at h
  · rename_i v e
    split at h
    · rename_i c
      cases h
      rw [G.reg _ _ e, Term.val, c.1, ← ofNat_add, ← c.2]
    · cases h
  · cases h

theorem bop_val {op : AluOp} {b : Bop} (h : bopOf op = some b) (i : Bool) (x y : UInt64) : evalAlu64 .v3 op i x y = some (b.val x y) := by
  cases op <;> cases h <;> rfl

/-- One word of the block written. -/
theorem cell_store {g g' : GuestMem} (F : Flat g) {i : Nat} (hi : i < 56) {v : UInt64} (h : g.store .b8 (.ofNat (lanes + 8 * i)) v = some g') :
    (∀ j, j < 56 → cell g' j = if j = i then v else cell g j) ∧ Keeps [(lanes + 8 * i, 8)] g g' := by
  have cl : lanes = 12884903088 := rfl
  have K := store_keeps F h
  rw [lit_toNat (by omega)] at K
  refine ⟨fun j hj => ?_, K⟩
  by_cases q : j = i
  · subst q
    rw [ite_eq_left rfl]
    show (g'.load _ _).getD 0 = v
    rw [store_load F h]; rfl
  · rw [ite_eq_right q]
    unfold cell
    rw [K.wd F (by omega) fun w hw => ?_]
    cases List.mem_singleton.1 hw
    simp only [size]; omega

theorem symStep_ok {f : Nat → UInt64} {s s' : RegSym} {m m' : Regs × GuestMem} (G : Good f s m) (F : Flat m.2) {i : Insn} (h : symStep i s = some s')
    (e : rawStep i m = some m') : Good f s' m' ∧ Keeps [(lanes, 440)] m.2 m'.2 := by
  unfold symStep at h
  split at h
  · rename_i op d i
    simp only [rawStep, Option.map_eq_some_iff] at e
    obtain ⟨v, hv, rfl⟩ := e
    refine ⟨?_, .refl F⟩
    split at h
    · rename_i q; subst q; cases h; cases hv; exact G.set rfl
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, x, hx, rfl⟩ := h
      rw [bop_val hb] at hv; cases hv
      exact G.set (by rw [G.reg _ _ hx]; rfl)
  · rename_i op d r
    simp only [rawStep, Option.map_eq_some_iff] at e
    obtain ⟨v, hv, rfl⟩ := e
    refine ⟨?_, .refl F⟩
    split at h
    · rename_i q; subst q; cases hv
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact G.set (G.reg _ _ hx)
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, x, hx, y, hy, rfl⟩ := h
      rw [bop_val hb] at hv; cases hv
      exact G.set (by rw [G.reg _ _ hx, G.reg _ _ hy]; rfl)
  · cases h; cases e; exact ⟨G.set rfl, .refl F⟩
  · rename_i d r o
    simp only [rawStep, Option.map_eq_some_iff] at e
    obtain ⟨v, hv, rfl⟩ := e
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, t, ht, rfl⟩ := h
    refine ⟨G.set ?_, .refl F⟩
    rw [place_ok G hi] at hv
    rw [← G.mem _ _ ht]
    show v = (m.2.load _ _).getD 0
    rw [hv]; rfl
  · rename_i d r o
    simp only [rawStep, Option.map_eq_some_iff] at e
    obtain ⟨g, hg, rfl⟩ := e
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨i, hi, h⟩ := h
    split at h
    · rename_i lt
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      rw [place_ok G hi] at hg
      obtain ⟨c, K⟩ := cell_store F (show i < 56 by omega) hg
      have few := G.few
      refine ⟨⟨G.reg, fun j u hj => ?_, by simpa using few⟩, K.widen fun w hw => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      · have lj : j < 56 := by have := (List.getElem?_eq_some_iff.1 hj).1; simp only [List.length_set] at this; omega
        show cell g j = _
        rw [c j lj]
        simp only [List.getElem?_set] at hj
        by_cases q : j = i
        · subst q
          rw [ite_eq_left rfl, ite_eq_left (by omega)] at hj
          cases hj; rw [ite_eq_left rfl]; exact G.reg _ _ ht
        · rw [ite_eq_right (Ne.symm q)] at hj
          rw [ite_eq_right q]; exact G.mem _ _ hj
      · cases List.mem_singleton.1 hw; simp only; omega
    · cases h
  · cases h

theorem symRun_ok {f : Nat → UInt64} : ∀ {is : List Insn} {s s' : RegSym} {m m' : Regs × GuestMem}, Good f s m → Flat m.2 → symRun is s = some s' → rawRun is m = some m' →
    Good f s' m' ∧ Keeps [(lanes, 440)] m.2 m'.2
  | [], _, _, _, _, G, F, h, e => by cases h; cases e; exact ⟨G, .refl F⟩
  | i :: is, s, s', m, m', G, F, h, e => by
    simp only [symRun, rawRun, Option.bind_eq_some_iff] at h e
    obtain ⟨t, h1, h2⟩ := h
    obtain ⟨p, e1, e2⟩ := e
    obtain ⟨G1, K1⟩ := symStep_ok G F h1 e1
    obtain ⟨G2, K2⟩ := symRun_ok G1 K1.flat h2 e2
    exact ⟨G2, K1.trans K2⟩

/-! ## A round -/

def xorT (a b : Term) : Term := .bin .xor a b

/-- The parity of a column. -/
def parityT (x : Nat) : Term := xorT (xorT (xorT (xorT (.slot x) (.slot (x + 5))) (.slot (x + 10))) (.slot (x + 15))) (.slot (x + 20))
/-- What theta adds to column `x`. -/
def thetaT (x : Nat) : Term :=
  xorT (xorT (parityT ((x + 4) % 5)) (.bin .lsh (parityT ((x + 1) % 5)) (.lit 1))) (.bin .rsh (parityT ((x + 1) % 5)) (.lit 63))
def rotT (t : Term) (n : Nat) : Term := if n = 0 then t else .bin .or (.bin .lsh t (.lit (.ofNat n))) (.bin .rsh t (.lit (.ofNat (64 - n))))
/-- Lane `i` before the row step. -/
def movedT (i : Nat) : Term := rotT (xorT (.slot (piSrc i)) (thetaT (piSrc i % 5))) (rhoOff (piSrc i))
def rowT (i : Nat) : Term :=
  xorT (.bin .and (xorT (movedT ((i + 1) % 5 + 5 * (i / 5))) (.lit (sext32To64 (-1)))) (movedT ((i + 2) % 5 + 5 * (i / 5)))) (movedT i)
/-- Lane `i` after a round, whose constant is word 55. -/
def roundTerm (i : Nat) : Term := if i = 0 then xorT (rowT i) (.slot 55) else rowT i

def roundCode : List Insn := match roundF with
  | .raw is => is
  | _ => []

theorem roundF_eq : roundF = .raw roundCode := rfl

def sym0 : RegSym := ⟨List.replicate 11 none, (List.range 56).map .slot⟩

/-- **The instructions of a round leave the formula in the lanes.** -/
theorem round_table : (symRun roundCode sym0).map (·.mem.take 25) = some ((List.range 25).map roundTerm) := by decide +kernel

theorem shl_shr (x : UInt64) {n : Nat} (h0 : 0 < n) (hn : n < 64) (i : Nat) (hi : i < 64) :
    (x <<< (UInt64.ofNat n &&& 63)).toBitVec.getLsbD i = (!decide (i < n) && x.toBitVec.getLsbD (i - n)) ∧
    (x >>> (UInt64.ofNat (64 - n) &&& 63)).toBitVec.getLsbD i = x.toBitVec.getLsbD (64 - n + i) := by
  have sx : ∀ k : Fin 64, (UInt64.ofNat k.val &&& 63) = UInt64.ofNat k.val := by decide +kernel
  rw [sx ⟨n, hn⟩, sx ⟨64 - n, by omega⟩]
  have n1 : (UInt64.ofNat n).toBitVec.toNat = n := lit_toNat (by omega)
  have n2 : (UInt64.ofNat (64 - n)).toBitVec.toNat = 64 - n := lit_toNat (by omega)
  rw [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.toNat_umod, BitVec.toNat_umod, n1, n2, show (64 : BitVec 64).toNat = 64 from rfl,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show 64 - n < 64 by omega)]
  simp [hi]

theorem rotT_val (f : Nat → UInt64) (t : Term) {n : Nat} (hn : n < 64) : ((rotT t n).val f).toBitVec = (t.val f).toBitVec.rotateLeft n := by
  unfold rotT
  by_cases h : n = 0
  · subst h; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · rw [ite_eq_right h]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain ⟨a, b⟩ := shl_shr (t.val f) (by omega) hn i hi
    simp only [Term.val, Bop.val]
    rw [UInt64.toBitVec_or, BitVec.getLsbD_or, a, b, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hn]
    by_cases hi' : i < n
    · rw [ite_eq_left hi']; simp [hi']
    · rw [ite_eq_right hi', BitVec.getLsbD_of_ge _ (64 - n + i) (by omega)]; simp [hi, hi']

theorem rot1_xor (x : UInt64) : (x <<< ((1 : UInt64) &&& 63)).toBitVec ^^^ (x >>> ((63 : UInt64) &&& 63)).toBitVec = x.toBitVec.rotateLeft 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨a, b⟩ := shl_shr x (n := 1) (by omega) (by omega) i hi
  refine (BitVec.getLsbD_xor ..).trans ((congr (congrArg Bool.xor a) b).trans ?_)
  rw [BitVec.getLsbD_rotateLeft]
  by_cases hi' : i < 1
  · rw [ite_eq_left (by omega)]; simp [hi']
  · rw [ite_eq_right (by omega), BitVec.getLsbD_of_ge _ (64 - 1 + i) (by omega)]; simp [hi, hi']

theorem rho_small : ∀ i : Fin 25, rhoOff (piSrc i.val) < 64 := by decide +kernel

/-- **The formula is the model's round.** -/
theorem roundTerm_val (f : Nat → UInt64) {i : Nat} (hi : i < 25) :
    ((roundTerm i).val f).toBitVec = keccakRoundBV (f 55).toBitVec (fun j => (f j).toBitVec) i := by
  have par : ∀ x, ((parityT x).val f).toBitVec = colParity (fun j => (f j).toBitVec) x := fun x => rfl
  have th : ∀ x, ((thetaT x).val f).toBitVec =
      colParity (fun j => (f j).toBitVec) ((x + 4) % 5) ^^^ (colParity (fun j => (f j).toBitVec) ((x + 1) % 5)).rotateLeft 1 := fun x => by
    rw [← par, ← par, ← rot1_xor, ← BitVec.xor_assoc]; rfl
  have mv : ∀ i, i < 25 → ((movedT i).val f).toBitVec = rhoPiLimb (fun j => (f j).toBitVec) i := fun i h => by
    unfold movedT
    rw [rotT_val _ _ (rho_small ⟨i, h⟩)]
    show (f (piSrc i) ^^^ (thetaT (piSrc i % 5)).val f).toBitVec.rotateLeft _ = (thetaLimb _ (piSrc i)).rotateLeft _
    rw [UInt64.toBitVec_xor, th]; rfl
  have ones : ∀ x : UInt64, (x ^^^ sext32To64 (-1)).toBitVec = ~~~ x.toBitVec := fun x => by
    rw [UInt64.toBitVec_xor, show (sext32To64 (-1)).toBitVec = BitVec.allOnes 64 by decide, BitVec.xor_allOnes]
  have row : ((rowT i).val f).toBitVec = rhoPiLimb (fun j => (f j).toBitVec) i ^^^
      (~~~ rhoPiLimb (fun j => (f j).toBitVec) ((i + 1) % 5 + 5 * (i / 5)) &&& rhoPiLimb (fun j => (f j).toBitVec) ((i + 2) % 5 + 5 * (i / 5))) := by
    show ((((movedT _).val f ^^^ sext32To64 (-1)) &&& (movedT _).val f) ^^^ (movedT i).val f).toBitVec = _
    rw [UInt64.toBitVec_xor, UInt64.toBitVec_and, ones, mv _ (by omega), mv _ (by omega), mv _ hi, BitVec.xor_comm]
  unfold keccakRoundBV roundTerm
  by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_left h, ← row]; exact UInt64.toBitVec_xor ..
  · rw [ite_eq_right h, ite_eq_right h, ← row, BitVec.xor_zero]

/-- Lane `i` of the 25 words at `lanes`. -/
def lane (g : GuestMem) (i : Nat) : BitVec 64 := ((wd g (lanes + 8 * i)).getD 0).toBitVec

section
variable {S : Runtime} {fs : List Stm} {n d : Nat} {g g' : GuestMem}

/-- **A round.** -/
theorem round_ok (F : Flat g) (h : roundF.eval S fs (n + 1) d g = .ok g') :
    (∀ i, i < 25 → lane g' i = keccakRoundBV ((wd g roundAt).getD 0).toBitVec (lane g) i) ∧ Keeps [(lanes, 440)] g g' := by
  rw [roundF_eq] at h
  have h := Res.of_ok h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨m, hm, rfl⟩ := h
  have t := round_table
  simp only [Option.map_eq_some_iff] at t
  obtain ⟨s, hs, t⟩ := t
  have G0 : Good (cell g) sym0 (fun _ => 0, g) := by
    refine ⟨fun r t e => ?_, fun i t e => ?_, rfl⟩
    · simp only [RegSym.get, sym0, List.getElem?_replicate] at e
      split at e <;> cases e
    · simp only [sym0, List.getElem?_map, Option.map_eq_some_iff] at e
      obtain ⟨j, hj, rfl⟩ := e
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hj
      rw [List.getElem_range]; rfl
  obtain ⟨G, K⟩ := symRun_ok G0 F hs hm
  refine ⟨fun i hi => ?_, K⟩
  have e : s.mem[i]? = some (roundTerm i) := by
    rw [← List.getElem?_take_of_lt hi, t, List.getElem?_map, List.getElem?_range hi]; rfl
  show (cell m.2 i).toBitVec = _
  rw [G.mem _ _ e, roundTerm_val _ hi]; rfl

/-! ## The permutation -/

theorem called_ok {k : Nat} {b : Stm} (hf : fs[k]? = some b) (h : (Stm.call k).eval S fs (n + 1) d g = .ok g') : b.eval S fs n (d + 1) g = .ok g' := by
  change (if d < 63 then (match fs[k]? with | some b => b.eval S fs n (d + 1) g | none => Res.no) else Res.no) = _ at h
  split at h
  · rw [hf] at h; exact h
  · cases h

/-- The constant of a round put in its place, and the round. -/
theorem turn_ok {k : Nat} {c : UInt64} (hr : fs[k]? = some roundF) (F : Flat g) (h : (put roundAt (.lit c) ++ .call k : Stm).eval S fs (n + 1) d g = .ok g') :
    (∀ i, i < 25 → lane g' i = keccakRoundBV c.toBitVec (lane g) i) ∧ Keeps [(lanes, 448)] g g' := by
  have cl : lanes = 12884903088 := rfl
  have cr : roundAt = 12884903528 := rfl
  obtain ⟨m, h1, h2⟩ := Res.bind_ok h
  obtain ⟨v, hv, w, K⟩ := put_word (by omega) F h1
  cases hv
  have h2 := called_ok hr h2
  cases n with
  | zero => cases h2
  | succ n =>
    obtain ⟨L, K2⟩ := round_ok K.flat h2
    refine ⟨fun i hi => ?_, (K.widen fun x hx => ⟨_, List.mem_singleton_self _, ?_⟩).trans (K2.widen fun x hx => ⟨_, List.mem_singleton_self _, ?_⟩)⟩
    · rw [L i hi, w]
      refine keccakRoundBV_congr _ (fun j hj => ?_) i
      unfold lane
      rw [K.wd F (by omega) fun x hx => ?_]
      cases List.mem_singleton.1 hx
      simp only; omega
    · cases List.mem_singleton.1 hx; simp only; omega
    · cases List.mem_singleton.1 hx; simp only; omega

theorem turns_ok {k : Nat} (hr : fs[k]? = some roundF) {s : Nat → BitVec 64} : ∀ (l : List UInt64) (j : Nat) {g : GuestMem}, l ≠ [] → Flat g →
    (∀ i c, l[i]? = some c → c.toBitVec = keccakPRc 12 (j + i)) → (∀ i, i < 25 → lane g i = keccakPRounds 12 j s i) →
    (Stm.all (l.map fun c => put roundAt (.lit c) ++ .call k)).eval S fs (n + 1) d g = .ok g' →
    (∀ i, i < 25 → lane g' i = keccakPRounds 12 (j + l.length) s i) ∧ Keeps [(lanes, 448)] g g'
  | [], _, _, h, _, _, _, _ => absurd rfl h
  | [c], j, g, _, F, hc, hs, h => by
    obtain ⟨L, K⟩ := turn_ok hr F h
    refine ⟨fun i hi => ?_, K⟩
    rw [L i hi, hc 0 c rfl]
    show _ = keccakPRounds 12 (j + 1) s i
    rw [keccakPRounds_succ]; exact keccakRoundBV_congr _ hs i
  | c :: c' :: l, j, g, _, F, hc, hs, h => by
    obtain ⟨m, h1, h2⟩ := all_ok h
    obtain ⟨L, K⟩ := turn_ok hr F h1
    obtain ⟨L2, K2⟩ := turns_ok hr (s := s) (c' :: l) (j + 1) (g := m) (by simp) K.flat
      (fun i x hx => by rw [show j + 1 + i = j + (i + 1) by omega]; exact hc (i + 1) x hx)
      (fun i hi => by rw [L i hi, hc 0 c rfl, keccakPRounds_succ]; exact keccakRoundBV_congr _ hs i) h2
    refine ⟨fun i hi => ?_, K.trans K2⟩
    rw [L2 i hi]
    simp only [List.length_cons]
    rw [show j + 1 + (l.length + 1) = j + (l.length + 1 + 1) by omega]

theorem rounds12_are : ∀ i : Fin 12, rounds12[i.val]?.map UInt64.toBitVec = some (keccakPRc 12 i.val) := by decide +kernel

/-- The lanes went through the permutation, Keccak-p[1600] at 12 rounds. -/
def Permuted (g m : GuestMem) : Prop := ∀ i, i < 25 → lane m i = PanZk.Zkvm.SemVmRegionsEmit.keccakPRounds 12 12 (lane g) i

/-- **The permutation.** -/
theorem permute_ok {fRound : Nat} (hr : fs[fRound]? = some roundF) (F : Flat g) (h : (permuteF fRound).eval S fs n d g = .ok g') :
    Permuted g g' ∧ Keeps [(lanes, 448)] g g' := by
  cases n with
  | zero => cases h
  | succ n =>
    refine turns_ok hr rounds12 0 (by decide) F (fun i c hc => ?_) (fun _ _ => rfl) h
    have hi : i < 12 := (List.getElem?_eq_some_iff.1 hc).1
    have := rounds12_are ⟨i, hi⟩
    simp only [hc, Option.map_some, Option.some.injEq] at this
    rw [this, Nat.zero_add]

/-! ## One block -/

/-- The four words at `a` as a digest. -/
def dgAt4 (g : GuestMem) (a : UInt64) : Dg :=
  ⟨((g.load .b8 a).getD 0).toBitVec, ((g.load .b8 (a + 8)).getD 0).toBitVec, ((g.load .b8 (a + 16)).getD 0).toBitVec, ((g.load .b8 (a + 24)).getD 0).toBitVec⟩

/-- A lane written. -/
theorem lane_put {i o : Nat} (hi : i < 25) (ho : o = 8 * i) {e : E} (F : Flat g) (h : (Stm.st .b8 (lit lanes) o e).eval S fs (n + 1) d g = .ok g') :
    ∃ v, e.val g = some v ∧ (∀ j, j < 25 → lane g' j = if j = i then v.toBitVec else lane g j) ∧ Keeps [(lanes, 448)] g g' := by
  subst ho
  have h := Res.of_ok h
  simp only [E.val, lit, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, h⟩ := h
  rw [ofNat_off _ (by omega)] at h
  obtain ⟨c, K⟩ := cell_store F (by omega) h
  refine ⟨v, hv, fun j hj => ?_, K.widen fun w hw => ⟨_, List.mem_singleton_self _, ?_⟩⟩
  · show (cell g' j).toBitVec = _
    rw [c j (by omega)]
    split <;> rfl
  · cases List.mem_singleton.1 hw; simp only; omega

theorem clear_ok : ∀ (l : List Nat) {g : GuestMem}, l ≠ [] → (∀ i ∈ l, i < 25) → Flat g →
    (Stm.all (l.map fun i => .st .b8 (lit lanes) (8 * i) 0)).eval S fs (n + 1) d g = .ok g' →
    (∀ j, j < 25 → lane g' j = if j ∈ l then 0 else lane g j) ∧ Keeps [(lanes, 448)] g g'
  | [], _, h, _, _, _ => absurd rfl h
  | [i], g, _, hl, F, h => by
    obtain ⟨v, hv, L, K⟩ := lane_put (hl i (by simp)) rfl F h
    cases hv
    refine ⟨fun j hj => ?_, K⟩
    rw [L j hj]; simp only [List.mem_singleton]; rfl
  | i :: i' :: l, g, _, hl, F, h => by
    obtain ⟨m, h1, h2⟩ := all_ok h
    obtain ⟨v, hv, L, K⟩ := lane_put (hl i (by simp)) rfl F h1
    cases hv
    obtain ⟨L2, K2⟩ := clear_ok (i' :: l) (g := m) (by simp) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) K.flat h2
    refine ⟨fun j hj => ?_, K.trans K2⟩
    rw [L2 j hj, L j hj]
    by_cases a : j ∈ i' :: l
    · rw [ite_eq_left a, ite_eq_left (List.mem_cons_of_mem _ a)]
    · rw [ite_eq_right a]
      by_cases b : j = i
      · rw [ite_eq_left b, ite_eq_left (b ▸ List.mem_cons_self)]; rfl
      · rw [ite_eq_right b, ite_eq_right (fun x => (List.mem_cons.1 x).elim b a)]

theorem add_off (A : UInt64) {o k : Nat} (h : o + k < 32768) : A + off (.ofNat (o + k)) = A + off (.ofNat o) + .ofNat k := by
  rw [off_nat h, off_nat (by omega), UInt64.add_assoc, ofNat_add]

theorem add_toNat {B : UInt64} {k : Nat} (h : B.toNat + k < 2 ^ 64) : (B + .ofNat k).toNat = B.toNat + k := by
  rw [UInt64.toNat_add, lit_toNat (by have := B.toNat_lt; omega), Nat.mod_eq_of_lt h]

theorem copy32 (a b : E) (oa ob : Nat) : copy 32 a b oa ob =
    .all [.st .b8 a (oa + 0) (.ld .b8 b (ob + 0)), .st .b8 a (oa + 8) (.ld .b8 b (ob + 8)), .st .b8 a (oa + 16) (.ld .b8 b (ob + 16)), .st .b8 a (oa + 24) (.ld .b8 b (ob + 24))] := rfl

/-- Four words from elsewhere into the lanes from `i` on. -/
theorem take_ok {g0 : GuestMem} {i o : Nat} (hi : i + 4 ≤ 25) (hio : o = 8 * i) {a : E} {oa : Nat} {A : UInt64} (F0 : Flat g0)
    (ha : ∀ m, Keeps [(lanes, 448)] g0 m → a.val m = some A) (hoa : oa + 32 < 32768) (hA : (A + off (.ofNat oa)).toNat + 32 ≤ 2 ^ 64)
    (away : Off [(lanes, 448)] (A + off (.ofNat oa)).toNat 32) (K0 : Keeps [(lanes, 448)] g0 g) (h : (copy 32 (lit lanes) a o oa).eval S fs (n + 1) d g = .ok g') :
    (∀ j, j < 25 → lane g' j = if j < i ∨ i + 4 ≤ j then lane g j else (dgAt4 g0 (A + off (.ofNat oa))).words.getD (j - i) 0) ∧ Keeps [(lanes, 448)] g0 g' := by
  subst hio
  have rd : ∀ (k : Nat), k + 8 ≤ 32 → ∀ (m : GuestMem) (v : UInt64), Keeps [(lanes, 448)] g0 m → (E.ld .b8 a (oa + k)).val m = some v →
      v = (g0.load .b8 (A + off (.ofNat oa) + .ofNat k)).getD 0 := fun k hk m v K e => by
    simp only [E.val, ha m K, Option.bind_some] at e
    rw [add_off A (by omega), K.load F0 (w := .b8) fun w hw => ?_] at e
    · rw [e]; rfl
    · have := away w hw
      rw [add_toNat (by omega)]
      simp only [size]; omega
  rw [copy32] at h
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  obtain ⟨v0, e0, L0, K1⟩ := lane_put (i := i) (by omega) (by omega) K0.flat h1
  have K1 := K0.trans K1
  obtain ⟨v1, e1, L1, K2⟩ := lane_put (i := i + 1) (by omega) (by omega) K1.flat h2
  have K2 := K1.trans K2
  obtain ⟨v2, e2, L2, K3⟩ := lane_put (i := i + 2) (by omega) (by omega) K2.flat h3
  have K3 := K2.trans K3
  obtain ⟨v3, e3, L3, K4⟩ := lane_put (i := i + 3) (by omega) (by omega) K3.flat h4
  refine ⟨fun j hj => ?_, K3.trans K4⟩
  have r0 := rd 0 (by omega) _ _ K0 e0
  have r1 := rd 8 (by omega) _ _ K1 e1
  have r2 := rd 16 (by omega) _ _ K2 e2
  have r3 := rd 24 (by omega) _ _ K3 e3
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at r0
  rw [L3 j hj, L2 j hj, L1 j hj, L0 j hj]
  by_cases c : j < i ∨ i + 4 ≤ j
  · rw [ite_eq_left c, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right c]
    rcases (by omega : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3) with rfl | rfl | rfl | rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, r0, Nat.sub_self]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, r1, Nat.add_sub_cancel_left]; rfl
    · rw [ite_eq_right (by omega), ite_eq_left rfl, r2, Nat.add_sub_cancel_left]; rfl
    · rw [ite_eq_left rfl, r3, Nat.add_sub_cancel_left]; rfl

/-- The first four lanes to a place elsewhere. -/
theorem give_ok {g0 : GuestMem} {W : List (Nat × Nat)} {out : E} {oo : Nat} {O : UInt64} (hoo : oo + 32 < 32768)
    (hO : (O + off (.ofNat oo)).toNat + 32 ≤ 2 ^ 64) (ho : ∀ m, Keeps (((O + off (.ofNat oo)).toNat, 32) :: W) g0 m → out.val m = some O)
    (away : Off [(lanes, 448)] (O + off (.ofNat oo)).toNat 32) (K0 : Keeps W g0 g) (h : (copy 32 out (lit lanes) oo 0).eval S fs (n + 1) d g = .ok g') :
    dgAt4 g' (O + off (.ofNat oo)) = ⟨lane g 0, lane g 1, lane g 2, lane g 3⟩ ∧ Keeps (((O + off (.ofNat oo)).toNat, 32) :: W) g0 g' := by
  have cl : lanes = 12884903088 := rfl
  have far : lanes + 448 ≤ (O + off (.ofNat oo)).toNat ∨ (O + off (.ofNat oo)).toNat + 32 ≤ lanes := (away _ (List.mem_singleton_self _)).symm
  -- one word given
  have one : ∀ (i : Nat), i < 4 → ∀ m m' : GuestMem, Keeps (((O + off (.ofNat oo)).toNat, 32) :: W) g0 m →
      (Stm.st .b8 out (oo + 8 * i) (.ld .b8 (lit lanes) (0 + 8 * i))).eval S fs (n + 1) d m = .ok m' →
      ((m'.load .b8 (O + off (.ofNat oo) + .ofNat (8 * i))).getD 0).toBitVec = lane m i ∧ Keeps [((O + off (.ofNat oo)).toNat + 8 * i, 8)] m m' := fun i hi m m' K e => by
    have e := Res.of_ok e
    simp only [E.val, lit, ho m K, Option.bind_some, Option.bind_eq_some_iff] at e
    obtain ⟨v, hv, e⟩ := e
    rw [Nat.zero_add, ofNat_off _ (by omega)] at hv
    rw [add_off O (by omega)] at e
    have k := store_keeps K.flat e
    rw [add_toNat (by omega)] at k
    refine ⟨?_, k⟩
    rw [store_load K.flat e]
    show v.toBitVec = ((m.load _ _).getD 0).toBitVec
    rw [hv]; rfl
  generalize hP : O + off (.ofNat oo) = P at *
  have wide : ∀ {i : Nat}, i < 4 → ∀ {m m' : GuestMem}, Keeps [(P.toNat + 8 * i, 8)] m m' → Keeps ((P.toNat, 32) :: W) m m' := fun hi _ _ k =>
    k.widen fun w hw => ⟨_, List.mem_cons_self, by cases List.mem_singleton.1 hw; simp only; omega⟩
  have still : ∀ {i j : Nat}, i < 4 → j < 4 → ∀ {m m' : GuestMem}, Flat m → Keeps [(P.toNat + 8 * i, 8)] m m' → lane m' j = lane m j := fun hi hj _ _ F k => by
    unfold lane
    rw [k.wd F (by omega) fun w hw => ?_]
    cases List.mem_singleton.1 hw; simp only; omega
  have stay : ∀ {i j : Nat}, i < 4 → j < 4 → j ≠ i → ∀ {m m' : GuestMem}, Flat m → Keeps [(P.toNat + 8 * i, 8)] m m' →
      m'.load .b8 (P + .ofNat (8 * j)) = m.load .b8 (P + .ofNat (8 * j)) := fun hi hj ne _ _ F k => by
    refine k.load F (w := .b8) fun w hw => ?_
    cases List.mem_singleton.1 hw
    rw [add_toNat (by omega)]; simp only [size]; omega
  rw [copy32] at h
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  have K0 : Keeps ((P.toNat, 32) :: W) g0 g := K0.mono fun _ => List.mem_cons_of_mem _
  obtain ⟨a0, k0⟩ := one 0 (by omega) _ _ K0 h1
  have K1 := K0.trans (wide (by omega) k0)
  obtain ⟨a1, k1⟩ := one 1 (by omega) _ _ K1 h2
  have K2 := K1.trans (wide (by omega) k1)
  obtain ⟨a2, k2⟩ := one 2 (by omega) _ _ K2 h3
  have K3 := K2.trans (wide (by omega) k2)
  obtain ⟨a3, k3⟩ := one 3 (by omega) _ _ K3 h4
  refine ⟨?_, K3.trans (wide (by omega) k3)⟩
  have b0 : ((g'.load .b8 (P + .ofNat (8 * 0))).getD 0).toBitVec = lane g 0 := by
    rw [stay (by omega) (by omega) (by omega) K3.flat k3, stay (by omega) (by omega) (by omega) K2.flat k2, stay (by omega) (by omega) (by omega) K1.flat k1, a0]
  have b1 : ((g'.load .b8 (P + .ofNat (8 * 1))).getD 0).toBitVec = lane g 1 := by
    rw [stay (by omega) (by omega) (by omega) K3.flat k3, stay (by omega) (by omega) (by omega) K2.flat k2, a1, still (by omega) (by omega) K0.flat k0]
  have b2 : ((g'.load .b8 (P + .ofNat (8 * 2))).getD 0).toBitVec = lane g 2 := by
    rw [stay (by omega) (by omega) (by omega) K3.flat k3, a2, still (by omega) (by omega) K1.flat k1, still (by omega) (by omega) K0.flat k0]
  have b3 : ((g'.load .b8 (P + .ofNat (8 * 3))).getD 0).toBitVec = lane g 3 := by
    rw [a3, still (by omega) (by omega) K2.flat k2, still (by omega) (by omega) K1.flat k1, still (by omega) (by omega) K0.flat k0]
  rw [show UInt64.ofNat (8 * 0) = 0 from rfl, UInt64.add_zero] at b0
  unfold dgAt4
  rw [b0, ← b1, ← b2, ← b3]; rfl

theorem dgAt_four (f : Nat → BitVec 64) : dgAt ((List.range 4).map f) 0 = ⟨f 0, f 1, f 2, f 3⟩ := rfl

/-- **The compression.** `out` may be where `a` or `b` is. -/
theorem compress_ok {fRound fPermute : Nat} (hr : fs[fRound]? = some roundF) (hp : fs[fPermute]? = some (permuteF fRound)) (F : Flat g)
    {out a b : E} {oo oa ob : Nat} {O A B : UInt64}
    (ho : ∀ m, Keeps [((O + off (.ofNat oo)).toNat, 32), (lanes, 448)] g m → out.val m = some O)
    (ha : ∀ m, Keeps [(lanes, 448)] g m → a.val m = some A) (hb : ∀ m, Keeps [(lanes, 448)] g m → b.val m = some B)
    (hoo : oo + 32 < 32768) (hoa : oa + 32 < 32768) (hob : ob + 32 < 32768)
    (hO : (O + off (.ofNat oo)).toNat + 32 ≤ 2 ^ 64) (hA : (A + off (.ofNat oa)).toNat + 32 ≤ 2 ^ 64) (hB : (B + off (.ofNat ob)).toNat + 32 ≤ 2 ^ 64)
    (wO : Off [(lanes, 448)] (O + off (.ofNat oo)).toNat 32) (wA : Off [(lanes, 448)] (A + off (.ofNat oa)).toNat 32) (wB : Off [(lanes, 448)] (B + off (.ofNat ob)).toNat 32)
    (h : (compress fPermute out a b oo oa ob).eval S fs (n + 1) d g = .ok g') :
    dgAt4 g' (O + off (.ofNat oo)) = turbo (dgAt4 g (A + off (.ofNat oa))) (dgAt4 g (B + off (.ofNat ob))) ∧
      Keeps [(lanes, 448), ((O + off (.ofNat oo)).toNat, 32)] g g' := by
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨m5, h5, h⟩ := all_ok h
  obtain ⟨m6, h6, h7⟩ := all_ok h
  obtain ⟨L1, K1⟩ := clear_ok ((List.range 17).map (8 + ·)) (by decide) (by decide) F h1
  obtain ⟨L2, K2⟩ := take_ok (i := 0) (by omega) rfl F ha hoa hA wA K1 h2
  obtain ⟨L3, K3⟩ := take_ok (i := 4) (by omega) rfl F hb hob hB wB K2 h3
  obtain ⟨v4, e4, L4, k4⟩ := lane_put (i := 8) (by omega) rfl K3.flat h4
  cases e4
  obtain ⟨v5, e5, L5, k5⟩ := lane_put (i := 16) (by omega) rfl k4.flat h5
  cases e5
  obtain ⟨L6, k6⟩ := permute_ok hr k5.flat (called_ok hp h6)
  obtain ⟨D, K7⟩ := give_ok hoo hO ho wO (((K3.trans k4).trans k5).trans k6) h7
  refine ⟨?_, K7.mono fun w hw => (List.Perm.swap _ _ _).mem_iff.1 hw⟩
  have start : ∀ i, i < 25 → lane m5 i =
      sponge64InitState 0x1f (fun i => ((dgAt4 g (A + off (.ofNat oa))).words ++ (dgAt4 g (B + off (.ofNat ob))).words).getD i 0#64) i := fun i hi => by
    rw [L5 i hi, L4 i hi, L3 i hi, L2 i hi, L1 i hi]
    generalize dgAt4 g (A + off (.ofNat oa)) = x
    generalize dgAt4 g (B + off (.ofNat ob)) = y
    have all : ∀ i : Fin 25, 8 ≤ i.val → (if i.val = 16 then (0x8000000000000000 : UInt64).toBitVec else if i.val = 8 then (0x1F : UInt64).toBitVec else 0) = sponge64PadLimb 0x1f i.val := by
      decide +kernel
    by_cases c : i < 8
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [sponge64InitState, c, ite_false]
      rw [← all ⟨i, hi⟩ (by simp only; omega), ite_eq_left (show i < 4 ∨ 4 + 4 ≤ i by omega), ite_eq_left (show i < 0 ∨ 0 + 4 ≤ i by omega),
        ite_eq_left (List.mem_map.2 ⟨i - 8, List.mem_range.2 (by omega), by omega⟩)]
      rfl
  have go : ∀ i, i < 25 → lane m6 i = keccakPRounds 12 12
      (sponge64InitState 0x1f fun i => ((dgAt4 g (A + off (.ofNat oa))).words ++ (dgAt4 g (B + off (.ofNat ob))).words).getD i 0#64) i := fun i hi => by
    rw [L6 i hi]
    have cong : ∀ (k : Nat) {s t : Nat → BitVec 64}, (∀ j, j < 25 → s j = t j) → ∀ j, j < 25 → keccakPRounds 12 k s j = keccakPRounds 12 k t j := fun k => by
      induction k with
      | zero => exact fun e => e
      | succ k ih => intro s t e j _; rw [keccakPRounds_succ, keccakPRounds_succ]; exact keccakRoundBV_congr _ (ih e) j
    exact cong 12 start i hi
  rw [D, go 0 (by omega), go 1 (by omega), go 2 (by omega), go 3 (by omega)]
  exact (dgAt_four _).symm
end

#assert_std_axioms round_ok permute_ok compress_ok

end SolanaLift.Vault
