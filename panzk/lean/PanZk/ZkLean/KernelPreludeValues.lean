-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelEntries
import PanZk.ZkLean.KernelPrelude

/-!
# PanZk.ZkLean.KernelPreludeValues — what the constants of the prelude stand for in a set model

`preludeVal M` gives each constant of `PanZk.ZkLean.KernelPrelude` its value and type: `Eq` and `Exists` as in `PanZk.ZkLean.KernelFixture`, `And` and
`True` by truth, `Nat`, bits, `add` and `num` as Lean's own (`Rep`), and the recursors of the two types from their descriptions (`natData`,
`bitsData`). `HasPrelude C`: the values `C` of an environment's names are these at the names of the prelude. Every environment over the
prelude is an instance, and the lemmas about its constants are stated for all of them.
-/

namespace PanZk.ZkLean.KernelPreludeModel

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.KernelData
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.VkRefinement (add)
open PanZk.ZkLean.VaultFloor (Bits num)
open Rep

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N}

/-! ## Numbers and bits -/

def natData : Data := ⟨iNat, iNatRec, 1, [(iNatZero, []), (iNatSucc, [.self])]⟩
def bitsData : Data := ⟨iBits, iBitsRec, 1, [(iBitsNil, []), (iBitsB0, [.self]), (iBitsB1, [.self])]⟩

theorem nat_con (n : Nat) : n + 1 = natData.con 1 [n] := by
  show n + 1 = 1 + (1 * n + 0)
  omega

def bitsCode : Bits → Nat
  | .nil => bitsData.con 0 []
  | .b0 b => bitsData.con 1 [bitsCode b]
  | .b1 b => bitsData.con 2 [bitsCode b]

def bitsAlg : Nat → List Nat → List Bits → Bits
  | 1, _, [b] => .b0 b
  | 2, _, [b] => .b1 b
  | _, _, _ => .nil

abbrev bitsAt : Nat → Bits := bitsData.fold rfl bitsAlg

theorem bitsAt_code (b : Bits) : bitsAt (bitsCode b) = b := by induction b <;> code_case

theorem bits_surj : ∀ n, ∃ b, bitsCode b = n :=
  Data.ind_ctors (S := bitsData) rfl ⟨⟨.nil, rfl⟩, fun _ ⟨b, h⟩ => ⟨.b0 b, h ▸ rfl⟩, fun _ ⟨b, h⟩ => ⟨.b1 b, h ▸ rfl⟩, trivial⟩

noncomputable instance : Rep M Bits := .coded bitsCode bitsAt bitsAt_code (enc_dec bitsAt_code bits_surj)
instance : IsCode M Bits bitsCode := ⟨rfl, fun _ => rfl, bits_surj⟩

/-! ## Logic -/

/-- `And` of any two elements of `U 0`. -/
noncomputable def andv (p q : M.V) : M.V := c (p = M.tr ∧ q = M.tr)
noncomputable def andRec (u : Nat) : Pt M :=
  (M.lam (M.U 0) fun p => M.lam (M.U 0) fun q => M.lam (M.pi (andv p q) fun _ => M.U u) fun m =>
      M.lam (M.pi p fun _ => M.pi q fun _ => M.app m M.pt) fun h => M.lam (andv p q) fun _ => M.app (M.app h M.pt) M.pt,
   M.pi (M.U 0) fun p => M.pi (M.U 0) fun q => M.pi (M.pi (andv p q) fun _ => M.U u) fun m =>
      M.pi (M.pi p fun _ => M.pi q fun _ => M.app m M.pt) fun _ => M.pi (andv p q) fun t => M.app m t)
noncomputable def trueRec (u : Nat) : Pt M :=
  (M.lam (M.pi M.tr fun _ => M.U u) fun m => M.lam (M.app m M.pt) fun h => M.lam M.tr fun _ => h,
   M.pi (M.pi M.tr fun _ => M.U u) fun m => M.pi (M.app m M.pt) fun _ => M.pi M.tr fun t => M.app m t)

/-! ## The constants -/

variable (M) in
/-- An element of a type, as the value of a constant. -/
noncomputable abbrev lean {T : Type} [Rep M T] (t : T) : Pt M := (c t, D T)

variable (M) in
noncomputable def preludeVal (i : Nat) (ns : List Nat) : Pt M :=
  match i with
  | iEq => KernelModel.constVal M 10 ns
  | iEqRec => KernelModel.constVal M 12 ns
  | iExists => KernelModel.constVal M 30 ns
  | iAnd => (M.lam (M.U 0) fun p => M.lam (M.U 0) fun q => andv p q, M.pi (M.U 0) fun _ => M.pi (M.U 0) fun _ => M.U 0)
  | iAndRec => andRec (ns.getD 0 0)
  | iTrue => lean M True
  | iTrueRec => trueRec (ns.getD 0 0)
  | iNat | iBits => (M.nat, M.U 1)
  | iNatZero => lean M 0
  | iNatSucc => lean M Nat.succ
  | iNatRec => natData.recV rfl (ns.getD 0 0)
  | iBitsNil => lean M Bits.nil
  | iBitsB0 => lean M Bits.b0
  | iBitsB1 => lean M Bits.b1
  | iBitsRec => bitsData.recV rfl (ns.getD 0 0)
  | iAdd => lean M add
  | iNum => lean M num
  | _ => (M.pt, M.tr)

/-- The names of the prelude stand for what the prelude says. -/
class HasPrelude (C : Vals M) : Prop where
  val : ∀ i ns, i ≤ 25 → C i ns = preludeVal M i ns

variable {C : Vals M} [HasPrelude C] {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

theorem pv (i : Nat) (ns : List Nat) (h : i ≤ 25 := by decide) : C i ns = preludeVal M i ns := HasPrelude.val i ns h

theorem ty_nat : IsT C ℓ ρ (k iNat) σ Nat := h_const (pv _ _) M.nat_U
theorem ty_bits : IsT C ℓ ρ (k iBits) σ Bits := h_const (pv _ _) M.nat_U
theorem v_zero {us : List Level} : V C ℓ ρ (.const iNatZero us) σ (0 : Nat) := v_const (pv _ _)
theorem v_succ {us : List Level} : V C ℓ ρ (.const iNatSucc us) σ Nat.succ := v_const (pv _ _)
theorem v_bnil {us : List Level} : V C ℓ ρ (.const iBitsNil us) σ Bits.nil := v_const (pv _ _)
theorem v_b0 {us : List Level} : V C ℓ ρ (.const iBitsB0 us) σ Bits.b0 := v_const (pv _ _)
theorem v_b1 {us : List Level} : V C ℓ ρ (.const iBitsB1 us) σ Bits.b1 := v_const (pv _ _)
theorem v_add : V C ℓ ρ (k iAdd) σ add := v_const (pv _ _)
theorem v_numC : V C ℓ ρ (k iNum) σ num := v_const (pv _ _)

theorem isNat : IsData C natData :=
  isData rfl (fun _ => pv _ _) (by simp [Data.others, natData])
    ⟨fun _ => pv (C := C) iNatZero _ ▸ Data.con_nil (T := Nat) rfl,
     fun _ => pv (C := C) iNatSucc _ ▸ Data.con_step (A := Nat) fun n => Data.con_nil (T := Nat) (nat_con n), trivial⟩ fun _ => pv _ _

theorem isBits : IsData C bitsData :=
  isData rfl (fun _ => pv _ _) (by simp [Data.others, bitsData])
    ⟨fun _ => pv (C := C) iBitsNil _ ▸ Data.con_nil (T := Bits) rfl,
     fun _ => pv (C := C) iBitsB0 _ ▸ Data.con_step (A := Bits) fun _ => Data.con_nil (T := Bits) rfl,
     fun _ => pv (C := C) iBitsB1 _ ▸ Data.con_step (A := Bits) fun _ => Data.con_nil (T := Bits) rfl, trivial⟩ fun _ => pv _ _

/-- `Nat.rec` with a motive that is one type. -/
theorem v_natRec {X : Type} [Rep M X] {R z s : Expr} {a : X} {g : Nat → X → X} (hR : ∀ p, IsT C ℓ ρ R (p :: σ) X)
    (hz : V C ℓ ρ z σ a) (hs : V C ℓ ρ s σ g) :
    V C ℓ ρ (.app (.app (.app (.const iNatRec [.succ .zero]) (.lam (k iNat) R)) z) s) σ fun n : Nat => (Nat.rec a g n : X) :=
  Data.v_rec (T := Nat) (S := natData) (es := [z, s]) (hs := [c a, c g]) isNat hR ⟨hz, hs, trivial⟩ fun n => by
    induction n with
    | zero =>
      show natData.R _ _ (natData.con 0 []) = _
      rec_case
    | succ n ih =>
      refine (congrArg _ (nat_con n)).trans ?_
      rec_case

theorem v_bitsRec {X : Type} [Rep M X] {R z f g : Expr} {a : X} {F G : Bits → X → X} (hR : ∀ p, IsT C ℓ ρ R (p :: σ) X)
    (hz : V C ℓ ρ z σ a) (hf : V C ℓ ρ f σ F) (hg : V C ℓ ρ g σ G) :
    V C ℓ ρ (.app (.app (.app (.app (.const iBitsRec [.succ .zero]) (.lam (k iBits) R)) z) f) g) σ fun b : Bits => (Bits.rec a F G b : X) :=
  Data.v_rec (T := Bits) (S := bitsData) (es := [z, f, g]) (hs := [c a, c F, c G]) isBits hR ⟨hz, hf, hg, trivial⟩ fun b => by
    induction b <;> rec_case

/-! ## The definitions, and numbers as terms -/

theorem d_add : V C ℓ ρ addBody σ add :=
  v_lam (h_ty ty_nat) fun a : Nat => v_lam (h_ty ty_nat) fun b : Nat =>
    v_app (v_natRec (X := Nat) (a := a) (g := fun _ r => Nat.succ r) (fun _ => ty_nat) (v_var rfl)
      (v_lam (h_ty ty_nat) fun _ : Nat => v_lam (h_ty ty_nat) fun _ : Nat => v_app v_succ (v_var rfl))) (v_var (t := b) rfl)

theorem d_num : V C ℓ ρ numBody σ num :=
  v_lam (h_ty ty_bits) fun b : Bits =>
    v_app (v_bitsRec (X := Nat) (a := 0) (F := fun _ r => add r r) (G := fun _ r => Nat.succ (add r r)) (fun _ => ty_nat) v_zero
      (v_lam (h_ty ty_bits) fun _ : Bits => v_lam (h_ty ty_nat) fun r : Nat => v_app (v_app v_add (v_var (t := r) rfl)) (v_var (t := r) rfl))
      (v_lam (h_ty ty_bits) fun _ : Bits => v_lam (h_ty ty_nat) fun r : Nat => v_app v_succ (v_app (v_app v_add (v_var (t := r) rfl)) (v_var (t := r) rfl))))
      (v_var (t := b) rfl)

theorem v_index : ∀ n, V C ℓ ρ (indexE n) σ n
  | 0 => v_zero
  | n + 1 => v_app (A := Nat) (x := n) v_succ (v_index n)

theorem v_bitsE : ∀ b, V C ℓ ρ (bitsE b) σ b
  | .nil => v_bnil
  | .b0 b => v_app v_b0 (v_bitsE b)
  | .b1 b => v_app v_b1 (v_bitsE b)

end PanZk.ZkLean.KernelPreludeModel
