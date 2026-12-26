-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Stages
import SolanaLift.Vault.VaultFields

/-!
# A run on symbols in legs

A handler's run on symbols may be more than the kernel has room for at once. Here it goes on from the states that the leg before came to, which are written out (`states%`): the kernel checks each leg by itself, and
`Comes.more` joins them. Nothing of a state is lost between two legs but what was done to come there (`Trail.bare`).
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

deriving instance DecidableEq for Join

/-! ## States as terms

`states% t` is the value of `t`, worked out and put down as a term, with what it has more than once shared. Nothing takes it for the value but a proof that says so. -/

namespace Legs
open Lean

instance : ToExpr UInt64 := ⟨fun v => mkApp (mkConst ``UInt64.ofNat) (mkRawNatLit v.toNat), mkConst ``UInt64⟩
instance : ToExpr UInt32 := ⟨fun v => mkApp (mkConst ``UInt32.ofNat) (mkRawNatLit v.toNat), mkConst ``UInt32⟩
instance : ToExpr UInt8 := ⟨fun v => mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit v.toNat), mkConst ``UInt8⟩
instance : ToExpr Int16 := ⟨fun v => mkApp (mkConst ``Int16.ofNat) (mkRawNatLit v.toUInt16.toNat), mkConst ``Int16⟩
instance : ToExpr Int32 := ⟨fun v => mkApp (mkConst ``Int32.ofNat) (mkRawNatLit v.toUInt32.toNat), mkConst ``Int32⟩
deriving instance ToExpr for MemWidth
deriving instance ToExpr for AluOp
deriving instance ToExpr for EndianKind
deriving instance ToExpr for JmpCond
deriving instance ToExpr for Insn
deriving instance ToExpr for Bop
deriving instance ToExpr for E
deriving instance ToExpr for Test
deriving instance ToExpr for Stm
deriving instance ToExpr for V
deriving instance ToExpr for Cell
deriving instance ToExpr for Fact
deriving instance ToExpr for Sym
deriving instance ToExpr for Call
deriving instance ToExpr for After
deriving instance ToExpr for Act
deriving instance ToExpr for Ev
deriving instance ToExpr for Trail
deriving instance ToExpr for Span
deriving instance ToExpr for Join

open Elab Term in
elab "states% " t:term : term <= ty => do
  let v ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← Meta.mkAppM ``toExpr #[← instantiateMVars v]
  let r ← unsafe Meta.evalExpr Expr (mkConst ``Expr) (← instantiateMVars e)
  return ShareCommon.shareCommon' r
end Legs

/-- A state, without what was done to come to it. -/
def Trail.bare (a : Trail) : Trail := ⟨⟨a.at_.sym, [], []⟩, []⟩

/-- From each of the states `mid` through the statements `p`. A state that cannot be is left out. -/
def goOn (U : List Nat) (J : List Join) (p : List Stm) (mid : List Trail) : Option (List Trail) :=
  (mid.mapM fun (a : Trail) => if a.bare.tight then sweep U J 9000 ⟨⟨a.at_.sym, [], p⟩, []⟩ else none).map fun (l : List (List Trail)) => (l.flatten.filter fun (o : Trail) => !never o.at_.sym.facts).map Trail.bare

section
variable {S : Runtime} {U : List Nat} {J : List Join} {ε₀ : Env} {g : GuestMem}

/-- Every run through the statements `p` from `g` comes to one of these states. -/
def Comes_ (S : Runtime) (U : List Nat) (ε₀ : Env) (g : GuestMem) (p : List Stm) (mid : List Trail) : Prop :=
  ∀ {g' : GuestMem}, Runs S statements p g g' → ∃ o ∈ mid, ∃ ε, ε.base = ε₀.base ∧ ε.ext = ε₀.ext ∧ ε.g0 = ε₀.g0 ∧ Holds ε U o.at_.sym g'

theorem Comes_.more (T : Tidy' S) (Y : SystemDoes S) (gd : Ground ε₀ U) {p q : List Stm} {mid mid' : List Trail} (h : Comes_ S U ε₀ g p mid) (e : goOn U J q mid = some mid') : Comes_ S U ε₀ g (p ++ q) mid' := by
  intro r
  obtain ⟨m, r1, r2⟩ := Runs.cut r
  obtain ⟨o, ho, ε, b1, b2, b3, H⟩ := h r1
  obtain ⟨ls, hl, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨l, hm, e⟩ : ∃ l ∈ ls, (if o.bare.tight then sweep U J 9000 ⟨⟨o.at_.sym, [], q⟩, []⟩ else none) = some l := get hl o ho
  split at e
  · rename_i t
    have gd' : Ground ε U := ⟨by have := gd.long; unfold Env.Long Env.at_ at *; rw [b1, b2, b3]; exact this, by rw [b1]; exact gd.low⟩
    obtain ⟨o', ho', ε', G, H', -, -⟩ := sweep_sound T Y 9000 e t H gd' (fun _ h => by cases h) (fun _ h => by cases h) r2
    exact ⟨o'.bare, List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_flatten.2 ⟨l, hm, ho'⟩, by rw [never_no H'.facts]; rfl⟩), ε', G.base.trans b1, G.ext.trans b2, G.g0.trans b3, H'⟩
  · cases e
where get {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ a ∈ l, ∃ b ∈ l', f a = some b
  | [], _, _, a, ha => by cases ha
  | x :: l, l', h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hs, rfl⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨y, List.mem_cons_self, hy⟩
    · obtain ⟨b, h1, h2⟩ := get hs a ha; exact ⟨b, List.mem_cons_of_mem _ h1, h2⟩

end

#assert_std_axioms Comes_.more
end SolanaLift.Vault
