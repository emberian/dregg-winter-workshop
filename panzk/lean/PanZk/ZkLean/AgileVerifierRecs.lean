-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.AgileVerifierValues

/-!
# PanZk.ZkLean.AgileVerifierRecs — the types of the verifier statements are what their declarations say

For each type, that its names stand for what its description says (`isTm` …), from which `PanZk.ZkLean.KernelData` has its recursor and the
recursor's rules, and that with a motive that is one type the recursor is Lean's (`v_tmRec` …).
-/

namespace PanZk.ZkLean.AgileVerifierModel

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.AgileVerifierEnv PanZk.ZkLean.KernelData PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.VaultFloor (Bits)
open PanZk.ZkLean.AgileVerifier (Tm Fm Code Tms Nats Ports Lbls)
open Rep

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-! ## `Tm` -/

theorem isTm : IsData (vals M) tmData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, tmData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_step (A := Bits) fun _ => Data.con_nil (T := Tm) rfl,
     fun _ => Data.con_step (A := Nat) fun _ => Data.con_nil (T := Tm) rfl,
     fun _ => Data.con_step (A := Tm) fun _ => Data.con_step (A := Tm) fun _ => Data.con_nil (T := Tm) rfl,
     fun _ => Data.con_step (A := Tm) fun _ => Data.con_step (A := Tm) fun _ => Data.con_nil (T := Tm) rfl,
     fun _ => Data.con_step (A := Tm) fun _ => Data.con_step (A := Tm) fun _ => Data.con_nil (T := Tm) rfl,
     fun _ => Data.con_step (A := Tm) fun _ => Data.con_step (A := Tm) fun _ => Data.con_nil (T := Tm) rfl,
     fun _ => Data.con_step (A := Bits) fun _ => Data.con_step (A := Tm) fun _ => Data.con_step (A := Tm) fun _ => Data.con_nil (T := Tm) rfl,
     fun _ => Data.con_step (A := Tm) fun _ => Data.con_step (A := Tm) fun _ => Data.con_step (A := Tm) fun _ => Data.con_step (A := Tm) fun _ => Data.con_nil (T := Tm) rfl,
     fun _ => Data.con_step (A := Nat) fun _ => Data.con_nil (T := Tm) rfl, trivial⟩ fun _ => rfl

theorem v_tmRec {X : Type} [Rep M X] {R e0 e1 e2 e3 e4 e5 e6 e7 e8 : Expr} {A' : Bits → X} {B' : Nat → X} {C' : Tm → Tm → X → X → X} {D' : Tm → Tm → X → X → X} {E' : Tm → Tm → X → X → X} {F' : Tm → Tm → X → X → X} {G' : Bits → Tm → Tm → X → X → X} {H' : Tm → Tm → Tm → Tm → X → X → X → X → X} {I' : Nat → X}
    (hR : ∀ p, IsT (vals M) ℓ ρ R (p :: σ) X) (h0 : V (vals M) ℓ ρ e0 σ A') (h1 : V (vals M) ℓ ρ e1 σ B') (h2 : V (vals M) ℓ ρ e2 σ C') (h3 : V (vals M) ℓ ρ e3 σ D') (h4 : V (vals M) ℓ ρ e4 σ E') (h5 : V (vals M) ℓ ρ e5 σ F') (h6 : V (vals M) ℓ ρ e6 σ G') (h7 : V (vals M) ℓ ρ e7 σ H') (h8 : V (vals M) ℓ ρ e8 σ I') :
    V (vals M) ℓ ρ (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.const iTmRec [.succ .zero]) (.lam (k iTm) R)) e0) e1) e2) e3) e4) e5) e6) e7) e8) σ (@Tm.rec (fun _ => X) A' B' C' D' E' F' G' H' I' : Tm → X) :=
  Data.v_rec (T := Tm) (S := tmData) (es := [e0, e1, e2, e3, e4, e5, e6, e7, e8]) (hs := [c A', c B', c C', c D', c E', c F', c G', c H', c I']) isTm hR
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, trivial⟩ fun t => by induction t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_tmRec (fun _ => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)

/-! ## `Fm` -/

theorem isFm : IsData (vals M) fmData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, fmData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_nil (T := Fm) rfl,
     fun _ => Data.con_step (A := Tm) fun _ => Data.con_step (A := Tm) fun _ => Data.con_nil (T := Fm) rfl,
     fun _ => Data.con_step (A := Fm) fun _ => Data.con_step (A := Fm) fun _ => Data.con_nil (T := Fm) rfl,
     fun _ => Data.con_step (A := Fm) fun _ => Data.con_step (A := Fm) fun _ => Data.con_nil (T := Fm) rfl, trivial⟩ fun _ => rfl

theorem v_fmRec {X : Type} [Rep M X] {R e0 e1 e2 e3 : Expr} {A' : X} {B' : Tm → Tm → X} {C' : Fm → Fm → X → X → X} {D' : Fm → Fm → X → X → X}
    (hR : ∀ p, IsT (vals M) ℓ ρ R (p :: σ) X) (h0 : V (vals M) ℓ ρ e0 σ A') (h1 : V (vals M) ℓ ρ e1 σ B') (h2 : V (vals M) ℓ ρ e2 σ C') (h3 : V (vals M) ℓ ρ e3 σ D') :
    V (vals M) ℓ ρ (.app (.app (.app (.app (.app (.const iFmRec [.succ .zero]) (.lam (k iFm) R)) e0) e1) e2) e3) σ (@Fm.rec (fun _ => X) A' B' C' D' : Fm → X) :=
  Data.v_rec (T := Fm) (S := fmData) (es := [e0, e1, e2, e3]) (hs := [c A', c B', c C', c D']) isFm hR
    ⟨h0, h1, h2, h3, trivial⟩ fun t => by induction t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_fmRec (fun _ => ?_) ?_ ?_ ?_ ?_)

/-! ## `Code` -/

theorem isCode : IsData (vals M) codeData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, codeData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_step (A := Tm) fun _ => Data.con_nil (T := Code) rfl,
     fun _ => Data.con_step (A := Fm) fun _ => Data.con_nil (T := Code) rfl,
     fun _ => Data.con_step (A := Code) fun _ => Data.con_step (A := Code) fun _ => Data.con_nil (T := Code) rfl,
     fun _ => Data.con_step (A := Bits) fun _ => Data.con_step (A := Code) fun _ => Data.con_nil (T := Code) rfl, trivial⟩ fun _ => rfl

theorem v_codeRec {X : Type} [Rep M X] {R e0 e1 e2 e3 : Expr} {A' : Tm → X} {B' : Fm → X} {C' : Code → Code → X → X → X} {D' : Bits → Code → X → X}
    (hR : ∀ p, IsT (vals M) ℓ ρ R (p :: σ) X) (h0 : V (vals M) ℓ ρ e0 σ A') (h1 : V (vals M) ℓ ρ e1 σ B') (h2 : V (vals M) ℓ ρ e2 σ C') (h3 : V (vals M) ℓ ρ e3 σ D') :
    V (vals M) ℓ ρ (.app (.app (.app (.app (.app (.const iCodeRec [.succ .zero]) (.lam (k iCode) R)) e0) e1) e2) e3) σ (@Code.rec (fun _ => X) A' B' C' D' : Code → X) :=
  Data.v_rec (T := Code) (S := codeData) (es := [e0, e1, e2, e3]) (hs := [c A', c B', c C', c D']) isCode hR
    ⟨h0, h1, h2, h3, trivial⟩ fun t => by induction t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_codeRec (fun _ => ?_) ?_ ?_ ?_ ?_)

/-! ## `Tms` -/

theorem isTms : IsData (vals M) tmsData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, tmsData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_nil (T := Tms) rfl,
     fun _ => Data.con_step (A := Tm) fun _ => Data.con_step (A := Tms) fun _ => Data.con_nil (T := Tms) rfl, trivial⟩ fun _ => rfl

theorem v_tmsRec {X : Type} [Rep M X] {R e0 e1 : Expr} {A' : X} {B' : Tm → Tms → X → X}
    (hR : ∀ p, IsT (vals M) ℓ ρ R (p :: σ) X) (h0 : V (vals M) ℓ ρ e0 σ A') (h1 : V (vals M) ℓ ρ e1 σ B') :
    V (vals M) ℓ ρ (.app (.app (.app (.const iTmsRec [.succ .zero]) (.lam (k iTms) R)) e0) e1) σ (@Tms.rec (fun _ => X) A' B' : Tms → X) :=
  Data.v_rec (T := Tms) (S := tmsData) (es := [e0, e1]) (hs := [c A', c B']) isTms hR
    ⟨h0, h1, trivial⟩ fun t => by induction t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_tmsRec (fun _ => ?_) ?_ ?_)

/-! ## `Nats` -/

theorem isNats : IsData (vals M) natsData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, natsData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_nil (T := Nats) rfl,
     fun _ => Data.con_step (A := Nat) fun _ => Data.con_step (A := Nats) fun _ => Data.con_nil (T := Nats) rfl, trivial⟩ fun _ => rfl

theorem v_natsRec {X : Type} [Rep M X] {R e0 e1 : Expr} {A' : X} {B' : Nat → Nats → X → X}
    (hR : ∀ p, IsT (vals M) ℓ ρ R (p :: σ) X) (h0 : V (vals M) ℓ ρ e0 σ A') (h1 : V (vals M) ℓ ρ e1 σ B') :
    V (vals M) ℓ ρ (.app (.app (.app (.const iNatsRec [.succ .zero]) (.lam (k iNats) R)) e0) e1) σ (@Nats.rec (fun _ => X) A' B' : Nats → X) :=
  Data.v_rec (T := Nats) (S := natsData) (es := [e0, e1]) (hs := [c A', c B']) isNats hR
    ⟨h0, h1, trivial⟩ fun t => by induction t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_natsRec (fun _ => ?_) ?_ ?_)

/-! ## `Ports` -/

theorem isPorts : IsData (vals M) portsData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, portsData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_nil (T := Ports) rfl,
     fun _ => Data.con_step (A := Nat) fun _ => Data.con_step (A := Bits) fun _ => Data.con_step (A := Ports) fun _ => Data.con_nil (T := Ports) rfl, trivial⟩ fun _ => rfl

theorem v_portsRec {X : Type} [Rep M X] {R e0 e1 : Expr} {A' : X} {B' : Nat → Bits → Ports → X → X}
    (hR : ∀ p, IsT (vals M) ℓ ρ R (p :: σ) X) (h0 : V (vals M) ℓ ρ e0 σ A') (h1 : V (vals M) ℓ ρ e1 σ B') :
    V (vals M) ℓ ρ (.app (.app (.app (.const iPortsRec [.succ .zero]) (.lam (k iPorts) R)) e0) e1) σ (@Ports.rec (fun _ => X) A' B' : Ports → X) :=
  Data.v_rec (T := Ports) (S := portsData) (es := [e0, e1]) (hs := [c A', c B']) isPorts hR
    ⟨h0, h1, trivial⟩ fun t => by induction t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_portsRec (fun _ => ?_) ?_ ?_)

/-! ## `Lbls` -/

theorem isLbls : IsData (vals M) lblsData :=
  isData rfl (fun _ => rfl) (by simp [Data.others, lblsData] <;> repeat' first | exact rfl | apply And.intro)
    ⟨fun _ => Data.con_nil (T := Lbls) rfl,
     fun _ => Data.con_step (A := Nat) fun _ => Data.con_step (A := Code) fun _ => Data.con_step (A := Lbls) fun _ => Data.con_nil (T := Lbls) rfl, trivial⟩ fun _ => rfl

theorem v_lblsRec {X : Type} [Rep M X] {R e0 e1 : Expr} {A' : X} {B' : Nat → Code → Lbls → X → X}
    (hR : ∀ p, IsT (vals M) ℓ ρ R (p :: σ) X) (h0 : V (vals M) ℓ ρ e0 σ A') (h1 : V (vals M) ℓ ρ e1 σ B') :
    V (vals M) ℓ ρ (.app (.app (.app (.const iLblsRec [.succ .zero]) (.lam (k iLbls) R)) e0) e1) σ (@Lbls.rec (fun _ => X) A' B' : Lbls → X) :=
  Data.v_rec (T := Lbls) (S := lblsData) (es := [e0, e1]) (hs := [c A', c B']) isLbls hR
    ⟨h0, h1, trivial⟩ fun t => by induction t <;> rec_case

macro_rules | `(tactic| den_rec) => `(tactic| refine v_lblsRec (fun _ => ?_) ?_ ?_)

end PanZk.ZkLean.AgileVerifierModel
