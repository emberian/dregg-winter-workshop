-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldReached

/-! A partial evaluator for the initializer. Every read must be known, every store aligned and in its declared write set. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


abbrev MapW := Nat → Option Nat
abbrev Zone := Nat → Bool
abbrev Image := MapW × List Nat

def Agrees (m : MapW) (f : Mem) := ∀ i x, m i = some x → reg f i = x
def Kept (w : Zone) (f g : Mem) := ∀ i, w i = false → reg g i = reg f i

structure Tracks (w : Zone) (base : Mem) (m : MapW) (f : Mem) : Prop where
  known : Agrees m f
  kept : Kept w base f

def Models (e : Env) (w : Zone) (base : Mem) (z : Image) (t : Frame.State) :=
  ∃ f, Tracks w base z.1 f ∧ Line e.w f z.2 t

def writeW (m : MapW) (a v : Nat) : MapW := fun j => if j = a then some v else m j

def cCore (w : Zone) (n : Nat) (m : MapW) (s : List Nat) : Option Image :=
  if n = 81 then
    match s with
    | a::r => if a%32 = 0 then (m (a/32)).map (fun x => (m,x::r)) else none
    | _ => none
  else if n = 82 then
    match s with
    | a::x::r =>
      if a%32 = 0 ∧ w (a/32) ∧ x < 2^256 then some (writeW m (a/32) x,r) else none
    | _ => none
  else if [1,2,3,4,6,8,9,16,17,20,21,22,23,24,27,28,95].contains n then
    (pcore [] n (fun _ => 0) s).map fun q => (m,q.2)
  else none

def cPrim (w : Zone) : PrimOp → Image → Option Image
  | .coreOp b, (m,s) => cCore w b.toNat m s
  | .pushBytes bs, (m,s) =>
    if 1 ≤ bs.length ∧ bs.length ≤ 32 then some (m,Bytes.toNat bs::s) else none

variable {e : Env} {base f : Mem} {m : MapW} {w : Zone} {s : List Nat} {z : Image}

theorem Tracks.set (h : Tracks w base m f) {i v : Nat} (hi : w i) (hv : v < 2^256) :
    Tracks w base (writeW m i v) (put f i v) := by
  constructor
  · intro j x hx
    unfold writeW at hx
    split at hx
    · rename_i eq; subst j; cases hx; exact same _ _ hv
    · rename_i ne; rw [other _ _ ne]; exact h.known _ _ hx
  · intro j hj
    have ne : j ≠ i := by intro eq;subst j; rw [hi] at hj;contradiction
    rw [other _ _ ne,h.kept _ hj]

private theorem alu (cd : Bytes) (F : Mem) (s t : List Nat) (op : Nat)
    (ok : [1,2,3,4,6,8,9,16,17,20,21,22,23,24,27,28,95].contains op = true)
    (h : ((pcore [] op (fun _ => 0) s).map Prod.snd) = some t) :
    pcore cd op F s = some (F,t) := by
  simp only [List.contains_cons,List.contains_nil,Bool.or_eq_true,beq_iff_eq,
    Bool.false_eq_true,or_false] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases s with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩ <;>
    first | contradiction | (cases h; rfl)

theorem core_match (cd : Bytes) (p : Tracks w base m f) {n : Nat} (h : cCore w n m s = some z) :
    ∃ g, Tracks w base z.1 g ∧ pcore cd n f s = some (g,z.2) := by
  unfold cCore at h
  split at h
  · rename_i eq; subst n
    cases s with
    | nil => contradiction
    | cons a r =>
      dsimp only at h
      split at h
      · rename_i aligned
        cases h1 : m (a/32) with
        | none => simp [h1] at h
        | some x =>
          rw [h1,Option.map_some] at h
          cases h
          have hx := p.known _ _ h1
          rw [reg,show 32*(a/32)=a by omega] at hx
          exact ⟨f,p,by rw [← hx];rfl⟩
      · contradiction
  split at h
  · rename_i eq; subst n
    rcases s with _ | ⟨a,_|⟨x,r⟩⟩
    · contradiction
    · contradiction
    dsimp only at h
    split at h
    · rename_i ok
      cases h
      refine ⟨_, p.set ok.2.1 ok.2.2, ?_⟩
      unfold put
      rw [show 32*(a/32)=a by have := ok.1; omega]
      rfl
    · contradiction
  split at h
  · rename_i ok
    cases q : pcore [] n (fun _ => 0) s with
    | none => simp [q] at h
    | some t =>
      rw [q,Option.map_some] at h
      cases h
      exact ⟨f,p,alu _ _ _ _ _ ok (by rw [q]; rfl)⟩
  · contradiction

theorem cprim_run {p : PrimOp} {r : Image} (h : cPrim w p r = some z) :
    Triple e (Models e w base r) (Models e w base z) (Accepts False) (.prim p) := by
  obtain ⟨m,s⟩ := r
  intro u ⟨F,ok,l⟩
  suffices ∃ g, Tracks w base z.1 g ∧ pstep e.ctx.calldata p (F,s) = some (g,z.2) by
    obtain ⟨g,t,q⟩ := this
    exact hoare_weaken (fun _ r => r) (fun _ r => ⟨g,t,r⟩) (fun _ r => r)
      (pstep_sound (accepts_haltOk _) p q) u l
  cases p with
  | coreOp b => exact core_match _ ok h
  | pushBytes bs =>
    rw [cPrim] at h
    split at h
    · rename_i valid
      cases h;exact ⟨F,ok,by rw [pstep,ite_eq_left valid]⟩
    · contradiction

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.core_match
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.cprim_run
