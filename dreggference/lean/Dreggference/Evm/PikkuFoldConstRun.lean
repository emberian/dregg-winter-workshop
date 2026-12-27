-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldConstStep

/-! Refinement of a successful bounded table computation. The bound is on the evaluator, never on Jaune gas or the input frame. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def loopC (cond body : Image → Option Image) : Nat → Image → Option Image
  | 0, _ => none
  | n+1,z => do
    let (m,[x]) ← cond z | none
    if x = 0 then some (m,[]) else do
      let f ← body (m,[])
      loopC cond body n f

def runC (w : Zone) : EvmStmt → Image → Option Image
  | .skip, z => some z
  | .prim p, z => cPrim w p z
  | .seq a b, z => (runC w a z).bind (runC w b)
  | .ifNz a b, (m,[x]) => if x = 0 then runC w b (m,[]) else runC w a (m,[])
  | .whileNz c b, z => loopC (runC w c) (runC w b) 40 z
  | _,_ => none

variable {e : Env} {w : Zone} {base : Mem} {r z : Image} {a b : EvmStmt}

theorem matches_stable (e : Env) (w : Zone) (base : Mem) (s : Image) :
    Stable (Models e w base s) :=
  fun _ _ ⟨f,h,l⟩ k eq => ⟨f,h,line_stable _ _ _ _ _ l k eq⟩

def Sound (e : Env) (base : Mem) (w : Zone) (a : EvmStmt) :=
  ∀ r z, runC w a r = some z →
    Triple e (Models e w base r) (Models e w base z) (Accepts False) a

private theorem if_sound (ha : Sound e base w a) (hb : Sound e base w b) :
    Sound e base w (.ifNz a b) := by
  rintro ⟨m,st⟩ z h
  rcases st with _ | ⟨x, _|⟨y,ys⟩⟩
  · contradiction
  · rw [runC] at h
    let P := fun t => x ≠ 0 ∧ Models e w base (m,[]) t
    let Q := fun t => x = 0 ∧ Models e w base (m,[]) t
    refine hoare_weaken (P := Branch P Q) ?_ (fun _ p => p) (fun _ p => p)
      (hoare_if (accepts_haltOk _) (matches_stable _ _ _ _) ?_ ?_)
    · intro u ⟨f,p,l⟩
      exact branch_line (fun n _ y => ⟨n,f,p,y⟩) (fun n _ y => ⟨n,f,p,y⟩) l
    · intro u ⟨hx,l⟩
      exact ha _ _ (by rwa [ite_eq_right hx] at h) u l
    · intro u ⟨hx,l⟩
      exact hb _ _ (by rwa [ite_eq_left hx] at h) u l
  · contradiction

private theorem while_sound (ha : Sound e base w a) (hb : Sound e base w b) :
    Sound e base w (.whileNz a b) := by
  intro start final h
  let run := loopC (runC w a) (runC w b)
  let I := fun t => ∃ z n, run n z = some final ∧ Models e w base z t
  let B := fun t => ∃ m z n, runC w b (m,[]) = some z ∧ run n z = some final ∧
    Models e w base (m,[]) t
  refine hoare_weaken (fun _ p => ⟨start,40,h,p⟩) (fun _ p => p) (fun _ p => p)
    (hoare_while (I := I) (Ib := B) (accepts_haltOk _) (accepts_err _) ?_ ?_ ?_)
  · exact fun _ _ ⟨z,n,eq,l⟩ k st => ⟨z,n,eq,matches_stable _ _ _ _ _ _ l k st⟩
  · intro u ⟨z,n,eq,l⟩
    cases n with
    | zero => contradiction
    | succ n =>
      unfold run at eq
      rw [loopC] at eq
      cases c : runC w a z with
      | none => simp [c] at eq
      | some p =>
        obtain ⟨m,st⟩ := p
        rcases st with _|⟨x,_|⟨y,t⟩⟩
        · simp [c] at eq
        · refine hoare_weaken (fun _ p => p) ?_ (fun _ p => p) (ha _ _ c) u l
          intro t ⟨f,hf,hl⟩
          refine branch_line ?_ ?_ hl
          · intro hx v q
            cases k : runC w b (m,[]) with
            | none => simp [c,hx,k] at eq
            | some p => exact ⟨m,p,n,k,by simpa [c,hx,k] using eq,f,hf,q⟩
          · intro hx v q
            have d : (m, ([] : List Nat)) = final := by simpa [c,hx] using eq
            rw [← d]; exact ⟨f,hf,q⟩
        · simp [c] at eq
  · intro u ⟨m,z,n,k,q,l⟩
    exact hoare_weaken (fun _ p => p) (fun _ p => ⟨z,n,q,p⟩) (fun _ p => p)
      (hb _ _ k) u l

theorem runC_sound (e : Env) (base : Mem) (w : Zone) (a : EvmStmt) : Sound e base w a := by
  induction a with
  | skip =>
    intro r z h; cases h; exact hoare_skip fun _ p => p
  | prim p => exact fun _ _ h => cprim_run h
  | seq a b ha hb =>
    intro r z h
    rw [runC] at h
    cases eq : runC w a r with
    | none => simp [eq] at h
    | some mid =>
      rw [eq,Option.bind_some] at h
      exact hoare_seq (ha _ _ eq) (hb _ _ h)
  | ifNz a b ha hb => exact if_sound ha hb
  | whileNz a b ha hb => exact while_sound ha hb
  | halt _ | callFn _ => intro r z h; contradiction

abbrev Facts := List (Nat × Nat)
def EnvOf (l : Facts) : MapW := fun i => l.lookup i
def Has (l : Facts) (f : Mem) := ∀ p ∈ l, reg f p.1 = p.2

def checks (w : Zone) (code : EvmStmt) (input output : Facts) :=
  match runC w code (EnvOf input,[]) with
  | some (m,[]) => output.all fun p => m p.1 == some p.2
  | _ => false

theorem tracks_input (w : Zone) {input : Facts} {F : Mem} (hin : Has input F) :
    Tracks w F (EnvOf input) F := by
  refine ⟨fun i x h => ?_,fun _ _ => rfl⟩
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp h
  exact hin (i,x) (by rw [eq]; simp)

theorem checked (e : Env) (code : EvmStmt) (input output : Facts)
    (ok : checks w code input output = true) (F : Mem) (hin : Has input F) :
    From e F (fun G => Kept w F G ∧ Has output G) code := by
  have p := tracks_input w hin
  unfold checks at ok
  cases r : runC w code (EnvOf input,[]) with
  | none => simp [r] at ok
  | some z =>
    obtain ⟨m,st⟩ := z
    cases st with
    | cons _ _ => simp [r] at ok
    | nil =>
      rw [r] at ok
      change (output.all fun p => m p.1 == some p.2) = true at ok
      simp only [List.all_eq_true,beq_iff_eq] at ok
      refine hoare_weaken (fun _ h => ⟨F,p,h⟩) ?_ (fun _ h => h) (runC_sound e F w code _ _ r)
      intro u ⟨g,q,l⟩
      exact ⟨g,⟨q.kept,fun x hx => q.known _ _ (ok x hx)⟩,l⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.runC_sound
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.checked
