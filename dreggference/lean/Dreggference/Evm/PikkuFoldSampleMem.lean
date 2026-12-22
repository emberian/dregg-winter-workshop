-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSampleDraw

/-! Exact byte memory rules for the verifier loops and nested calls. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


abbrev Mem := Nat → UInt8
abbrev permBase : Nat := 0xb9c0
def reg (F : Mem) (i : Nat) := val F (32*i)
def put (F : Mem) (i x : Nat) := upd F (32*i) (word x)
def store (F : Mem) (a x : Nat) := upd F a (word x)
def byte (F : Mem) (a : Nat) (x : UInt8) := upd F a [x]

theorem reg_lt (F : Mem) (i : Nat) : reg F i < 2^256 := val_lt _ _
theorem same (F : Mem) (i : Nat) {x : Nat} (h : x < 2^256) :
    reg (put F i x) i = x := val_word _ _ h
theorem other (F : Mem) {i j : Nat} (x : Nat) (h : j ≠ i) :
    reg (put F i x) j = reg F j := val_upd_apart _ _ (word_length x) (by omega)
theorem reg_byte (F : Mem) {i a : Nat} (x : UInt8) (h : 32*i+32 ≤ a) :
    reg (byte F a x) i = reg F i := by
  unfold reg val byte
  rw [rd_upd_apart _ _ _ _ _ (.inl h)]
theorem reg_store (F : Mem) {i a : Nat} (x : Nat) (h : 32*i+32 ≤ a) :
    reg (store F a x) i = reg F i := val_upd_apart _ _ (word_length x) (.inl h)
theorem byte_at (F : Mem) (a : Nat) (x : UInt8) : byte F a x a = x := by
  simp [byte,upd,List.getD]
theorem byte_ne (F : Mem) {a b : Nat} (x : UInt8) (h : b ≠ a) :
    byte F a x b = F b := upd_apart _ _ _ (by simp only [List.length_cons,List.length_nil]; omega)

structure Env where
  ctx : CallContext
  w : World
  d : Nat
  rank : Nat

def Holds (e : Env) (p : Mem → Prop) (s : Frame.State) :=
  ∃ F, p F ∧ Line e.w F [] s

abbrev Triple (e : Env) := EvmHoare pikkuFoldVerifierProg.fns e.ctx e.rank e.d
abbrev Step (e : Env) (F G : Mem) (a : EvmStmt) :=
  Triple e (Line e.w F []) (Line e.w G []) (Accepts False) a
abbrev Exec (e : Env) (P Q : Mem → Prop) (a : EvmStmt) :=
  Triple e (Holds e P) (Holds e Q) (Accepts False) a
abbrev From (e : Env) (F : Mem) (Q : Mem → Prop) (a : EvmStmt) :=
  Triple e (Line e.w F []) (Holds e Q) (Accepts False) a

variable {e : Env} {P Q I : Mem → Prop} {F G : Mem} {a b : EvmStmt}

theorem stable (e : Env) (P : Mem → Prop) : Stable (Holds e P) :=
  fun _ _ ⟨f,h,l⟩ k eq => ⟨f,h,line_stable _ _ _ _ _ l k eq⟩

theorem start (h : ∀ f, P f → From e f Q a) : Exec e P Q a :=
  fun s ⟨f,p,l⟩ => h f p s l
theorem enter (h : P F) (run : Exec e P Q a) : From e F Q a :=
  fun s l => run s ⟨F,h,l⟩
theorem doneWith (run : Step e F G a) (h : Q G) : From e F Q a :=
  hoare_weaken (fun _ l => l) (fun _ l => ⟨_,h,l⟩) (fun _ l => l) run
theorem imply (h : ∀ f, P f → Q f) (s : Frame.State) : Holds e P s → Holds e Q s :=
  fun ⟨f,p,l⟩ => ⟨f,h f p,l⟩

theorem exactStep (h : prun e.ctx.calldata a (F,[]) = some (G,[])) : Step e F G a :=
  prun_sound (accepts_haltOk _) a h

theorem assign (e : Env) (F : Mem) {i : Nat} (hi : i < 48) {expr : EvmStmt} (x : Nat)
    (h : prun e.ctx.calldata expr (F,[]) = some (F,[x])) :
    Step e F (put F i x) (setVar i expr) := by
  apply exactStep
  simp only [setVar,mstore,seqList,prun,h,Option.bind_some,prun_pushNat,varAddr]
  rw [Nat.mod_eq_of_lt (show 32*i < 2^256 by omega)]
  rfl

theorem condRule (e : Env) (P : Mem → Prop) {cond : EvmStmt} (x : Mem → Nat)
    (h : ∀ f, P f → prun e.ctx.calldata cond (f,[]) = some (f,[x f])) :
    Triple e (Holds e P)
      (Branch (Holds e fun f => P f ∧ x f ≠ 0) (Holds e fun f => P f ∧ x f = 0))
      (Accepts False) cond := by
  intro s ⟨f,p,l⟩
  exact hoare_weaken (fun _ z => z) (fun _ z => branch_line
    (fun n _ r => ⟨f,⟨p,n⟩,r⟩) (fun n _ r => ⟨f,⟨p,n⟩,r⟩) z)
    (fun _ z => z) (prun_sound (accepts_haltOk _) _ (h f p)) s l

theorem loop (x : Mem → Nat) {c : EvmStmt}
    (hc : ∀ f, I f → prun e.ctx.calldata c (f,[]) = some (f,[x f]))
    (hb : Exec e (fun f => I f ∧ x f ≠ 0) I b)
    (out : ∀ f, I f → x f = 0 → Q f) :
    Exec e I Q (whileDo c b) :=
  hoare_weaken (fun _ h => h) (imply (fun f h => out f h.1 h.2)) (fun _ h => h)
    (hoare_while (accepts_haltOk _) (accepts_err _) (stable _ _) (condRule e I x hc) hb)

theorem branch (x : Mem → Nat) {c : EvmStmt}
    (hc : ∀ f, P f → prun e.ctx.calldata c (f,[]) = some (f,[x f]))
    (yes : Exec e (fun f => P f ∧ x f ≠ 0) Q b)
    (no : ∀ f, P f → x f = 0 → Q f) :
    Exec e P Q (whenDo c b) :=
  hoare_seq (condRule e P x hc) (hoare_if (accepts_haltOk _) (stable _ _) yes
    (hoare_skip (imply fun f h => no f h.1 h.2)))

/-- Append a checked straight-line fragment without changing association in the emitter. -/
theorem chain {A B C : Frame.State → Prop} {xs : List EvmStmt} {y : EvmStmt}
    {ys : List EvmStmt} (ha : Triple e A B (Accepts False) (seqList xs))
    (hb : Triple e B C (Accepts False) (seqList (y::ys))) :
    Triple e A C (Accepts False) (seqList (xs ++ y::ys)) := by
  induction xs generalizing A with
  | nil =>
    exact hoare_weaken (fun s h => by have := ha s h; simpa only [seqList,evalStmt] using this)
      (fun _ h => h) (fun _ h => h) hb
  | cons x xs ih =>
    cases xs with
    | nil => exact hoare_seq ha hb
    | cons z zs =>
      let M := fun u => ∃ t, A t ∧ evalStmt pikkuFoldVerifierProg.fns e.ctx e.rank x e.d t = .cont u
      have h1 : Triple e A M (Accepts False) x := by
        intro t ht
        have h := ha t ht
        change (match evalStmt _ _ _ (.seq x (seqList (z::zs))) _ t with
          | .cont u => B u | .halt o => Accepts False o) at h
        cases eq : evalStmt pikkuFoldVerifierProg.fns e.ctx e.rank x e.d t with
        | cont u => exact ⟨t,ht,eq⟩
        | halt o => simpa only [evalStmt,eq] using h
      have h2 : Triple e M B (Accepts False) (seqList (z::zs)) := by
        intro u ⟨t,ht,eq⟩
        have h := ha t ht
        change (match evalStmt _ _ _ (.seq x (seqList (z::zs))) _ t with
          | .cont u => B u | .halt o => Accepts False o) at h
        rw [evalStmt,eq] at h
        exact h
      exact hoare_seq h1 (ih h2)

end Dreggference.Evm.PikkuFoldSeam.Reference.C80

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.assign
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.loop
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.branch
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.chain
