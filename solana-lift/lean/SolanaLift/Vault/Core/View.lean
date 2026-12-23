-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Program

/-!
# The vault's program on words

`Act.on` runs an act on a `Pic`: the input as words, the heap's first 128 words (`none` where a word is not known), and `r6` to `r9`. It gives what the act
leaves, or that it refuses, or `stuck` where an address is no word of either. `on_sound`: where a state of the machine is a picture's, `Act.eval` does
what `on` says. So a handler is read, and its theorem proved, on words alone.
-/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.HiddenSponge

set_option autoImplicit false

structure Pic where
  /-- The input's words, and how many there are. -/
  inp : Nat → UInt64
  size : Nat
  heap : Nat → Option UInt64
  r6 : UInt64
  r7 : UInt64
  r8 : UInt64
  r9 : UInt64

inductive Res (α : Type) where
  | ok (a : α)
  | refuse
  | stuck

def Res.bind {α β : Type} (r : Res α) (f : α → Res β) : Res β :=
  match r with
  | .ok a => f a
  | .refuse => .refuse
  | .stuck => .stuck

@[simp] theorem Res.bind_ok {α β : Type} (a : α) (f : α → Res β) : (Res.ok a).bind f = f a := rfl
@[simp] theorem Res.bind_refuse {α β : Type} (f : α → Res β) : (Res.refuse : Res α).bind f = .refuse := rfl

/-- The address of word `i` of the input, and of word `j` of the heap. -/
def ia (i : Nat) : UInt64 := .ofNat (inputBase + 8 * i)
def ha (j : Nat) : UInt64 := .ofNat (heapBase + 8 * j)

inductive Place where
  | input (i : Nat)
  | heap (j : Nat)
  | other

def place (a : UInt64) : Place :=
  if inputBase ≤ a.toNat ∧ a.toNat < inputBase + 2 ^ 32 ∧ a.toNat % 8 = 0 then .input ((a.toNat - inputBase) / 8)
  else if heapBase ≤ a.toNat ∧ a.toNat < heapBase + 1024 ∧ a.toNat % 8 = 0 then .heap ((a.toNat - heapBase) / 8)
  else .other

def Pic.reg (p : Pic) (r : Nat) : Res UInt64 :=
  if r = 6 then .ok p.r6 else if r = 7 then .ok p.r7 else if r = 8 then .ok p.r8 else if r = 9 then .ok p.r9 else .stuck

def Pic.word (p : Pic) (a : UInt64) : Res UInt64 :=
  match place a with
  | .input i => if i < p.size then .ok (p.inp i) else .refuse
  | .heap j => match p.heap j with | some v => .ok v | none => .stuck
  | .other => .stuck

def put1 {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun j => if j = i then v else f j

def Pic.put (p : Pic) (a v : UInt64) : Res Pic :=
  match place a with
  | .input i => if i < p.size then .ok { p with inp := put1 p.inp i v } else .refuse
  | .heap j => .ok { p with heap := put1 p.heap j (some v) }
  | .other => .stuck

def Pic.set (p : Pic) (r : Nat) (v : UInt64) : Pic :=
  { p with r6 := if r = 6 then v else p.r6, r7 := if r = 7 then v else p.r7, r8 := if r = 8 then v else p.r8, r9 := if r = 9 then v else p.r9 }

def _root_.SolanaLift.Asm.Ex.on (p : Pic) : Ex → Res UInt64
  | .lit v => .ok v
  | .reg r => p.reg r
  | .ld a => (a.on p).bind p.word
  | .at_ r o => (p.reg r).bind fun b => p.word (b + off o)
  | .bin b x y => (x.on p).bind fun a => (y.on p).bind fun c => .ok (b.val a c)
  | .imm b x i => (x.on p).bind fun a => .ok (b.val a i)

def timesOn (f : Pic → Res Pic) (r : Nat) : Nat → Pic → Res Pic
  | 0, p => .ok p
  | n + 1, p => (f p).bind fun q => (q.reg r).bind fun v => timesOn f r n (q.set r (v - 1))

def _root_.SolanaLift.Asm.Act.on (callee : Nat → Pic → Res Pic) : Act → Pic → Res Pic
  | .nop, p => .ok p
  | .seq a b, p => (a.on callee p).bind (b.on callee)
  | .set r e, p => if 6 ≤ r ∧ r ≤ 9 then (e.on p).bind fun v => .ok (p.set r v) else .stuck
  | .put a v, p => (a.on p).bind fun a => (v.on p).bind fun v => p.put a v
  | .putAt r o v, p => (v.on p).bind fun v => (p.reg r).bind fun b => p.put (b + off o) v
  | .need op x y, p => (x.on p).bind fun a => (y.on p).bind fun b => if evalJcc64 op a b then .ok p else .refuse
  | .unless op x y b, p => (x.on p).bind fun a => (y.on p).bind fun c => if evalJcc64 op a c then .ok p else b.on callee p
  | .loop r b, p => if 6 ≤ r ∧ r ≤ 9 then (p.reg r).bind fun v => timesOn (b.on callee) r v.toNat p else .stuck
  | .call f, p => callee f p

/-- The state of the machine is the picture's. -/
structure Pic.Of (p : Pic) (s : St) : Prop where
  small : p.size ≤ 2 ^ 29
  on : ∀ i, i < p.size → s.mem.reads (ia i) 8 ∧ s.mem.writes (ia i) 8
  off_ : ∀ i, p.size ≤ i → i < 2 ^ 29 → ¬ s.mem.reads (ia i) 8 ∧ ¬ s.mem.writes (ia i) 8
  word : ∀ i, i < p.size → get64 s.mem.byte (ia i) = p.inp i
  hon : ∀ j, j < 128 → s.mem.reads (ha j) 8 ∧ s.mem.writes (ha j) 8
  hword : ∀ j v, j < 128 → p.heap j = some v → get64 s.mem.byte (ha j) = v
  h6 : s.reg (rg 6) = p.r6
  h7 : s.reg (rg 7) = p.r7
  h8 : s.reg (rg 8) = p.r8
  h9 : s.reg (rg 9) = p.r9

theorem ia_nat {i : Nat} (h : i < 2 ^ 29) : (ia i).toNat = inputBase + 8 * i := by
  unfold ia; rw [UInt64.toNat_ofNat']; simp only [inputBase]; omega
theorem ha_nat {j : Nat} (h : j < 128) : (ha j).toNat = heapBase + 8 * j := by
  unfold ha; rw [UInt64.toNat_ofNat']; simp only [heapBase]; omega

theorem place_input {a : UInt64} {i : Nat} (h : place a = .input i) : i < 2 ^ 29 ∧ a = ia i := by
  unfold place at h
  split at h
  · rename_i k
    cases h
    simp only [inputBase] at k
    have : (a.toNat - inputBase) / 8 < 2 ^ 29 := by simp only [inputBase]; omega
    exact ⟨this, UInt64.toNat_inj.mp (by rw [ia_nat this]; simp only [inputBase]; omega)⟩
  · split at h <;> cases h

theorem place_heap {a : UInt64} {j : Nat} (h : place a = .heap j) : j < 128 ∧ a = ha j := by
  unfold place at h
  split at h
  · cases h
  · split at h
    · rename_i k
      cases h
      simp only [heapBase] at k
      have : (a.toNat - heapBase) / 8 < 128 := by simp only [heapBase]; omega
      exact ⟨this, UInt64.toNat_inj.mp (by rw [ha_nat this]; simp only [heapBase]; omega)⟩
    · cases h

theorem place_ia {i : Nat} (h : i < 2 ^ 29) : place (ia i) = .input i := by
  unfold place
  rw [ia_nat h, ite_eq_left (by simp only [inputBase]; omega)]
  congr 1; omega
theorem place_ha {j : Nat} (h : j < 128) : place (ha j) = .heap j := by
  unfold place
  rw [ha_nat h, ite_eq_right (by simp only [inputBase, heapBase]; omega), ite_eq_left (by simp only [heapBase]; omega)]
  congr 1; omega

/-- Two words that do not overlap. -/
theorem get_put_far {m : UInt64 → UInt8} {a b v : UInt64} (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) :
    get64 (put64 m a v) b = get64 m b := get64_put64_far fun i hi => by
  have := UInt64.lt_iff_toNat_lt.mp hi
  simp only [UInt64.reduceToNat] at this
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.toNat_add]
  have := a.toNat_lt; have := b.toNat_lt
  simp only [UInt64.reduceToNat]; omega

theorem Pic.Of.reg {p : Pic} {s : St} (h : p.Of s) {r : Nat} {v : UInt64} (e : p.reg r = .ok v) : s.reg (rg r) = v := by
  unfold Pic.reg at e
  repeat' split at e
  all_goals first | (cases e; subst_vars; first | exact h.h6 | exact h.h7 | exact h.h8 | exact h.h9) | cases e

theorem Pic.reg_ne {p : Pic} {r : Nat} : p.reg r ≠ .refuse := by unfold Pic.reg; repeat' split
                                                                 all_goals simp

/-- What a result of `on` says of one of `eval`. -/
def Says {α β : Type} (R : α → β → Prop) : Res α → Option β → Prop
  | .ok a, o => ∃ b, o = some b ∧ R a b
  | .refuse, o => o = none
  | .stuck, _ => True

theorem Says.bind {α β α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop} {r : Res α} {o : Option β} {f : α → Res α'} {g : β → Option β'}
    (h : Says R r o) (k : ∀ a b, R a b → Says R' (f a) (g b)) : Says R' (r.bind f) (o.bind g) := by
  cases r with
  | ok a => obtain ⟨b, rfl, hr⟩ := h; exact k a b hr
  | refuse => cases h; exact rfl
  | stuck => exact trivial

theorem reg_says {p : Pic} {s : St} (h : p.Of s) (r : Nat) : Says (· = ·) (p.reg r) (some (s.reg (rg r))) := by
  cases e : p.reg r with
  | ok v => exact ⟨_, rfl, (h.reg e).symm⟩
  | refuse => exact absurd e Pic.reg_ne
  | stuck => exact trivial

theorem word_says {p : Pic} {s : St} (h : p.Of s) (a : UInt64) : Says (· = ·) (p.word a) (s.word a) := by
  unfold Pic.word St.word
  split
  · rename_i i hp
    obtain ⟨hi, rfl⟩ := place_input hp
    split
    · rename_i k; rw [ite_eq_left (h.on i k).1]; exact ⟨_, rfl, (h.word i k).symm⟩
    · rename_i k; rw [ite_eq_right (h.off_ i (by omega) hi).1]; exact rfl
  · rename_i j hp
    obtain ⟨hj, rfl⟩ := place_heap hp
    split
    · rename_i v e; rw [ite_eq_left (h.hon j hj).1]; exact ⟨_, rfl, (h.hword j v hj e).symm⟩
    · exact trivial
  · exact trivial

theorem put_says {p : Pic} {s : St} (h : p.Of s) (a v : UInt64) : Says Pic.Of (p.put a v) (s.wrote a v) := by
  unfold Pic.put St.wrote
  have ends : ∀ i, i < 2 ^ 29 → (ia i).toNat + 8 ≤ 2 ^ 64 := fun i hi => by rw [ia_nat hi]; simp only [inputBase]; omega
  have hends : ∀ j, j < 128 → (ha j).toNat + 8 ≤ 2 ^ 64 := fun i hi => by rw [ha_nat hi]; simp only [heapBase]; omega
  split
  · rename_i i hp
    obtain ⟨hi, rfl⟩ := place_input hp
    split
    · rename_i k
      rw [ite_eq_left (h.on i k).2]
      refine ⟨_, rfl, h.small, h.on, h.off_, fun j hj => ?_, h.hon, fun j w hj e => ?_, h.h6, h.h7, h.h8, h.h9⟩
      · have := h.small
        have hj : j < p.size := hj
        show get64 (put64 _ _ _) _ = put1 p.inp i v j
        unfold put1
        by_cases e : j = i
        · subst e; rw [ite_eq_left rfl, get64_put64]
        · rw [ite_eq_right e, get_put_far (by rw [ia_nat hi, ia_nat (by omega)]; omega) (ends i hi) (ends j (by omega))]; exact h.word j hj
      · show get64 (put64 _ _ _) _ = w
        rw [get_put_far (by rw [ia_nat hi, ha_nat hj]; simp only [inputBase, heapBase]; omega) (ends i hi) (hends j hj)]; exact h.hword j w hj e
    · rename_i k; rw [ite_eq_right (h.off_ i (by omega) hi).2]; exact rfl
  · rename_i j hp
    obtain ⟨hj, rfl⟩ := place_heap hp
    rw [ite_eq_left (h.hon j hj).2]
    refine ⟨_, rfl, h.small, h.on, h.off_, fun i hi => ?_, h.hon, fun i w hi e => ?_, h.h6, h.h7, h.h8, h.h9⟩
    · have := h.small
      have hi : i < p.size := hi
      show get64 (put64 _ _ _) _ = _
      rw [get_put_far (by rw [ia_nat (by omega), ha_nat hj]; simp only [inputBase, heapBase]; omega) (hends j hj) (ends i (by omega))]; exact h.word i hi
    · show get64 (put64 _ _ _) _ = w
      have e : put1 p.heap j (some v) i = some w := e
      unfold put1 at e
      by_cases c : i = j
      · subst c; rw [ite_eq_left rfl] at e; cases e; exact get64_put64 _ _ _
      · rw [ite_eq_right c] at e
        rw [get_put_far (by rw [ha_nat hi, ha_nat hj]; omega) (hends j hj) (hends i hi)]; exact h.hword i w hi e
  · exact trivial

theorem Pic.Of.set {p : Pic} {s : St} (h : p.Of s) {r : Nat} (h6 : 6 ≤ r) (h9 : r ≤ 9) (v : UInt64) : (p.set r v).Of (s.set (rg r) v) := by
  refine ⟨h.small, h.on, h.off_, h.word, h.hon, h.hword, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Pic.set, St.set_reg]
     rcases (by omega : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9) with rfl | rfl | rfl | rfl <;>
      first
        | (rw [ite_eq_left rfl, Regs.set_self])
        | (rw [ite_eq_right (by decide), Regs.set_ne _ _ (by decide)]; first | exact h.h6 | exact h.h7 | exact h.h8 | exact h.h9))

theorem Ex.on_sound {p : Pic} {s : St} (h : p.Of s) : ∀ e : Ex, Says (· = ·) (e.on p) (e.val s)
  | .lit v => ⟨_, rfl, rfl⟩
  | .reg r => reg_says h r
  | .ld a => (Ex.on_sound h a).bind fun a b e => by subst e; exact word_says h a
  | .at_ r o => by
    have := (reg_says h r).bind (R' := (· = ·)) (f := fun b => p.word (b + off o)) (g := fun b => s.word (b + off o)) fun a b e => by subst e; exact word_says h _
    exact this
  | .bin b x y => (Ex.on_sound h x).bind fun a a' e => by
      subst e
      have := (Ex.on_sound h y).bind (R' := (· = ·)) (f := fun c => .ok (b.val a c)) (g := fun c => some (b.val a c)) fun c c' e => by subst e; exact ⟨_, rfl, rfl⟩
      rwa [show ((y.val s).bind fun c => some (b.val a c)) = (y.val s).map fun c => b.val a c by cases y.val s <;> rfl] at this
  | .imm b x i => by
      have := (Ex.on_sound h x).bind (R' := (· = ·)) (f := fun c => .ok (b.val c i)) (g := fun c => some (b.val c i)) fun c c' e => by subst e; exact ⟨_, rfl, rfl⟩
      rwa [show ((x.val s).bind fun c => some (b.val c i)) = (x.val s).map fun c => b.val c i by cases x.val s <;> rfl] at this

theorem times_sound {f : Pic → Res Pic} {g : St → Option St} (hf : ∀ p s, p.Of s → Says Pic.Of (f p) (g s)) {r : Nat} (h6 : 6 ≤ r) (h9 : r ≤ 9) :
    ∀ (n : Nat) {p : Pic} {s : St}, p.Of s → Says Pic.Of (timesOn f r n p) (times g (rg r) n s)
  | 0, _, _, h => ⟨_, rfl, h⟩
  | n + 1, p, s, h => (hf p s h).bind fun q t k => by
      have := (reg_says k r).bind (R' := Pic.Of) (f := fun v => timesOn f r n (q.set r (v - 1))) (g := fun v => times g (rg r) n (t.set (rg r) (v - 1)))
        fun a b e => by subst e; exact times_sound hf h6 h9 n (k.set h6 h9 _)
      exact this

/-- **The machine does what the picture says.** -/
theorem Act.on_sound {calleeOn : Nat → Pic → Res Pic} {callee : Nat → St → Option St} (hc : ∀ f p s, p.Of s → Says Pic.Of (calleeOn f p) (callee f s)) :
    ∀ (a : Act) {p : Pic} {s : St}, p.Of s → Says Pic.Of (a.on calleeOn p) (a.evalWith callee s)
  | .nop, _, _, h => ⟨_, rfl, h⟩
  | .seq a b, _, _, h => (Act.on_sound hc a h).bind fun _ _ k => Act.on_sound hc b k
  | .set r e, p, s, h => by
    simp only [Act.on, Act.evalWith]
    split
    · rename_i hr
      have := (Ex.on_sound h e).bind (R' := Pic.Of) (f := fun v => .ok (p.set r v)) (g := fun v => some (s.set (rg r) v)) fun a b e => by
        subst e; exact ⟨_, rfl, h.set hr.1 hr.2 a⟩
      rwa [show ((e.val s).bind fun v => some (s.set (rg r) v)) = (e.val s).map fun v => s.set (rg r) v by cases e.val s <;> rfl] at this
    · exact trivial
  | .put a v, _, _, h => (Ex.on_sound h a).bind fun x _ e => by subst e; exact (Ex.on_sound h v).bind fun y _ e => by subst e; exact put_says h x y
  | .putAt r o v, p, s, h => (Ex.on_sound h v).bind fun y _ e => by
      subst e
      have := (reg_says h r).bind (R' := Pic.Of) (f := fun b => p.put (b + off o) y) (g := fun b => s.wrote (b + off o) y) fun a b e => by subst e; exact put_says h _ _
      exact this
  | .need op x y, _, _, h => (Ex.on_sound h x).bind fun a _ e => by
      subst e
      exact (Ex.on_sound h y).bind fun b _ e => by
        subst e
        cases evalJcc64 op a b with
        | true => exact ⟨_, rfl, h⟩
        | false => exact rfl
  | .unless op x y b, _, _, h => (Ex.on_sound h x).bind fun a _ e => by
      subst e
      exact (Ex.on_sound h y).bind fun c _ e => by
        subst e
        cases evalJcc64 op a c with
        | true => exact ⟨_, rfl, h⟩
        | false => exact Act.on_sound hc b h
  | .loop r b, p, s, h => by
    simp only [Act.on, Act.evalWith]
    split
    · rename_i hr
      have := (reg_says h r).bind (R' := Pic.Of) (f := fun v => timesOn (b.on calleeOn) r v.toNat p) (g := fun v => times (b.evalWith callee) (rg r) v.toNat s)
        fun a _ e => by subst e; exact times_sound (fun p s h => Act.on_sound hc b h) hr.1 hr.2 _ h
      exact this
    · exact trivial
  | .call f, p, s, h => hc f p s h

#assert_std_axioms Act.on_sound

end SolanaLift.Vault.Core
