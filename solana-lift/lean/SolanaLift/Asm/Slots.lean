-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Word

/-!
# Assignments among the words of one block of memory

A `Asg` gives a word of a block, by its number, the value of an expression in the others; the block starts where `r9` says. `asgs_eval`: a list of
them, in a block that may be read and written, does to the words what `upd` says, one after another, and to nothing else. `stage`: where no
assignment of a list reads what the list writes, they are done at once.
-/

namespace SolanaLift.Asm
open Trjitt.Sbpf

set_option autoImplicit false

/-- A call, its function being known. -/
theorem calls_at {fs : List Act} {f : Nat} {b : Act} (h : fs[f]? = some b) (d : Nat) (s : St) :
    calls fs (d + 1) f s = (b.evalWith (calls fs d) s.enter).map s.leave := by
  simp only [calls, h, Option.bind_some]

inductive SEx where
  | slot (i : Nat)
  /-- What `r7` has. -/
  | r7
  | lit (v : UInt64)
  | bin (b : Bin) (x y : SEx)
  | imm (b : Imm) (x : SEx) (i : Int32)
  deriving Repr

def SEx.ex : SEx → Ex
  | .slot i => .at_ 9 (.ofNat (8 * i))
  | .r7 => .reg 7
  | .lit v => .lit v
  | .bin b x y => .bin b x.ex y.ex
  | .imm b x i => .imm b x.ex i

def SEx.val (c : UInt64) (f : Nat → UInt64) : SEx → UInt64
  | .slot i => f i
  | .r7 => c
  | .lit v => v
  | .bin b x y => b.val (x.val c f) (y.val c f)
  | .imm b x i => b.val (x.val c f) i

/-- Every word it reads has `p`. -/
def SEx.all (p : Nat → Bool) : SEx → Bool
  | .slot i => p i
  | .r7 | .lit _ => true
  | .bin _ x y => x.all p && y.all p
  | .imm _ x _ => x.all p

abbrev Asg := Nat × SEx

def Asg.act (a : Asg) : Act := .putAt 9 (.ofNat (8 * a.1)) a.2.ex

def upd (c : UInt64) (f : Nat → UInt64) (a : Asg) : Nat → UInt64 := fun j => if j = a.1 then a.2.val c f else f j

/-- The words of the block at `b`. -/
def lanes (m : UInt64 → UInt8) (b : UInt64) (i : Nat) : UInt64 := get64 m (b + 8 * UInt64.ofNat i)

/-- `n` words at `b` may be read and written. -/
structure Block (m : Mem) (b : UInt64) (n : Nat) : Prop where
  few : n ≤ 512
  rd : ∀ i, i < n → m.reads (b + 8 * UInt64.ofNat i) 8
  wr : ∀ i, i < n → m.writes (b + 8 * UInt64.ofNat i) 8

theorem off_slot {i : Nat} (h : i < 512) : off (.ofNat (8 * i)) = 8 * UInt64.ofNat i := by
  have : ∀ i : Fin 512, off (.ofNat (8 * i.val)) = 8 * UInt64.ofNat i.val := by decide +kernel
  exact this ⟨i, h⟩

theorem slot_ne {i j : Nat} (hi : i < 512) (hj : j < 512) (h : i ≠ j) :
    8 ≤ (8 * UInt64.ofNat i - 8 * UInt64.ofNat j).toNat ∧ (8 * UInt64.ofNat i - 8 * UInt64.ofNat j).toNat ≤ 18446744073709551608 := by
  rw [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  simp only [UInt64.reduceToNat]; omega

/-- A byte outside the block's first `n` words. -/
def Outside (b : UInt64) (n : Nat) (x : UInt64) : Prop := 8 * n ≤ (x - b).toNat

theorem lanes_put {m : UInt64 → UInt8} {b v : UInt64} {i j : Nat} (hi : i < 512) (hj : j < 512) :
    lanes (put64 m (b + 8 * UInt64.ofNat i) v) b j = if j = i then v else lanes m b j := by
  unfold lanes
  by_cases h : j = i
  · rw [ite_eq_left h, h, get64_put64]
  · rw [ite_eq_right h]; exact get64_put64_slot _ _ _ _ _ (slot_ne hj hi h)

theorem outside_put {m : UInt64 → UInt8} {b v x : UInt64} {i n : Nat} (hn : n ≤ 512) (hi : i < n) (h : Outside b n x) :
    put64 m (b + 8 * UInt64.ofNat i) v x = m x := by
  refine put64_apart _ fun k => ?_
  have e : x - b = (x - (b + 8 * UInt64.ofNat i)) + 8 * UInt64.ofNat i := by grind
  have := UInt64.lt_iff_toNat_lt.mp k
  unfold Outside at h
  rw [e, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat'] at h
  simp only [UInt64.reduceToNat] at *
  omega

theorem SEx.eval {s : St} {b : UInt64} {n : Nat} (B : Block s.mem b n) (h9 : s.reg (rg 9) = b) : ∀ (e : SEx), e.all (· < n) = true →
    e.ex.val s = some (e.val (s.reg (rg 7)) (lanes s.mem.byte b))
  | .slot i, h => by
    have hi : i < n := by simpa [SEx.all] using h
    have := B.few
    simp only [SEx.ex, Ex.val, h9, off_slot (show i < 512 by omega), St.word, B.rd i hi, ite_true, SEx.val, lanes]
  | .r7, _ => rfl
  | .lit _, _ => rfl
  | .bin b x y, h => by
    simp only [SEx.all, Bool.and_eq_true] at h
    simp only [SEx.ex, Ex.val, x.eval B h9 h.1, y.eval B h9 h.2, Option.bind_some, Option.map_some, SEx.val]
  | .imm b x i, h => by simp only [SEx.ex, Ex.val, x.eval B h9 h, Option.map_some, SEx.val]

/-- What a list of assignments leaves of a state: its registers, the words, and the bytes outside. -/
structure Left (s t : St) (b : UInt64) (n : Nat) (f : Nat → UInt64) : Prop where
  reg : t.reg = s.reg
  rd : t.mem.rd = s.mem.rd
  wr : t.mem.wr = s.mem.wr
  lanes : ∀ j, j < n → lanes t.mem.byte b j = f j
  rest : ∀ x, Outside b n x → t.mem.byte x = s.mem.byte x

theorem Block.of_eq {m m' : Mem} {b : UInt64} {n : Nat} (B : Block m b n) (h1 : m'.rd = m.rd) (h2 : m'.wr = m.wr) : Block m' b n :=
  ⟨B.few, fun i hi j hj => by rw [h1]; exact B.rd i hi j hj, fun i hi j hj => by rw [h2]; exact B.wr i hi j hj⟩

theorem SEx.val_congr (c : UInt64) {f g : Nat → UInt64} : ∀ (e : SEx) {p : Nat → Bool}, e.all p = true → (∀ i, p i = true → f i = g i) → e.val c f = e.val c g
  | .slot i, _, h, k => k i h
  | .r7, _, _, _ | .lit _, _, _, _ => rfl
  | .bin b x y, _, h, k => by
    simp only [SEx.all, Bool.and_eq_true] at h
    simp only [SEx.val, x.val_congr c h.1 k, y.val_congr c h.2 k]
  | .imm b x i, _, h, k => by simp only [SEx.val, x.val_congr c h k]

theorem upd_congr (c : UInt64) {n : Nat} {f g : Nat → UInt64} {a : Asg} (h : a.2.all (· < n) = true) (k : ∀ j, j < n → f j = g j) :
    ∀ j, j < n → upd c f a j = upd c g a j := fun j hj => by
  unfold upd; rw [a.2.val_congr c h fun i hi => k i (by simpa using hi), k j hj]

/-- **Assignments one after another.** -/
theorem asgs_eval (callee : Nat → St → Option St) {b : UInt64} {n : Nat} : ∀ (as : List Asg) {s : St}, Block s.mem b n → s.reg (rg 9) = b →
    as.all (fun a => a.1 < n && a.2.all (· < n)) = true →
    ∃ t, (Act.all (as.map Asg.act)).evalWith callee s = some t ∧ Left s t b n (as.foldl (upd (s.reg (rg 7))) (lanes s.mem.byte b))
  | [], s, _, _, _ => ⟨s, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | a :: as, s, B, h9, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hx⟩, has⟩ := h
    have := B.few
    let u : St := { s with mem := { s.mem with byte := put64 s.mem.byte (b + 8 * UInt64.ofNat a.1) (a.2.val (s.reg (rg 7)) (lanes s.mem.byte b)) } }
    have e : a.act.evalWith callee s = some u := by
      simp only [Asg.act, Act.evalWith, a.2.eval B h9 hx, Option.bind_some, h9, off_slot (show a.1 < 512 by omega), St.wrote, B.wr _ ha, ite_true, u]
    have hu : ∀ j, j < n → lanes u.mem.byte b j = upd (s.reg (rg 7)) (lanes s.mem.byte b) a j := fun j hj => lanes_put (by omega) (by omega)
    obtain ⟨t, et, L⟩ := asgs_eval callee as (s := u) (B.of_eq rfl rfl) h9 has
    have go : (Act.all ((a :: as).map Asg.act)).evalWith callee s = some t := by
      cases as with
      | nil => simp only [List.map_nil, Act.all, Act.evalWith] at et; simpa only [List.map_cons, List.map_nil, Act.all, e] using et
      | cons a' as => simp only [List.map_cons, Act.all, Act.evalWith, e, Option.bind_some] at et ⊢; exact et
    refine ⟨t, go, L.reg, L.rd, L.wr, fun j hj => (L.lanes j hj).trans ?_, fun x hx => (L.rest x hx).trans (outside_put B.few ha hx)⟩
    have cong : ∀ (as : List Asg) (f g : Nat → UInt64), as.all (fun a => a.1 < n && a.2.all (· < n)) = true → (∀ j, j < n → f j = g j) →
        ∀ j, j < n → as.foldl (upd (s.reg (rg 7))) f j = as.foldl (upd (s.reg (rg 7))) g j := by
      intro as
      induction as with
      | nil => intro f g _ k; exact k
      | cons a as ih =>
        intro f g h k
        simp only [List.all_cons, Bool.and_eq_true] at h
        exact ih _ _ h.2 (upd_congr _ h.1.2 k)
    exact cong as _ _ has hu j hj

/-- Assignments that read nothing the list writes are done at once. -/
theorem stage (c : UInt64) (w : Nat → Bool) : ∀ (as : List Asg) (f : Nat → UInt64), as.all (fun a => w a.1 && a.2.all fun i => !w i) = true →
    (as.map (·.1)).Nodup → (∀ a ∈ as, as.foldl (upd c) f a.1 = a.2.val c f) ∧ ∀ j, w j = false → as.foldl (upd c) f j = f j
  | [], _, _, _ => ⟨by simp, fun _ _ => rfl⟩
  | a :: as, f, h, nd => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, List.nodup_cons] at nd
    obtain ⟨i1, i2⟩ := stage c w as (upd c f a) h.2 nd.2
    have same : ∀ i, w i = false → upd c f a i = f i := fun i hi => by
      unfold upd; rw [ite_eq_right (fun e => by rw [e, h.1.1] at hi; cases hi)]
    have untouched : ∀ (as : List Asg) (g : Nat → UInt64) (j : Nat), j ∉ as.map (·.1) → as.foldl (upd c) g j = g j := by
      intro as
      induction as with
      | nil => intros; rfl
      | cons b as ih =>
        intro g j hj
        simp only [List.map_cons, List.mem_cons, not_or] at hj
        rw [List.foldl_cons, ih _ _ hj.2]; unfold upd; rw [ite_eq_right hj.1]
    refine ⟨fun x hx => ?_, fun j hj => (i2 j hj).trans (same j hj)⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [List.foldl_cons, untouched _ _ _ nd.1]; unfold upd; rw [ite_eq_left rfl]
    · rw [List.foldl_cons, i1 x hx]
      exact x.2.val_congr c (List.all_eq_true.mp h.2 x hx |> (Bool.and_eq_true _ _ |>.mp ·) |>.2) fun i hi => same i (by simpa using hi)

#assert_std_axioms asgs_eval stage

end SolanaLift.Asm
