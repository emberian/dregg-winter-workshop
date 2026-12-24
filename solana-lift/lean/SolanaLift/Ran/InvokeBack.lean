-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeGiven
import SolanaLift.Layout.Later

/-!
# What the caller gets back

After the callee has run, each account that it could write is written back into the caller's copy: its lamports, its owner, its data, and where it is of another length, that length, in the header and in the caller's description. `back_one`
says of one account what is in the caller's memory afterwards, and that nothing else is changed; a range that gets the bytes that it had counts as unchanged.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm
open SolanaLift.Vault hiding bytesAt
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Refine SolanaLift.Path
open Cpi (exec Shape)

set_option autoImplicit false
attribute [local irreducible] near

/-- **A place of a region has its address.** -/
theorem translate_here {m : Memory} {c : MemCfg} (o : One m) (l : Lower c) {q : Loc} {n : Nat} (r : q.region ≠ .unmapped) (k : q.region ≠ .rodata) (z : ∀ i, q.region = .input i → i = 0) (f : q.off + n ≤ (m.bytes q.region).size) :
    m.translate c (.ofNat (baseOf q.region + q.off)) n true = some q := by
  have s2 : m.stack.size = 262144 := o.stackSize
  have s3 : m.heap.size + 8 ≤ 2 ^ 32 := o.heapSize
  have s4 : (inputOf_ m).size + 8 ≤ 2 ^ 32 := o.inputSize
  obtain ⟨g, x⟩ := q
  obtain ⟨hi, lo⟩ := low_part (.ofNat (baseOf g + x))
  dsimp only at f
  unfold Memory.translate
  rw [l.gaps]
  dsimp only
  rw [hi, lo]
  have num : ∀ b, b < 5 → x < 2 ^ 32 → baseOf g = b * 2 ^ 32 → (UInt64.ofNat (baseOf g + x)).toNat / 2 ^ 32 = b ∧ (UInt64.ofNat (baseOf g + x)).toNat % 2 ^ 32 = x := fun b hb hx e => by
    rw [UInt64.toNat_ofNat', e]; omega
  cases g with
  | unmapped => exact absurd rfl r
  | rodata => exact absurd rfl k
  | stack =>
    have f : x + n ≤ m.stack.size := f
    obtain ⟨e1, e2⟩ := num 2 (by decide) (by omega) rfl
    rw [e1, e2]
    exact (ite_eq_right Bool.false_ne_true).trans (ite_eq_left (by omega))
  | heap =>
    have f : x + n ≤ m.heap.size := f
    obtain ⟨e1, e2⟩ := num 3 (by decide) (by omega) rfl
    rw [e1, e2]
    exact ite_eq_left (by omega)
  | input i =>
    obtain rfl := z i rfl
    have f : x + n ≤ (inputOf_ m).size := f
    obtain ⟨e1, e2⟩ := num 4 (by decide) (by omega) rfl
    rw [e1, e2]
    have g : m.input[0]? = some { vaddrOffset := 0, data := inputOf_ m, addressSpaceReserved := (inputOf_ m).size, writable := true } := by rw [o.region]; rfl
    simp only [inputIdx_one o, g, Nat.sub_zero, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    rw [ite_eq_right (by omega)]

/-- The ranges `W` have the `n` bytes from `a` on. -/
def Cov (W : List (Nat × Nat)) (a n : Nat) : Prop := ∃ w ∈ W, w.1 ≤ a ∧ a + n ≤ w.1 + w.2

theorem Cov.less {W : List (Nat × Nat)} {a n a' n' : Nat} (h : Cov W a n) (l : a ≤ a') (r : a' + n' ≤ a + n) : Cov W a' n' := by
  obtain ⟨w, m, h1, h2⟩ := h; exact ⟨w, m, by omega, by omega⟩

/-- `m` is `m₁` but for what is in `W`. -/
structure Wr (W : List (Nat × Nat)) (m₁ m : Memory) : Prop where
  one : One m
  shape : Shape m m₁
  keeps : Keeps W (guest m₁) (guest m)

theorem Wr.refl (W : List (Nat × Nat)) {m : Memory} (o : One m) : Wr W m m := ⟨o, .refl _, .refl (guest_flat o)⟩
theorem Wr.trans {W : List (Nat × Nat)} {a b c : Memory} (h : Wr W a b) (g : Wr W b c) : Wr W a c := ⟨g.one, g.shape.trans h.shape, h.keeps.trans g.keeps⟩

theorem Wr.put {W : List (Nat × Nat)} {m₁ m m' : Memory} {a : Nat} {b : ByteArray} (h : Wr W m₁ m) (p : Put m m' a b) (k : Cov W a b.size ∨ Has m a b) : Wr W m₁ m' := by
  refine ⟨p.one h.one, p.shape.trans h.shape, h.keeps.trans ?_⟩
  rcases k with k | k
  · exact p.keeps h.one (.inr k)
  · refine ⟨guest_flat (p.one h.one), p.rd h.one, p.wr h.one, fun x _ => ?_⟩
    have := p.byte x
    unfold byteOf at this
    rw [this]
    split
    · rename_i i
      have := (k (x.toNat - a) (by omega)).2
      rw [show a + (x.toNat - a) = x.toNat by omega, UInt64.ofNat_toNat] at this
      exact this.symm
    · rfl

/-- Runs that change the memory alone. -/
def Puts (s : SysState) (V : TxnCtx) (m : Memory) {α : Type} (x : SysM α) (R : α → Memory → Prop) : Prop := ∀ c a t', exec x (at_ s c V m) = (.ok a, t') → ∃ c' m', t' = at_ s c' V m' ∧ R a m'

namespace Puts
variable {s : SysState} {V : TxnCtx} {m m₀ : Memory} {α β : Type} {R : α → Memory → Prop} {Q : β → Memory → Prop}

theorem pure {a : α} (h : R a m) : Puts s V m (Pure.pure a : SysM α) R := fun c b t' e => by cases e; exact ⟨c, m, rfl, h⟩
theorem fail (e : SyscallErr) : Puts s V m (Sys.fail e : SysM α) R := fun _ _ _ e => by cases e
theorem fail_bind (e : SyscallErr) (f : α → SysM β) : Puts s V m ((Sys.fail e : SysM α) >>= f) Q := fun _ _ _ e => by cases e
theorem bind {x : SysM α} {f : α → SysM β} (h : Puts s V m x R) (hf : ∀ a m', R a m' → Puts s V m' (f a) Q) : Puts s V m (x >>= f) Q := fun c b t' e => by
  obtain ⟨a, t₁, e1, e2⟩ := Cpi.Kept.ok_bind e
  obtain ⟨c', m', rfl, r⟩ := h c a t₁ e1
  exact hf a m' r c' b t' e2
theorem ite {c : Prop} [Decidable c] {x y : SysM α} (h : c → Puts s V m x R) (h' : ¬ c → Puts s V m y R) : Puts s V m (if c then x else y) R := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem mono {x : SysM α} {R' : α → Memory → Prop} (h : Puts s V m x R) (w : ∀ a m', R a m' → R' a m') : Puts s V m x R' := fun c a t' e => by
  obtain ⟨c', m', e', r⟩ := h c a t' e; exact ⟨c', m', e', w a m' r⟩
theorem looks {x : SysM α} {r : α → Prop} (h : Gives (at_ s 0 V m) x r) : Puts s V m x fun a m' => r a ∧ m' = m := fun c a t' e => by
  obtain ⟨⟨c', e'⟩, k⟩ := h c a t' e
  exact ⟨c', m, e', k, rfl⟩

variable (o : One m) (L : Lower s.memCfg)
include o L

theorem store {a : Nat} {q : Loc} (ha : a < 2 ^ 64) (h : m.translate s.memCfg (.ofNat a) 8 true = some q) (v : Nat) : Puts s V m (Sys.storeU64 q v) fun _ m' => Put m m' a (Bytes.le 8 v) := fun c x t' e => by
  rw [at_storeU64] at e; cases e
  exact ⟨c, _, rfl, put_word o L ha h v⟩

theorem write {a n : Nat} {q : Loc} (ha : a < 2 ^ 64) (h : m.translate s.memCfg (.ofNat a) n true = some q) (pos : 0 < n) {b : ByteArray} (hb : b.size ≤ n) : Puts s V m (Sys.writeBytes q b) fun _ m' => Put m m' a b := fun c x t' e => by
  rw [at_writeBytes] at e; cases e
  exact ⟨c, _, rfl, put_bytes o L ha h pos hb⟩

/-- Data written where a slice was found. -/
theorem data {a n : Nat} {l : Option Loc} (ha : a < 2 ^ 64) (h : (n = 0 ∧ l = none) ∨ (0 < n ∧ ∃ q, l = some q ∧ m.translate s.memCfg (.ofNat a) n true = some q)) {b : ByteArray} (hb : b.size = n) : Puts s V m (Sys.writeSerialized l b) fun _ m' => Put m m' a b := by
  rcases h with ⟨n0, rfl⟩ | ⟨pos, q, rfl, t⟩
  · exact .pure (.none _ _ (by omega))
  · exact write o L ha t pos (by omega)

/-- Zeros over what is left of longer data. -/
theorem zeros {a n p : Nat} {l : Option Loc} (ha : a + n < 2 ^ 64) (h : (n = 0 ∧ l = none) ∨ (0 < n ∧ ∃ q, l = some q ∧ m.translate s.memCfg (.ofNat a) n true = some q)) (hp : p < n) : Puts s V m (Sys.zeroSerialized l p n) fun _ m' => Put m m' (a + p) (Bytes.zeros (n - p)) := by
  rcases h with ⟨n0, rfl⟩ | ⟨pos, q, rfl, t⟩
  · omega
  obtain ⟨r, e, f, k, z⟩ := translate_there o L t pos
  have k := k rfl
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at e
  -- The place of the rest is that of the whole, further on.
  have t' : m.translate s.memCfg (.ofNat (a + p)) (n - p) true = some ⟨q.region, q.off + p⟩ := by
    have := translate_here o L (q := ⟨q.region, q.off + p⟩) (n := n - p) r k z (by show q.off + p + (n - p) ≤ (m.bytes q.region).size; omega)
    rwa [show baseOf q.region + (q.off + p) = a + p by omega] at this
  intro c x tt ex
  unfold Sys.zeroSerialized at ex
  dsimp only at ex
  rw [Cpi.Sim.run_bind] at ex
  have st : min (q.off + n) ((at_ s c V m).vm.mem.bytes q.region).size = q.off + n := Nat.min_eq_left f
  change exec (if q.off + p < min (q.off + n) ((at_ s c V m).vm.mem.bytes q.region).size then _ else _) (at_ s c V m) = _ at ex
  rw [st, ite_eq_left (by omega), show q.off + n - (q.off + p) = n - p by omega] at ex
  exact write (q := ⟨q.region, q.off + p⟩) o L (by omega) t' (by omega) (Nat.le_of_eq (Path.zeros_size _)) c x tt ex
end Puts

/-- What is at the place of the account at `h` when it is `v`. -/
structure Shown_ (m : Memory) (h n : Nat) (v : Account) : Prop where
  lam : Has m (h + 72) (Bytes.le 8 v.lamports)
  own : Has m (h + 40) v.owner.bytes
  data : Has m (h + 88) v.data
  len : n ≠ v.data.size → Has m (h + 80) (Bytes.le 8 v.data.size)

/-- **One account is written back.** -/
theorem back_one {instr : InstrInfo} {s : SysState} {V : TxnCtx} {m₀ m : Memory} (ix : s.ctx.instr = instr) (dep : s.ctx.isDeprecated = false) (older : s.ctx.features.active .virtual_address_space_adjustments = false) (L : Lower s.memCfg) (o : One m) (sh : Shape m m₀)
    {infos h orig ic j n : Nat} {w : Bool} {ca : CallerAccount} (C : Copy_ m₀ s.memCfg infos h orig ic j w n ca) (hi : ic < instr.accounts.size) {v : Account} (hv : V.accounts[idxOf instr ic]? = some v) (high : 0x400000000 ≤ h) (small : h + 88 + orig + 10240 < 2 ^ 63)
    (hn : Has m (infos + 56 * j + 16) (Bytes.le 8 n)) {W : List (Nat × Nat)} (c1 : Cov W (h + 72) 8 ∨ Has m (h + 72) (Bytes.le 8 v.lamports)) (c2 : Cov W (h + 40) 32 ∨ Has m (h + 40) v.owner.bytes)
    (c3 : Cov W (h + 88) (max n v.data.size) ∨ (n = v.data.size ∧ Has m (h + 88) v.data)) (c4 : n = v.data.size ∨ (Cov W (infos + 56 * j + 16) 8 ∧ Cov W (h + 80) 8)) :
    Puts s V m (Sys.updateCallerAccount ca) fun _ m' => Wr W m m' ∧ Shown_ m' h n v ∧ v.data.size ≤ orig + 10240 := by
  have low := C.low
  have sz8 : ∀ v, (Bytes.le 8 v).size = 8 := Alike.le_size 8
  have szo : v.owner.bytes.size = 32 := v.owner.size_eq
  have eq : ∀ c, exec (Sys.updateCallerAccount ca) (at_ s c V m) = exec (olders ca v (ca.origDataLen + 10240)) (at_ s c V m) := fun c => olders_eq ix dep older hi hv C.index
  suffices k : Puts s V m (olders ca v (ca.origDataLen + 10240)) fun _ m' => Wr W m m' ∧ Shown_ m' h n v ∧ v.data.size ≤ orig + 10240 from fun c a t' e => k c a t' (by rw [← eq]; exact e)
  have tr : ∀ {m' : Memory}, Wr W m m' → ∀ (a k : Nat) (w : Bool), m'.translate s.memCfg (.ofNat a) k w = m₀.translate s.memCfg (.ofNat a) k w := fun X a k w => (X.shape.trans sh).translate _ _ _ _
  have rd : ∀ {m' : Memory}, Wr W m m' → ∀ {a k : Nat} {w : Bool} {q : Loc}, a < 2 ^ 64 → m₀.translate s.memCfg (.ofNat a) k w = some q → ∀ i, i < k → (memOf (guest m')).rd (.ofNat (a + i)) := fun X a k w q ha t => there_rd X.one L ha (by rw [tr X]; exact t)
  have X0 := Wr.refl W o
  unfold olders
  have sho := C.short
  -- Its lamports and its owner.
  refine .bind (.store (a := h + 72) o L (by omega) (by rw [tr X0]; exact C.lam) _) fun _ m1 p1 => ?_
  have X1 := X0.put p1 (by rw [sz8]; exact c1)
  have l1 : Has m1 (h + 72) (Bytes.le 8 v.lamports) := p1.near o (by rw [sz8]; omega) (by rw [sz8]; exact rd X0 (by omega) C.lam)
  have o1 : Cov W (h + 40) 32 ∨ Has m1 (h + 40) v.owner.bytes := c2.imp_right fun k => p1.far o k (by omega) (by rw [sz8]; omega)
  have d1 : Cov W (h + 88) (max n v.data.size) ∨ (n = v.data.size ∧ Has m1 (h + 88) v.data) := c3.imp_right fun k => ⟨k.1, p1.far o k.2 (by have := k.1; omega) (by rw [sz8]; omega)⟩
  have n1 : Has m1 (infos + 56 * j + 16) (Bytes.le 8 n) := p1.far o hn (by rw [sz8]; omega) (by rw [sz8]; omega)
  refine .bind (.write (a := h + 40) X1.one L (n := 32) (by omega) (by rw [tr X1]; exact C.own) (by decide) (Nat.le_of_eq szo)) fun _ m2 p2 => ?_
  have X2 := X1.put p2 (by rw [szo]; exact o1)
  have l2 := p2.far X1.one l1 (by rw [sz8]; omega) (by rw [sz8]; omega)
  have o2 : Has m2 (h + 40) v.owner.bytes := p2.near X1.one (by omega) (by rw [szo]; exact rd X1 (by omega) C.own)
  have d2 : Cov W (h + 88) (max n v.data.size) ∨ (n = v.data.size ∧ Has m2 (h + 88) v.data) := d1.imp_right fun k => ⟨k.1, p2.far X1.one k.2 (by have := k.1; omega) (by omega)⟩
  have n2 : Has m2 (infos + 56 * j + 16) (Bytes.le 8 n) := p2.far X1.one n1 (by rw [sz8]; omega) (by rw [sz8]; omega)
  clear d1 o1 n1 l1 c1 c2 c3
  -- Its length, before.
  refine .bind (.looks (r := fun x => x = n) ?_) fun x m3 ⟨hx, hm⟩ => ?_
  · refine (Gives.loadU64 ca.len).mono fun x e => ?_
    have e : x = (m2.load ca.len 8).toNat := e
    have k := has_load X2.one L (a := infos + 56 * j + 16) (by omega) (by rw [tr X2]; exact C.len)
    have a1 := word_le X2.one (UInt64.toNat_lt _) k
    have a2 := word_le X2.one (v := n) (by omega) n2
    rw [a1] at a2
    have := congrArg UInt64.toNat (Option.some.inj a2)
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (UInt64.toNat_lt _), Nat.mod_eq_of_lt (by omega)] at this
    rw [e]; exact this
  rw [hx, hm]
  rw [C.first, C.size]
  refine .ite (fun _ => .fail _) fun short => .ite (fun ne => ?_) fun same => ?_
  · -- It has another.
    have c3 := d2.resolve_right fun k => ne k.1
    obtain ⟨c5, c6⟩ := c4.resolve_left ne
    refine .bind (R := fun _ m' => Wr W m m' ∧ Has m' (h + 72) (Bytes.le 8 v.lamports) ∧ Has m' (h + 40) v.owner.bytes) (.ite (fun lt => .ite (fun _ => .fail _) fun _ => ?_) fun _ => .pure ⟨X2, l2, o2⟩) fun _ m4 ⟨X4, l4, o4⟩ => ?_
    · refine (Puts.zeros (a := h + 88) X2.one L (by omega) (by simp only [tr X2]; exact C.data) lt).mono fun _ m' p => ?_
      have zs : (Bytes.zeros (n - v.data.size)).size = n - v.data.size := Path.zeros_size _
      exact ⟨X2.put p (.inl (by rw [zs]; exact c3.less (by omega) (by omega))), p.far X2.one l2 (by rw [sz8]; omega) (by rw [sz8]; omega), p.far X2.one o2 (by omega) (by omega)⟩
    refine .bind (.looks (Gives.sliceSt (s := at_ s 0 V m4) L.vas _ _ _)) fun d m5 ⟨hd, hm⟩ => ?_
    rw [hm]
    refine .bind (.store (a := infos + 56 * j + 16) X4.one L (by omega) (by rw [tr X4]; exact C.len) _) fun _ m6 p6 => ?_
    have X6 := X4.put p6 (by rw [sz8]; exact .inl c5)
    have l6 := p6.far X4.one l4 (by rw [sz8]; omega) (by rw [sz8, sz8]; omega)
    have o6 := p6.far X4.one o4 (by omega) (by rw [sz8]; omega)
    refine .bind (.looks (Gives.st (s := at_ s 0 V m6) L.vas _ _ _)) fun q m7 ⟨hq, hm⟩ => ?_
    rw [hm]
    have hq : m6.translate s.memCfg (.ofNat (h + 80)) 8 true = some q := by
      have := hq; rw [C.addr] at this; exact this
    refine .bind (.store (a := h + 80) X6.one L (by omega) hq _) fun _ m8 p8 => ?_
    have X8 := X6.put p8 (by rw [sz8]; exact .inl c6)
    have l8 := p8.far X6.one l6 (by rw [sz8]; omega) (by rw [sz8, sz8]; omega)
    have o8 := p8.far X6.one o6 (by omega) (by rw [sz8]; omega)
    have n8 : Has m8 (h + 80) (Bytes.le 8 v.data.size) := p8.near X6.one (by rw [sz8]; omega) (by rw [sz8]; exact there_rd X6.one L (by omega) hq)
    have hd : (v.data.size = 0 ∧ d = none) ∨ (0 < v.data.size ∧ ∃ q, d = some q ∧ m₀.translate s.memCfg (.ofNat (h + 88)) v.data.size true = some q) := by
      have := hd; rw [C.addr] at this
      rcases this with k | ⟨p, q, e, t⟩
      · exact .inl k
      · exact .inr ⟨p, q, e, by rw [← tr X4]; exact t⟩
    refine (Puts.data (a := h + 88) X8.one L (by omega) (by simp only [tr X8]; exact hd) rfl).mono fun _ m' p => ?_
    refine ⟨X8.put p (.inl (c3.less (by omega) (by omega))), ⟨p.far X8.one l8 (by rw [sz8]; omega) (by rw [sz8]; omega), p.far X8.one o8 (by omega) (by omega), ?_, fun _ => p.far X8.one n8 (by rw [sz8]; omega) (by rw [sz8]; omega)⟩, by omega⟩
    refine p.near X8.one (by omega) fun i hi => ?_
    rcases hd with ⟨z, -⟩ | ⟨pos, q, -, t⟩
    · omega
    · exact rd X8 (by omega) t i hi
  · -- It has the same.
    have same := Decidable.not_not.1 same
    refine .ite (fun ne => absurd same ne) fun _ => ?_
    refine (Puts.data (a := h + 88) (n := n) X2.one L (by omega) (by simp only [tr X2]; exact C.data) same.symm).mono fun _ m' p => ?_
    refine ⟨X2.put p (d2.imp (fun k => k.less (by omega) (by omega)) And.right), ⟨p.far X2.one l2 (by rw [sz8]; omega) (by rw [sz8]; omega), p.far X2.one o2 (by omega) (by omega), ?_, fun ne => absurd same ne⟩, by omega⟩
    refine p.near X2.one (by omega) fun i hi => ?_
    rcases C.data with ⟨z, -⟩ | ⟨pos, q, -, t⟩
    · omega
    · exact rd X2 (by omega) t i (by omega)

/-- What is in no range that was written is still there. -/
theorem Has.kept {m m' : Memory} {Z : List (Nat × Nat)} (K : Keeps Z (guest m) (guest m')) {a : Nat} {b : ByteArray} (h : Has m a b) (small : a + b.size ≤ 2 ^ 64) (off : Off Z a b.size) : Has m' a b := fun i hi => by
  obtain ⟨h1, h2⟩ := h i hi
  refine ⟨by rw [K.rd]; exact h1, ?_⟩
  refine (K.byte _ fun ⟨w, m, w1, w2⟩ => ?_).trans h2
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at w1 w2
  rcases off w m with q | q <;> omega

section
variable {instr : InstrInfo} {s : SysState} {V : TxnCtx} {m₀ : Memory} {infos : Nat} (H O : Nat → Nat) (J : CallerAccount → Nat)

/-- Where the caller has the account and its length: all that may be written for it. -/
def zone (infos : Nat) (ca : CallerAccount) : List (Nat × Nat) := [(H ca.indexInCaller + 40, 48 + O ca.indexInCaller + 10240), (infos + 56 * J ca + 16, 8)]

/-- One that is to be written back into `m`, where it may change `W`. -/
structure Due (instr : InstrInfo) (c : MemCfg) (V : TxnCtx) (m₀ : Memory) (infos : Nat) (W : List (Nat × Nat)) (m : Memory) (ca : CallerAccount) : Prop where
  copy : Copy_ m₀ c infos (H ca.indexInCaller) (O ca.indexInCaller) ca.indexInCaller (J ca) true (claimed m₀ ca) ca
  ic : ca.indexInCaller < instr.accounts.size
  acct : V.accounts[idxOf instr ca.indexInCaller]? = some (acctOf V instr ca.indexInCaller)
  high : 0x400000000 ≤ H ca.indexInCaller
  small : H ca.indexInCaller + 88 + O ca.indexInCaller + 10240 < 2 ^ 63
  len : Has m (infos + 56 * J ca + 16) (Bytes.le 8 (claimed m₀ ca))
  lam : Cov W (H ca.indexInCaller + 72) 8 ∨ Has m (H ca.indexInCaller + 72) (Bytes.le 8 (acctOf V instr ca.indexInCaller).lamports)
  own : Cov W (H ca.indexInCaller + 40) 32 ∨ Has m (H ca.indexInCaller + 40) (acctOf V instr ca.indexInCaller).owner.bytes
  data : Cov W (H ca.indexInCaller + 88) (max (claimed m₀ ca) (acctOf V instr ca.indexInCaller).data.size) ∨ (claimed m₀ ca = (acctOf V instr ca.indexInCaller).data.size ∧ Has m (H ca.indexInCaller + 88) (acctOf V instr ca.indexInCaller).data)
  told : claimed m₀ ca = (acctOf V instr ca.indexInCaller).data.size ∨ (Cov W (infos + 56 * J ca + 16) 8 ∧ Cov W (H ca.indexInCaller + 80) 8)

/-- Two accounts are apart in the caller's memory. -/
def Away (ca cb : CallerAccount) : Prop := (H ca.indexInCaller + 88 + O ca.indexInCaller + 10240 ≤ H cb.indexInCaller ∨ H cb.indexInCaller + 88 + O cb.indexInCaller + 10240 ≤ H ca.indexInCaller) ∧ J ca ≠ J cb

variable {H O J}

theorem Due.kept {W : List (Nat × Nat)} {m m' : Memory} {c : MemCfg} {ca cb : CallerAccount} (D : Due H O J instr c V m₀ infos W m cb) (Da : Due H O J instr c V m₀ infos W m ca) (K : Keeps (zone H O J infos ca) (guest m) (guest m')) (aw : Away H O J ca cb) : Due H O J instr c V m₀ infos W m' cb := by
  have h1 := D.high; have h2 := D.small; have h3 := D.copy.low; have h4 := D.copy.short; have g1 := Da.high; have g3 := Da.copy.low
  obtain ⟨a1, a2⟩ := aw
  have sz8 : ∀ v, (Bytes.le 8 v).size = 8 := Alike.le_size 8
  have szo : (acctOf V instr cb.indexInCaller).owner.bytes.size = 32 := Pubkey.size_eq _
  have off : ∀ {a n : Nat}, H cb.indexInCaller + 40 ≤ a → a + n ≤ H cb.indexInCaller + 88 + O cb.indexInCaller + 10240 → Off (zone H O J infos ca) a n := fun {a n} l r w m => by
    simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · dsimp only; rcases a1 with a1 | a1 <;> omega
    · dsimp only; omega
  refine ⟨D.copy, D.ic, D.acct, D.high, D.small, ?_, D.lam.imp_right fun k => k.kept K (by rw [sz8]; omega) (off (by omega) (by rw [sz8]; omega)), D.own.imp_right fun k => k.kept K (by omega) (off (by omega) (by omega)),
    D.data.imp_right fun k => ⟨k.1, k.2.kept K (by have := k.1; omega) (off (by omega) (by have := k.1; omega))⟩, D.told⟩
  refine D.len.kept K (by rw [sz8]; omega) fun w m => ?_
  rw [sz8]
  simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · dsimp only; omega
  · dsimp only; omega

theorem back_list (ix : s.ctx.instr = instr) (dep : s.ctx.isDeprecated = false) (older : s.ctx.features.active .virtual_address_space_adjustments = false) (L : Lower s.memCfg) {W : List (Nat × Nat)} :
    ∀ (cas : List CallerAccount) (m : Memory), One m → Shape m m₀ → (∀ ca ∈ cas, ca.writable = true → Due H O J instr s.memCfg V m₀ infos W m ca) → cas.Pairwise (Away H O J) →
      Puts s V m (forIn cas PUnit.unit fun ca _ => (if ca.writable = true then Sys.updateCallerAccount ca else pure ()) >>= fun _ => pure (ForInStep.yield PUnit.unit)) fun _ m' =>
        Wr W m m' ∧ Keeps (cas.flatMap fun ca => if ca.writable then zone H O J infos ca else []) (guest m) (guest m') ∧ ∀ ca ∈ cas, ca.writable = true → Shown_ m' (H ca.indexInCaller) (claimed m₀ ca) (acctOf V instr ca.indexInCaller)
  | [], m, o, _, _, _ => .pure ⟨.refl _ o, .refl (guest_flat o), fun _ h => by cases h⟩
  | ca :: cas, m, o, sh, due, aw => by
    rw [List.pairwise_cons] at aw
    obtain ⟨aw, aws⟩ := aw
    rw [List.forIn_cons, bind_assoc]
    -- The first of them.
    refine .bind (R := fun _ m' => Wr W m m' ∧ Keeps (if ca.writable then zone H O J infos ca else []) (guest m) (guest m') ∧ (ca.writable = true → Shown_ m' (H ca.indexInCaller) (claimed m₀ ca) (acctOf V instr ca.indexInCaller)) ∧ (ca.writable = true → (acctOf V instr ca.indexInCaller).data.size ≤ O ca.indexInCaller + 10240)) (.ite (fun w => ?_) fun w => ?_) fun _ m' ⟨X, K, sw, sho⟩ => ?_
    · have D := due ca (List.mem_cons_self ..) w
      rw [w]
      intro c x t' e
      obtain ⟨c', m1, e1, X, sw, sho⟩ := back_one ix dep older L o sh D.copy D.ic D.acct D.high D.small D.len D.lam D.own D.data D.told c x t' e
      have sho' := D.copy.short
      obtain ⟨c'', m2, e2, X', -, -⟩ := back_one ix dep older L o sh D.copy D.ic D.acct D.high D.small D.len (W := zone H O J infos ca) (.inl ⟨_, List.mem_cons_self .., by dsimp only; omega, by dsimp only; omega⟩) (.inl ⟨_, List.mem_cons_self .., Nat.le_refl _, by dsimp only; omega⟩)
        (.inl ⟨_, List.mem_cons_self .., by dsimp only; omega, by dsimp only; omega⟩) (.inr ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Nat.le_refl _, Nat.le_refl _⟩, ⟨_, List.mem_cons_self .., by dsimp only; omega, by dsimp only; omega⟩⟩) c x t' e
      have em : m2 = m1 := congrArg (fun q : SysState => q.vm.mem) (e2.symm.trans e1)
      subst em
      exact ⟨c', m2, e1, X, X'.keeps, fun _ => sw, fun _ => sho⟩
    · exact .pure ⟨.refl _ o, .refl (guest_flat o), fun h => absurd h w, fun h => absurd h w⟩
    simp only [pure_bind]
    refine (back_list ix dep older L cas m' X.one (X.shape.trans sh) (fun cb mb wb => ?_) aws).mono fun _ m2 ⟨X2, K2, sw2⟩ => ⟨X.trans X2, ?_, fun cb mb wb => ?_⟩
    · have Db := due cb (List.mem_cons_of_mem _ mb) wb
      by_cases w : ca.writable = true
      · rw [w] at K
        exact Db.kept (due ca (List.mem_cons_self ..) w) K (aw cb mb)
      · have K' : Keeps (zone H O J infos ca) (guest m) (guest m') := by
          rw [ite_eq_right w] at K; exact K.mono fun _ h => by cases h
        rw [ite_eq_right w] at K
        have kp : ∀ {a : Nat} {b : ByteArray}, a + b.size ≤ 2 ^ 64 → Has m a b → Has m' a b := fun h k => k.kept K h fun _ h => by cases h
        have h1 := Db.high; have h2 := Db.small; have h3 := Db.copy.low; have h4 := Db.copy.short
        have sz8 : ∀ v, (Bytes.le 8 v).size = 8 := Alike.le_size 8
        have szo : (acctOf V instr cb.indexInCaller).owner.bytes.size = 32 := Pubkey.size_eq _
        exact ⟨Db.copy, Db.ic, Db.acct, Db.high, Db.small, kp (by rw [sz8]; omega) Db.len, Db.lam.imp_right (kp (by rw [sz8]; omega)), Db.own.imp_right (kp (by omega)), Db.data.imp_right fun k => ⟨k.1, kp (by have := k.1; omega) k.2⟩, Db.told⟩
    · refine (K.mono fun x h => ?_).trans (K2.mono fun x h => ?_)
      · rw [List.flatMap_cons]
        exact List.mem_append_left _ h
      · rw [List.flatMap_cons]; exact List.mem_append_right _ h
    · rcases List.mem_cons.1 mb with rfl | mb
      · -- What comes later is elsewhere.
        have D := due cb (List.mem_cons_self ..) wb
        have h1 := D.high; have h2 := D.small; have h3 := D.copy.low
        obtain ⟨g1, g2, g3, g4⟩ := sw wb
        have sz8 : ∀ v, (Bytes.le 8 v).size = 8 := Alike.le_size 8
        have szo : (acctOf V instr cb.indexInCaller).owner.bytes.size = 32 := Pubkey.size_eq _
        have off : ∀ {a n : Nat}, H cb.indexInCaller + 40 ≤ a → a + n ≤ H cb.indexInCaller + 88 + O cb.indexInCaller + 10240 → Off (cas.flatMap fun ca => if ca.writable then zone H O J infos ca else []) a n := fun {a n} l r x hx => by
          obtain ⟨cc, mc, hx⟩ := List.mem_flatMap.1 hx
          split at hx
          case isFalse => cases hx
          rename_i wc
          have Dc := due cc (List.mem_cons_of_mem _ mc) wc
          have k1 := Dc.high; have k3 := Dc.copy.low
          obtain ⟨a1, -⟩ := aw cc mc
          simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · dsimp only; rcases a1 with a1 | a1 <;> omega
          · dsimp only; omega
        have fits : (acctOf V instr cb.indexInCaller).data.size ≤ O cb.indexInCaller + 10240 := sho wb
        exact ⟨g1.kept K2 (by rw [sz8]; omega) (off (by omega) (by rw [sz8]; omega)), g2.kept K2 (by omega) (off (by omega) (by omega)), g3.kept K2 (by omega) (off (by omega) (by omega)), fun ne => (g4 ne).kept K2 (by rw [sz8]; omega) (off (by omega) (by rw [sz8]; omega))⟩
      · exact sw2 cb mb wb

/-- **The copies are written back**, and nothing else is written. -/
theorem back_goes (ix : s.ctx.instr = instr) (dep : s.ctx.isDeprecated = false) (older : s.ctx.features.active .virtual_address_space_adjustments = false) (L : Lower s.memCfg) {W : List (Nat × Nat)} {cas : Array CallerAccount} {fl : Array Bool} (o : One m₀)
    (due : ∀ ca ∈ cas, ca.writable = true → Due H O J instr s.memCfg V m₀ infos W m₀ ca) (aw : cas.toList.Pairwise (Away H O J)) :
    Puts s V m₀ (writes cas fl) fun _ m' => Wr W m₀ m' ∧ ∀ ca ∈ cas, ca.writable = true → Shown_ m' (H ca.indexInCaller) (claimed m₀ ca) (acctOf V instr ca.indexInCaller) := by
  unfold writes
  rw [← Array.forIn_toList]
  refine .bind (back_list ix dep older L cas.toList m₀ o (.refl _) (fun ca m w => due ca (by simpa using m) w) aw) fun _ m' ⟨X, _, sw⟩ => ?_
  refine .bind (.looks (r := fun e => e = { s.ctx with txn := V }) .getCtx) fun e m2 ⟨he, hm⟩ => ?_
  subst he; rw [hm]
  dsimp only
  rw [older]
  exact .pure ⟨X, fun ca m w => sw ca (by simpa using m) w⟩
end

#assert_std_axioms back_one back_goes
end SolanaLift.Ran
