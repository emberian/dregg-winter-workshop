-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapePortSound
import SolanaLift.Vault.Homes
import SolanaLift.Vault.Inline
import SolanaLift.Vault.CleanLedgerRuns
import PanZk.Zkvm.FrozenPortCheck

/-!
# The native port at the authorization point of opcode 39

* `accepted_observed` follows the emitted entry from the real account walk.
  `decoded_walk` also supplies the walk from a serialized input layout.
* `Observed.ledger`, `Observed.digests` and `Observed.signed` give the model
  opening, clock and signed word without any assumption on prior signatures.
* `accepted_checked` adds three explicit Step openings checked against the
  entry records. Deriving those openings from earlier instructions remains
  separate. No claim is made about the subsequent receipt transition.
-/

namespace SolanaLift.Shown.EscapeItem.PortOut
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Vault.Crossing (xAt xLeft xFrom xBytes xLen rec_ zOpening zInbox zState)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm

set_option autoImplicit false

variable {S : Runtime} {g g₀ m m' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat}

/-- A caller with a decoded transaction need not exhibit an account-walk
trace. The layout of the serialized input and space for the heap suffice. -/
theorem decoded_walk (S : Runtime) {P : Nat → Nat} (F : Flat g)
    (heapRoom : Roomy 32768 g) (inputLayout : Laid g c P A L D l) :
    ∃ j m, accounts.eval S functions j 0 g = .ok m ∧ Walked m c A L D l := by
  obtain ⟨m, walked, -, layout⟩ := accounts_go (S := S) (d := 0) F heapRoom inputLayout
  obtain ⟨j, runs⟩ := walked.ok
  have sh : Shares (fun _ => false) statements functions := by intro _ hi; cases hi
  exact ⟨j, m, inl_ok sh j 0 accounts (s' := accounts) rfl (Nat.le_refl 0) runs, layout⟩

/-- Strengthen the dispatch step of `accepted_port`. Retain the walk so the
opcode premise selects the original byte at its unique pointer. -/
theorem accepted_take {out : Assembled} (b : image = .ok out)
    {h : SyscallHandler} (hS : Answers h S) {vm v : VmState}
    (entry : Entry vm) (flat : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v)
    {j : Nat} (walk : accounts.eval S functions j 0 vm.mem = .ok m)
    (layout : Walked m c A L D l) (opcode : vm.mem.load .b1 (.ofNat D) = some (.ofNat op)) :
    ∃ g n u, Began vm.mem g c A L D l ∧ take.eval S functions (n + 1) 1 g = .ok u := by
  have run := accepted_means b hS entry e
  cases k with
  | zero => cases run
  | succ k =>
    have nd : (handlers.map (·.1)).Nodup := by decide
    have sm : ∀ x ∈ handlers, x.1 < 256 := fun x hx => of_decide_eq_true (List.all_eq_true.mp
      (show handlers.all (fun x => decide (x.1 < 256)) = true by decide) x hx)
    obtain ⟨m₀, g, tag, F, h₀, read, K, -, x, hx, rfl, u, r, -⟩ :=
      table_runs (fs := functions) (hs := handlers) (first := fHandlers)
        (fun j x hx => by rw [Nat.zero_add]; exact fn_handler hx) nd sm flat run
    obtain rfl := Stm.eval_one h₀ walk
    obtain ⟨_, _, _, _, _, K₀, -⟩ := walked flat h₀
    have := layout.low
    have := layout.high
    rw [w1, ixd, ld_at layout.data, off_zero, UInt64.add_zero,
      input_same flat K₀ (by omega) (by omega), opcode] at read
    obtain rfl : x = (op, take) := handler_unique nd sm hx (by simp [handlers]) (Option.some.inj read.symm)
    have t : tagAt = heap + 1176 := rfl
    have start : Began vm.mem g c A L D l :=
      ⟨F, layout.keeps K₀.flat K (by intro y hy; cases List.mem_singleton.1 hy; simp only [t, heap, input]; omega),
        K₀.trans (K.widen fun y hy => by cases List.mem_singleton.1 hy; exact ⟨_, List.mem_singleton_self _, by simp only [t]; omega⟩)⟩
    cases k with
    | zero => cases r
    | succ n => exact ⟨g, n, u, start, r⟩

/-- A fixed address in the input, in the same four-word representation as
the vault's account opening. -/
def block (g : GuestMem) (p : Nat) : Dg := dgAt4 g (.ofNat p)

private theorem equal_blocks {a b : E} {p q i j : Nat}
    (e : Equal32 m a b i j) (ha : a.val m = some (.ofNat p)) (hb : b.val m = some (.ofNat q))
    (hi : i < 32000) (hj : j < 32000) : block m (p + i) = block m (q + j) := by
  apply Crossing.dgAt4_same
  intro k hk
  obtain ⟨x, h₁, h₂⟩ := e k hk
  change (a.val m).bind _ = _ at h₁
  change (b.val m).bind _ = _ at h₂
  rw [ha, Option.bind_some, ofNat_off _ (by omega), ← Nat.add_assoc] at h₁
  rw [hb, Option.bind_some, ofNat_off _ (by omega), ← Nat.add_assoc] at h₂
  exact ⟨x, h₁, h₂⟩

private theorem dat_val (w : Walked m c A L D l) (o : Nat) :
    (dat o).val m = some (.ofNat (D + o)) := by
  show (ixd.val m).bind (fun a => some (a + .ofNat o)) = _
  rw [ixd, at_val, w.data, Option.bind_some, ofNat_add]

private theorem dev_val {p : Nat} (atP : wd m xAt = some (.ofNat p)) (i : Nat) :
    (deviceAt i).val m = some (.ofNat (p + (32 + i * 32))) := by
  show ((at_ xAt).val m).bind (fun a => some (a + .ofNat (32 + i * 32))) = _
  rw [at_val, atP, Option.bind_some, ofNat_add]

def termsAt (g : GuestMem) (p : Nat) : FrozenPort.Policy :=
  ⟨block g p, block g (p + 32), block g (p + 64), block g (p + 96),
   block g (p + 128), block g (p + 160), block g (p + 192)⟩

def stateAt (g : GuestMem) (p : Nat) : FrozenPort.State :=
  ⟨block g (p + 224), block g (p + 256), block g (p + 288), block g (p + 320)⟩

def runKey (g : GuestMem) (A : Nat → Nat) (i : Nat) := block g (A (7 + i) + (aData + Consent.rKey))
def runMsg (g : GuestMem) (A : Nat → Nat) (i : Nat) := block g (A (7 + i) + (aData + Consent.rMessage))
def runLeaf (g : GuestMem) (A : Nat → Nat) (i : Nat) := wd g (A (7 + i) + (aData + Consent.rWhich))

/-- The correspondence is positional, including the full index, not just
its low ten bits. Nothing about a signature follows from this alone. -/
theorem three_reads (w : Walked m 10 A L D l) {p : Nat} (atP : wd m xAt = some (.ofNat p))
    (three : Three m) (i : Nat) (hi : i < 3) :
    runKey m A i = block m (p + (32 + i * 32)) ∧ runMsg m A i = block m Out.oMsg ∧
    runLeaf m A i = some (.ofNat lastKey) ∧
    block m (A (7 + i) + (aData + Consent.rVault)) = block m (A 4 + aKey) := by
  have r := three i hi
  have addr : (acct (7 + i)).val m = some (.ofNat (A (7 + i))) :=
    (at_val _ _).trans (w.walk.table _ (by omega))
  have vault : (acct 4).val m = some (.ofNat (A 4)) := (at_val _ _).trans (w.walk.table _ (by decide))
  refine ⟨equal_blocks (j := 0) (q := p + (32 + i * 32)) r.key addr (dev_val atP i) (by decide) (by decide),
    equal_blocks (j := 0) (q := Out.oMsg) r.digest addr rfl (by decide) (by decide), ?_,
    equal_blocks r.vault addr vault (by decide) (by decide)⟩
  have leaf := r.leaf
  rw [w8, acct, ld_at (w.walk.table _ (by omega)), ofNat_off _ (by decide)] at leaf
  exact leaf

/-! ## From the walked input to the account opening -/

private def sharedCalls := [fRound, fPermute, Crossing.fAccount]

private theorem same_calls : Shares sharedCalls.contains functions statements := by
  intro i hi body hb
  have mem := List.contains_iff_mem.mp hi
  simp only [sharedCalls, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · rw [fn_round] at hb
    cases hb
    exact ⟨rfl, rfl⟩
  · rw [fn_permute] at hb
    cases hb
    exact ⟨rfl, rfl⟩
  · rw [fn_account] at hb
    cases hb
    exact ⟨rfl, rfl⟩

private def header := take.list.take 13
private def guards := (check.list.drop 1).take 14
private def hashes := (check.list.drop 15).take 8

/-- Name cuts by the program itself. The equalities also pin the indices. -/
private theorem stages (r : beforeApprovals.eval S functions (n + 1) d g = .ok m) :
    ∃ u v w y,
      (Stm.all header).eval S statements (n + 1) d g = .ok u ∧
      (Stm.call Crossing.fAccount).eval S statements (n + 1) d u = .ok v ∧
      (Stm.all [put Out.oKind 0, Out.account, same 1412 32 (lit Out.oKey) (dat dItem),
        ProgramOut.checkFrozenPinnedVault (acct 4) (dat dPins)]).eval S statements (n + 1) d v = .ok w ∧
      (Stm.all guards).eval S statements (n + 1) d w = .ok y ∧
      (Stm.all hashes).eval S statements (n + 1) d y = .ok m := by
  have e := inl_ok same_calls (n + 1) 0 beforeApprovals (s' := beforeApprovals) rfl (Nat.le_refl d) r
  let t := [put Out.oKind 0, Out.account, same 1412 32 (lit Out.oKey) (dat dItem)]
  let pin := ProgramOut.checkFrozenPinnedVault (acct 4) (dat dPins)
  have eqs : beforeApprovals = .seq (.all (header ++ [.call Crossing.fAccount] ++ t ++ [.skip]))
      (.all (pin :: (guards ++ hashes ++ [.skip]))) := rfl
  rw [eqs] at e
  obtain ⟨z, a, b⟩ := Res.bind_ok e
  change (Stm.all (header ++ [Stm.call Crossing.fAccount] ++ t ++ [Stm.skip])).eval S statements (n + 1) d g = .ok z at a
  change (Stm.all (pin :: (guards ++ hashes ++ [Stm.skip]))).eval S statements (n + 1) d z = .ok m at b
  obtain ⟨z', a, fin⟩ := all_split (a := header ++ [.call Crossing.fAccount] ++ t) (b := [.skip]) rfl rfl a
  cases (show Res.ok z' = Res.ok z from fin)
  obtain ⟨v, a, t₁⟩ := all_split (a := header ++ [.call Crossing.fAccount]) (b := t) rfl rfl a
  obtain ⟨u, a, call⟩ := all_split (a := header) (b := [.call Crossing.fAccount]) rfl rfl a
  obtain ⟨w, hp, tail⟩ := all_cut (a := pin) (l := guards ++ hashes ++ [.skip]) (by simp) b
  obtain ⟨m', tail, fin⟩ := all_split (a := guards ++ hashes) (b := [.skip]) rfl rfl tail
  cases (show Res.ok m' = Res.ok m from fin)
  obtain ⟨y, gs, hs⟩ := all_split (a := guards) (b := hashes) rfl rfl tail
  refine ⟨u, v, w, y, a, call, ?_, gs, hs⟩
  obtain ⟨q, q₁, q₂⟩ := all_ok t₁
  obtain ⟨q', q₃, q₄⟩ := all_ok q₂
  show ((put Out.oKind 0).eval S statements (n + 1) d v).bind _ = _
  rw [q₁]
  show (Out.account.eval S statements (n + 1) d q).bind _ = _
  rw [q₃]
  show ((same 1412 32 (lit Out.oKey) (dat dItem)).eval S statements (n + 1) d q').bind _ = _
  change (same 1412 32 (lit Out.oKey) (dat dItem)).eval S statements (n + 1) d q' = .ok z at q₄
  rw [q₄]
  exact hp

private theorem word_val {e : E} {p j : Nat} (a : e.val m = some (.ofNat p)) (hj : j < 32768) :
    (w8 e j).val m = wd m (p + j) := by
  show (e.val m).bind (fun x => m.load .b8 (x + off (.ofNat j))) = _
  rw [a, Option.bind_some, ofNat_off _ hj]
  rfl

private theorem block_words (g : GuestMem) (p : Nat) :
    block g p = ⟨openW g p 0, openW g p 8, openW g p 16, openW g p 24⟩ := by
  unfold block dgAt4 openW wd
  rw [show UInt64.ofNat p + 8 = .ofNat (p + 8) from ofNat_add p 8,
    show UInt64.ofNat p + 16 = .ofNat (p + 16) from ofNat_add p 16,
    show UInt64.ofNat p + 24 = .ofNat (p + 24) from ofNat_add p 24]
  rfl

private theorem nonzero_block {r p : Nat} {e : E} (a : e.val m = some (.ofNat p))
    (run : (nonzero r 32 e).eval S statements (n + 1) d m = .ok m') :
    m' = m ∧ block m p ≠ Dg.zero := by
  refine ⟨need_same run, fun zero => ?_⟩
  obtain ⟨w, j, x, hj, hx, ne⟩ := nonzero_held run
  change (w, j) ∈ [(.b8, 0), (.b8, 8), (.b8, 16), (.b8, 24)] at hj
  rw [block_words] at zero
  simp only [Dg.zero, Dg.mk.injEq, openW] at zero
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  have diff : ∀ j, j < 32768 → (w8 e j).val m = some x → openW m p j ≠ 0#64 := by
    intro i hi he
    rw [word_val a hi] at he
    unfold openW
    rw [he]
    exact fun eq => ne (UInt64.toBitVec_inj.mp eq)
  rcases hj with h | h | h | h <;> cases h <;> rw [Nat.zero_add] at hx
  · exact diff 0 (by decide) hx zero.1
  · exact diff 8 (by decide) hx zero.2.1
  · exact diff 16 (by decide) hx zero.2.2.1
  · exact diff 24 (by decide) hx zero.2.2.2

private def scratch := [(heap + 288, 32768 - 288)]
private theorem scratch_ok : ∀ x ∈ scratch, heap + 288 ≤ x.1 ∧ x.1 + x.2 ≤ input := by decide

private theorem scratch_heap (K : Keeps scratch g m) : Keeps [(heap, 32768)] g m :=
  K.widen (by decide)

private theorem back {p : Nat} (F : Flat g) (K : Keeps [(heap, 32768)] g m)
    (range : input ≤ p ∧ p < 2 ^ 42) : block m p = block g p :=
  K.dg4At F (by omega) (off_heap range.1)

private theorem as_input {p : Nat} (F : Flat g) (K : Keeps [(heap, 32768)] g m)
    (range : input ≤ p ∧ p < 2 ^ 42) : wd m p = wd g p :=
  K.wd F (by omega) (off_heap range.1)

private theorem footprint {s : Stm} {W : List (Nat × Nat)} (T : Tidy S) (F : Flat g)
    (r : s.eval S statements (n + 1) d g = .ok m)
    (bound : ∀ w ∈ s.foot.getD [], ∃ v ∈ W, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (ok : s.foot.isSome = true) : Keeps W g m := by
  cases e : s.foot with
  | none => rw [e] at ok; cases ok
  | some ws =>
    rw [e] at bound
    exact (foot_keeps T (n + 1) d s ws e g m F r).widen bound

private theorem addr_bounds (w : Walked m c A L D l) {k : Nat} (hk : k < c) :
    input ≤ A k ∧ A k < 2 ^ 40 := by
  have := w.walk.low k hk
  have := w.walk.top k hk
  have := w.high
  omega

/-- What `brought` and the pointer writes established before calling the
account reader. Both inline and buffered openings are in the input. -/
private theorem header_ok (T : Tidy S) (F : Flat g) (w : Walked g c A L D l)
    (r : (Stm.all header).eval S statements (n + 1) d g = .ok m) :
    c = 10 ∧ Keeps scratch g m ∧ block g (D + dTo) ≠ Dg.zero ∧
    ∃ o xi, input ≤ o ∧ o < 2 ^ 40 + 2 ^ 33 ∧ wd m xAt = some (.ofNat o) ∧
      wd m zInbox = some xi ∧ wd g (D + dInbox) = some xi ∧
      block m zState = block g (D + dRoot) := by
  have K : Keeps scratch g m := footprint T F r (by decide +kernel) (by decide +kernel)
  have low := w.low
  have high := w.high
  have dpr : dProof = 354 := rfl
  have dr : dRoot = 42 := rfl
  have di : dInbox = 74 := rfl
  have dt : dTo = 250 := rfl
  obtain ⟨_, a, r⟩ := all_ok r
  obtain ⟨_, _, lhs, rhs, large⟩ := lt_held (must_held a)
  cases lhs
  rw [ixl, at_val, w.long] at rhs
  cases rhs
  change 354 < (UInt64.ofNat l).toNat at large
  rw [lit_toNat (by omega)] at large
  rw [(must_ok a).2] at r
  obtain ⟨_, b, r⟩ := all_ok r
  obtain ⟨t, eqb⟩ := must_ok b
  rw [eqb] at r
  obtain ⟨x, hx, hx'⟩ := eq_held t
  rw [at_val, w.count] at hx
  have few := w.few
  have cnt : c = 10 := by
    have eq := congrArg UInt64.toNat (Option.some.inj (hx.trans hx'.symm))
    rw [lit_toNat (by omega)] at eq
    exact eq
  subst c
  obtain ⟨_, a, r⟩ := all_ok r
  rw [(must_ok a).2] at r
  obtain ⟨u, sys, r⟩ := all_ok r
  have K₀ : Keeps [] g u := footprint T F sys (by decide +kernel) (by decide +kernel)
  have W := w.keeps F K₀ (by simp)
  obtain ⟨_, nz, r⟩ := all_ok r
  obtain ⟨en, dest⟩ := nonzero_block (dat_val W dTo) nz
  rw [en] at r
  rw [back F (K₀.mono (by simp)) (by omega)] at dest
  obtain ⟨u₁, p₁, r⟩ := all_ok r
  obtain ⟨_, v₁, e₁, K₁⟩ := put_word (by decide) K₀.flat p₁
  rw [acct, at_val, W.walk.table 3 (by decide)] at v₁
  cases v₁
  have W₁ := W.keeps K₀.flat K₁ (by decide)
  obtain ⟨u₂, p₂, r⟩ := all_ok r
  obtain ⟨_, v₂, e₂, K₂⟩ := put_word (by decide) K₁.flat p₂
  rw [dat_val W₁] at v₂
  cases v₂
  obtain ⟨u₃, p₃, r⟩ := all_ok r
  obtain ⟨_, _, _, K₃⟩ := put_word (by decide) K₂.flat p₃
  obtain ⟨u₄, b₄, r⟩ := all_ok r
  have at₃ := (K₃.wd K₂.flat (p := xAt) (by decide) (by decide)).trans e₂
  have from₃ := (K₃.wd K₂.flat (p := xFrom) (by decide) (by decide)).trans
    ((K₂.wd K₁.flat (by decide) (by decide)).trans e₁)
  obtain ⟨o, bytes, ol, oh⟩ := Crossing.brought_ok K₃.flat at₃ from₃ (by omega) (addr_bounds w (by decide)) b₄
  have K₄ : Keeps scratch u₃ u₄ := footprint T K₃.flat b₄ (by decide +kernel) (by decide +kernel)
  obtain ⟨u₅, p₅, r⟩ := all_ok r
  obtain ⟨_, v₅, e₅, K₅⟩ := put_word (by decide) K₄.flat p₅
  rw [at_val, bytes] at v₅
  cases v₅
  obtain ⟨u₆, p₆, r⟩ := all_ok r
  obtain ⟨_, _, _, K₆⟩ := put_word (by decide) K₅.flat p₆
  have K₀₆ : Keeps scratch g u₆ :=
    ((((((K₀.mono (by simp)).trans (K₁.widen (by decide))).trans (K₂.widen (by decide))).trans
      (K₃.widen (by decide))).trans K₄).trans (K₅.widen (by decide))).trans (K₆.widen (by decide))
  obtain ⟨u₇, cp, ib⟩ := all_ok r
  obtain ⟨K₇, copied⟩ := Crossing.copied_words (b := D + dRoot) K₆.flat (by decide)
    (fun q k => dat_val (w.keeps F (K₀₆.trans (k.widen (by decide))) scratch_ok) dRoot)
    (by omega) (by decide) cp
  have K₀₇ := K₀₆.trans (K₇.widen (by decide))
  obtain ⟨xi, hxi, inbox, K₈⟩ := put_word (by decide) K₇.flat ib
  rw [word_val (dat_val (w.keeps F K₀₇ scratch_ok) dInbox) (by decide),
    Nat.add_zero, as_input F (scratch_heap K₀₇) (by omega)] at hxi
  refine ⟨rfl, K, dest, o, xi, ol, by omega, ?_, inbox, hxi, ?_⟩
  · rw [K₈.wd K₇.flat (by decide) (by decide), K₇.wd K₆.flat (by decide) (by decide),
      K₆.wd K₅.flat (by decide) (by decide)]
    exact e₅
  · unfold block
    rw [K₈.dg4At K₇.flat (by decide) (by decide), Crossing.dgAt4_same copied]
    exact back F (scratch_heap K₀₆) (by omega)

/-! ## The guards that establish the model's scalar and policy conditions -/

private theorem different {a b : E} {p q : Nat}
    (ha : a.val m = some (.ofNat p)) (hb : b.val m = some (.ofNat q))
    (r : (must 1754 (Kit.ne (Out.unlike 32 a b) 0)).eval S statements (n + 1) d m = .ok m') :
    m' = m ∧ block m p ≠ block m q := by
  obtain ⟨test, eqm⟩ := must_ok r
  subst m'
  obtain ⟨x, _, hx, zero, ne⟩ := ne_held test
  cases zero
  refine ⟨rfl, fun same => ?_⟩
  rw [block_words, block_words] at same
  simp only [Dg.mk.injEq] at same
  let diff (j : Nat) := E.bin .xor (w8 a j) (w8 b j)
  have eq : ∀ {i : Nat} {v : UInt64}, i < 32768 → openW m p i = openW m q i →
      (diff i).val m = some v → v = 0 := by
    intro i v hi he h
    obtain ⟨l, r, hl, hr, rfl⟩ := E.bin_some h
    rw [word_val ha hi] at hl
    rw [word_val hb hi] at hr
    unfold openW at he
    rw [hl, hr] at he
    have e : l = r := UInt64.toBitVec_inj.mp he
    rw [e]
    exact UInt64.xor_self
  change (E.bin .or (.bin .or (.bin .or (.bin .or 0 (diff 0)) (diff 8)) (diff 16)) (diff 24)).val m = some x at hx
  obtain ⟨_, _, h₂, d₃, rfl⟩ := E.bin_some hx
  obtain ⟨_, _, h₁, d₂, rfl⟩ := E.bin_some h₂
  obtain ⟨_, _, h₀, d₁, rfl⟩ := E.bin_some h₁
  obtain ⟨_, _, h, d₀, rfl⟩ := E.bin_some h₀
  cases h
  apply ne
  rw [eq (by decide) same.1 d₀, eq (by decide) same.2.1 d₁,
    eq (by decide) same.2.2.1 d₂, eq (by decide) same.2.2.2 d₃]
  rfl

private theorem upper {p j : Nat} (atP : wd m xAt = some (.ofNat p)) (hj : j < 32768)
    (r : (must 1756 (Kit.lt (w8 (at_ xAt) j) Notes.limit)).eval S statements (n + 1) d m = .ok m') :
    m' = m ∧ (openW m p j).toNat < lim := by
  obtain ⟨t, rfl⟩ := must_ok r
  obtain ⟨x, _, hx, hy, lt⟩ := lt_held t
  cases hy
  rw [word_val ((at_val _ _).trans atP) hj] at hx
  refine ⟨rfl, ?_⟩
  unfold openW
  rw [hx]
  exact lt

private theorem lower {p j : Nat} (atP : wd m xAt = some (.ofNat p)) (hj : j < 32768)
    (r : (must 1756 (Kit.ne (w8 (at_ xAt) j) 0)).eval S statements (n + 1) d m = .ok m') :
    m' = m ∧ openW m p j ≠ 0#64 := by
  obtain ⟨t, rfl⟩ := must_ok r
  obtain ⟨x, _, hx, hy, ne⟩ := ne_held t
  cases hy
  rw [word_val ((at_val _ _).trans atP) hj] at hx
  refine ⟨rfl, ?_⟩
  unfold openW
  rw [hx]
  exact fun e => ne (UInt64.toBitVec_inj.mp e)

private theorem policy_ok {p : Nat} (w : Walked m 10 A L D l) (atP : wd m xAt = some (.ofNat p))
    (nz : block m (D + dTo) ≠ Dg.zero)
    (r : (Stm.all (guards.drop 8)).eval S statements (n + 1) d m = .ok m') :
    m' = m ∧ (termsAt m p).payee = block m (D + dTo) ∧ (termsAt m p).Valid := by
  obtain ⟨_, ks, r⟩ := all_ok r
  obtain ⟨_, a, ks⟩ := all_ok ks
  obtain ⟨e0, a₀⟩ := nonzero_block (dev_val atP 0) a
  rw [e0] at ks
  obtain ⟨_, b, c⟩ := all_ok ks
  obtain ⟨e1, b₀⟩ := nonzero_block (dev_val atP 1) b
  rw [e1] at c
  obtain ⟨e2, c₀⟩ := nonzero_block (dev_val atP 2) c
  rw [e2] at r
  obtain ⟨_, ds, r⟩ := all_ok r
  obtain ⟨_, ab, ds⟩ := all_ok ds
  obtain ⟨e3, ab⟩ := different (dev_val atP 0) (dev_val atP 1) ab
  rw [e3] at ds
  obtain ⟨_, ac, bc⟩ := all_ok ds
  obtain ⟨e4, ac⟩ := different (dev_val atP 0) (dev_val atP 2) ac
  rw [e4] at bc
  obtain ⟨e5, bc⟩ := different (dev_val atP 1) (dev_val atP 2) bc
  rw [e5] at r
  obtain ⟨_, pay, r⟩ := all_ok r
  obtain ⟨e6, pay⟩ := same_words pay
  rw [e6] at r
  have dest : (termsAt m p).payee = block m (D + dTo) :=
    equal_blocks (a := at_ xAt) (b := dat dTo) (i := 128) (j := 0) pay
      ((at_val _ _).trans atP) (dat_val w dTo) (by decide) (by decide)
  obtain ⟨_, ca, r⟩ := all_ok r
  obtain ⟨e7, ca⟩ := lower atP (by decide) ca
  rw [e7] at r
  obtain ⟨_, la, r⟩ := all_ok r
  obtain ⟨e8, la⟩ := lower atP (by decide) la
  rw [e8] at r
  obtain ⟨_, h, r⟩ := all_ok r
  obtain ⟨e9, h₀⟩ := upper atP (by decide) h
  rw [e9] at r
  obtain ⟨_, h, r⟩ := all_ok r
  obtain ⟨e10, h₁⟩ := upper atP (by decide) h
  rw [e10] at r
  obtain ⟨_, h, r⟩ := all_ok r
  obtain ⟨e11, h₂⟩ := upper atP (by decide) h
  rw [e11] at r
  obtain ⟨_, h, r⟩ := all_ok r
  obtain ⟨e12, h₃⟩ := upper atP (by decide) h
  rw [e12] at r
  obtain ⟨_, h, r⟩ := all_ok r
  obtain ⟨e13, h₄⟩ := upper atP (by decide) h
  rw [e13] at r
  obtain ⟨ef, h₅⟩ := upper atP (by decide) r
  subst m'
  refine ⟨rfl, dest, ab, ac, bc, a₀, b₀, c₀, (by rw [dest]; exact nz), ?_⟩
  simp only [termsAt, block_words]
  exact ⟨ca, la, h₀, h₁, h₂, h₃, h₄, h₅⟩

private theorem read_lit {r : Nat} {e : E} {v : UInt64}
    (h : (must r (Kit.eq e (.lit v))).eval S statements (n + 1) d m = .ok m') :
    m' = m ∧ e.val m = some v := by
  obtain ⟨t, rfl⟩ := must_ok h
  obtain ⟨_, h, k⟩ := eq_held t
  cases k
  exact ⟨rfl, h⟩

private theorem record_ptr {o : Nat} (atO : wd m zOpening = some (.ofNat o)) :
    rec_.val m = some (.ofNat (o + 96)) := by
  show ((at_ zOpening).val m).bind (fun x => some (x + .ofNat 96)) = _
  rw [at_val, atO, Option.bind_some, ofNat_add]

/-- The live nonce comes from the record. The Step leaf comes from each run. -/
def nonceAt (g : GuestMem) (o : Nat) := openW g (o + 96) 72
def portAt (g : GuestMem) (o : Nat) := block g (o + 96 + 160)
def vkAt (g : GuestMem) (o : Nat) := block g (o + 96 + 32)
def cmAt (g : GuestMem) (o : Nat) := block g (o + 96 + 128)

set_option maxHeartbeats 800000 in
private theorem record_fields {o : Nat} (atO : wd m zOpening = some (.ofNat o))
    (r : (Stm.all ((guards.drop 4).take 3)).eval S statements (n + 1) d m = .ok m') :
    m' = m ∧ ((portAt m o).a = 1#64 ∨ (portAt m o).a = 2#64) ∧
    openRec m o = FrozenPort.record (openKey m o) (vkAt m o) (cmAt m o) (nonceAt m o) (portAt m o) := by
  obtain ⟨_, tag, r⟩ := all_ok r
  obtain ⟨e14, tag⟩ := read_lit tag
  rw [e14] at r
  obtain ⟨_, z, pt⟩ := all_ok r
  obtain ⟨_, z₀, z⟩ := all_ok z
  obtain ⟨e15, z₀⟩ := read_lit z₀
  rw [e15] at z
  obtain ⟨_, z₁, z⟩ := all_ok z
  obtain ⟨e16, z₁⟩ := read_lit z₁
  rw [e16] at z
  obtain ⟨_, z₂, z⟩ := all_ok z
  obtain ⟨e17, z₂⟩ := read_lit z₂
  rw [e17] at z
  obtain ⟨_, z₃, z⟩ := all_ok z
  obtain ⟨e18, z₃⟩ := read_lit z₃
  rw [e18] at z
  obtain ⟨_, z₄, z⟩ := all_ok z
  obtain ⟨e19, z₄⟩ := read_lit z₄
  rw [e19] at z
  obtain ⟨e20, z₅⟩ := read_lit z
  rw [e20] at pt
  have val : ∀ {j : Nat} {x : UInt64}, j < 32768 → (w8 rec_ j).val m = some x →
      openW m (o + 96) j = x.toBitVec := by
    intro j x hj h
    rw [word_val (record_ptr atO) hj] at h
    unfold openW
    rw [h]
    rfl
  refine ⟨need_same pt, ?_, ?_⟩
  · obtain ⟨t, ht, ok⟩ := need_held pt
    change openW m (o + 96) 160 = 1#64 ∨ openW m (o + 96) 160 = 2#64
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · obtain ⟨_, h, e⟩ := eq_held ok
      cases e
      exact .inl (val (by decide) h)
    · obtain ⟨_, h, e⟩ := eq_held ok
      cases e
      exact .inr (val (by decide) h)
  · have h₁ : block m (o + 96 + 64) = ⟨tagPlain, nonceAt m o, 0, 0⟩ := by
      rw [block_words]
      exact Dg.ext (val (j := 64) (by decide) tag) rfl (val (j := 80) (by decide) z₀) (val (j := 88) (by decide) z₁)
    have h₂ : block m (o + 96 + 96) = Dg.zero := by
      rw [block_words]
      exact Dg.ext (val (j := 96) (by decide) z₂) (val (j := 104) (by decide) z₃) (val (j := 112) (by decide) z₄) (val (j := 120) (by decide) z₅)
    change [openKey m o, vkAt m o, block m (o + 96 + 64), block m (o + 96 + 96), cmAt m o, portAt m o] = _
    rw [h₁, h₂]
    rfl

/-- `Out.keyed` refuses the branch that would leave zero in `oLam`. The
other branch takes the *second* port word as the recorded balance. -/
private theorem keyed_ok {o : Nat} (F : Flat g) (atO : wd g zOpening = some (.ofNat o))
    (ho : input ≤ o ∧ o < 2 ^ 41)
    (r : (Out.keyed (w8 rec_ 64) (w8 rec_ 160) (w8 rec_ 168)).eval S statements (n + 1) d g = .ok m) :
    ∃ amount, wd g (o + 96 + 168) = some amount ∧ wd m Out.oLam = some amount ∧
      0 < amount.toNat ∧ amount.toNat < lim ∧ Keeps [(Out.oLam, 8)] g m := by
  obtain ⟨_, a, r⟩ := all_ok r
  rw [need_same a] at r
  obtain ⟨_, b, r⟩ := all_ok r
  rw [need_same b] at r
  obtain ⟨_, c, r⟩ := all_ok r
  rw [need_same c] at r
  obtain ⟨u, init, r⟩ := all_ok r
  obtain ⟨_, v, z, K⟩ := put_word (by decide) F init
  cases v
  obtain ⟨u', br, r⟩ := all_ok r
  obtain ⟨_, nz, lt⟩ := all_ok r
  obtain ⟨t, en⟩ := must_ok nz
  rw [en] at lt
  obtain ⟨x, _, hx, zero, ne⟩ := ne_held t
  cases zero
  rw [at_val] at hx
  obtain ⟨test, el⟩ := must_ok lt
  subst m
  obtain ⟨_, _, hy, cap, bound⟩ := lt_held test
  rw [at_val, hx] at hy
  cases hy
  cases cap
  rcases unless_ok br with ⟨-, same⟩ | ⟨-, put⟩
  · rw [same, z] at hx
    exact absurd (Option.some.inj hx.symm) ne
  obtain ⟨_, read, sent, K'⟩ := put_word (by decide) K.flat put
  rw [hx] at sent
  cases sent
  have ptr := record_ptr ((K.wd F (p := zOpening) (by decide) (by decide)).trans atO)
  rw [word_val ptr (by decide), as_input F (K.widen (by decide)) (by omega)] at read
  exact ⟨x, read, hx, Nat.pos_of_ne_zero (fun h => ne (UInt64.toNat_inj.mp h)), bound, K.trans K'⟩

private theorem guards_ok {o p : Nat} (w : Walked m 10 A L D l) (atP : wd m xAt = some (.ofNat p))
    (atO : wd m zOpening = some (.ofNat o)) (nz : block m (D + dTo) ≠ Dg.zero)
    (r : (Stm.all guards).eval S statements (n + 1) d m = .ok m') :
    m' = m ∧ m.load .b1 (.ofNat (A 4 + (aData + Clean.v3Frozen))) = some 1 ∧
    block m (A 4 + aKey) = block m (D + dVault) ∧
    block m (A 4 + (aData + Clean.v3StateRoot)) = block m (D + dRoot) ∧
    wd m (A 4 + (aData + Clean.v3ConsumedSeq)) = wd m (D + dInbox) ∧
    ((portAt m o).a = 1#64 ∨ (portAt m o).a = 2#64) ∧
    openRec m o = FrozenPort.record (openKey m o) (vkAt m o) (cmAt m o) (nonceAt m o) (portAt m o) ∧
    (termsAt m p).payee = block m (D + dTo) ∧ (termsAt m p).Valid := by
  have v : (acct 4).val m = some (.ofNat (A 4)) := (at_val _ _).trans (w.walk.table _ (by decide))
  obtain ⟨_, a, r⟩ := all_ok r
  obtain ⟨e₁, a⟩ := read_lit a
  rw [e₁] at r
  rw [w1, acct, ld_at (w.walk.table _ (by decide)), ofNat_off _ (by decide)] at a
  obtain ⟨_, b, r⟩ := all_ok r
  obtain ⟨e₂, b⟩ := same_words b
  rw [e₂] at r
  obtain ⟨_, c, r⟩ := all_ok r
  obtain ⟨e₃, c⟩ := same_words c
  rw [e₃] at r
  obtain ⟨_, cursor, r⟩ := all_ok r
  obtain ⟨t, e₄⟩ := must_ok cursor
  rw [e₄] at r
  obtain ⟨_, x, y⟩ := eq_held t
  rw [word_val v (by decide)] at x
  rw [word_val (dat_val w dInbox) (by decide), Nat.add_zero] at y
  obtain ⟨_, recd, r⟩ := all_split (a := (guards.drop 4).take 3) (b := guards.drop 7) rfl rfl r
  obtain ⟨e₅, tags, recd⟩ := record_fields atO recd
  rw [e₅] at r
  obtain ⟨_, size, r⟩ := all_ok r
  rw [(must_ok size).2] at r
  obtain ⟨e₆, dest, valid⟩ := policy_ok w atP nz r
  exact ⟨e₆, a, equal_blocks (j := 0) b v (dat_val w dVault) (by decide) (by decide),
    equal_blocks (j := 0) c v (dat_val w dRoot) (by decide) (by decide),
    x.trans y.symm, tags, recd, dest, valid⟩

private def pinW := (ProgramOut.checkFrozenPinnedVault (acct 4) (dat dPins)).foot.getD []

set_option maxHeartbeats 1000000 in
/-- The selected record really was copied into the three hash inputs. -/
private theorem loaded_ok {o p : Nat} (T : Tidy S) (F : Flat g) (w : Walked g 10 A L D l)
    (atP : wd g xAt = some (.ofNat p)) (atO : wd g zOpening = some (.ofNat o))
    (ho : input ≤ o ∧ o < 2 ^ 40 + 2 ^ 33)
    (r : (Stm.all [put Out.oKind 0, Out.account, same 1412 32 (lit Out.oKey) (dat dItem),
        ProgramOut.checkFrozenPinnedVault (acct 4) (dat dPins)]).eval S statements (n + 1) d g = .ok m) :
    Keeps scratch g m ∧ wd m xAt = some (.ofNat p) ∧ wd m zOpening = some (.ofNat o) ∧
    block m Out.oKey = openKey m o ∧ block m Out.oVk = vkAt m o ∧ block m Out.oCm = cmAt m o ∧
    openKey m o = block m (D + dItem) ∧
    ∃ amount, wd m (o + 96 + 168) = some amount ∧ wd m Out.oLam = some amount ∧
      0 < amount.toNat ∧ amount.toNat < lim := by
  obtain ⟨u, init, r⟩ := all_ok r
  obtain ⟨_, _, _, K₀⟩ := put_word (by decide) F init
  obtain ⟨u', account, r⟩ := all_ok r
  obtain ⟨v, key, rest⟩ := all_ok account
  have a₀ := (K₀.wd F (p := zOpening) (by decide) (by decide)).trans atO
  obtain ⟨amt, read, lam, pos, lt, K₁⟩ := keyed_ok K₀.flat a₀ (by omega) key
  have a₁ := (K₁.wd K₀.flat (p := zOpening) (by decide) (by decide)).trans a₀
  obtain ⟨v₁, cp, rest⟩ := all_ok rest
  obtain ⟨K₂, copied⟩ := Crossing.copied_words (b := o + 96) K₁.flat (by decide)
    (fun q k => record_ptr ((k.wd K₁.flat (by decide) (by decide)).trans a₁))
    (by omega) (by decide) cp
  have ke := Crossing.dgAt4_same copied
  have a₂ := (K₂.wd K₁.flat (p := zOpening) (by decide) (by decide)).trans a₁
  obtain ⟨v₂, cp, cp'⟩ := all_ok rest
  obtain ⟨K₃, copied⟩ := Crossing.copied_words (b := o + 96) K₂.flat (by decide)
    (fun q k => record_ptr ((k.wd K₂.flat (by decide) (by decide)).trans a₂))
    (by omega) (by decide) cp
  have vk := Crossing.dgAt4_same copied
  have a₃ := (K₃.wd K₂.flat (p := zOpening) (by decide) (by decide)).trans a₂
  obtain ⟨K₄, copied⟩ := Crossing.copied_words (b := o + 96) K₃.flat (by decide)
    (fun q k => record_ptr ((k.wd K₃.flat (by decide) (by decide)).trans a₃))
    (by omega) (by decide) cp'
  have cm := Crossing.dgAt4_same copied
  obtain ⟨_, same, pin⟩ := all_ok r
  obtain ⟨es, he⟩ := same_words same
  rw [es] at pin
  have K₅ : Keeps pinW u' m := foot_keeps T _ _ (ProgramOut.checkFrozenPinnedVault (acct 4) (dat dPins))
    pinW (by decide +kernel) _ _ K₄.flat pin
  have K : Keeps scratch g u' := ((((K₀.widen (by decide)).trans (K₁.widen (by decide))).trans
    (K₂.widen (by decide))).trans (K₃.widen (by decide))).trans (K₄.widen (by decide))
  have wt := w.keeps F K scratch_ok
  have item : block u' Out.oKey = block u' (D + dItem) :=
    equal_blocks (a := lit Out.oKey) (p := Out.oKey) (i := 0) (j := 0) he rfl (dat_val wt dItem) (by decide) (by decide)
  have K₀₅ : Keeps [(Out.oKind, 112)] g u' := ((((K₀.widen (by decide)).trans (K₁.widen (by decide))).trans
    (K₂.widen (by decide))).trans (K₃.widen (by decide))).trans (K₄.widen (by decide))
  have K₂₅ : Keeps [(Out.oKey, 96)] v u' := ((K₂.widen (by decide)).trans (K₃.widen (by decide))).trans (K₄.widen (by decide))
  have K₃₅ : Keeps [(Out.oVk, 64)] v₁ u' := (K₃.widen (by decide)).trans (K₄.widen (by decide))
  have Kp : Keeps scratch u' m := K₅.widen (by decide +kernel)
  have low := w.low
  have high := w.high
  have itemoff : dItem = 290 := rfl
  have hk : block m Out.oKey = openKey m o := by
    change block m Out.oKey = block m (o + 96)
    rw [back (p := o + 96) K₁.flat (scratch_heap ((K₂₅.widen (by decide)).trans Kp)) (by omega)]
    unfold block
    rw [K₅.dg4At K₄.flat (by decide) (by decide +kernel), K₃₅.dg4At K₂.flat (by decide) (by decide)]
    exact ke
  refine ⟨K.trans Kp, ?_, ?_, hk, ?_, ?_, ?_, amt, ?_, ?_, pos, lt⟩
  · rw [K₅.wd K₄.flat (by decide) (by decide +kernel), K₀₅.wd F (by decide) (by decide), atP]
  · rw [K₅.wd K₄.flat (by decide) (by decide +kernel), K₄.wd K₃.flat (by decide) (by decide), a₃]
  · unfold vkAt
    rw [back (p := o + 96 + 32) K₂.flat (scratch_heap ((K₃₅.widen (by decide)).trans Kp)) (by omega)]
    unfold block
    rw [K₅.dg4At K₄.flat (by decide) (by decide +kernel), K₄.dg4At K₃.flat (by decide) (by decide)]
    exact vk
  · unfold cmAt
    rw [back (p := o + 96 + 128) K₃.flat (scratch_heap ((K₄.widen (by decide)).trans Kp)) (by omega)]
    unfold block
    rw [K₅.dg4At K₄.flat (by decide) (by decide +kernel)]
    exact cm
  · rw [← hk, back (p := D + dItem) K₄.flat (scratch_heap Kp) (by omega), ← item]
    exact K₅.dg4At K₄.flat (by decide) (by decide +kernel)
  · exact (as_input K₀.flat (scratch_heap ((K₁.widen (by decide)).trans
      ((K₂₅.widen (by decide)).trans Kp))) (by omega)).trans read
  · rw [K₅.wd K₄.flat (by decide) (by decide +kernel), K₂₅.wd K₁.flat (by decide) (by decide), lam]

private def hashW := (footPure permCalls (Stm.all hashes)).getD []

private theorem hashing_keeps (F : Flat g)
    (r : (Stm.all hashes).eval S statements (n + 1) d g = .ok m) :
    Keeps scratch g m ∧ wd m xAt = wd g xAt ∧ wd m Out.oLam = wd g Out.oLam := by
  have K : Keeps hashW g m := footPure_keeps permCalls (fun f W k d' u u' hf Fu hc => by
    unfold permCalls at hf
    split at hf
    · rename_i ef; subst ef; cases hf
      cases k with
      | zero => cases hc
      | succ k =>
        have hr : statements[fRound]? = some roundF := rfl
        have hp : statements[fPermute]? = some (permuteF fRound) := rfl
        exact (permute_ok hr Fu (called_ok hp hc)).2
    · cases hf) (n + 1) d (Stm.all hashes) hashW (by decide +kernel) g m F r
  exact ⟨K.widen (by decide +kernel), K.wd F (by decide) (by decide +kernel),
    K.wd F (by decide) (by decide +kernel)⟩

/-- The count and receipt branches can choose the amount that remains.
The instruction still has to name the entire recorded balance. -/
private def tailW := (Stm.all (check.list.drop 23)).foot.getD []

private theorem named_ok (T : Tidy S) (F : Flat m) (w : Walked m 10 A L D l)
    (run : take.eval S functions (n + 1) d g = .ok m')
    (pre : beforeApprovals.eval S functions (n + 1) d g = .ok m) :
    wd m (D + dAmount) = wd m Out.oLam := by
  obtain ⟨u, a, r⟩ := all_split (a := take.list.take 17) (b := take.list.drop 17) rfl rfl run
  obtain ⟨v, h, r⟩ := all_ok r
  obtain ⟨t, b, after⟩ := all_split (a := check.list.take 23) (b := check.list.drop 23) rfl rfl h
  have same : t = m := by
    have eqs : beforeApprovals = .seq (.all (take.list.take 17 ++ [.skip]))
        (.all (check.list.take 23 ++ [.skip])) := rfl
    rw [eqs] at pre
    obtain ⟨z, a', b'⟩ := Res.bind_ok pre
    change (Stm.all (take.list.take 17 ++ [Stm.skip])).eval S functions (n + 1) d g = .ok z at a'
    change (Stm.all (check.list.take 23 ++ [Stm.skip])).eval S functions (n + 1) d z = .ok m at b'
    obtain ⟨_, ha, fin⟩ := all_split (a := take.list.take 17) (b := [.skip]) rfl rfl a'
    cases Stm.eval_one a ha
    cases (show Res.ok u = Res.ok z from fin)
    obtain ⟨_, hb, fin⟩ := all_split (a := check.list.take 23) (b := [.skip]) rfl rfl b'
    cases Stm.eval_one b hb
    exact Res.ok.inj fin
  subst t
  have K : Keeps tailW m v :=
    foot_keeps T _ _ (Stm.all (check.list.drop 23)) _ (by decide +kernel) _ _ F after
  have K' : Keeps scratch m v := K.widen (by decide +kernel)
  obtain ⟨_, nz, r⟩ := all_ok r
  rw [(must_ok nz).2] at r
  obtain ⟨_, a, _⟩ := all_ok r
  obtain ⟨_, lhs, rhs⟩ := eq_held (must_held a)
  have low := w.low
  have high := w.high
  have da : dAmount = 282 := rfl
  rw [at_val, K.wd F (by decide) (by decide +kernel)] at lhs
  rw [word_val (dat_val (w.keeps F K' scratch_ok) dAmount) (by decide),
    Nat.add_zero, as_input F (scratch_heap K') (by omega)] at rhs
  exact rhs.trans lhs.symm

/-! ## The opened account, terms and authorization all in the same run -/

/-- Data at the cut immediately before the handler hashes the policy and
state. The inputs live above the heap. -/
structure Prepared (m : GuestMem) (A L : Nat → Nat) (D l o : Nat) (amount : UInt64) : Prop where
  flat : Flat m
  layout : Walked m 10 A L D l
  location : input ≤ o ∧ o < 2 ^ 40 + 2 ^ 33
  ptr : wd m zOpening = some (.ofNat o)
  policy : wd m xAt = some (.ofNat (openPast m o))
  key : block m Out.oKey = openKey m o
  vk : block m Out.oVk = vkAt m o
  cm : block m Out.oCm = cmAt m o
  lam : wd m Out.oLam = some amount
  balance : wd m (o + 96 + 168) = some amount

/-- The instruction, opening and policy in the input, and the three
completed runs. The two intermediate memories are the actual cuts before
hashing and before the approval checks respectively. -/
structure Observed (S : Runtime) (g₀ m y : GuestMem) (A L : Nat → Nat) (D l o : Nat)
    (ib amount : UInt64) : Prop where
  initial : Flat g₀
  kept : Keeps [(heap, 32768)] g₀ m
  prepared : Prepared m A L D l o amount
  execution : ∃ n, (Stm.all hashes).eval S statements (n + 1) 1 m = .ok y
  finished : Three y
  frozen : m.load .b1 (.ofNat (A 4 + (aData + Clean.v3Frozen))) = some 1
  vault : block m (A 4 + aKey) = block m (D + dVault)
  root : block m (A 4 + (aData + Clean.v3StateRoot)) = block m (D + dRoot)
  inbox : wd m (A 4 + (aData + Clean.v3ConsumedSeq)) = some ib
  cursor : wd m (D + dInbox) = some ib
  rooted : Crossing.Rooted m (block m (D + dRoot)) o ib.toNat
  item : openKey m o = block m (D + dItem)
  record : openRec m o = FrozenPort.record (openKey m o) (vkAt m o) (cmAt m o) (nonceAt m o) (portAt m o)
  tag : (portAt m o).a = 1#64 ∨ (portAt m o).a = 2#64
  named : wd g₀ (D + dAmount) = some amount
  positive : 0 < amount.toNat
  small : amount.toNat < lim
  payee : (termsAt m (openPast m o)).payee = block m (D + dTo)
  valid : (termsAt m (openPast m o)).Valid
  runs : ∀ i, i < 3 → runKey g₀ A i = block m (openPast m o + (32 + i * 32)) ∧
    runMsg g₀ A i = block y Out.oMsg ∧ runLeaf g₀ A i = some (.ofNat lastKey) ∧
    block g₀ (A (7 + i) + (aData + Consent.rVault)) = block m (D + dVault)

private theorem original_runs {o : Nat} {y : GuestMem}
    (F : Flat g₀) (K : Keeps [(heap, 32768)] g₀ m) (w : Walked m 10 A L D l)
    (ho : input ≤ o ∧ o < 2 ^ 41)
    (vault : block m (A 4 + aKey) = block m (D + dVault))
    (Ky : Keeps scratch m y) (atP : wd y xAt = some (.ofNat (openPast m o)))
    (three : Three y) (i : Nat) (hi : i < 3) :
    runKey g₀ A i = block m (openPast m o + (32 + i * 32)) ∧
    runMsg g₀ A i = block y Out.oMsg ∧ runLeaf g₀ A i = some (.ofNat lastKey) ∧
    block g₀ (A (7 + i) + (aData + Consent.rVault)) = block m (D + dVault) := by
  obtain ⟨key, msg, leaf, name⟩ := three_reads (w.keeps K.flat Ky scratch_ok) atP three i hi
  have KH := scratch_heap Ky
  have K₀ := K.trans KH
  have va := addr_bounds (k := 4) w (by decide)
  have ra := addr_bounds (k := 7 + i) w (by omega)
  have b : input ≤ openPast m o ∧ openPast m o < 2 ^ 42 - 352 := by
    unfold openPast
    have := openCount_le m o
    omega
  have pos : ∀ j, j < 1024 → input ≤ A (7 + i) + j ∧ A (7 + i) + j < 2 ^ 42 := by
    intro j hj; omega
  unfold runKey at key
  unfold runMsg at msg
  unfold runLeaf at leaf
  rw [back F K₀ (pos _ (by decide)), back K.flat KH (by omega)] at key
  rw [back F K₀ (pos _ (by decide))] at msg
  rw [as_input F K₀ (pos _ (by decide))] at leaf
  rw [back F K₀ (pos _ (by decide)), back K.flat KH (by unfold aKey; omega), vault] at name
  exact ⟨key, msg, leaf, name⟩

set_option maxHeartbeats 800000 in
/-- The handler-level refinement. Dispatch is the only part that needs
the assembled program and VM trace. -/
theorem take_observed (T : Tidy S) (flat : Flat g₀) (begin_ : Began g₀ g c A L D l)
    (run : take.eval S functions (n + 1) 1 g = .ok m') :
    c = 10 ∧ ∃ w y o ib amount, Observed S g₀ w y A L D l o ib amount := by
  obtain ⟨y, pre, three⟩ := take_checked run
  obtain ⟨u, v, w, z, hdr, call, loaded, gd, hs⟩ := stages pre
  obtain ⟨ec, K₁, nz, o, ib, ol, oh, atO, ib₁, ib₀, st⟩ :=
    header_ok T begin_.flat begin_.walked hdr
  subst c
  have ho : input ≤ o ∧ o < 2 ^ 41 := by omega
  obtain ⟨K₂, ptr, optr, rooted, -⟩ := Crossing.opened_ok K₁.flat ho atO ⟨ib, ib₁, rfl⟩ call
  have K₂' : Keeps scratch u v := K₂.widen (by decide)
  have Wv := begin_.walked.keeps begin_.flat (K₁.trans K₂') scratch_ok
  obtain ⟨K₃, ptr', optr', hk, hv, hc, it, amt, balance, lam, pos, lt⟩ :=
    loaded_ok T K₂.flat Wv ptr optr ⟨ol, oh⟩ loaded
  have Kw := (K₁.trans K₂').trans K₃
  have W := begin_.walked.keeps begin_.flat Kw scratch_ok
  have K₀ : Keeps [(heap, 32768)] g₀ w := (begin_.kept.widen (by decide)).trans (scratch_heap Kw)
  obtain ⟨root, -, count, -⟩ := open_same (ib := ib.toNat) K₁.flat (scratch_heap (K₂'.trans K₃))
    (fun h => off_heap h) ho
  have past : openPast w o = openPast u o := by unfold openPast; rw [count]
  rw [← past] at ptr'
  have low := W.low
  have high := W.high
  have dest : block w (D + dTo) ≠ Dg.zero := by
    rw [back begin_.flat (scratch_heap Kw) (by unfold dTo dPins pinsLen; omega)]
    exact nz
  obtain ⟨ez, frozen, vault, vr, cursor, tag, recd, to_, valid⟩ := guards_ok W ptr' optr' dest gd
  subst z
  obtain ⟨Ky, aty, ly⟩ := hashing_keeps K₃.flat hs
  have Wy := W.keeps K₃.flat Ky scratch_ok
  have named := named_ok T Ky.flat Wy run pre
  have di : dInbox = 74 := rfl
  have da : dAmount = 282 := rfl
  have inbox := (as_input begin_.flat (scratch_heap Kw) (p := D + dInbox) (by omega)).trans ib₀
  rw [as_input flat (K₀.trans (scratch_heap Ky)) (by omega), ly, lam] at named
  refine ⟨rfl, w, y, o, ib, amt, flat, K₀, ⟨K₃.flat, W, ⟨ol, oh⟩, optr', ptr', hk, hv, hc, lam, balance⟩,
    ⟨n, hs⟩, three, frozen, vault, vr, cursor.trans inbox, inbox, ⟨by rw [count]; exact rooted.1, ?_⟩,
    it, recd, tag, named, pos, lt, to_, valid, original_runs flat K₀ W ho vault Ky (aty.trans ptr') three⟩
  rw [root, back begin_.flat (scratch_heap Kw) (by unfold dRoot; omega), ← st]
  exact rooted.2

/-- No assumption on a prior signature or hash result. The real decoded
opcode is required up front, and the three run tuples and the amount are
read back from the entry memory. -/
theorem accepted_observed {out : Assembled} (b : image = .ok out)
    {h : SyscallHandler} (hS : Answers h S) (T : Tidy S) {vm v : VmState}
    (entry : Entry vm) (flat : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v)
    {j : Nat} (walk : accounts.eval S functions j 0 vm.mem = .ok m)
    (layout : Walked m c A L D l) (opcode : vm.mem.load .b1 (.ofNat D) = some (.ofNat op)) :
    c = 10 ∧ ∃ w y o ib amount, Observed S vm.mem w y A L D l o ib amount := by
  obtain ⟨g, n, dest, begin_, run⟩ := accepted_take b hS entry flat e walk layout opcode
  exact take_observed T flat begin_ run

/-! ## From the read tuples to the model, with explicit Step openings -/

open PanZk.Zkvm.SolanaSquared

/-- Replaying completed Step runs needs the signature material consumed
before this invocation. The handler has no path or chain values to read. -/
structure Openings where
  a : Sig × List Dg
  b : Sig × List Dg
  c : Sig × List Dg

def checkRun (H : Comp) (g : GuestMem) (A : Nat → Nat) (i : Nat) (proof : Sig × List Dg) : Bool :=
  match runLeaf g A i with
  | none => false
  | some index => CrossRoot.checkOpening H (runKey g A i) index.toBitVec (runMsg g A i) proof.1 proof.2

def replay (H : Comp) (g : GuestMem) (A : Nat → Nat) (sigs : Openings) : Bool :=
  checkRun H g A 0 sigs.a && (checkRun H g A 1 sigs.b && checkRun H g A 2 sigs.c)

private def sigInputs (g : GuestMem) (A : Nat → Nat) (i : Nat) (proof : Sig × List Dg) :=
  CrossRoot.signatureInputs turbo (w64 lastKey) (runMsg g A i) proof.1 proof.2

/-- Build a finite query set from these bytes and these three signatures.
The Step verifier consumes the supplied signatures and paths. -/
def queries (g m : GuestMem) (A : Nat → Nat) (D o : Nat) (ib : UInt64) (sigs : Openings) : Queries :=
  let t := termsAt m (openPast m o)
  let s := stateAt m (openPast m o)
  let ss := FrozenPort.scope (block m (D + dRoot)) (openKey m o) (t.key turbo)
    (chain turbo s.blocks) (nonceAt m o) (portAt m o).b (openW m o 80)
  openBlocks m o ib.toNat ++
    (chainInputs turbo Dg.zero [FrozenPort.shape] ++
    (chainInputs turbo Dg.zero t.blocks ++
    (chainInputs turbo (Closing.boundHead 0#64) (Closing.provenBlocks (chain turbo [FrozenPort.shape]) (chain turbo t.blocks)) ++
    (chainInputs turbo Dg.zero s.blocks ++
    (chainInputs turbo Dg.zero ss ++
    (chainInputs turbo Dg.zero [block m (D + dVault), chain turbo ss, t.payee, ⟨10#64, 0#64, 0#64, 0#64⟩] ++
    (sigInputs g A 0 sigs.a ++ (sigInputs g A 1 sigs.b ++ sigInputs g A 2 sigs.c))))))))

variable {o : Nat} {ib amt : UInt64} {y : GuestMem}

theorem Observed.recorded (r : Observed S g m y A L D l o ib amt) :
    (portAt m o).b = amt.toBitVec := by
  unfold portAt; rw [block_words]; change openW m (o + 96) 168 = _
  unfold openW
  rw [r.prepared.balance]
  rfl

def signedWord (m : GuestMem) (D o : Nat) : Dg :=
  FrozenPort.message turbo (block m (D + dVault)) (block m (D + dRoot)) (openKey m o)
    (vkAt m o) (cmAt m o) (block m (D + dTo)) (nonceAt m o) (portAt m o).b (openW m o 80)

private theorem approved_at {Q : Asked} (r : Observed S g m y A L D l o ib amt)
    {i : Nat} (hi : i < 3) {w : Sig × List Dg}
    (hQ : Covers Q (sigInputs g A i w)) (checked : checkRun turbo g A i w = true) :
    FrozenPort.Approved turbo Q (block m (openPast m o + (32 + i * 32))) (block y Out.oMsg) := by
  obtain ⟨key, msg, leaf, _⟩ := r.runs i hi
  unfold checkRun at checked
  rw [leaf] at checked
  rw [← key, ← msg]
  exact ⟨w.1, w.2, (CrossRoot.checkOpening_iff (n := w64 lastKey) (key := runKey g A i) hQ).mp checked⟩

private theorem clock_of (r : Observed S g m y A L D l o ib amt)
    {Q : Asked} (qs : Covers Q (openBlocks m o ib.toNat)) :
    Clock turbo Q (block m (D + dRoot)) (openW m o 80) := by
  refine ⟨chain turbo [openAcc m o, block m o, openIn m o ib.toNat], block m (o + 32),
    openW m o 64, openW m o 88, chained_in ?_, r.rooted.2⟩
  exact fun b hb => qs b.1 b.2 (List.mem_append_right _ hb)

set_option maxHeartbeats 800000 in
private theorem checked_of (r : Observed S g m y A L D l o ib amt)
    (vk : vkAt m o = (termsAt m (openPast m o)).key turbo)
    (cm : cmAt m o = chain turbo (stateAt m (openPast m o)).blocks)
    (msg : block y Out.oMsg = signedWord m D o)
    {sigs : Openings} (ok : replay turbo g A sigs = true) :
    FrozenPort.Checked turbo (FrozenPort.seen (queries g m A D o ib sigs)) (block m (D + dVault))
      (block m (D + dRoot)) (openKey m o) (termsAt m (openPast m o)) (stateAt m (openPast m o))
      (nonceAt m o) (openW m o 80) (portAt m o) := by
  let Q := FrozenPort.seen (queries g m A D o ib sigs)
  have qs : Covers Q (queries g m A D o ib sigs) := fun _ _ h => h
  unfold queries at qs
  obtain ⟨openQ, q⟩ := qs.split
  obtain ⟨names, q⟩ := q.split
  obtain ⟨terms, q⟩ := q.split
  obtain ⟨key, q⟩ := q.split
  obtain ⟨state, q⟩ := q.split
  obtain ⟨scope, q⟩ := q.split
  obtain ⟨consent, q⟩ := q.split
  obtain ⟨a, q⟩ := q.split
  obtain ⟨b, c⟩ := q.split
  have opens := opens_ok (Q := Q) (g := m) (o := o) (ib := ib.toNat)
    (fun b h => openQ b.1 b.2 h) r.rooted.1 r.rooted.2
  rw [r.record, vk, cm] at opens
  refine ⟨opens, clock_of r openQ, r.tag, ?_, ?_, r.valid, names.chain, terms.chain, key.chain,
    state.chain, scope.chain, consent.chain, ?_⟩
  · rw [r.recorded]; exact r.positive
  · rw [r.recorded]; exact r.small
  · simp only [replay, Bool.and_eq_true] at ok
    unfold signedWord at msg
    rw [vk, cm, ← r.payee] at msg
    intro key' hkey
    rw [← msg]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkey
    rcases hkey with rfl | rfl | rfl
    · exact approved_at r (i := 0) (by decide) a ok.1
    · exact approved_at r (i := 1) (by decide) b ok.2.1
    · exact approved_at r (i := 2) (by decide) c ok.2.2

/-! ## The compressions executed between the two cuts -/

open ProgramOut (pBlk pTx pDigest pOwed pVk computeBoundKey)

private def stepW (q : Nat) := [(lanes, 448), (q, 32)]
private def room (q : Nat) : Prop := lanes + 448 ≤ q ∧ q + 32 < 2 ^ 42
private instance (q : Nat) : Decidable (room q) := by unfold room; infer_instance

private theorem push {q b j : Nat} {e : E}
    (F : Flat g) (dst : room q) (src : room (b + j)) (shed : j < 32000)
    (addr : ∀ u, Keeps [(lanes, 448)] g u → e.val u = some (.ofNat b))
    (r : (compress fPermute (lit q) (lit q) e 0 0 j).eval S statements (n + 1) d g = .ok m) :
    Keeps (stepW q) g m ∧ block m q = turbo (block g q) (block g (b + j)) := by
  have hr : statements[fRound]? = some roundF := rfl
  have hp : statements[fPermute]? = some (permuteF fRound) := rfl
  unfold room at dst src
  have hq : (UInt64.ofNat q + off (.ofNat 0)).toNat = q := by
    rw [off_zero, UInt64.add_zero, lit_toNat (by omega)]
  have hb : (UInt64.ofNat b + off (.ofNat j)).toNat = b + j := by
    rw [ofNat_off _ (by omega), lit_toNat (by omega)]
  have offq : Off [(lanes, 448)] q 32 := by
    intro x hx; cases List.mem_singleton.1 hx; exact .inr dst.1
  have offb : Off [(lanes, 448)] (b + j) 32 := by
    intro x hx; cases List.mem_singleton.1 hx; exact .inr src.1
  obtain ⟨e, K⟩ := compress_ok (O := .ofNat q) (A := .ofNat q) hr hp F
    (fun _ _ => rfl) (fun _ _ => rfl) addr (by decide) (by decide) (by omega)
    (by rw [hq]; omega) (by rw [hq]; omega) (by rw [hb]; omega)
    (by rw [hq]; exact offq) (by rw [hq]; exact offq) (by rw [hb]; exact offb) r
  rw [hq] at K
  rw [off_zero, UInt64.add_zero, ofNat_off _ (by omega)] at e
  exact ⟨K, e⟩

private def up (q p : Nat) := compress fPermute (lit q) (lit q) (lit p)

private theorem push_lit {q p : Nat} (F : Flat g) (dst : room q) (src : room p)
    (r : (up q p).eval S statements (n + 1) d g = .ok m) :
    Keeps (stepW q) g m ∧ block m q = turbo (block g q) (block g p) :=
  push (b := p) (j := 0) (e := lit p) F dst src (by decide) (fun _ _ => rfl) r

set_option maxHeartbeats 400000 in
private theorem many {q : Nat} (dst : room q) (ps : List Nat) {g m : GuestMem}
    (ne : ps ≠ []) (ok : ∀ p ∈ ps, room p ∧ Off (stepW q) p 32) (F : Flat g)
    (r : (Stm.all (ps.map (up q))).eval S statements (n + 1) d g = .ok m) :
    Keeps (stepW q) g m ∧ block m q = (ps.map (block g)).foldl turbo (block g q) := by
  induction ps generalizing g with
  | nil => exact absurd rfl ne
  | cons p ps ih =>
    have room_p := (ok p List.mem_cons_self).1
    cases ps with
    | nil =>
      change (up q p).eval S statements (n + 1) d g = .ok m at r
      exact push_lit F dst room_p r
    | cons t ps =>
      have r' : ((up q p).eval S statements (n + 1) d g).bind
          ((Stm.all ((t :: ps).map (up q))).eval S statements (n + 1) d) = .ok m := r
      obtain ⟨v, h, rest⟩ := Res.bind_ok r'
      obtain ⟨K, val⟩ := push_lit F dst room_p h
      have ok' := fun z (hz : z ∈ t :: ps) => ok z (List.mem_cons_of_mem _ hz)
      obtain ⟨J, end_⟩ := ih (by simp) ok' K.flat rest
      have eq : (t :: ps).map (block v) = (t :: ps).map (block g) := by
        refine List.map_congr_left fun z hz => K.dg4At F ?_ (ok' z hz).2
        have := (ok' z hz).1.2
        omega
      rw [eq, val] at end_
      rw [List.map_cons, List.foldl_cons]
      exact ⟨K.trans J, end_⟩

private theorem cleared {q : Nat} (hq : room q) (F : Flat g)
    (r : (zero 32 (lit q)).eval S statements (n + 1) d g = .ok m) :
    Keeps [(q, 32)] g m ∧ block m q = Dg.zero := by
  obtain ⟨z, K⟩ := zeros_ok hq.2 F r
  exact ⟨K, dgAt4_of (z 0 (by decide)) (z 1 (by decide)) (z 2 (by decide)) (z 3 (by decide))⟩

private def scanW := [(lanes, 448), (pOwed, 32), (Out.oFrom, 16)]
private def blocks (g : GuestMem) (b : Nat) : Nat → List Dg
  | 0 => []
  | k + 1 => block g b :: blocks g (b + 32) k

private def scanBody : Stm := .all [
  compress fPermute (lit pOwed) (lit pOwed) (at_ Out.oFrom),
  put Out.oFrom (at_ Out.oFrom + 32)]
private def scan : Stm := .loop scanBody (Kit.lt (at_ Out.oFrom) (at_ Out.oTill))

set_option maxHeartbeats 400000 in
private theorem scan_ok (F : Flat g) : ∀ (n d count b : Nat) {u m : GuestMem},
    input ≤ b → b + 32 * (count + 1) < 2 ^ 42 → Keeps scanW g u →
    wd u Out.oFrom = some (.ofNat b) → wd u Out.oTill = some (.ofNat (b + 32 * (count + 1))) →
    scan.eval S statements n d u = .ok m →
    Keeps scanW g m ∧ block m pOwed = (blocks g b (count + 1)).foldl turbo (block u pOwed)
  | 0, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, d, count, b, u, m, low, high, K, ptr₀, ptr₁, h => by
    unfold scan at h
    obtain ⟨v, body, next⟩ := Res.bind_ok h
    change scanBody.eval S statements (n + 1) d u = .ok v at body
    obtain ⟨w, update, inc⟩ := all_ok body
    have rm : room b := ⟨Nat.le_trans (by decide : lanes + 448 ≤ input) low, by omega⟩
    obtain ⟨J, digest⟩ := push (b := b) (e := at_ Out.oFrom) (j := 0) K.flat (by decide) rm
      (by decide) (fun q k => (at_val _ _).trans ((k.wd K.flat (by decide) (by decide)).trans ptr₀)) update
    obtain ⟨_, val, write, W⟩ := put_word (by decide) J.flat inc
    change ((at_ Out.oFrom).val w).bind (fun a => some (a + .ofNat 32)) = _ at val
    rw [at_val, J.wd K.flat (by decide) (by decide), ptr₀, Option.bind_some, ofNat_add] at val
    cases val
    have W' : Keeps scanW g v := (K.trans (J.widen (by decide))).trans (W.widen (by decide))
    have last := (W.wd J.flat (p := Out.oTill) (by decide) (by decide)).trans
      ((J.wd K.flat (by decide) (by decide)).trans ptr₁)
    have got : block v pOwed = turbo (block u pOwed) (block g b) := by
      rw [Nat.add_zero, back (p := b) F (K.widen (by decide)) (by omega)] at digest
      exact (W.dg4At J.flat (by decide) (by decide)).trans digest
    split at next
    · cases next
    · rename_i more
      obtain ⟨_, _, x, y, lt⟩ := lt_held more
      rw [at_val, write] at x; rw [at_val, last] at y
      cases x; cases y
      rw [lit_toNat (by omega), lit_toNat (by omega)] at lt
      cases count with
      | zero => omega
      | succ k =>
        have last' : wd v Out.oTill = some (.ofNat (b + 32 + 32 * (k + 1))) := by
          rw [last, show b + 32 + 32 * (k + 1) = b + 32 * (k + 1 + 1) by omega]
        obtain ⟨Wm, result⟩ := scan_ok F n d k (b + 32) (by omega) (by omega) W' write last' next
        rw [got] at result
        rw [blocks, List.foldl_cons]
        exact ⟨Wm, result⟩
    · rename_i done
      cases next
      obtain ⟨_, _, x, y, ge⟩ := lt_false done
      rw [at_val, write] at x; rw [at_val, last] at y
      cases x; cases y
      rw [lit_toNat (by omega), lit_toNat (by omega)] at ge
      have e : count = 0 := by omega
      subst count
      rw [blocks, List.foldl_cons, blocks, List.foldl_nil]
      exact ⟨W', got⟩

set_option maxHeartbeats 400000 in
private theorem chain_ok {b k : Nat} {base count : E} (F : Flat g)
    (lo : input ≤ b) (hi : b + 32 * (k + 1) < 2 ^ 42) (addr : base.val g = some (.ofNat b))
    (till : ∀ q, Keeps [(Out.oFrom, 8)] g q →
      (base + count * 32).val q = some (.ofNat (b + 32 * (k + 1))))
    (r : (chainBlocks pOwed base count).eval S statements (n + 1) d g = .ok m) :
    Keeps scanW g m ∧ block m pOwed = chain turbo (blocks g b (k + 1)) := by
  obtain ⟨u, a, r⟩ := all_ok r
  obtain ⟨_, v, ptr, K⟩ := put_word (by decide) F a
  rw [addr] at v; cases v
  obtain ⟨v, e, r⟩ := all_ok r
  obtain ⟨_, val, end_, J⟩ := put_word (by decide) K.flat e
  rw [till u K] at val; cases val
  obtain ⟨w, z, loop⟩ := all_ok r
  obtain ⟨W, zero⟩ := cleared (by decide) J.flat z
  have K₀ : Keeps scanW g w :=
    ((K.widen (by decide)).trans (J.widen (by decide))).trans (W.widen (by decide))
  obtain ⟨H, result⟩ := scan_ok F (n + 1) d k b lo hi K₀
    ((W.wd J.flat (by decide) (by decide)).trans ((J.wd K.flat (by decide) (by decide)).trans ptr))
    ((W.wd J.flat (by decide) (by decide)).trans end_) loop
  rw [zero] at result
  exact ⟨H, result⟩

private def updateBlock (x : Dg) (j : Nat) (a : UInt64) : Dg :=
  ⟨if j = 0 then a.toBitVec else x.a, if j = 8 then a.toBitVec else x.b,
    if j = 16 then a.toBitVec else x.c, if j = 24 then a.toBitVec else x.d⟩

private theorem poke {q j : Nat} {e : E} (F : Flat g) (hq : room q) (hj : j ≤ 24 ∧ j % 8 = 0)
    (r : (put (q + j) e).eval S statements (n + 1) d g = .ok m) :
    ∃ x, e.val g = some x ∧ Keeps [(q, 32)] g m ∧ block m q = updateBlock (block g q) j x := by
  have := hq.2
  obtain ⟨x, val, w, K⟩ := put_word (by omega) F r
  have word : ∀ i, i ≤ 24 → i % 8 = 0 →
      openW m q i = if j = i then x.toBitVec else openW g q i := by
    intro i hi align
    unfold openW
    split
    · rename_i eq; subst i; rw [w]; rfl
    · rw [K.wd F (by omega) (by
        intro z hz; cases List.mem_singleton.1 hz; dsimp only; omega)]
  refine ⟨x, val, K.widen ?_, ?_⟩
  · intro z hz; cases List.mem_singleton.1 hz
    exact ⟨_, List.mem_singleton_self _, by dsimp only; omega⟩
  · rw [block_words, block_words, word 0 (by decide) (by decide), word 8 (by decide) (by decide),
      word 16 (by decide) (by decide), word 24 (by decide) (by decide)]
    rfl

private theorem constant_at {q j : Nat} {x : UInt64} (F : Flat g) (hq : room q)
    (hj : j ≤ 24 ∧ j % 8 = 0)
    (r : (put (q + j) (.lit x)).eval S statements (n + 1) d g = .ok m) :
    Keeps [(q, 32)] g m ∧ block m q = updateBlock (block g q) j x := by
  obtain ⟨_, val, K, eq⟩ := poke F hq hj r
  cases val
  exact ⟨K, eq⟩

private def namesW := [(lanes, 448), (pBlk, 32), (pDigest, 32)]

private theorem names_ok (F : Flat g) (r : portNames.eval S statements (n + 1) d g = .ok m) :
    Keeps namesW g m ∧ block m pDigest = chain turbo [FrozenPort.shape] := by
  obtain ⟨_, h, r⟩ := all_ok r
  obtain ⟨K₁, a⟩ := constant_at (q := pBlk) (j := 0) F (by decide) (by decide) h
  obtain ⟨_, h, r⟩ := all_ok r
  obtain ⟨K₂, b⟩ := constant_at (q := pBlk) (j := 8) K₁.flat (by decide) (by decide) h
  obtain ⟨_, h, r⟩ := all_ok r
  obtain ⟨K₃, c⟩ := constant_at (q := pBlk) (j := 16) K₂.flat (by decide) (by decide) h
  obtain ⟨_, h, r⟩ := all_ok r
  obtain ⟨K₄, d'⟩ := constant_at (q := pBlk) (j := 24) K₃.flat (by decide) (by decide) h
  obtain ⟨v, z, last⟩ := all_ok r
  obtain ⟨K₅, zero⟩ := cleared (by decide) K₄.flat z
  obtain ⟨K₆, digest⟩ := push_lit (q := pDigest) (p := pBlk) K₅.flat (by decide) (by decide) last
  have K : Keeps namesW g m := (((K₁.trans K₂ |>.trans K₃ |>.trans K₄).widen (by decide)).trans
    (K₅.widen (by decide))).trans (K₆.widen (by decide))
  have blk : block v pBlk = block _ pBlk := K₅.dg4At K₄.flat (p := pBlk) (by decide) (by decide)
  rw [zero, blk, d', c, b, a] at digest
  exact ⟨K, digest⟩

private def boundW := [(lanes, 448), (pVk, 32), (pBlk, 32)]

set_option maxHeartbeats 800000 in
private theorem bound_ok (F : Flat g)
    (r : (computeBoundKey (lit pDigest) (lit pOwed) 0).eval S statements (n + 1) d g = .ok m) :
    Keeps boundW g m ∧ block m pVk = Closing.boundKey turbo (block g pDigest) (block g pOwed) 0 := by
  obtain ⟨_, z, r⟩ := all_ok r
  obtain ⟨K₀, zero_⟩ := cleared (by decide) F z
  obtain ⟨_, h, r⟩ := all_ok r
  obtain ⟨K₁, a⟩ := constant_at (q := pVk) (j := 0) K₀.flat (by decide) (by decide) h
  obtain ⟨v, h, r⟩ := all_ok r
  obtain ⟨K₂, b⟩ := constant_at (q := pVk) (j := 8) K₁.flat (by decide) (by decide) h
  let tail := List.replicate 10 pBlk
  let tag := [zero 32 (lit pBlk), put pBlk 19]
  obtain ⟨w, init, r⟩ := all_split (a := [pDigest, pOwed].map (up pVk))
    (b := tag ++ tail.map (up pVk)) rfl rfl r
  obtain ⟨K₃, head⟩ := many (q := pVk) (by decide) [pDigest, pOwed] (by decide) (by decide) K₂.flat init
  obtain ⟨_, z, r⟩ := all_ok r
  obtain ⟨K₄, empty⟩ := cleared (by decide) K₃.flat z
  obtain ⟨u, h, r⟩ := all_ok r
  obtain ⟨K₅, last⟩ := constant_at (q := pBlk) (j := 0) K₄.flat (by decide) (by decide) h
  obtain ⟨K₆, result⟩ := many (q := pVk) (by decide) tail (by decide) (by decide) K₅.flat r
  have K := (K₀.trans K₁).trans K₂
  have J := K₄.trans K₅
  have W : Keeps boundW g m := (((K.widen (by decide)).trans (K₃.widen (by decide))).trans
    (J.widen (by decide))).trans (K₆.widen (by decide))
  have vk : block u pVk = block w pVk := J.dg4At K₃.flat (by decide) (by decide)
  have names : block v pDigest = block g pDigest := K.dg4At F (by decide) (by decide)
  have owed : block v pOwed = block g pOwed := K.dg4At F (by decide) (by decide)
  change block w pVk = turbo (turbo (block v pVk) (block v pDigest)) (block v pOwed) at head
  have headTag : block v pVk = Closing.boundHead 0 := by rw [b, a, zero_]; rfl
  have tailTag : block u pBlk = Closing.provenTail := by rw [last, empty]; rfl
  rw [names, owed, headTag] at head
  unfold tail at result
  rw [List.map_replicate, tailTag, vk, head] at result
  refine ⟨W, ?_⟩
  unfold Closing.boundKey chainFrom Closing.provenBlocks
  rw [List.cons_append, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_cons]
  exact result

private def beforeMsgW := [(lanes, 448), (pVk, 256), (Out.oFrom, 16)]

set_option maxHeartbeats 600000 in
private theorem walk_hashes (pr : Prepared g A L D l o amt)
    (r : (Stm.all hashes).eval S statements (n + 1) d g = .ok m) :
    vkAt g o = (termsAt g (openPast g o)).key turbo ∧
    cmAt g o = chain turbo (stateAt g (openPast g o)).blocks ∧
    ∃ u, Keeps beforeMsgW g u ∧ message.eval S statements (n + 1) d u = .ok m := by
  let p := openPast g o
  have lo : input ≤ p := by unfold p openPast; have := pr.location; omega
  have hi : p + 352 < 2 ^ 42 := by
    unfold p openPast; have := pr.location; have := openCount_le g o; omega
  have P : (at_ xAt).val g = some (.ofNat p) := (at_val _ _).trans pr.policy
  obtain ⟨u, t, r⟩ := all_ok r
  obtain ⟨K₁, terms⟩ := chain_ok (k := 6) pr.flat lo (by omega) P (fun q k => by
    change ((at_ xAt).val q).bind (fun a => some (a + .ofNat 224)) = _
    rw [at_val, k.wd pr.flat (by decide) (by decide), pr.policy, Option.bind_some, ofNat_add]) t
  obtain ⟨v, names, r⟩ := all_ok r
  obtain ⟨K₂, names⟩ := names_ok K₁.flat names
  obtain ⟨w, bound, r⟩ := all_ok r
  obtain ⟨K₃, bound⟩ := bound_ok K₂.flat bound
  obtain ⟨_, key, r⟩ := all_ok r
  obtain ⟨ek, key⟩ := same_words key
  rw [ek] at r
  have K : Keeps beforeMsgW g w :=
    ((K₁.widen (by decide)).trans (K₂.widen (by decide))).trans (K₃.widen (by decide))
  have vk : block w pVk = block w Out.oVk := equal_blocks
    (p := pVk) (q := Out.oVk) (i := 0) (j := 0) key rfl rfl (by decide) (by decide)
  have old : block w Out.oVk = block g Out.oVk := K.dg4At pr.flat (by decide) (by decide)
  have owed : block v pOwed = block u pOwed := K₂.dg4At K₁.flat (by decide) (by decide)
  rw [bound, old, pr.vk, names, owed, terms] at vk
  have atW : wd w xAt = some (.ofNat p) := (K.wd pr.flat (by decide) (by decide)).trans pr.policy
  obtain ⟨z, st, r⟩ := all_ok r
  have start_ : (at_ xAt + 224).val w = some (.ofNat (p + 224)) := by
    change ((at_ xAt).val w).bind (fun a => some (a + .ofNat 224)) = _
    rw [at_val, atW, Option.bind_some, ofNat_add]
  obtain ⟨K₄, state⟩ := chain_ok (k := 3) K.flat (by omega) (by omega) start_ (fun q k => by
    change (((at_ xAt).val q).bind (fun a => some (a + .ofNat 224))).bind
      (fun a => some (a + .ofNat 128)) = _
    rw [at_val, k.wd K.flat (by decide) (by decide), atW, Option.bind_some, ofNat_add,
      Option.bind_some, ofNat_add]) st
  obtain ⟨_, cm, r⟩ := all_ok r
  obtain ⟨ec, cm⟩ := same_words cm
  rw [ec] at r
  obtain ⟨_, sel, msg⟩ := all_ok r
  rw [(same_words sel).1] at msg
  have J : Keeps beforeMsgW g z := K.trans (K₄.widen (by decide))
  have hc : block z pOwed = block z Out.oCm := equal_blocks
    (p := pOwed) (q := Out.oCm) (i := 0) (j := 0) cm rfl rfl (by decide) (by decide)
  have old' : block z Out.oCm = block g Out.oCm := J.dg4At pr.flat (by decide) (by decide)
  have state_blocks : blocks w (p + 224) 4 = (stateAt g p).blocks := by
    change [block w (p + 224), block w (p + 256), block w (p + 288), block w (p + 320)] = _
    have H : Keeps [(heap, 32768)] g w := K.widen (by decide)
    rw [back pr.flat H (by omega), back pr.flat H (by omega), back pr.flat H (by omega),
      back pr.flat H (by omega)]
    rfl
  rw [state, state_blocks, old', pr.cm] at hc
  exact ⟨vk.symm, hc.symm, z, J, msg⟩

private def scopeHash (g : GuestMem) (D o : Nat) :=
  chain turbo (FrozenPort.scope (block g (D + dRoot)) (openKey g o) (vkAt g o)
    (cmAt g o) (nonceAt g o) (portAt g o).b (openW g o 80))

/-- The first twelve steps hash the domain block, four linked blocks,
and the last block of nonce, recorded amount, ledger slot and zero. -/
private def inner := message.list.take 12

set_option maxHeartbeats 800000 in
private theorem scope_ok (pr : Prepared g A L D l o amt) (K : Keeps beforeMsgW g m)
    (r : (Stm.all inner).eval S statements (n + 1) d m = .ok m') :
    Keeps beforeMsgW g m' ∧ block m' pTx = scopeHash g D o := by
  obtain ⟨_, z, r⟩ := all_ok r
  obtain ⟨K₀, init⟩ := cleared (by decide) K.flat z
  obtain ⟨_, z, r⟩ := all_ok r
  obtain ⟨K₁, z⟩ := cleared (by decide) K₀.flat z
  obtain ⟨v, mark, r⟩ := all_ok r
  obtain ⟨K₂, label⟩ := constant_at (q := pBlk) (j := 0) K₁.flat (by decide) (by decide) mark
  have z' := K₁.trans K₂
  have init' : block v pTx = Dg.zero := (z'.dg4At K₀.flat (by decide) (by decide)).trans init
  rw [z] at label
  obtain ⟨w, h, r⟩ := all_ok r
  obtain ⟨K₃, f₁⟩ := push_lit (q := pTx) (p := pBlk) K₂.flat (by decide) (by decide) h
  have Kw : Keeps beforeMsgW g w := ((K.trans (K₀.widen (by decide))).trans
    (z'.widen (by decide))).trans (K₃.widen (by decide))
  have low := pr.layout.low
  have high := pr.layout.high
  have dr : dRoot = 42 := rfl
  have loc : room (D + dRoot + 0) :=
    ⟨Nat.le_trans (by decide : lanes + 448 ≤ input) (by omega), by omega⟩
  obtain ⟨u, h, r⟩ := all_ok r
  obtain ⟨K₄, f₂⟩ := push (q := pTx) (e := dat dRoot) (j := 0) K₃.flat (by decide) loc (by decide)
    (fun q k => dat_val (pr.layout.keeps pr.flat
      ((Kw.trans (k.widen (by decide))).widen (W' := scratch) (by decide)) scratch_ok) dRoot) h
  have Ku := Kw.trans (K₄.widen (by decide))
  obtain ⟨t, cs, r⟩ := all_split (a := [Out.oKey, Out.oVk, Out.oCm].map (up pTx))
    (b := inner.drop 8) rfl rfl r
  obtain ⟨K₅, f₅⟩ := many (q := pTx) (by decide) [Out.oKey, Out.oVk, Out.oCm]
    (by decide) (by decide) K₄.flat cs
  have Kt := Ku.trans (K₅.widen (by decide))
  have oldKey : block u Out.oKey = openKey g o := (Ku.dg4At pr.flat (by decide) (by decide)).trans pr.key
  have oldVk : block u Out.oVk = vkAt g o := (Ku.dg4At pr.flat (by decide) (by decide)).trans pr.vk
  have oldCm : block u Out.oCm = cmAt g o := (Ku.dg4At pr.flat (by decide) (by decide)).trans pr.cm
  have oldRoot : block w (D + dRoot + 0) = block g (D + dRoot) :=
    back pr.flat (Kw.widen (by decide)) (by omega)
  rw [init', label] at f₁
  rw [f₁, oldRoot] at f₂
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, f₂, oldKey, oldVk, oldCm] at f₅
  have keptBlk : block t pBlk = block v pBlk :=
    ((K₃.trans K₄).trans K₅).dg4At K₂.flat (by decide) (by decide)
  obtain ⟨q₁, put₁, r⟩ := all_ok r
  obtain ⟨nonce, hn, J₁, a⟩ := poke (q := pBlk) (j := 0) K₅.flat (by decide) (by decide) put₁
  have ptr := (Kt.wd pr.flat (p := zOpening) (by decide) (by decide)).trans pr.ptr
  have ho := pr.location
  rw [word_val (record_ptr ptr) (by decide), as_input pr.flat (Kt.widen (by decide)) (by omega)] at hn
  have nonce' : nonceAt g o = nonce.toBitVec := by unfold nonceAt openW; rw [hn]; rfl
  obtain ⟨q₂, put₂, r⟩ := all_ok r
  obtain ⟨_, ha, J₂, b⟩ := poke (q := pBlk) (j := 8) J₁.flat (by decide) (by decide) put₂
  have J := Kt.trans (J₁.widen (by decide))
  rw [at_val, J.wd pr.flat (by decide) (by decide), pr.lam] at ha
  cases ha
  have amount : (portAt g o).b = amt.toBitVec := by
    unfold portAt; rw [block_words]; change openW g (o + 96) 168 = _
    unfold openW; rw [pr.balance]; rfl
  obtain ⟨q₃, put₃, last⟩ := all_ok r
  obtain ⟨slot, hs, J₃, c⟩ := poke (q := pBlk) (j := 16) J₂.flat (by decide) (by decide) put₃
  have J' := J.trans (J₂.widen (by decide))
  have ptr' := (J'.wd pr.flat (p := zOpening) (by decide) (by decide)).trans pr.ptr
  rw [word_val ((at_val _ _).trans ptr') (by decide), as_input pr.flat (J'.widen (by decide)) (by omega)] at hs
  have slot' : openW g o 80 = slot.toBitVec := by unfold openW; rw [hs]; rfl
  obtain ⟨K₆, f₆⟩ := push_lit (q := pTx) (p := pBlk) J₃.flat (by decide) (by decide) last
  have tx : block q₃ pTx = block t pTx := ((J₁.trans J₂).trans J₃).dg4At K₅.flat (by decide) (by decide)
  rw [tx, f₅, c, b, a, keptBlk, label] at f₆
  refine ⟨(J'.trans (J₃.widen (by decide))).trans (K₆.widen (by decide)), ?_⟩
  unfold scopeHash
  rw [nonce', slot', amount]
  exact f₆

/-- The outer consent takes a copy of the inner digest, temporarily
occupying the heap slot of the account key. -/
private theorem copy_scope (F : Flat g)
    (r : (copy 32 (lit Out.oKey) (lit pTx)).eval S statements (n + 1) d g = .ok m) :
    Keeps [(Out.oKey, 32)] g m ∧ block m Out.oKey = block g pTx := by
  obtain ⟨_, h, r⟩ := all_ok r
  obtain ⟨_, v₀, K₀, a⟩ := poke (S := S) (n := n) (d := d) (q := Out.oKey) (j := 0) (e := w8 (lit pTx) 0)
    F (by decide) (by decide) h
  obtain ⟨_, h, r⟩ := all_ok r
  obtain ⟨_, v₁, K₁, b⟩ := poke (S := S) (n := n) (d := d) (q := Out.oKey) (j := 8) (e := w8 (lit pTx) 8)
    K₀.flat (by decide) (by decide) h
  obtain ⟨_, h, r⟩ := all_ok r
  obtain ⟨_, v₂, K₂, c⟩ := poke (S := S) (n := n) (d := d) (q := Out.oKey) (j := 16) (e := w8 (lit pTx) 16)
    K₁.flat (by decide) (by decide) h
  obtain ⟨_, v₃, K₃, d'⟩ := poke (S := S) (n := n) (d := d) (q := Out.oKey) (j := 24) (e := w8 (lit pTx) 24)
    K₂.flat (by decide) (by decide) r
  have K := K₀.trans K₁
  have J := K.trans K₂
  rw [word_val (e := lit pTx) (p := pTx) rfl (by decide)] at v₀
  rw [word_val (e := lit pTx) (p := pTx) rfl (by decide), K₀.wd F (by decide) (by decide)] at v₁
  rw [word_val (e := lit pTx) (p := pTx) rfl (by decide), K.wd F (by decide) (by decide)] at v₂
  rw [word_val (e := lit pTx) (p := pTx) rfl (by decide), J.wd F (by decide) (by decide)] at v₃
  rw [c, b, a] at d'
  refine ⟨J.trans K₃, ?_⟩
  unfold block
  rw [dgAt4_of (p := pTx) v₀ v₁ v₂ v₃]
  exact d'

private def zeroTail := (zero 50 (lit Out.oMsg)).list.drop 4
private def wordW := [(lanes, 448), (Out.oMsg, 50)]

private theorem clear_message (F : Flat g)
    (r : (zero 50 (lit Out.oMsg)).eval S statements (n + 1) d g = .ok m) :
    Keeps wordW g m ∧ block m Out.oMsg = Dg.zero := by
  obtain ⟨u, z, more⟩ := all_split (a := (zero 32 (lit Out.oMsg)).list) (b := zeroTail) rfl rfl r
  obtain ⟨K, e⟩ := cleared (q := Out.oMsg) (by decide) F z
  let W := [(Out.oMsg + 32, 8), (Out.oMsg + 40, 8), (Out.oMsg + 48, 2)]
  have J : Keeps W u m := footPure_keeps (fun _ => none) (by intros; contradiction)
    (n + 1) d (Stm.all zeroTail) W (by decide) u m K.flat more
  exact ⟨(K.widen (by decide)).trans (J.widen (by decide)), (J.dg4At K.flat (by decide) (by decide)).trans e⟩

private theorem word_ok (F : Flat g) (lo : input ≤ D) (hi : D < 2 ^ 40)
    (ptr : wd g Crossing.xKey = some (.ofNat (D + 242)))
    (r : Out.word_.eval S statements (n + 1) d g = .ok m) :
    Flat m ∧ block m Out.oMsg = chain turbo [block g Out.oName, block g Out.oKey, block g (D + dTo), block g Out.oLast] := by
  obtain ⟨u, z, r⟩ := all_ok r
  obtain ⟨K, init⟩ := clear_message F z
  obtain ⟨v, first, r⟩ := all_split (a := [Out.oName, Out.oKey].map (up Out.oMsg))
    (b := Out.word_.list.drop 3) rfl rfl r
  obtain ⟨J, f₂⟩ := many (q := Out.oMsg) (by decide) [Out.oName, Out.oKey] (by decide) (by decide) K.flat first
  have V := K.trans (J.widen (by decide))
  obtain ⟨w, third, last⟩ := all_ok r
  have room' : room (D + 242 + aKey) :=
    ⟨Nat.le_trans (by decide : lanes + 448 ≤ input) (by omega), by unfold aKey; omega⟩
  obtain ⟨W, f₃⟩ := push (q := Out.oMsg) (e := Crossing.key) (j := aKey) V.flat (by decide) room'
    (by decide) (fun q k => (at_val _ _).trans (((V.trans (k.widen (by decide))).wd F
      (by decide) (by decide)).trans ptr)) third
  obtain ⟨K₄, f₄⟩ := push_lit (q := Out.oMsg) (p := Out.oLast) W.flat (by decide) (by decide) last
  have h₁ : block u Out.oName = block g Out.oName := K.dg4At F (by decide) (by decide)
  have h₂ : block u Out.oKey = block g Out.oKey := K.dg4At F (by decide) (by decide)
  have h₃ : block v (D + 242 + aKey) = block g (D + dTo) :=
    back F (V.widen (by decide)) (by unfold aKey; omega)
  have h₄ : block w Out.oLast = block g Out.oLast :=
    (V.trans (W.widen (by decide))).dg4At F (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, init, h₁, h₂] at f₂
  rw [f₃, f₂, h₃, h₄] at f₄
  exact ⟨K₄.flat, f₄⟩

private def afterTxW := [(Out.oName, 32), (Out.oKey, 32), (Crossing.xKey, 8), (Out.oLast, 32)]

set_option maxHeartbeats 600000 in
private theorem message_ok (pr : Prepared g A L D l o amt) (K : Keeps beforeMsgW g m)
    (h : message.eval S statements (n + 1) d m = .ok m') :
    block m' Out.oMsg = signedWord g D o := by
  obtain ⟨u, innerRun, h⟩ := all_split (a := inner) (b := message.list.drop 12) rfl rfl h
  obtain ⟨U, tx⟩ := scope_ok pr K innerRun
  have low := pr.layout.low
  have high := pr.layout.high
  have dv : dVault = 10 := rfl
  have dt : dTo = 250 := rfl
  obtain ⟨v, cp, h⟩ := all_ok h
  obtain ⟨K₁, copied⟩ := Crossing.copied_words (b := D + dVault) U.flat (by decide)
    (fun q k => dat_val (pr.layout.keeps pr.flat
      ((U.widen (by decide)).trans (k.widen (by decide))) scratch_ok) dVault)
    (by omega) (by decide) cp
  have vn : block v Out.oName = block g (D + dVault) :=
    (Crossing.dgAt4_same copied).trans (back pr.flat (U.widen (by decide)) (by omega))
  obtain ⟨w, cp, h⟩ := all_ok h
  obtain ⟨K₂, scope⟩ := copy_scope K₁.flat cp
  have sk : block w Out.oKey = scopeHash g D o :=
    scope.trans ((K₁.dg4At U.flat (by decide) (by decide)).trans tx)
  have W : Keeps scratch g w := ((U.widen (by decide)).trans (K₁.widen (by decide))).trans (K₂.widen (by decide))
  obtain ⟨z, put, h⟩ := all_ok h
  obtain ⟨_, dest, ptr, K₃⟩ := put_word (by decide) W.flat put
  change ((dat dTo).val w).bind (fun a => some (a - .ofNat aKey)) = _ at dest
  rw [dat_val (pr.layout.keeps pr.flat W scratch_ok), Option.bind_some,
    show D + dTo = D + 242 + aKey from rfl, ← ofNat_add, UInt64.add_sub_cancel] at dest
  cases dest
  obtain ⟨_, zero, h⟩ := all_ok h
  obtain ⟨K₄, empty⟩ := cleared (by decide) K₃.flat zero
  obtain ⟨t, marker, h⟩ := all_ok h
  obtain ⟨K₅, tag⟩ := constant_at (q := Out.oLast) (j := 0) K₄.flat (by decide) (by decide) marker
  have J := K₄.trans K₅
  have V : Keeps afterTxW w t := (K₃.widen (by decide)).trans (J.widen (by decide))
  have VN : Keeps [(Out.oKey, 32), (Crossing.xKey, 8), (Out.oLast, 32)] v t :=
    ((K₂.widen (by decide)).trans (K₃.widen (by decide))).trans (J.widen (by decide))
  have VK : Keeps [(Crossing.xKey, 8), (Out.oLast, 32)] w t :=
    (K₃.widen (by decide)).trans (J.widen (by decide))
  obtain ⟨q, out, restore⟩ := all_ok h
  obtain ⟨Fq, dig⟩ := word_ok K₅.flat (D := D) (by omega) (by omega)
    ((J.wd K₃.flat (by decide) (by decide)).trans ptr) out
  have key : block t Out.oKey = scopeHash g D o := (VK.dg4At W.flat (by decide) (by decide)).trans sk
  have name : block t Out.oName = block g (D + dVault) := (VN.dg4At K₁.flat (by decide) (by decide)).trans vn
  have pay : block t (D + dTo) = block g (D + dTo) :=
    back pr.flat (scratch_heap (W.trans (V.widen (by decide)))) (by omega)
  rw [name, key, pay, tag, empty] at dig
  have R : Keeps [(Out.oKey, 8), (Out.oKey + 8, 8), (Out.oKey + 16, 8), (Out.oKey + 24, 8)] q m' :=
    footPure_keeps (fun _ => none) (by intros; contradiction) (n + 1) d
      (copy 32 (lit Out.oKey) rec_) _ (by decide) q m' Fq restore
  exact (R.dg4At Fq (by decide) (by decide)).trans dig

/-! ## Model conclusion -/

/-- In particular, the agreed message binds the amount named by the
instruction even if the amount that remains has decreased. -/
theorem Observed.digests (r : Observed S g m y A L D l o ib amt) :
    vkAt m o = (termsAt m (openPast m o)).key turbo ∧
    cmAt m o = chain turbo (stateAt m (openPast m o)).blocks ∧
    block y Out.oMsg = signedWord m D o := by
  obtain ⟨_, run⟩ := r.execution
  obtain ⟨vk, cm, _, K, msg⟩ := walk_hashes r.prepared run
  exact ⟨vk, cm, message_ok r.prepared K msg⟩

theorem Observed.signed (r : Observed S g m y A L D l o ib amt) (i : Nat) (hi : i < 3) :
    runMsg g A i = FrozenPort.message turbo (block m (D + dVault)) (block m (D + dRoot))
      (openKey m o) (vkAt m o) (cmAt m o) (block m (D + dTo)) (nonceAt m o)
      amt.toBitVec (openW m o 80) := by
  rw [← r.recorded]
  exact (r.runs i hi).2.1.trans r.digests.2.2

/-- The ledger part of the link is independent of the Step history.
Use just the finite compression trace of this account opening. -/
theorem Observed.ledger (r : Observed S g m y A L D l o ib amt) :
    let Q := FrozenPort.seen (openBlocks m o ib.toNat)
    Opens turbo Q (block m (D + dRoot)) (slotOf (openKey m o))
      (FrozenPort.record (openKey m o) ((termsAt m (openPast m o)).key turbo)
        (chain turbo (stateAt m (openPast m o)).blocks) (nonceAt m o) (portAt m o)) ∧
    Clock turbo Q (block m (D + dRoot)) (openW m o 80) := by
  let Q := FrozenPort.seen (openBlocks m o ib.toNat)
  have cover : Covers Q (openBlocks m o ib.toNat) := fun _ _ h => h
  have opened := opens_ok (Q := Q) (g := m) (o := o) (ib := ib.toNat)
    (fun b h => cover b.1 b.2 h) r.rooted.1 r.rooted.2
  rw [r.record, r.digests.1, r.digests.2.1] at opened
  exact ⟨opened, clock_of r cover⟩

/-- All inputs to the model are from the entry memory. The log records
the opening, the policy, state, scope and consent, and all three replays. -/
theorem Observed.checked (r : Observed S g m y A L D l o ib amt)
    {sigs : Openings} (ok : replay turbo g A sigs = true) :
    FrozenPort.Checked turbo (FrozenPort.seen (queries g m A D o ib sigs)) (block g (D + dVault))
      (block g (D + dRoot)) (openKey g o) (termsAt g (openPast g o)) (stateAt g (openPast g o))
      (nonceAt g o) (openW g o 80) (portAt g o) := by
  obtain ⟨vk, cm, msg⟩ := r.digests
  have checked := checked_of r vk cm msg ok
  have F := r.initial
  have K := r.kept
  have loc := r.prepared.location
  have lo := r.prepared.layout.low
  have hi := r.prepared.layout.high
  obtain ⟨-, -, count, key⟩ := open_same (ib := ib.toNat) F K (fun h => off_heap h)
    (o := o) (by omega)
  have past : openPast m o = openPast g o := by unfold openPast; rw [count]
  have p := openCount_le g o
  have blocks : ∀ j, j < 352 → block m (openPast g o + j) = block g (openPast g o + j) :=
    fun j hj => back F K (by unfold openPast; omega)
  have terms : termsAt m (openPast g o) = termsAt g (openPast g o) := by
    unfold termsAt
    rw [show block m (openPast g o) = block g (openPast g o) from blocks 0 (by decide),
      blocks _ (by decide), blocks _ (by decide), blocks _ (by decide), blocks _ (by decide),
      blocks _ (by decide), blocks _ (by decide)]
  have state : stateAt m (openPast g o) = stateAt g (openPast g o) := by
    unfold stateAt
    rw [blocks _ (by decide), blocks _ (by decide), blocks _ (by decide), blocks _ (by decide)]
  have nonce : nonceAt m o = nonceAt g o := by
    unfold nonceAt openW
    rw [as_input F K (by omega)]
  have slot : openW m o 80 = openW g o 80 := by
    unfold openW
    rw [as_input F K (by omega)]
  have port : portAt m o = portAt g o := back F K (by omega)
  rw [back (p := D + dVault) F K (by unfold dVault; omega),
    back (p := D + dRoot) F K (by unfold dRoot; omega), key, past, terms, state, nonce, slot, port] at checked
  exact checked

/-- An entry-level refusal, independent of any signature history. In
particular a repeated first device, a mismatched message or a leaf in
the next generation cannot give an accepted port invocation. -/
theorem rejected_mismatch {out : Assembled} (b : image = .ok out)
    {h : SyscallHandler} (hS : Answers h S) (T : Tidy S) {vm v : VmState}
    (entry : Entry vm) (flat : Flat vm.mem) {k : Nat}
    {j : Nat} (walk : accounts.eval S functions j 0 vm.mem = .ok m)
    (layout : Walked m c A L D l) (opcode : vm.mem.load .b1 (.ofNat D) = some (.ofNat op))
    (bad : runKey vm.mem A 1 = runKey vm.mem A 0 ∨
      runMsg vm.mem A 1 ≠ runMsg vm.mem A 0 ∨ runLeaf vm.mem A 1 = some 2047) :
    ¬ Accepts out.prog h k vm v := by
  intro e
  obtain ⟨-, w, y, o, _, _, r⟩ := accepted_observed b hS T entry flat e walk layout opcode
  obtain ⟨k₀, m₀, -, -⟩ := r.runs 0 (by decide)
  obtain ⟨k₁, m₁, l₁, -⟩ := r.runs 1 (by decide)
  rcases bad with key | msg | leaf
  · exact r.valid.1 (k₀.symm.trans (key.symm.trans k₁))
  · exact msg (m₁.trans m₀.symm)
  · exact (by decide : UInt64.ofNat lastKey ≠ 2047) (Option.some.inj (l₁.symm.trans leaf))

/-- From acceptance of the emitted handler to the model. The only prior
authorization evidence required is the three Step openings replayed on
the original run-account bytes. Establishing this replay from a sequence
of accepted open/items instructions is a separate history obligation. -/
theorem accepted_checked {out : Assembled} (b : image = .ok out)
    {h : SyscallHandler} (hS : Answers h S) (T : Tidy S) {vm v : VmState}
    (entry : Entry vm) (flat : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v)
    {j : Nat} (walk : accounts.eval S functions j 0 vm.mem = .ok m)
    (layout : Walked m c A L D l) (opcode : vm.mem.load .b1 (.ofNat D) = some (.ofNat op))
    {sigs : Openings} (ok : replay turbo vm.mem A sigs = true) :
    c = 10 ∧ ∃ w y o inbox amount,
      Observed S vm.mem w y A L D l o inbox amount ∧
      wd vm.mem (D + dAmount) = some amount ∧ (portAt vm.mem o).b = amount.toBitVec ∧
      FrozenPort.Checked turbo (FrozenPort.seen (queries vm.mem w A D o inbox sigs))
        (block vm.mem (D + dVault)) (block vm.mem (D + dRoot)) (openKey vm.mem o)
        (termsAt vm.mem (openPast vm.mem o)) (stateAt vm.mem (openPast vm.mem o))
        (nonceAt vm.mem o) (openW vm.mem o 80) (portAt vm.mem o) := by
  obtain ⟨count, w, y, o, inbox, amount, r⟩ := accepted_observed b hS T entry flat e walk layout opcode
  have loc := r.prepared.location
  have port : portAt w o = portAt vm.mem o := back flat r.kept (by omega)
  exact ⟨count, w, y, o, inbox, amount, r, r.named, by rw [← port]; exact r.recorded, r.checked ok⟩

/-! ## Serialized controls through the instruction amount check

Use the existing vault test runtime for the pin and item syscalls. The
opening and all policy, state and message compressions run in the handler.
The fixture supplies completed run records, without the prior signatures.
This cut ends before any receipt or count account is created. -/
namespace Control

open Clean.Runs (Given pidB memory flatRuntime z vaultData)

/-- Materialize the 25 words at each round to compute the test inputs.
The program under test executes its own permutation instructions. -/
private def testHash (a b : Dg) : Dg :=
  let positions := List.range 25
  let words := a.words ++ b.words
  let init := positions.map (SemVmRegionsEmit.sponge64InitState 0x1f (fun i => words.getD i 0))
  let out := (List.range 12).foldl (fun st j => positions.map
    (Dsig.Compiler.SlabKeccak.keccakRoundBV (SemVmRegionsEmit.keccakPRc 12 j) (fun i => st.getD i 0))) init
  ⟨out.getD 0 0, out.getD 1 0, out.getD 2 0, out.getD 3 0⟩

private def tag (n : Nat) : Dg := ⟨w64 n, 0, 0, 0⟩
private def wallet : FrozenPort.Policy := ⟨tag 60, tag 1211, tag 1311, tag 1411, tag 61,
  ⟨10, 1, 2, 3⟩, ⟨4, 8, 6, 9⟩⟩
private def state : FrozenPort.State := ⟨tag 62, ⟨4, 8, 8, 3⟩, Dg.zero, Dg.zero⟩
private def cm := chain testHash state.blocks
private def account := tag 70
private def vault := tag 65
private def record := FrozenPort.record account (wallet.key testHash) cm 1022 ⟨1, 7, 0, 0⟩
private def siblings := List.replicate 32 Dg.zero
private def root :=
  let acc := climbs testHash (slotOf account) (chain testHash record) 0 [siblings]
  chain testHash [chain testHash [acc, tag 63, ⟨0, 4, 0, 0⟩], tag 64, ⟨7, 5, 0, 0⟩]
private def digest (amount : Word) := FrozenPort.message testHash vault root account (wallet.key testHash)
  cm wallet.payee 1022 amount 5

private def opening : List UInt8 :=
  dgB (tag 63) ++ dgB (tag 64) ++ dgB ⟨7, 0, 5, 0⟩ ++ record.flatMap dgB ++ leB 8 1 ++
  siblings.flatMap dgB ++ wallet.blocks.flatMap dgB ++ state.blocks.flatMap dgB

private def instruction : List UInt8 :=
  [39] ++ z 9 ++ dgB vault ++ dgB root ++ leB 8 4 ++ z 128 ++ leB 8 1 ++ z 32 ++
    dgB wallet.payee ++ leB 8 7 ++ dgB account ++ dgB cm ++ [1] ++ leB 4 0 ++ leB 4 (.ofNat opening.length)

private def row (id : Nat) (device : Dg) (index : UInt64) (msg : Dg) : Given :=
  let data := leB 8 (word "SSQRUN01") ++ dgB (tag 90) ++ dgB vault ++
    z (Consent.rMessage - 72) ++ dgB msg ++ z (Consent.rKey - Consent.rMessage - 32) ++
    dgB device ++ z (Consent.rOp - Consent.rKey - 32) ++ leB 8 3 ++ leB 8 index ++
    z (Consent.runLen - Consent.rLeft)
  .acc false false (dgB (tag id)) pidB 1 data

private def fixture : List Given :=
  let v := vaultData 7 1
  let data := v.take Clean.v3StateRoot ++ dgB root ++ v.drop (Clean.v3StateRoot + 32)
  [.acc true true (dgB (tag 90)) (z 32) 1000000 [], .acc false true (dgB (tag 91)) (z 32) 0 [],
   .acc false false (z 32) (z 32) 1 [], .acc false false (dgB (tag 92)) (z 32) 1 opening,
   .acc false false (dgB vault) (z 32) 7 data, .acc false true (dgB (tag 93)) (z 32) 0 [],
   .acc false true (dgB (tag 94)) pidB 1 (leB 8 (word "SSQECNT0") ++ leB 8 1),
   row 95 wallet.a 1023 (digest 7), row 96 wallet.b 1023 (digest 7), row 97 wallet.c 1023 (digest 7)]

private def finish (g : GuestMem) : Option Bool :=
  let tail := Stm.all (check.list.drop 23 ++ (take.list.drop 18).take 2)
  match tail.eval flatRuntime functions 200 1 g with
  | .ok q => if wd q Crossing.xAmount == some 6 && wd q Out.oLam == some 7 then some true else none
  | .no => some false
  | .more => none

/-- Share the expensive permutation prefix. Only change bytes the tail
still has to read, starting each refusal from the same memory. -/
private def tests : List (Option Bool) := Id.run do
  let g := memory fixture instruction
  let .ok m := (Stm.all (dispatch.list.take 3)).eval flatRuntime functions 200 0 g | return []
  if wd m tagAt != some 39 then return []
  let .ok y := beforeApprovals.eval flatRuntime functions 200 1 m | return []
  let some a := (acct 7).val y | return []
  let some r := (acct 8).val y | return []
  let some d := ixd.val y | return []
  if g.load .b1 d != some 39 then return []
  let alter := fun (a x : UInt64) => (y.store .b8 a x).bind finish
  let data := r + .ofNat aData
  let swapped := (SolanaLift.Vault.write (dgB wallet.b) (a + .ofNat (aData + Consent.rKey)) y).bind
    (SolanaLift.Vault.write (dgB wallet.a) (data + .ofNat Consent.rKey))
  return [finish y,
    swapped.bind finish,
    alter (data + .ofNat Consent.rKey) 1211,
    alter (data + .ofNat Consent.rWhich) 2047,
    (SolanaLift.Vault.write (dgB (digest 6)) (data + .ofNat Consent.rMessage) y).bind finish,
    alter (d + .ofNat dAmount) 6]

-- One of seven was paid earlier. Six remains. The named amount must still be seven.
-- Swapped positions, duplicated device, wrong generation, wrong signed
-- amount, and wrong instruction amount must each give a refusal.
#guard tests == [some true, some false, some false, some false, some false, some false]

/-- Even a successful record read cannot dispense with Step evidence. -/
theorem absent_path (g : GuestMem) (A : Nat → Nat) (i : Nat) :
    checkRun turbo g A i (⟨0, []⟩, []) = false := by
  unfold checkRun
  split
  · rfl
  · simp [CrossRoot.checkOpening, sigChains]

end Control

#assert_std_axioms decoded_walk accepted_take three_reads take_observed accepted_observed Observed.recorded
  Observed.digests Observed.signed Observed.ledger Observed.checked rejected_mismatch accepted_checked Control.absent_path

end SolanaLift.Shown.EscapeItem.PortOut
