-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabVerifier
import Dreggference.Evm.Erc8551Pack

/-!
# What `KeccakSlabVerifier` binds: a theorem of its bytes

A call `verifyReceipt(vkDigest, statementsRoot, envelope)` of the compiled contract that finishes had an envelope whose key
payload hashes to `vkDigest` and whose proof's public block hashes to `statementsRoot` (`Bound`), whatever the rest of
the call data is and whatever the later phases do (`accepts_bound`, and `accepts_bound_U80` and `accepts_bound_J106` at the
other two tiers). So a caller that pins a key and a root learns that
the proof it was given is of that circuit on those public words. That the later phases (the sum-checks and the opening)
then accept only satisfied circuits is the argument's soundness; it is not proved of these bytes here.

`bindEnvelope` runs before any function, so the proof reads two straight stretches of code. Every other way out of the
contract before them is a revert.
-/

namespace Dreggference.Evm.KeccakSlab.Binding
open Jaune Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.Straight Dreggference.Evm.KeccakSlab Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk upd rd rd_upd_same)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip hoare_halt IsRevertOrHalt)
open Dreggference.Evm.Wp (keccakNat abi)
open Dreggference.Evm.P3WideTimes (word rd_upd_apart)
open Dreggference.Evm.Erc8551.Verifier (rootOf root_words keccak_lt)
set_option autoImplicit false

/-- `n` bytes of the call data at `o`, zero past its end. -/
def range (cd : Bytes) (o n : Nat) : Bytes := cd.sliceD o n 0

def wordAt' (cd : Bytes) (o : Nat) : Nat := Bytes.toNat (range cd o 32)

/-- Length of the envelope's key payload. -/
def keyLength (cd : Bytes) (head : Nat := 96) : Nat := wordAt' cd (head + 36) / 2 ^ 224

/-- Length of the proof's public block: a little-endian 16-bit number at its byte 10. -/
def blockLength (cd : Bytes) (head : Nat := 96) : Nat :=
  let w := wordAt' cd ((head + 40) + keyLength cd head + 10)
  (w >>> 248 &&& 0xff) ||| (w >>> 240 &&& 0xff) <<< 8

/-- **The envelope is of the key and the statement the call names**: the key and the public block lie in it. -/
structure BoundAt (head : Nat) (cd : Bytes) : Prop where
  key : keccakNat (range cd (head + 40) (keyLength cd head)) = wordAt' cd 4
  root : rootOf (range cd ((head + 40) + keyLength cd head + 44) (blockLength cd head)) = wordAt' cd 36
  fits : 4 + keyLength cd head + 44 + blockLength cd head ≤ wordAt' cd (head + 4)

abbrev Bound := BoundAt 96

/-- A finished run has `C`. -/
def Fin (C : Prop) : Except Fault Frame.Exit → Prop
  | .ok (.finished _ _) => C
  | _ => True

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat} {w : World} {C : Prop}

theorem fin_halt : HaltOk (Fin C) := fun _ _ => trivial
theorem fin_rev (o : Except Fault Frame.Exit) (h : IsRevertOrHalt o) : Fin C o := by
  cases o with
  | error _ => trivial
  | ok e => cases e <;> first | trivial | exact h.elim

/-- With `C` at hand nothing else is asked. -/
theorem given (h : C) (s : EvmStmt) (P : Frame.State → Prop) : EvmHoare fns ctx rank hidden P (fun _ => C) (Fin C) s := fun t _ => by
  cases evalStmt fns ctx rank s hidden t with
  | cont _ => exact h
  | halt o => cases o with
    | error _ => trivial
    | ok e => cases e <;> first | exact h | trivial

/-! ## Expressions -/

/-- `e` pushes `v` and changes nothing. -/
def Ev (cd : Bytes) (F : Nat → UInt8) (e : EvmStmt) (v : Nat) : Prop := ∀ st, prun cd e (F, st) = some (F, v :: st)

variable {cd : Bytes} {F : Nat → UInt8}

theorem ev_push {k : Nat} (h : k < 2 ^ 256) : Ev cd F (pushNat k) k := fun st => by rw [prun_pushNat, Nat.mod_eq_of_lt h]

theorem ev_un {op : UInt8} {e : EvmStmt} {a v : Nat} (he : Ev cd F e a) (h : ∀ st, prun cd (.prim (.coreOp op)) (F, a :: st) = some (F, v :: st)) :
    Ev cd F (unOp op e) v := fun st => by
  show (prun cd e (F, st)).bind _ = _
  rw [he st]; exact h st

theorem ev_bin {op : UInt8} {a b : EvmStmt} {x y v : Nat} (ha : Ev cd F a x) (hb : Ev cd F b y)
    (h : ∀ st, prun cd (.prim (.coreOp op)) (F, x :: y :: st) = some (F, v :: st)) : Ev cd F (binOp op a b) v := fun st => by
  show (prun cd b (F, st)).bind (fun σ => (prun cd a σ).bind _) = _
  rw [hb st]
  show (prun cd a (F, y :: st)).bind _ = _
  rw [ha (y :: st)]; exact h st

theorem ev_ld {a v : Nat} (ha : a < 2 ^ 256) (h : val F a = v) : Ev cd F (ld a) v := ev_un (ev_push ha) fun st => by rw [← h]; rfl
theorem ev_cdl {e : EvmStmt} {o : Nat} (h : Ev cd F e o) : Ev cd F (KeccakSlab.cd e) (wordAt' cd o) := ev_un h fun _ => rfl
theorem ev_add {a b : EvmStmt} {x y : Nat} (ha : Ev cd F a x) (hb : Ev cd F b y) (h : x + y < 2 ^ 256) : Ev cd F (eAdd a b) (x + y) :=
  ev_bin ha hb fun st => by show some (F, (x + y) % 2 ^ 256 :: st) = _; rw [Nat.mod_eq_of_lt h]
theorem ev_sub {a b : EvmStmt} {x y : Nat} (ha : Ev cd F a x) (hb : Ev cd F b y) (hx : x < 2 ^ 256) (h : y ≤ x) : Ev cd F (eSub a b) (x - y) :=
  ev_bin ha hb fun st => by show some (F, (2 ^ 256 + x - y) % 2 ^ 256 :: st) = _; rw [show (2 ^ 256 + x - y) % 2 ^ 256 = x - y by omega]
theorem ev_shr {a : EvmStmt} {x k : Nat} (ha : Ev cd F a x) (hk : k < 2 ^ 256) : Ev cd F (eShr a (pushNat k)) (x >>> k) := fun st => by
  show (prun cd a (F, st)).bind (fun σ => (prun cd (pushNat k) σ).bind _) = _
  rw [ha st]; show (prun cd (pushNat k) (F, x :: st)).bind _ = _; rw [ev_push hk]; rfl
theorem ev_shl {a : EvmStmt} {x k : Nat} (ha : Ev cd F a x) (hk : k < 2 ^ 256) : Ev cd F (eShl a (pushNat k)) ((x <<< k) % 2 ^ 256) := fun st => by
  show (prun cd a (F, st)).bind (fun σ => (prun cd (pushNat k) σ).bind _) = _
  rw [ha st]; show (prun cd (pushNat k) (F, x :: st)).bind _ = _; rw [ev_push hk]; rfl
theorem ev_and {a b : EvmStmt} {x y : Nat} (ha : Ev cd F a x) (hb : Ev cd F b y) : Ev cd F (eAnd a b) (x &&& y) := ev_bin ha hb fun _ => rfl
theorem ev_or {a b : EvmStmt} {x y : Nat} (ha : Ev cd F a x) (hb : Ev cd F b y) : Ev cd F (eOr a b) (x ||| y) := ev_bin ha hb fun _ => rfl
theorem ev_eq {a b : EvmStmt} {x y : Nat} (ha : Ev cd F a x) (hb : Ev cd F b y) : Ev cd F (eEq a b) (if x = y then 1 else 0) := ev_bin ha hb fun _ => rfl
theorem ev_lt {a b : EvmStmt} {x y : Nat} (ha : Ev cd F a x) (hb : Ev cd F b y) : Ev cd F (eLt a b) (if x < y then 1 else 0) := ev_bin ha hb fun _ => rfl
theorem ev_gt {a b : EvmStmt} {x y : Nat} (ha : Ev cd F a x) (hb : Ev cd F b y) : Ev cd F (eGt a b) (if y < x then 1 else 0) := ev_bin ha hb fun _ => rfl
theorem ev_isz {a : EvmStmt} {x : Nat} (ha : Ev cd F a x) : Ev cd F (eIsZero a) (if x = 0 then 1 else 0) := ev_un ha fun _ => rfl
theorem ev_size (h : cd.length < 2 ^ 256) : Ev cd F eCalldataSize cd.length := fun st => by
  show some (F, cd.length % 2 ^ 256 :: st) = _; rw [Nat.mod_eq_of_lt h]
theorem ev_hash {a b : EvmStmt} {o n : Nat} (ha : Ev cd F a o) (hb : Ev cd F b n) : Ev cd F (eKeccakMem a b) (keccakNat (rd F o n)) := fun st => by
  show (prun cd b (F, st)).bind (fun σ => (prun cd a σ).bind _) = _
  rw [hb st]; show (prun cd a (F, n :: st)).bind _ = _; rw [ha (n :: st)]; rfl

theorem bit_ne {c : Prop} [Decidable c] : ((if c then 1 else 0 : Nat) ≠ 0) ↔ c := by split <;> simp_all

/-! ## Statements -/

theorem store {a : Nat} {e : EvmStmt} {v : Nat} (ha : a < 2 ^ 256) (he : Ev cd F e v) (st : List Nat) :
    prun cd (mstore (pushNat a) e) (F, st) = some (upd F a (word v), st) := by
  show (prun cd e (F, st)).bind (fun σ => (prun cd (pushNat a) σ).bind _) = _
  rw [he st]; show (prun cd (pushNat a) (F, v :: st)).bind _ = _; rw [ev_push ha]; rfl

theorem copy {d s n : EvmStmt} {a o k : Nat} (hd : Ev cd F d a) (hs : Ev cd F s o) (hn : Ev cd F n k) (st : List Nat) :
    prun cd (calldataCopy d s n) (F, st) = some (upd F a (range cd o k), st) := by
  show (prun cd n (F, st)).bind (fun σ => (prun cd s σ).bind fun σ => (prun cd d σ).bind _) = _
  rw [hn st]; show (prun cd s (F, k :: st)).bind (fun σ => (prun cd d σ).bind _) = _
  rw [hs]; show (prun cd d (F, o :: k :: st)).bind _ = _; rw [hd]; rfl

/-- The shared revert. -/
theorem reject_sound (F : Nat → UInt8) (Q : Frame.State → Prop) (h : Nat) : EvmHoare fns ctx rank h (Line w F []) Q (Fin C) fReject.body := by
  have pw : ∀ x : Word, pushWord x = pushNat x.toNat := fun x => by unfold pushNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold fReject
  simp only [seqList, pw]
  refine hoare_seq (prun_sound fin_halt _ (store (by decide) (ev_push (BitVec.isLt _)) [])) ?_
  refine hoare_seq (prun_sound fin_halt _ (store (by decide) (ev_ld (by decide) rfl) [])) ?_
  refine hoare_seq (prun_sound fin_halt _ (ev_push (by decide) _)) (hoare_seq (prun_sound fin_halt _ (ev_push (by decide) _)) ?_)
  exact hoare_halt fun s _ => fin_rev _ (P3AirFinish.revert_any s)

/-- A passed check. -/
theorem need_sound (hf : fns[fnReject]? = some fReject) (hr : fnReject < rank) {c : EvmStmt} {v code : Nat} (hc : Ev ctx.calldata F c v)
    (hcode : code < 2 ^ 256) : EvmHoare fns ctx rank hidden (Line w F []) (fun s => v ≠ 0 ∧ Line w F [] s) (Fin C) (needF c code) := by
  unfold needF unlessDo
  refine hoare_seq (prun_sound fin_halt _ (hc [])) ?_
  refine hoare_weaken (P := Branch (fun t => v ≠ 0 ∧ Line w F [] t) (fun t => v = 0 ∧ Line w F [] t))
    (fun s hs => P3WideRead.branch_st (fun hc t ht => ⟨hc, ht⟩) (fun hc t ht => ⟨hc, ht⟩) hs) (fun _ h => h) (fun _ h => h)
    (hoare_if fin_halt (fun s t ⟨hc, h⟩ k e => ⟨hc, line_stable w F [] s t h k e⟩) (hoare_skip fun _ h => h) ?_)
  intro s ⟨_, hs⟩
  refine (hoare_seq (prun_sound fin_halt _ (store (by decide) (ev_push hcode) [])) (hoare_weaken (fun _ h => h) (fun _ h => h.elim) (fun _ h => h)
    (hoare_weaken (fun _ h => h) (fun t ⟨_, hg, _⟩ => hg) (fun _ h => h) (hoare_callFn_ex (Pg := fun _ => False) fin_halt hr hf fun h => reject_sound _ _ h)))) s hs

theorem val_far {a b : Nat} {bs : List UInt8} (h : a + 32 ≤ b) : val (upd F b bs) a = val F a := by
  unfold val; rw [rd_upd_apart _ _ _ _ _ (.inl h)]

theorem val_off {a b v : Nat} (h : a + 32 ≤ b ∨ b + 32 ≤ a) : val (upd F b (word v)) a = val F a := by
  unfold val; rw [rd_upd_apart _ _ _ _ _ (h.imp id fun h => by rw [show (word v).length = 32 from rfl]; exact h)]

theorem range_length (cd : Bytes) (o n : Nat) : (range cd o n).length = n := by simp [range, List.sliceD]

theorem wordAt_lt (cd : Bytes) (o : Nat) : wordAt' cd o < 2 ^ 256 := by
  have := Bytes.toNat_lt (range cd o 32); rw [range_length] at this; simpa [wordAt'] using this

theorem rd_head (F : Nat → UInt8) (a m n : Nat) (h : m ≤ n) : rd F a m = (rd F a n).take m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  rw [rd_split, List.take_left' (by simp [rd])]

theorem rd_word (H : Nat → UInt8) (a v : Nat) : rd (upd H a (word v)) a 32 = word v := by
  have := rd_upd_same H a (word v); rwa [show (word v).length = 32 from rfl] at this

/-- The first 34 bytes of two words in memory. -/
theorem two_words (G : Nat → UInt8) (a x y : Nat) : rd (upd (upd G (a + 32) (word y)) a (word x)) a 34 = (abi [x, y]).take 34 := by
  rw [show (34 : Nat) = 32 + 2 from rfl, rd_split, rd_word, rd_upd_apart (upd G (a + 32) (word y)) a (a + 32) 2 (word x) (.inr (Nat.le_refl _)), rd_head _ _ 2 32 (by decide), rd_word]
  have e : abi [x, y] = word x ++ word y := by simp [abi]
  rw [e, List.take_append, show (word x).length = 32 from rfl, List.take_of_length_le (show (word x).length ≤ 32 + 2 from Nat.le_add_right 32 2), Nat.add_sub_cancel_left]

/-- The 34 bytes `01 00 ‖ hash` as the contract lays them out. -/
theorem root_memory (G : Nat → UInt8) (a : Nat) (b : Bytes) :
    keccakNat (rd (upd (upd G (a + 32) (word (keccakNat b <<< 240 % 2 ^ 256))) a (word (0x0100 <<< 240 ||| keccakNat b >>> 16))) a 34) = rootOf b := by
  have k := keccak_lt b
  have hor : 0x0100 <<< 240 ||| keccakNat b >>> 16 = 0x0100 * 2 ^ 240 + keccakNat b / 2 ^ 16 := by
    rw [Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  rw [two_words, hor, Nat.shiftLeft_eq, root_words b]

/-! ## The two stretches -/

/-- The registers `parseEnvelope` leaves. -/
structure Parsed (head : Nat) (cd : Bytes) (F : Nat → UInt8) : Prop where
  small : head ≤ 128
  vk : val F rVK = (head + 40)
  vkLen : val F rVKLEN = keyLength cd head
  p0 : val F rP0 = (head + 40) + keyLength cd head
  pLen : ∃ n, val F rPLEN = n ∧ 4 + keyLength cd head + n = wordAt' cd (head + 4) ∧ (head + 36) + wordAt' cd (head + 4) ≤ cd.length
  vkd : val F rVKD = wordAt' cd 4
  str : val F rSTR = wordAt' cd 36

theorem keyLength_lt (cd : Bytes) (head : Nat := 96) : keyLength cd head < 2 ^ 32 := by have := wordAt_lt cd (head + 36); unfold keyLength; omega

theorem parseAt_sound (head : Nat) (hh : head ≤ 128) (hf : fns[fnReject]? = some fReject) (hr : fnReject < rank) (hl : ctx.calldata.length < 2 ^ 128) (F : Nat → UInt8) :
    EvmHoare fns ctx rank hidden (Line w F []) (fun s => ∃ G, Parsed head ctx.calldata G ∧ Line w G [] s) (Fin C) (parseEnvelopeAt head) := by
  have hk := keyLength_lt ctx.calldata head
  unfold parseEnvelopeAt
  simp only [seqList]
  -- no value
  refine hoare_seq (M := Line w F []) ?_ ?_
  · unfold needF unlessDo
    refine hoare_seq (hoare_seq (Wp.line_ctx fin_halt (b := 0x34) (op := .callvalue) (v := ctx.value.toNat) (by decide) rfl rfl (fun _ _ _ _ => ⟨_, rfl, rfl⟩) [])
      (prun_sound (σ := (F, [if ctx.value.toNat = 0 then 1 else 0])) fin_halt _ rfl)) ?_
    refine hoare_weaken (P := Branch (Line w F []) (Line w F [])) (fun s hs => P3WideRead.branch_st (fun _ t ht => ht) (fun _ t ht => ht) hs) (fun _ h => h) (fun _ h => h)
      (hoare_if fin_halt (line_stable w F []) (hoare_skip fun _ h => h) ?_)
    refine hoare_seq (prun_sound fin_halt _ (store (by decide) (ev_push (by decide)) [])) (hoare_weaken (fun _ h => h) (fun t ⟨_, hg, _⟩ => hg.elim) (fun _ h => h)
      (hoare_callFn_ex (Pg := fun _ => False) fin_halt hr hf fun h => reject_sound _ _ h))
  refine hoare_seq (need_sound hf hr (ev_isz (ev_lt (ev_size (by omega)) (ev_push (by omega)))) (by decide)) fun s ⟨_, hs⟩ => ?_
  refine (hoare_seq (need_sound hf hr (ev_eq (ev_cdl (ev_push (by omega))) (ev_push (by omega))) (by decide)) fun s ⟨_, hs⟩ => ?_) s hs
  -- the envelope's length
  refine (hoare_seq (prun_sound fin_halt _ (store (by decide) (ev_cdl (ev_push (by omega))) [])) ?_) s hs
  have kt : val (upd F rKt (word (wordAt' ctx.calldata (head + 4)))) rKt = wordAt' ctx.calldata (head + 4) := val_word F rKt (wordAt_lt _ _)
  generalize upd F rKt (word (wordAt' ctx.calldata (head + 4))) = F1 at kt ⊢
  refine hoare_seq (need_sound hf hr (ev_lt (ev_ld (by decide) kt) (ev_push (by decide))) (by decide)) fun s ⟨h1, hs⟩ => ?_
  have h1 := bit_ne.mp h1
  refine (hoare_seq (need_sound hf hr (ev_isz (ev_gt (ev_add (ev_push (by omega)) (ev_ld (by decide) kt) (by omega)) (ev_size (by omega)))) (by decide)) fun s ⟨h2, hs⟩ => ?_) s hs
  have h2 : (head + 36) + wordAt' ctx.calldata (head + 4) ≤ ctx.calldata.length := by
    by_cases q : ctx.calldata.length < (head + 36) + wordAt' ctx.calldata (head + 4)
    · simp [q] at h2
    · omega
  -- the key's length
  have shr224 : wordAt' ctx.calldata (head + 36) >>> 224 = keyLength ctx.calldata head := Nat.shiftRight_eq_div_pow _ _
  refine (hoare_seq (prun_sound fin_halt _ (store (by decide) (shr224 ▸ ev_shr (ev_cdl (ev_push (by omega))) (by decide)) [])) ?_) s hs
  have kt2 := (val_off (F := F1) (a := rKt) (b := rVKLEN) (v := keyLength ctx.calldata head) (by decide)).trans kt
  have vl : val (upd F1 rVKLEN (word (keyLength ctx.calldata head))) rVKLEN = keyLength ctx.calldata head := val_word F1 rVKLEN (by omega)
  generalize upd F1 rVKLEN (word (keyLength ctx.calldata head)) = F2 at kt2 vl ⊢
  refine hoare_seq (need_sound hf hr (ev_isz (ev_gt (ev_add (ev_ld (by decide) vl) (ev_push (by decide)) (by omega)) (ev_ld (by decide) kt2))) (by decide)) fun s ⟨h3, hs⟩ => ?_
  have h3 : keyLength ctx.calldata head + 4 ≤ wordAt' ctx.calldata (head + 4) := by
    by_cases q : wordAt' ctx.calldata (head + 4) < keyLength ctx.calldata head + 4
    · simp [q] at h3
    · omega
  -- the other registers
  refine (hoare_seq (prun_sound fin_halt _ (store (by decide) (ev_push (by omega)) [])) ?_) s hs
  have kt3 := (val_off (F := F2) (a := rKt) (b := rVK) (v := (head + 40)) (by decide)).trans kt2
  have vl3 := (val_off (F := F2) (a := rVKLEN) (b := rVK) (v := (head + 40)) (by decide)).trans vl
  have vk3 : val (upd F2 rVK (word (head + 40))) rVK = (head + 40) := val_word F2 rVK (by omega)
  generalize upd F2 rVK (word (head + 40)) = F3 at kt3 vl3 vk3 ⊢
  refine hoare_seq (prun_sound fin_halt _ (store (by decide) (ev_add (ev_push (by omega)) (ev_ld (by decide) vl3) (by omega)) [])) ?_
  have kt4 := (val_off (F := F3) (a := rKt) (b := rP0) (v := (head + 40) + keyLength ctx.calldata head) (by decide)).trans kt3
  have vl4 := (val_off (F := F3) (a := rVKLEN) (b := rP0) (v := (head + 40) + keyLength ctx.calldata head) (by decide)).trans vl3
  have vk4 := (val_off (F := F3) (a := rVK) (b := rP0) (v := (head + 40) + keyLength ctx.calldata head) (by decide)).trans vk3
  have p4 : val (upd F3 rP0 (word ((head + 40) + keyLength ctx.calldata head))) rP0 = (head + 40) + keyLength ctx.calldata head := val_word F3 rP0 (by omega)
  generalize upd F3 rP0 (word ((head + 40) + keyLength ctx.calldata head)) = F4 at kt4 vl4 vk4 p4 ⊢
  let n := wordAt' ctx.calldata (head + 4) - 4 - keyLength ctx.calldata head
  refine hoare_seq (prun_sound fin_halt _ (store (v := n) (by decide) (ev_sub (ev_sub (ev_ld (by decide) kt4) (ev_push (by decide)) (by omega) (by omega))
    (ev_ld (by decide) vl4) (by omega) (by omega)) [])) ?_
  have vl5 := (val_off (F := F4) (a := rVKLEN) (b := rPLEN) (v := n) (by decide)).trans vl4
  have vk5 := (val_off (F := F4) (a := rVK) (b := rPLEN) (v := n) (by decide)).trans vk4
  have p5 := (val_off (F := F4) (a := rP0) (b := rPLEN) (v := n) (by decide)).trans p4
  have n5 : val (upd F4 rPLEN (word n)) rPLEN = n := val_word F4 rPLEN (by show wordAt' ctx.calldata (head + 4) - 4 - keyLength ctx.calldata head < _; omega)
  generalize upd F4 rPLEN (word n) = F5 at vl5 vk5 p5 n5 ⊢
  refine hoare_seq (prun_sound fin_halt _ (store (by decide) (ev_cdl (ev_push (by decide))) [])) ?_
  have vl6 := (val_off (F := F5) (a := rVKLEN) (b := rVKD) (v := wordAt' ctx.calldata 4) (by decide)).trans vl5
  have vk6 := (val_off (F := F5) (a := rVK) (b := rVKD) (v := wordAt' ctx.calldata 4) (by decide)).trans vk5
  have p6 := (val_off (F := F5) (a := rP0) (b := rVKD) (v := wordAt' ctx.calldata 4) (by decide)).trans p5
  have n6 := (val_off (F := F5) (a := rPLEN) (b := rVKD) (v := wordAt' ctx.calldata 4) (by decide)).trans n5
  have d6 : val (upd F5 rVKD (word (wordAt' ctx.calldata 4))) rVKD = wordAt' ctx.calldata 4 := val_word F5 rVKD (wordAt_lt _ _)
  generalize upd F5 rVKD (word (wordAt' ctx.calldata 4)) = F6 at vl6 vk6 p6 n6 d6 ⊢
  refine hoare_seq (prun_sound fin_halt _ (store (by decide) (ev_cdl (ev_push (by decide))) [])) ?_
  have vl7 := (val_off (F := F6) (a := rVKLEN) (b := rSTR) (v := wordAt' ctx.calldata 36) (by decide)).trans vl6
  have vk7 := (val_off (F := F6) (a := rVK) (b := rSTR) (v := wordAt' ctx.calldata 36) (by decide)).trans vk6
  have p7 := (val_off (F := F6) (a := rP0) (b := rSTR) (v := wordAt' ctx.calldata 36) (by decide)).trans p6
  have n7 := (val_off (F := F6) (a := rPLEN) (b := rSTR) (v := wordAt' ctx.calldata 36) (by decide)).trans n6
  have d7 := (val_off (F := F6) (a := rVKD) (b := rSTR) (v := wordAt' ctx.calldata 36) (by decide)).trans d6
  have s7 : val (upd F6 rSTR (word (wordAt' ctx.calldata 36))) rSTR = wordAt' ctx.calldata 36 := val_word F6 rSTR (wordAt_lt _ _)
  generalize upd F6 rSTR (word (wordAt' ctx.calldata 36)) = F7 at vl7 vk7 p7 n7 d7 s7 ⊢
  refine hoare_weaken (fun _ h => h) (fun s ⟨_, hs⟩ => ⟨F7, ⟨hh, vk7, vl7, p7, ⟨n, n7, by show 4 + _ + (wordAt' ctx.calldata (head + 4) - 4 - keyLength ctx.calldata head) = _; omega, h2⟩, d7, s7⟩, hs⟩) (fun _ h => h)
    (need_sound hf hr (ev_and (ev_gt (ev_ld (by decide) d7) (ev_push (by decide))) (ev_gt (ev_ld (by decide) s7) (ev_push (by decide)))) (by decide))

theorem parse_sound (hf : fns[fnReject]? = some fReject) (hr : fnReject < rank) (hl : ctx.calldata.length < 2 ^ 128) (F : Nat → UInt8) :
    EvmHoare fns ctx rank hidden (Line w F []) (fun s => ∃ G, Parsed 96 ctx.calldata G ∧ Line w G [] s) (Fin C) parseEnvelope :=
  parseAt_sound 96 (by decide) hf hr hl F

theorem bind_sound {head : Nat} (hf : fns[fnReject]? = some fReject) (hr : fnReject < rank) {F : Nat → UInt8} (h : Parsed head ctx.calldata F) :
    EvmHoare fns ctx rank hidden (Line w F []) (fun s => BoundAt head ctx.calldata ∧ ∃ G, Line w G [] s) (Fin C) bindEnvelope := by
  have hk := keyLength_lt ctx.calldata head
  have hh := h.small
  obtain ⟨n, hn, hfit, hin⟩ := h.pLen
  unfold bindEnvelope
  simp only [seqList]
  -- the key
  refine hoare_seq (prun_sound fin_halt _ (copy (ev_push (by decide)) (ev_ld (by decide) h.vk) (ev_ld (by decide) h.vkLen) [])) ?_
  have hash : rd (upd F mFrontBig (range ctx.calldata (head + 40) (keyLength ctx.calldata head))) mFrontBig (keyLength ctx.calldata head) = range ctx.calldata (head + 40) (keyLength ctx.calldata head) := by
    have := rd_upd_same F mFrontBig (range ctx.calldata (head + 40) (keyLength ctx.calldata head)); rwa [range_length] at this
  have r0 : ∀ a, a + 32 ≤ mFrontBig → val (upd F mFrontBig (range ctx.calldata (head + 40) (keyLength ctx.calldata head))) a = val F a := fun a h => val_far h
  generalize upd F mFrontBig (range ctx.calldata (head + 40) (keyLength ctx.calldata head)) = F1 at hash r0 ⊢
  have kv := ev_hash (cd := ctx.calldata) (F := F1) (ev_push (show mFrontBig < 2 ^ 256 by decide)) (ev_ld (by decide) ((r0 rVKLEN (by decide)).trans h.vkLen))
  rw [hash] at kv
  refine hoare_seq (need_sound hf hr (ev_eq kv (ev_ld (by decide) ((r0 rVKD (by decide)).trans h.vkd))) (by decide)) fun s ⟨e1, hs⟩ => ?_
  have e1 := bit_ne.mp e1
  -- the block's length
  refine (hoare_seq (need_sound hf hr (ev_isz (ev_lt (ev_ld (by decide) ((r0 rPLEN (by decide)).trans hn)) (ev_push (by decide)))) (by decide)) fun s ⟨_, hs⟩ => ?_) s hs
  have p1 := (r0 rP0 (by decide)).trans h.p0
  have two : Ev ctx.calldata F1 (pLe 2 (pushNat 10)) (blockLength ctx.calldata head) := by
    have wv : Ev ctx.calldata F1 (KeccakSlab.cd (pAt (pushNat 10))) (wordAt' ctx.calldata ((head + 40) + keyLength ctx.calldata head + 10)) :=
      ev_cdl (ev_add (ev_ld (by decide) p1) (ev_push (by decide)) (by omega))
    have b0 := ev_and (ev_shr wv (show 248 < 2 ^ 256 by decide)) (ev_push (F := F1) (cd := ctx.calldata) (show 0xff < 2 ^ 256 by decide))
    have b1 := ev_and (ev_shr wv (show 240 < 2 ^ 256 by decide)) (ev_push (F := F1) (cd := ctx.calldata) (show 0xff < 2 ^ 256 by decide))
    have all := ev_or (ev_or (ev_push (F := F1) (cd := ctx.calldata) (show 0 < 2 ^ 256 by decide)) (ev_shl b0 (show 0 < 2 ^ 256 by decide))) (ev_shl b1 (show 8 < 2 ^ 256 by decide))
    have lt : ∀ x : Nat, x &&& 0xff < 2 ^ 8 := fun x => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have m0 : ∀ x : Nat, (x &&& 0xff) <<< 0 % 2 ^ 256 = x &&& 0xff := fun x => by rw [Nat.shiftLeft_zero, Nat.mod_eq_of_lt (Nat.lt_trans (lt x) (by decide))]
    have m1 : ∀ x : Nat, (x &&& 0xff) <<< 8 % 2 ^ 256 = (x &&& 0xff) <<< 8 := fun x => by
      have := lt x; rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [m0, m1, Nat.zero_or] at all
    exact all
  have tl : blockLength ctx.calldata head < 2 ^ 16 := by
    have lt : ∀ x : Nat, x &&& 0xff < 2 ^ 8 := fun x => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    unfold blockLength
    exact Nat.or_lt_two_pow (Nat.lt_trans (lt _) (by decide)) (by have := lt (wordAt' ctx.calldata ((head + 40) + keyLength ctx.calldata head + 10) >>> 240); rw [Nat.shiftLeft_eq]; omega)
  refine (hoare_seq (prun_sound fin_halt _ (store (by decide) two [])) ?_) s hs
  have r1 : ∀ a, a + 32 ≤ fTp ∨ fTp + 32 ≤ a → a + 32 ≤ mFrontBig → val (upd F1 fTp (word (blockLength ctx.calldata head))) a = val F a := fun a h h' => (val_off h).trans (r0 a h')
  have t2 : val (upd F1 fTp (word (blockLength ctx.calldata head))) fTp = blockLength ctx.calldata head := val_word F1 fTp (by omega)
  generalize upd F1 fTp (word (blockLength ctx.calldata head)) = F2 at r1 t2 ⊢
  refine hoare_seq (need_sound hf hr (ev_isz (ev_gt (ev_add (ev_push (by omega)) (ev_ld (by decide) t2) (by omega))
    (ev_ld (by decide) ((r1 rPLEN (by decide) (by decide)).trans hn)))) (by decide)) fun s ⟨e2, hs⟩ => ?_
  have e2 : 44 + blockLength ctx.calldata head ≤ n := by
    by_cases q : n < 44 + blockLength ctx.calldata head
    · simp [q] at e2
    · omega
  -- the block's hash
  refine (hoare_seq (prun_sound fin_halt _ (copy (ev_push (by decide)) (ev_add (ev_ld (by decide) ((r1 rP0 (by decide) (by decide)).trans h.p0)) (ev_push (by decide)) (by omega))
    (ev_ld (by decide) t2) [])) ?_) s hs
  let B := range ctx.calldata ((head + 40) + keyLength ctx.calldata head + 44) (blockLength ctx.calldata head)
  have hash : rd (upd F2 mFrontBig B) mFrontBig (blockLength ctx.calldata head) = B := by
    have := rd_upd_same F2 mFrontBig B; rwa [show B.length = _ from range_length _ _ _] at this
  have r2 : ∀ a, a + 32 ≤ mFrontBig → val (upd F2 mFrontBig B) a = val F2 a := fun a h => val_far h
  show EvmHoare fns ctx rank hidden (Line w (upd F2 mFrontBig B) []) _ _ _
  generalize upd F2 mFrontBig B = F3 at hash r2 ⊢
  have bv := ev_hash (cd := ctx.calldata) (F := F3) (ev_push (show mFrontBig < 2 ^ 256 by decide)) (ev_ld (by decide) ((r2 fTp (by decide)).trans t2))
  rw [hash] at bv
  refine hoare_seq (prun_sound fin_halt _ (store (by decide) bv [])) ?_
  have hv : val (upd F3 mFrontBig (word (keccakNat B))) mFrontBig = keccakNat B := val_word F3 mFrontBig (keccak_lt B)
  have r3 : ∀ a, a + 32 ≤ mFrontBig → val (upd F3 mFrontBig (word (keccakNat B))) a = val F2 a := fun a h => (val_far h).trans (r2 a h)
  generalize upd F3 mFrontBig (word (keccakNat B)) = F4 at hv r3 ⊢
  refine hoare_seq (prun_sound fin_halt _ (store (by decide) (ev_shl (ev_ld (by decide) hv) (by decide)) [])) ?_
  have hv2 := (val_off (F := F4) (a := mFrontBig) (b := mFrontBig + 32) (v := keccakNat B <<< 240 % 2 ^ 256) (.inl (Nat.le_refl _))).trans hv
  refine hoare_seq (prun_sound fin_halt _ (store (by decide) (ev_or (ev_push (by decide)) (ev_shr (ev_ld (by decide) hv2) (by decide))) [])) ?_
  have rootV := root_memory F4 mFrontBig B
  have r4 : ∀ a, a + 32 ≤ mFrontBig → val (upd (upd F4 (mFrontBig + 32) (word (keccakNat B <<< 240 % 2 ^ 256))) mFrontBig (word (0x0100 <<< 240 ||| keccakNat B >>> 16))) a = val F2 a :=
    fun a h => ((val_far h).trans (val_far (by omega))).trans (r3 a h)
  generalize upd (upd F4 (mFrontBig + 32) (word (keccakNat B <<< 240 % 2 ^ 256))) mFrontBig (word (0x0100 <<< 240 ||| keccakNat B >>> 16)) = F5 at rootV r4 ⊢
  have rv := ev_hash (cd := ctx.calldata) (F := F5) (ev_push (show mFrontBig < 2 ^ 256 by decide)) (ev_push (show 34 < 2 ^ 256 by decide))
  rw [rootV] at rv
  exact hoare_weaken (fun _ h => h) (fun s ⟨e3, hs⟩ => ⟨⟨e1, bit_ne.mp e3, by omega⟩, F5, hs⟩) (fun _ h => h)
    (need_sound hf hr (ev_eq rv (ev_ld (by decide) (((r4 rSTR (by decide)).trans (r1 rSTR (by decide) (by decide))).trans h.str))) (by decide))

/-! ## The bytes -/

theorem fin_obs : ∀ e₁ e₂, ExitObsEq e₁ e₂ → Fin C e₂ → Fin C e₁ := by
  intro e₁ e₂ h g
  cases e₁ with
  | error _ => trivial
  | ok x =>
    cases e₂ with
    | error _ => cases x <;> first | trivial | exact h.elim
    | ok y => cases x <;> cases y <;> first | trivial | exact h.elim | exact g

/-- The selector of a call. -/
def selector (cd : Bytes) : Nat := wordAt' cd 0 / 2 ^ 224

theorem main_sound (tier qe qo pow : Nat) (hf : fns[fnReject]? = some fReject) (hr : fnReject < rank) (hl : ctx.calldata.length < 2 ^ 128)
    (hs : selector ctx.calldata = (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat) (F : Nat → UInt8) :
    EvmHoare fns ctx rank hidden (Line w F []) (fun _ => Bound ctx.calldata) (Fin (Bound ctx.calldata)) (keccakSlabVerifierProg tier qe qo pow).main := by
  have rejects : ∀ (sig : String) (G : Nat → UInt8) (Q : Frame.State → Prop), EvmHoare fns ctx rank hidden (Line w G []) Q (Fin (Bound ctx.calldata)) (revertErr sig) :=
    fun sig G Q => hoare_weaken (fun _ _ => trivial) (fun _ h => h.elim) (fun o h => fin_rev o h) (Tactics.revertErr_halts fns ctx rank hidden sig)
  unfold keccakSlabVerifierProg selectorDispatch
  simp only [List.foldr, ifThenElse]
  refine hoare_seq (prun_sound fin_halt _ ((ev_lt (ev_size (by omega)) (ev_push (by decide))) [])) ?_
  refine hoare_weaken (P := Branch (Line w F []) (Line w F [])) (fun s hs => P3WideRead.branch_st (fun _ t ht => ht) (fun _ t ht => ht) hs) (fun _ h => h) (fun _ h => h)
    (hoare_if fin_halt (fun _ _ h _ _ => h) (rejects _ _ _) ?_)
  simp only [seqList]
  have sv : Ev ctx.calldata F eCallSelector (selector ctx.calldata) := by
    have := ev_shr (ev_cdl (ev_push (F := F) (cd := ctx.calldata) (show 0 < 2 ^ 256 by decide))) (show 224 < 2 ^ 256 by decide)
    rw [Nat.shiftRight_eq_div_pow] at this; exact this
  have slt : selector ctx.calldata < 2 ^ 256 := by have := wordAt_lt ctx.calldata 0; unfold selector; omega
  refine hoare_seq (prun_sound fin_halt _ (store (a := varAddr 0) (by decide) sv [])) ?_
  have v0 : val (upd F (varAddr 0) (word (selector ctx.calldata))) (varAddr 0) = selector ctx.calldata := val_word F _ slt
  generalize upd F (varAddr 0) (word (selector ctx.calldata)) = G at v0 ⊢
  have eq1 := ev_eq (ev_ld (cd := ctx.calldata) (show varAddr 0 < 2 ^ 256 by decide) v0) (ev_push (F := G) (cd := ctx.calldata)
    (show (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat < 2 ^ 256 from Nat.lt_trans (UInt32.toNat_lt _) (by decide)))
  rw [ite_eq_left hs] at eq1
  refine hoare_seq (prun_sound fin_halt _ (eq1 [])) ?_
  refine hoare_weaken (P := Branch (Line w G []) (fun _ => False)) (fun s hs => P3WideRead.branch_st (fun _ t ht => ht) (fun h _ _ => by cases h) hs) (fun _ h => h) (fun _ h => h)
    (hoare_if fin_halt (fun _ _ h _ _ => h) ?_ (fun _ h => h.elim))
  refine hoare_seq (parse_sound hf hr hl G) fun s ⟨H, hp, hs⟩ => ?_
  refine (hoare_seq (bind_sound hf hr hp) fun s ⟨b, _, _⟩ => given b _ (fun _ => True) s trivial) s hs

/-- `accepts_bound` at any tier. -/
theorem accepts_bound_at (tier : Nat) {code : ByteArray} (hcomp : (keccakSlabVerifierAt tier).compile = .ok code)
    {ctx : CallContext} (hcode : ctx.code = code)
    {s t : Frame.State} {o : Bytes} (hs : s.machine.stack = []) (hl : ctx.calldata.length < 2 ^ 128)
    (sel : selector ctx.calldata = (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : Bound ctx.calldata := by
  obtain ⟨qe, qo, pow, hp⟩ : ∃ qe qo pow, keccakSlabVerifierAt tier = keccakSlabVerifierProg tier qe qo pow := ⟨_, _, _, rfl⟩
  rw [hp] at hcomp
  have hf : (keccakSlabVerifierProg tier qe qo pow).fns[fnReject]? = some fReject := by
    show (kernelFns ++ frontFns tier qe qo pow)[kernelFns.size + 0]? = _
    rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rfl
  have r := Tactics.hoare_to_jaune_run hcomp hcode fin_obs (P := Line s.world (mb s.machine.memory) []) (Q := fun _ => Bound ctx.calldata) (fun _ q => q)
    (main_sound _ _ _ _ hf (Array.getElem?_eq_some_iff.mp hf).1 hl sel _) s hs ⟨rfl, rfl, by rw [hs]; rfl⟩
  rw [h] at r; exact r

/-- **An accepted envelope is of the key and the statement it was accepted for.** For the bytes that the `EvmJohnson128`
contract compiles to, any call of `verifyReceipt` that finishes had `Bound` call data. -/
theorem accepts_bound {code : ByteArray} (hcomp : keccakSlabVerifierJ128.compile = .ok code) {ctx : CallContext} (hcode : ctx.code = code)
    {s t : Frame.State} {o : Bytes} (hs : s.machine.stack = []) (hl : ctx.calldata.length < 2 ^ 128)
    (sel : selector ctx.calldata = (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : Bound ctx.calldata :=
  accepts_bound_at 4 hcomp hcode hs hl sel h

/-- `accepts_bound` for the `EvmUnique80` contract. -/
theorem accepts_bound_U80 {code : ByteArray} (hcomp : keccakSlabVerifierU80.compile = .ok code) {ctx : CallContext} (hcode : ctx.code = code)
    {s t : Frame.State} {o : Bytes} (hs : s.machine.stack = []) (hl : ctx.calldata.length < 2 ^ 128)
    (sel : selector ctx.calldata = (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : Bound ctx.calldata :=
  accepts_bound_at 3 hcomp hcode hs hl sel h

/-- `accepts_bound` for the `EvmJohnson106` contract. -/
theorem accepts_bound_J106 {code : ByteArray} (hcomp : keccakSlabVerifierJ106.compile = .ok code) {ctx : CallContext} (hcode : ctx.code = code)
    {s t : Frame.State} {o : Bytes} (hs : s.machine.stack = []) (hl : ctx.calldata.length < 2 ^ 128)
    (sel : selector ctx.calldata = (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : Bound ctx.calldata :=
  accepts_bound_at 5 hcomp hcode hs hl sel h

#assert_std_axioms keyLength_lt parseAt_sound parse_sound bind_sound accepts_bound accepts_bound_U80 accepts_bound_J106

end Dreggference.Evm.KeccakSlab.Binding
