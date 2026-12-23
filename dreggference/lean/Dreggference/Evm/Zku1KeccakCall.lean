-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Zku1SemVmVerifier
import Dreggference.Evm.EvmStraight
import Dreggference.Evm.Keccak256Jaune

/-!
# The Keccak Merkle entry points of `Zku1SemVmVerifier`, from the first byte, on every input

Each theorem runs the bytes `EvmProg.compile` returns for `Zku1.zku1Prog` in Jaune's
`Frame.run` from `pc = 0` and says what the call returns for every input of its ABI shape: the
binary system's Keccak Merkle hashes at 32-byte digests (`BinPcsVerify.hashNode`, `hashLeaf`,
`rootFromOpening` at `MerkleSuite.keccak 32`).

The route is the one of `VaultViewCall`: the structured program is evaluated with `evalStmt` and the
result moves to the bytes with `Tactics.hoare_to_jaune_run` (`evmCompile_sound_jaune_exit`).
Straight-line code runs in `krun`, `EvmStraight.prun` with `CALLVALUE` and `CALLDATASIZE`
(`krun_sound`); requires are `kneed_line`, subroutine calls `hoare_callFn`, the selector dispatch
`main_line`. The `KECCAK256` the bytecode executes is `Dsig.Emit.keccak256`
(`Keccak256Jaune.keccak256_eq_jaune`), and the node header word `fKNode` builds with `SHL`/`OR`
has the bytes of `keccakHeader` (`word_hdrW`).

* `binHashNode_call`: `hashNode (.keccak 32) tree level index left right`.
* `binHashLeaf_call`: `hashLeaf (.keccak 32) tree index leaf`.
* `binPathRoot_call`: the single-leaf `rootFromOpening (.keccak 32)` over `h` siblings is
  `some root`, and the call returns `root`. `rootFromOpening_one` is the pure half (the heap-index
  climb is the bit-by-bit `climbTo`); `kclimb_line`, `climbStep_spec` and `climbMem_spec` are
  `fn 12`'s loop.
* `binVerifyPath_call`: the word `1` when the given root is that root, `0` otherwise.

Gas is not bounded here, so no theorem says that a call returns: an exceptional halt (out of gas,
a stack limit) is always allowed. The two path entry points run a loop, and `EvmStraight.hoare_while`
allows the evaluator's internal fault when its loop fuel (the frame's gas plus one) runs out;
their result predicate `PathExit` allows that fault where `ViewExit` does not. Each theorem says
the call never reverts and, when it returns, returns exactly the stated bytes with the world
unchanged.
-/

namespace Dreggference.Evm.Zku1KeccakCall
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.ViewCall
open Dreggference.Evm.Zku1 (kCUR kL kR kTREE kLVL kPIDX kIDX kI kN kPTR kA kLP kLL kBUF kMaxLeaf
  kMaxPath fKNode fKClimb hKNode hKLeaf hKPathRoot hKVerifyPath zku1Prog)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq)
set_option autoImplicit false

/-! ## Words and memory -/

/-- The 32 bytes `MSTORE` writes for the natural `v`. -/
def word (v : Nat) : Bytes := (Nat.toU256 v).toBytes

/-- The natural `MLOAD` reads at `a`. -/
def val (F : Nat → UInt8) (a : Nat) : Nat := Bytes.toNat (rd F a 32)

theorem word_length (v : Nat) : (word v).length = 32 := rfl

theorem rd_length (F : Nat → UInt8) (a n : Nat) : (rd F a n).length = n := by simp [rd]

theorem toNat_word {v : Nat} (hv : v < 2 ^ 256) : Bytes.toNat (word v) = v := by
  rw [← Sym.Bytes.toU256_toNat _ (by rw [word_length]), word, U256.toU256_toBytes,
    U256.toNat_toU256_of_lt hv]

theorem toNat_append (xs ys : Bytes) :
    Bytes.toNat (xs ++ ys) = Bytes.toNat xs * 256 ^ ys.length + Bytes.toNat ys := by
  have go : ∀ (acc : Nat) (xs : Bytes),
      Bytes.toNat.go acc (xs ++ ys) = Bytes.toNat.go (Bytes.toNat.go acc xs) ys := by
    intro acc xs
    induction xs generalizing acc with
    | nil => rfl
    | cons b xs ih => exact ih _
  show Bytes.toNat.go 0 (xs ++ ys) = _
  rw [go, toNat_go]; rfl

theorem toNat_inj : ∀ {a b : Bytes}, a.length = b.length → Bytes.toNat a = Bytes.toNat b → a = b
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    have hl' : xs.length = ys.length := by simpa using hl
    rw [toNat_cons', toNat_cons', hl'] at h
    have h1 := Bytes.toNat_lt xs
    have h2 := Bytes.toNat_lt ys
    rw [hl'] at h1
    have hp : 0 < 256 ^ ys.length := Nat.pow_pos (by decide)
    have ex : x.toNat = y.toNat := by
      have e1 : (x.toNat * 256 ^ ys.length + Bytes.toNat xs) / 256 ^ ys.length = x.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h1, Nat.zero_add]
      have e2 : (y.toNat * 256 ^ ys.length + Bytes.toNat ys) / 256 ^ ys.length = y.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h2, Nat.zero_add]
      rw [← e1, h, e2]
    rw [ex] at h
    have : xs = ys := toNat_inj hl' (by omega)
    rw [UInt8.toNat_inj.mp ex, this]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem word_toNat {bs : Bytes} (h : bs.length = 32) : word (Bytes.toNat bs) = bs :=
  toNat_inj (by rw [word_length, h])
    (toNat_word (by have := Bytes.toNat_lt bs; rw [h] at this; exact this))

theorem val_lt (F : Nat → UInt8) (a : Nat) : val F a < 2 ^ 256 := by
  have := Bytes.toNat_lt (rd F a 32); rwa [rd_length] at this

theorem rd_upd_prefix (F : Nat → UInt8) (i n : Nat) (bs : List UInt8) (h : n ≤ bs.length) :
    rd (upd F i bs) i n = bs.take n := by
  apply List.ext_getElem
  · simp [rd, h]
  · intro k h1 h2
    simp only [rd, upd, List.getElem_map, List.getElem_range]
    simp only [rd, List.length_map, List.length_range] at h1
    rw [ite_eq_left ⟨by omega, by omega⟩]
    simp [show i + k - i = k by omega, List.getD, List.getElem?_eq_getElem (show k < bs.length by omega)]

theorem rd_upd_apart (F : Nat → UInt8) (i j n : Nat) (bs : List UInt8)
    (h : j + n ≤ i ∨ i + bs.length ≤ j) : rd (upd F i bs) j n = rd F j n := by
  unfold rd upd
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  rw [ite_eq_right (by omega)]

theorem rd_split (F : Nat → UInt8) (a m n : Nat) : rd F a (m + n) = rd F a m ++ rd F (a + m) n := by
  simp only [rd, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [Function.comp, Nat.add_assoc]

theorem rd_upd_word (F : Nat → UInt8) (i v : Nat) : rd (upd F i (word v)) i 32 = word v :=
  rd_upd_same F i (word v)

theorem val_upd_same (F : Nat → UInt8) (a : Nat) {v : Nat} (hv : v < 2 ^ 256) :
    val (upd F a (word v)) a = v := by
  rw [val, rd_upd_word, toNat_word hv]

theorem val_upd_apart (F : Nat → UInt8) {a b : Nat} (bs : List UInt8) (hb : bs.length = 32)
    (h : b + 32 ≤ a ∨ a + 32 ≤ b) : val (upd F a bs) b = val F b := by
  rw [val, rd_upd_apart _ _ _ _ _ (by rw [hb]; exact h)]; rfl

/-! ## Call data -/

theorem natToBytesBE_length (k v : Nat) : (natToBytesBE k v).length = k := by
  simp [natToBytesBE, EvmDsl.natToBytesBE_go_length]

theorem toNat_natToBytesBE (k v : Nat) : Bytes.toNat (natToBytesBE k v) = v % 256 ^ k := by
  simp [natToBytesBE, toNat_natToBytesBE_go]; rfl

theorem w32_length (n : Nat) : (Zku1.w32 n).length = 32 := natToBytesBE_length 32 n

theorem sel_length (s : String) : (Zku1.sel s).length = 4 := natToBytesBE_length 4 _

theorem toNat_w32 {n : Nat} (h : n < 2 ^ 256) : Bytes.toNat (Zku1.w32 n) = n := by
  rw [Zku1.w32, toNat_natToBytesBE, Nat.mod_eq_of_lt (by simpa using h)]

/-- `n` call-data bytes at the end of a prefix. -/
theorem slice_at (A B C : Bytes) {n : Nat} (h : B.length = n) :
    (A ++ B ++ C).sliceD A.length n 0 = B := by
  rw [List.sliceD, List.append_assoc, List.drop_left,
    List.takeD_eq_take _ (by simp [h]), List.take_left' h]

/-- The call's selector word: the first four call-data bytes, read as a number. -/
theorem selector_of (sig : String) (rest : Bytes) (h : 28 ≤ rest.length) :
    Bytes.toNat ((Zku1.sel sig ++ rest).sliceD 0 32 0) >>> 224 = (abiSelector32 sig).toNat := by
  have e : (Zku1.sel sig ++ rest).sliceD 0 32 0 = Zku1.sel sig ++ rest.take 28 := by
    rw [List.sliceD, List.drop_zero, List.takeD_eq_take _ (by simp [sel_length]; omega),
      show 32 = (Zku1.sel sig).length + 28 by rw [sel_length], List.take_length_add_append]
  have hx := Bytes.toNat_lt (rest.take 28)
  have hl : (rest.take 28).length = 28 := by simp; omega
  rw [hl] at hx
  rw [e, toNat_append, hl, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 224 = 256 ^ 28 by decide,
    Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hx, Nat.zero_add,
    Zku1.sel, toNat_natToBytesBE, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (abiSelector32 sig).toNat_lt (by decide)

theorem pushVal_pushNat (k : Nat) : (EvmDsl.pushVal (EvmDsl.pushNat k)).toNat = k % 2 ^ 256 := by
  have hv : (BitVec.ofNat 256 k).toNat = k % 2 ^ 256 := BitVec.toNat_ofNat _ _
  have hlt : k % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have hMin : ∀ n, n < 2 ^ 256 → (EvmDsl.pushVal (EvmDsl.pushMin n)).toNat = n := fun n hn => by
    have h := prun_pushMin [] hn (fun _ => 0) []
    simp only [EvmDsl.pushMin, prun, pstep] at h
    rw [ite_eq_left (EvmDsl.pushMin_length n)] at h
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
    exact (Sym.Bytes.toU256_toNat _ (EvmDsl.pushMin_length n).2).trans h
  unfold EvmDsl.pushNat
  rcases EvmDsl.pushWord_cases (BitVec.ofNat 256 k) with ⟨h0, h⟩ | ⟨_, h⟩ | ⟨m, s, hm, hs, h⟩ <;> rw [h]
  · rw [← hv, h0]; rfl
  · rw [hv]; exact hMin _ hlt
  · rw [hv] at hm
    have hm' : m < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right m (Nat.two_pow_pos s)) (hm ▸ hlt)
    show (EvmDsl.pushVal (EvmDsl.pushMin m) <<< (EvmDsl.pushVal (EvmDsl.pushMin s)).toNat).toNat = _
    rw [hMin s (Nat.lt_trans hs (by decide)), U256.toNat_shiftLeft, hMin m hm', Nat.shiftLeft_eq, hm]
    exact Nat.mod_eq_of_lt hlt

theorem selVal_eq (sig : String) : selVal sig = Nat.toU256 (abiSelector32 sig).toNat := by
  apply U256.toNat_inj
  have hl : (abiSelector32 sig).toNat < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (abiSelector32 sig).toNat_lt (by decide)
  rw [selVal, EvmDsl.pushU32, pushVal_pushNat, U256.toNat_toU256_of_lt hl, Nat.mod_eq_of_lt hl]

/-! ## Straight-line code with the call's value and call-data size -/

def kcore (cv cds : Nat) (cd : Bytes) (n : Nat) (F : Nat → UInt8) (st : List Nat) : Option PS :=
  if n = 0x34 then some (F, cv :: st) else if n = 0x36 then some (F, cds :: st) else pcore cd n F st

def kstep (cv cds : Nat) (cd : Bytes) : PrimOp → PS → Option PS
  | .pushBytes bs, σ => pstep cd (.pushBytes bs) σ
  | .coreOp b, (F, st) => kcore cv cds cd b.toNat F st

/-- `prun` with `CALLVALUE` pushing `cv` and `CALLDATASIZE` pushing `cds`. -/
def krun (cv cds : Nat) (cd : Bytes) : EvmStmt → PS → Option PS
  | .skip, σ => some σ
  | .prim p, σ => kstep cv cds cd p σ
  | .seq a b, σ => (krun cv cds cd a σ).bind (krun cv cds cd b)
  | _, _ => none

theorem krun_pushNat (cv cds : Nat) (cd : Bytes) (k : Nat) (F : Nat → UInt8) (st : List Nat) :
    krun cv cds cd (EvmDsl.pushNat k) (F, st) = some (F, k % 2 ^ 256 :: st) := by
  rw [← prun_pushNat cd k F st]; unfold EvmDsl.pushNat
  rcases EvmDsl.pushWord_cases (BitVec.ofNat 256 k) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨m, s, _, _, h⟩ <;> rw [h] <;> rfl

section Sound
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem line_context (hR : HaltOk R) {b : UInt8} {op : PlainOp} {read : Word.View → U256}
    {cost : Nat} (hdec : primOpToNextOp (.coreOp b) = some (.plain op))
    (hf : PlainOp.family op = .word (WordRow.context cost read)) {v : U256}
    (hv : ∀ view : Word.View, view.toEnv.context = ctx → read view = v) {F : Nat → UInt8}
    (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w F (v.toNat :: st)) R (.prim (.coreOp b)) :=
  hoare_plainH hR hdec fun s hs s' hst => by
    obtain ⟨e, k⟩ := context_post hf hst hv
    have := line_post hs k (v :: s.machine.stack) (by rw [e, pad_stack]; rfl)
    simpa [hs.2.2] using this

/-- The call's value and call-data size, as `krun` reads them. -/
def CtxVals (ctx : CallContext) (cv cds : Nat) : Prop :=
  ctx.value.toNat = cv ∧ ctx.calldata.length % 2 ^ 256 = cds

theorem kstep_sound (hR : HaltOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) (p : PrimOp)
    {F : Nat → UInt8} {st : List Nat} {σ : PS} (h : kstep cv cds ctx.calldata p (F, st) = some σ) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w σ.1 σ.2) R (.prim p) := by
  cases p with
  | pushBytes bs => exact pstep_sound hR _ h
  | coreOp b =>
    simp only [kstep, kcore] at h
    split at h
    · rename_i hb
      cases h
      obtain rfl := u8_eq hb
      have := line_context (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w) (F := F) hR
        (b := UInt8.ofNat 0x34) (op := .callvalue) (by decide) rfl (v := ctx.value)
        (fun view h => by rw [← h]) st
      rwa [hc.1] at this
    · split at h
      · rename_i hb
        cases h
        obtain rfl := u8_eq hb
        have := line_context (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w) (F := F) hR
          (b := UInt8.ofNat 0x36) (op := .calldatasize) (by decide) rfl
          (v := Nat.toU256 ctx.calldata.length) (fun view h => by rw [← h]) st
        rwa [Sym.lit_toNat, Sym.W_eq, hc.2] at this
      · exact pcore_sound hR b h

theorem krun_sound (hR : HaltOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) :
    ∀ (stmt : EvmStmt) {F : Nat → UInt8} {st : List Nat} {σ : PS},
    krun cv cds ctx.calldata stmt (F, st) = some σ →
    EvmHoare fns ctx rank hidden (Line w F st) (Line w σ.1 σ.2) R stmt
  | .skip, _, _, _, h => by
    cases h; exact Tactics.hoare_skip (fun _ hs => hs)
  | .prim p, _, _, _, h => kstep_sound hR hc p h
  | .seq a c, _, _, _, h => by
    simp only [krun] at h
    obtain ⟨⟨F₁, st₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact Tactics.hoare_seq (krun_sound hR hc a h1) (krun_sound hR hc c h2)
  | .halt _, _, _, _, h => by cases h
  | .ifNz _ _, _, _, _, h => by cases h
  | .whileNz _ _, _, _, _, h => by cases h
  | .callFn _, _, _, _, h => by cases h

/-- A straight-line statement from an empty stack to an empty stack. -/
theorem krun_line (hR : HaltOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) {stmt : EvmStmt}
    {F G : Nat → UInt8} (h : krun cv cds ctx.calldata stmt (F, []) = some (G, [])) :
    EvmHoare fns ctx rank hidden (Line w F []) (Line w G []) R stmt :=
  krun_sound hR hc stmt h

theorem branch_line {F : Nat → UInt8} {c : Nat} {Ib Q : Frame.State → Prop}
    (hb : c ≠ 0 → ∀ t, Line w F [] t → Ib t) (hq : c = 0 → ∀ t, Line w F [] t → Q t)
    {s : Frame.State} (hs : Line w F [c] s) : Branch Ib Q s := by
  obtain ⟨x, rest, hl, hx, hr⟩ := map_cons1 hs.2.2
  refine ⟨x, rest, hl, fun t k e => ⟨fun hc => hb ?_ t ?_, fun hc => hq ?_ t ?_⟩⟩
  · intro h0; apply hc; apply U256.toNat_inj; rw [hx, h0]; rfl
  · exact ⟨k.1.trans hs.1, k.2.trans hs.2.1, by rw [e, hr]⟩
  · rw [← hx, hc]; rfl
  · exact ⟨k.1.trans hs.1, k.2.trans hs.2.1, by rw [e, hr]⟩

/-- `kneed x` continues when `x` pushes a nonzero word. -/
theorem kneed_line (hR : HaltOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) {x : EvmStmt}
    {F : Nat → UInt8} {v : Nat} (hx : krun cv cds ctx.calldata x (F, []) = some (F, [v]))
    (hv : v ≠ 0) :
    EvmHoare fns ctx rank hidden (Line w F []) (Line w F []) R (Zku1.kneed x) := by
  refine hoare_seq (Tactics.hoare_weaken (fun _ h => h)
    (fun _ h => branch_line (Ib := Line w F []) (Q := fun _ => False) (fun _ _ ht => ht)
      (fun h0 => absurd h0 hv) h) (fun _ h => h) (krun_sound hR hc _ hx)) ?_
  exact hoare_if hR (line_stable w F []) (Tactics.hoare_skip fun _ h => h) (fun _ h => h.elim)

/-- `RETURN` of `n` bytes at `a`. -/
theorem line_ret {Q : Frame.State → Prop} {F : Nat → UInt8} {a n : Nat} {out : Bytes}
    (h : rd F a n = out) :
    EvmHoare fns ctx rank 0 (Line w F [a, n]) Q (ViewExit out w) (.halt .returnOp) := by
  intro s hs
  obtain ⟨x, y, rest, hl, hx, hy, hr⟩ := map_cons2 hs.2.2
  have hrest : rest = [] := List.map_eq_nil_iff.mp hr
  exact ViewCall.st_return (fns := fns) (ctx := ctx) (rank := rank) (w0 := w) (F := F) (Q := Q) x y []
    (out := out) (by rw [hx, hy]; exact h) s ⟨hs.1, hs.2.1, by rw [hl, hrest]⟩

end Sound

/-! ## `fn 10`: one node -/

/-- The header word `fKNode` stores, as `SHL` and `OR` compute it. -/
def hdrW (t l i : Nat) : Nat :=
  (0x1B <<< 248 ||| (t <<< 184) % 2 ^ 256) ||| ((l <<< 120) % 2 ^ 256 ||| (i <<< 56) % 2 ^ 256)

/-- Memory after `fKNode`. -/
def knodeMem (G : Nat → UInt8) : Nat → UInt8 :=
  let F1 := upd G 448 (word (hdrW (val G 128) (val G 160) (val G 192)))
  let F2 := upd F1 474 (word (val F1 64))
  let F3 := upd F2 506 (word (val F2 96))
  upd F3 32 (word (Bytes.keccak (rd F3 448 90)).toNat)

set_option maxRecDepth 100000 in
theorem knode_run (cv cds : Nat) (cd : Bytes) (G : Nat → UInt8) :
    krun cv cds cd fKNode.body (G, []) = some (knodeMem G, []) := rfl

open Dsig.Spine.BinPcsVerify (be64 le64 leNat keccakHeader keccakDigest hashNode hashLeaf)

theorem toNat_reverse : ∀ bs : Bytes, Bytes.toNat bs.reverse = leNat bs
  | [] => rfl
  | b :: bs => by
    rw [List.reverse_cons, toNat_append, toNat_reverse bs]
    show leNat bs * 256 ^ 1 + Bytes.toNat [b] = b.toNat + 256 * leNat bs
    rw [show Bytes.toNat [b] = b.toNat by rw [toNat_cons']; show b.toNat * 256 ^ 0 + 0 = _; simp]; omega

theorem be64_length (n : Nat) : (be64 n).length = 8 := by
  rw [be64, List.length_reverse, Dsig.Spine.OpeningExtractHonest.length_le64]

theorem toNat_be64 (n : Nat) : Bytes.toNat (be64 n) = n % 2 ^ 64 := by
  rw [be64, toNat_reverse, Dsig.Spine.OpeningExtractHonest.leNat_le64]

theorem hdrW_eq {t l i : Nat} (ht : t < 2 ^ 64) (hl : l < 2 ^ 64) (hi : i < 2 ^ 64) :
    hdrW t l i = 27 * 2 ^ 248 + t * 2 ^ 184 + l * 2 ^ 120 + i * 2 ^ 56 := by
  unfold hdrW
  have e0 : (0x1B <<< 248 : Nat) = 2 ^ 248 * 27 := by decide
  have e1 : (t <<< 184) % 2 ^ 256 = 2 ^ 184 * t := by rw [Nat.shiftLeft_eq]; omega
  have e2 : (l <<< 120) % 2 ^ 256 = 2 ^ 120 * l := by rw [Nat.shiftLeft_eq]; omega
  have e3 : (i <<< 56) % 2 ^ 256 = 2 ^ 56 * i := by rw [Nat.shiftLeft_eq]; omega
  rw [e0, e1, e2, e3, ← Nat.two_pow_add_eq_or_of_lt (show 2 ^ 56 * i < 2 ^ 120 by omega),
    ← Nat.two_pow_add_eq_or_of_lt (show 2 ^ 184 * t < 2 ^ 248 by omega),
    show 2 ^ 248 * 27 + 2 ^ 184 * t = 2 ^ 184 * (2 ^ 64 * 27 + t) by omega,
    ← Nat.two_pow_add_eq_or_of_lt (show 2 ^ 120 * l + 2 ^ 56 * i < 2 ^ 184 by omega)]
  omega

theorem keccakHeader_length (d : UInt8) (t l i : Nat) (b : UInt8) :
    (keccakHeader d t l i b).length = 26 := by
  simp [keccakHeader, be64_length]

/-- A header word's bytes: the 26-byte Keccak header (branch `0`) and six zero bytes. -/
theorem word_hdr (d : UInt8) {t l i : Nat} (ht : t < 2 ^ 64) (hl : l < 2 ^ 64) (hi : i < 2 ^ 64) :
    word (d.toNat * 2 ^ 248 + t * 2 ^ 184 + l * 2 ^ 120 + i * 2 ^ 56) =
      keccakHeader d t l i 0 ++ List.replicate 6 0 := by
  have hd := d.toNat_lt
  have hv : d.toNat * 2 ^ 248 + t * 2 ^ 184 + l * 2 ^ 120 + i * 2 ^ 56 < 2 ^ 256 := by omega
  apply toNat_inj (by rw [word_length, List.length_append, keccakHeader_length]; rfl)
  rw [toNat_word hv, toNat_append, keccakHeader]
  simp only [toNat_append, be64_length, toNat_be64, List.length_replicate,
    List.length_cons, List.length_nil]
  rw [show Bytes.toNat (List.replicate 6 0) = 0 from rfl,
    show Bytes.toNat [d] = d.toNat by rw [toNat_cons']; show d.toNat * 256 ^ 0 + 0 = _; simp,
    show Bytes.toNat [(0 : UInt8)] = 0 from rfl, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hl,
    Nat.mod_eq_of_lt hi]
  omega

/-- The node header word's bytes. -/
theorem word_hdrW {t l i : Nat} (ht : t < 2 ^ 64) (hl : l < 2 ^ 64) (hi : i < 2 ^ 64) :
    word (hdrW t l i) = keccakHeader 0x1B t l i 0 ++ List.replicate 6 0 := by
  rw [hdrW_eq ht hl hi]; exact word_hdr 0x1B ht hl hi

/-- The leaf header word `kLeafHeader` stores. -/
def lhdW (t i : Nat) : Nat := (0x1A <<< 248 ||| (t <<< 184) % 2 ^ 256) ||| (i <<< 56) % 2 ^ 256

theorem word_lhdW {t i : Nat} (ht : t < 2 ^ 64) (hi : i < 2 ^ 64) :
    word (lhdW t i) = keccakHeader 0x1A t 0 i 0 ++ List.replicate 6 0 := by
  have e : lhdW t i = (0x1A : UInt8).toNat * 2 ^ 248 + t * 2 ^ 184 + 0 * 2 ^ 120 + i * 2 ^ 56 := by
    unfold lhdW
    have e0 : (0x1A <<< 248 : Nat) = 2 ^ 248 * 26 := by decide
    have e1 : (t <<< 184) % 2 ^ 256 = 2 ^ 184 * t := by rw [Nat.shiftLeft_eq]; omega
    have e3 : (i <<< 56) % 2 ^ 256 = 2 ^ 56 * i := by rw [Nat.shiftLeft_eq]; omega
    rw [e0, e1, e3, ← Nat.two_pow_add_eq_or_of_lt (show 2 ^ 184 * t < 2 ^ 248 by omega),
      show 2 ^ 248 * 26 + 2 ^ 184 * t = 2 ^ 184 * (2 ^ 64 * 26 + t) by omega,
      ← Nat.two_pow_add_eq_or_of_lt (show 2 ^ 56 * i < 2 ^ 184 by omega)]
    show _ = 26 * 2 ^ 248 + _ + _ + _
    omega
  rw [e]; exact word_hdr 0x1A ht (by decide) hi

theorem keccak256_take {m : Bytes} : (Dsig.Emit.keccak256 m).take 32 = (Bytes.keccak m).toBytes := by
  rw [Keccak256Jaune.keccak256_eq_jaune, List.take_of_length_le (by rw [U256.length_toBytes])]

theorem word_keccak (m : Bytes) : word (Bytes.keccak m).toNat = (Bytes.keccak m).toBytes := by
  rw [word, ← Sym.eq_toU256_toNat]

/-- The node routine's digest: `hashNode (.keccak 32)` of the header words at `kTREE`, `kLVL`,
`kPIDX` and the children at `kL`, `kR`. -/
theorem knode_hash (G : Nat → UInt8) {t l i : Nat} (ht : val G 128 = t) (hl : val G 160 = l)
    (hi : val G 192 = i) (ht' : t < 2 ^ 64) (hl' : l < 2 ^ 64) (hi' : i < 2 ^ 64) :
    rd (knodeMem G) 32 32 = hashNode (.keccak 32) t l i (rd G 64 32) (rd G 96 32) := by
  have a1 : val (upd G 448 (word (hdrW (val G 128) (val G 160) (val G 192)))) 64 = val G 64 :=
    val_upd_apart _ _ (word_length _) (by omega)
  have a2 : val (upd (upd G 448 (word (hdrW (val G 128) (val G 160) (val G 192)))) 474
      (word (val (upd G 448 (word (hdrW (val G 128) (val G 160) (val G 192)))) 64))) 96 = val G 96 := by
    rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega)]
  have w64 : word (val G 64) = rd G 64 32 := word_toNat (rd_length _ _ _)
  have w96 : word (val G 96) = rd G 96 32 := word_toNat (rd_length _ _ _)
  simp only [knodeMem]
  rw [rd_upd_word, a2, a1, show (90 : Nat) = 26 + 64 from rfl, rd_split,
    rd_upd_apart _ _ _ _ _ (by rw [word_length]; omega),
    rd_upd_apart _ _ _ _ _ (by rw [word_length]; omega),
    rd_upd_prefix _ _ _ _ (by rw [word_length]; omega),
    show 448 + 26 = 474 from rfl, show (64 : Nat) = 32 + 32 from rfl, rd_split,
    rd_upd_apart _ _ _ _ _ (by rw [word_length]; omega), rd_upd_word, rd_upd_word, w64, w96,
    ht, hl, hi, word_hdrW ht' hl' hi', word_keccak, hashNode, keccakDigest, Dsig.Emit.Duplex.keccak_hash, ite_eq_left (by decide),
    keccak256_take, List.take_left' (keccakHeader_length _ _ _ _ _)]

/-! ## Selector dispatch -/

theorem slice_skip (A rest : Bytes) {o : Nat} (n : Nat) (h : A.length ≤ o) :
    (A ++ rest).sliceD o n 0 = rest.sliceD (o - A.length) n 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, o = A.length + k := ⟨o - A.length, by omega⟩
  rw [List.sliceD, List.sliceD, List.drop_append, Nat.add_sub_cancel_left,
    List.drop_eq_nil_of_le (by omega), List.nil_append]

theorem slice_head (B C : Bytes) {o n : Nat} (h : B.length = n) (ho : o = 0) :
    (B ++ C).sliceD o n 0 = B := by
  rw [ho, List.sliceD, List.drop_zero, List.takeD_eq_take _ (by simp [h]), List.take_left' h]

theorem slice_whole (B : Bytes) {o n : Nat} (h : B.length = n) (ho : o = 0) :
    B.sliceD o n 0 = B := by
  rw [ho, List.sliceD, List.drop_zero, List.takeD_eq_self _ h.symm]

theorem sliceD_length (cd : Bytes) (o n : Nat) : (cd.sliceD o n 0).length = n := by
  simp [List.sliceD]

section Main
variable {ctx : CallContext} {R : Except Fault Frame.Exit → Prop} {w : World}

theorem line_st {G : Nat → UInt8} {s : Frame.State} (h : Line w G [] s) : St w G [] s :=
  ⟨h.1, h.2.1, List.map_eq_nil_iff.mp h.2.2⟩

/-- **From the first byte to a route's handler.** On call data whose first four bytes are the
selector of `sig` (at least four bytes), the program's selector dispatch runs the first route for
`sig`; its handler may start from any memory. It holds for every program whose `main` is a selector
dispatch. -/
theorem main_line {prog : EvmProg} {sig : String} {body : EvmStmt} (hR : HaltOk R) {cv cds : Nat}
    (hc : CtxVals ctx cv cds)
    (hm : ∃ L fb, prog.main = EvmDsl.selectorDispatch L fb ∧ firstMatch (selVal sig) L = some body)
    (h4 : 4 ≤ cds)
    (hsel : Bytes.toNat (ctx.calldata.sliceD 0 32 0) >>> 224 = (abiSelector32 sig).toNat)
    (hbody : ∀ G, EvmHoare prog.fns ctx prog.fns.size 0 (Line w G []) (fun _ => False) R body) :
    EvmHoare prog.fns ctx prog.fns.size 0 (fun s => s.world = w ∧ s.machine.stack = [])
      (fun _ => False) R prog.main := by
  obtain ⟨L, fb, hmain, hfm⟩ := hm
  rw [hmain]
  intro s hs
  refine (?_ : EvmHoare prog.fns ctx prog.fns.size 0 (Line w (mb s.machine.memory) [])
    (fun _ => False) R (EvmDsl.selectorDispatch L fb)) s ⟨hs.1, rfl, by rw [hs.2]; rfl⟩
  generalize mb s.machine.memory = F
  have hlt : krun cv cds ctx.calldata (EvmDsl.eLt EvmDsl.eCalldataSize (EvmDsl.pushNat 4)) (F, []) =
      some (F, [if cds < 4 then 1 else 0]) := rfl
  have hst : krun cv cds ctx.calldata (EvmDsl.setVar 0 EvmDsl.eCallSelector) (F, []) =
      some (upd F 0 (word (Bytes.toNat (ctx.calldata.sliceD 0 32 0) >>> 224)), []) := rfl
  rw [hsel] at hst
  have dsp := dispatch_body (fns := prog.fns) (ctx := ctx) (rank := prog.fns.size) (w0 := w)
    hR (rd_upd_word F 0 (abiSelector32 sig).toNat) fb
    (Tactics.hoare_weaken (fun _ h => ⟨h.1, h.2.1, by rw [h.2.2]; rfl⟩) (fun _ h => h) (fun _ h => h)
      (hbody _)) L (by rw [← selVal_eq]; exact hfm)
  refine hoare_seq (Tactics.hoare_weaken (fun _ h => h)
    (fun _ h => branch_line (Ib := fun _ => False) (Q := Line w F [])
      (fun hne => absurd (by simp [Nat.not_lt.mpr h4]) hne) (fun _ _ ht => ht) h)
    (fun _ h => h) (krun_sound hR hc _ hlt)) ?_
  exact hoare_if hR (fun _ _ h => h.elim) (fun _ h => h.elim)
    (hoare_seq (krun_line hR hc hst) (Tactics.hoare_weaken (fun _ h => line_st h) (fun _ h => h)
      (fun _ h => h) dsp))

end Main

/-! ## `binHashNode` -/

/-- The call-data word at `o`, as `CALLDATALOAD` reads it. -/
def cw (cd : Bytes) (o : Nat) : Nat := Bytes.toNat (cd.sliceD o 32 0)

theorem word_cw (cd : Bytes) (o : Nat) : word (cw cd o) = cd.sliceD o 32 0 :=
  word_toNat (sliceD_length _ _ _)

theorem cw_lt (cd : Bytes) (o : Nat) : cw cd o < 2 ^ 256 := by
  have := Bytes.toNat_lt (cd.sliceD o 32 0); rwa [sliceD_length] at this

theorem fn10_lt : 10 < zku1Prog.fns.size := by decide

theorem fn10 : zku1Prog.fns[10]? = some fKNode := rfl

section Node
variable {ctx : CallContext} {R : Except Fault Frame.Exit → Prop} {w : World}

/-- A call of `fn 10` with the header words and children in memory. -/
theorem call_knode {fns : Array EvmFn} (hfn : fns[10]? = some fKNode) (hR : HaltOk R) {cv cds : Nat}
    (hc : CtxVals ctx cv cds) {rank hidden : Nat} (hrank : 10 < rank) (G : Nat → UInt8) :
    EvmHoare fns ctx rank hidden (Line w G []) (Line w (knodeMem G) []) R
      (.callFn Zku1.fnKNode) :=
  hoare_callFn hR hrank hfn fun _ => krun_line hR hc (knode_run cv cds ctx.calldata G)

/-- Memory after `binHashNode` reads its arguments. -/
def nodeArgs (cd : Bytes) (G : Nat → UInt8) : Nat → UInt8 :=
  upd (upd (upd (upd (upd G 128 (word (cw cd 4))) 160 (word (cw cd 36))) 192 (word (cw cd 68)))
    64 (word (cw cd 100))) 96 (word (cw cd 132))

theorem node_body {cv : Nat} (hc : CtxVals ctx cv 164) (hcv : cv = 0)
    (h64 : cw ctx.calldata 4 < 2 ^ 64 ∧ cw ctx.calldata 36 < 2 ^ 64 ∧ cw ctx.calldata 68 < 2 ^ 64)
    (G : Nat → UInt8) :
    EvmHoare zku1Prog.fns ctx zku1Prog.fns.size 0 (Line w G []) (fun _ => False)
      (ViewExit (hashNode (.keccak 32) (cw ctx.calldata 4) (cw ctx.calldata 36) (cw ctx.calldata 68)
        (ctx.calldata.sliceD 100 32 0) (ctx.calldata.sliceD 132 32 0)) w)
      (Zku1.kPay hKNode) := by
  subst hcv
  obtain ⟨h1, h2, h3⟩ := h64
  have hR := viewExit_haltOk (hashNode (.keccak 32) (cw ctx.calldata 4) (cw ctx.calldata 36)
    (cw ctx.calldata 68) (ctx.calldata.sliceD 100 32 0) (ctx.calldata.sliceD 132 32 0)) w
  let F3 := upd (upd (upd G 128 (word (cw ctx.calldata 4))) 160 (word (cw ctx.calldata 36))) 192 (word (cw ctx.calldata 68))
  have v128 : val F3 128 = cw ctx.calldata 4 := by
    simp only [F3]; rw [val_upd_apart _ _ (word_length _) (by omega),
      val_upd_apart _ _ (word_length _) (by omega), val_upd_same _ _ (cw_lt _ _)]
  have v160 : val F3 160 = cw ctx.calldata 36 := by
    simp only [F3]; rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_same _ _ (cw_lt _ _)]
  have v192 : val F3 192 = cw ctx.calldata 68 := by simp only [F3]; rw [val_upd_same _ _ (cw_lt _ _)]
  have c1 : krun 0 164 ctx.calldata (EvmDsl.eIsZero EvmDsl.eCallvalue) (G, []) = some (G, [1]) := rfl
  have c2 : krun 0 164 ctx.calldata (EvmDsl.eGe EvmDsl.eCalldataSize (EvmDsl.pushNat 164)) (G, []) =
      some (G, [1]) := rfl
  have s1 : krun 0 164 ctx.calldata (Zku1.ksw kTREE (Zku1.kcd (EvmDsl.pushNat 4))) (G, []) =
      some (upd G 128 (word (cw ctx.calldata 4)), []) := rfl
  have s2 : ∀ F, krun 0 164 ctx.calldata (Zku1.ksw kLVL (Zku1.kcd (EvmDsl.pushNat 36))) (F, []) =
      some (upd F 160 (word (cw ctx.calldata 36)), []) := fun _ => rfl
  have s3 : ∀ F, krun 0 164 ctx.calldata (Zku1.ksw kPIDX (Zku1.kcd (EvmDsl.pushNat 68))) (F, []) =
      some (upd F 192 (word (cw ctx.calldata 68)), []) := fun _ => rfl
  have c3 : krun 0 164 ctx.calldata (Zku1.klt64 (EvmDsl.eOr (EvmDsl.eOr (Zku1.kld kTREE) (Zku1.kld kLVL))
      (Zku1.kld kPIDX))) (F3, []) =
      some (F3, [if ((val F3 128 ||| val F3 160) ||| val F3 192) >>> 64 = 0 then 1 else 0]) := rfl
  have s4 : ∀ F, krun 0 164 ctx.calldata (Zku1.ksw kL (Zku1.kcd (EvmDsl.pushNat 100))) (F, []) =
      some (upd F 64 (word (cw ctx.calldata 100)), []) := fun _ => rfl
  have s5 : ∀ F, krun 0 164 ctx.calldata (Zku1.ksw kR (Zku1.kcd (EvmDsl.pushNat 132))) (F, []) =
      some (upd F 96 (word (cw ctx.calldata 132)), []) := fun _ => rfl
  have r1 : ∀ F, krun 0 164 ctx.calldata (EvmDsl.pushNat 32) (F, []) = some (F, [32]) := fun _ => rfl
  have r2 : ∀ F, krun 0 164 ctx.calldata (EvmDsl.pushNat kCUR) (F, [32]) = some (F, [32, 32]) :=
    fun _ => rfl
  have nz : (if ((val F3 128 ||| val F3 160) ||| val F3 192) >>> 64 = 0 then 1 else 0) ≠ 0 := by
    rw [v128, v160, v192, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (Nat.or_lt_two_pow (Nat.or_lt_two_pow h1 h2) h3)]
    decide
  have out : rd (knodeMem (nodeArgs ctx.calldata G)) 32 32 = hashNode (.keccak 32) (cw ctx.calldata 4) (cw ctx.calldata 36)
      (cw ctx.calldata 68) (ctx.calldata.sliceD 100 32 0) (ctx.calldata.sliceD 132 32 0) := by
    rw [knode_hash _ _ _ _ h1 h2 h3]
    · simp only [nodeArgs]
      rw [rd_upd_apart _ _ _ _ _ (by rw [word_length]; omega), rd_upd_word, rd_upd_word, word_cw,
        word_cw]
    · show val (upd (upd F3 64 _) 96 _) 128 = _
      rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega), v128]
    · show val (upd (upd F3 64 _) 96 _) 160 = _
      rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega), v160]
    · show val (upd (upd F3 64 _) 96 _) 192 = _
      rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega), v192]
  exact hoare_seq (kneed_line hR hc c1 (by decide))
    (hoare_seq (kneed_line hR hc c2 (by decide))
    (hoare_seq (krun_line hR hc s1) (hoare_seq (krun_line hR hc (s2 _))
    (hoare_seq (krun_line hR hc (s3 _)) (hoare_seq (kneed_line hR hc c3 nz)
    (hoare_seq (krun_line hR hc (s4 _)) (hoare_seq (krun_line hR hc (s5 _))
    (hoare_seq (call_knode fn10 hR hc fn10_lt _)
    (hoare_seq (krun_sound hR hc _ (r1 _)) (hoare_seq (krun_sound hR hc _ (r2 _))
      (line_ret out)))))))))))

end Node

/-! ## Arguments: the tree and index, a `bytes` argument, the leaf -/

theorem le_flag {a b : Nat} (h : a ≤ b) : (if (if b < a then 1 else 0) = 0 then 1 else 0) ≠ 0 := by
  simp [Nat.not_lt.mpr h]

theorem lt_flag {a b : Nat} (h : a < b) : (if a < b then 1 else 0) ≠ 0 := by simp [h]

section Args
variable {ctx : CallContext} {R : Except Fault Frame.Exit → Prop} {w : World}

/-- Memory after `kTreeIndex`. -/
def tiMem (cd : Bytes) (G : Nat → UInt8) : Nat → UInt8 :=
  upd (upd G 128 (word (cw cd 4))) 224 (word (cw cd 36))

theorem ti_line (hR : HaltOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) {rank hidden : Nat}
    (h4 : cw ctx.calldata 4 < 2 ^ 64) (h36 : cw ctx.calldata 36 < 2 ^ 64) (G : Nat → UInt8) :
    EvmHoare zku1Prog.fns ctx rank hidden (Line w G []) (Line w (tiMem ctx.calldata G) []) R
      Zku1.kTreeIndex := by
  have s1 : krun cv cds ctx.calldata (Zku1.ksw kTREE (Zku1.kcd (EvmDsl.pushNat 4))) (G, []) =
      some (upd G 128 (word (cw ctx.calldata 4)), []) := rfl
  have s2 : krun cv cds ctx.calldata (Zku1.ksw kIDX (Zku1.kcd (EvmDsl.pushNat 36)))
      (upd G 128 (word (cw ctx.calldata 4)), []) = some (tiMem ctx.calldata G, []) := rfl
  have c : krun cv cds ctx.calldata (Zku1.klt64 (EvmDsl.eOr (Zku1.kld kTREE) (Zku1.kld kIDX)))
      (tiMem ctx.calldata G, []) = some (tiMem ctx.calldata G,
        [if (val (tiMem ctx.calldata G) 128 ||| val (tiMem ctx.calldata G) 224) >>> 64 = 0
          then 1 else 0]) := rfl
  have v1 : val (tiMem ctx.calldata G) 128 = cw ctx.calldata 4 := by
    rw [tiMem, val_upd_apart _ _ (word_length _) (by omega), val_upd_same _ _ (cw_lt _ _)]
  have v2 : val (tiMem ctx.calldata G) 224 = cw ctx.calldata 36 := by
    rw [tiMem, val_upd_same _ _ (cw_lt _ _)]
  exact hoare_seq (krun_line hR hc s1) (hoare_seq (krun_line hR hc s2) (kneed_line hR hc c (by
    rw [v1, v2, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.or_lt_two_pow h4 h36)]; decide)))

/-- Memory after `kBytesArg _ pv lv _`: the offset word at `kA`, the length at `lv`, the data
pointer at `pv`. -/
def baMem (off len pv lv : Nat) (G : Nat → UInt8) : Nat → UInt8 :=
  upd (upd (upd G 352 (word off)) lv (word len)) pv (word (off + 36))

/-- `kBytesArg k pv lv M` on a well-formed `bytes` head word `k`: offset `off` below `2^32`, length
`len ≤ M`, the data inside the call data. The `e*` are the straight-line steps, each `rfl` at an
instance. -/
theorem ba_line (hR : HaltOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) {rank hidden : Nat}
    {k pv lv M : Nat}
    (hlv : 352 + 32 ≤ lv ∨ lv + 32 ≤ 352) (hpl : lv + 32 ≤ pv ∨ pv + 32 ≤ lv)
    (e1 : ∀ F, krun cv cds ctx.calldata (Zku1.ksw kA (Zku1.kcd (EvmDsl.pushNat (4 + 32 * k)))) (F, []) =
      some (upd F 352 (word (cw ctx.calldata (4 + 32 * k))), []))
    (e2 : ∀ F, krun cv cds ctx.calldata (EvmDsl.eLt (Zku1.kld kA) (EvmDsl.pushNat (2 ^ 32))) (F, []) =
      some (F, [if val F 352 < 2 ^ 32 then 1 else 0]))
    (e3 : ∀ F, krun cv cds ctx.calldata
      (EvmDsl.eLe (EvmDsl.eAdd (Zku1.kld kA) (EvmDsl.pushNat 36)) EvmDsl.eCalldataSize) (F, []) =
      some (F, [if (if cds < (val F 352 + 36) % 2 ^ 256 then 1 else 0) = 0 then 1 else 0]))
    (e4 : ∀ F, krun cv cds ctx.calldata
      (Zku1.ksw lv (Zku1.kcd (EvmDsl.eAdd (Zku1.kld kA) (EvmDsl.pushNat 4)))) (F, []) =
      some (upd F lv (word (cw ctx.calldata ((val F 352 + 4) % 2 ^ 256))), []))
    (e5 : ∀ F, krun cv cds ctx.calldata (EvmDsl.eLe (Zku1.kld lv) (EvmDsl.pushNat M)) (F, []) =
      some (F, [if (if M < val F lv then 1 else 0) = 0 then 1 else 0]))
    (e6 : ∀ F, krun cv cds ctx.calldata (Zku1.ksw pv (EvmDsl.eAdd (Zku1.kld kA) (EvmDsl.pushNat 36)))
      (F, []) = some (upd F pv (word ((val F 352 + 36) % 2 ^ 256)), []))
    (e7 : ∀ F, krun cv cds ctx.calldata
      (EvmDsl.eLe (EvmDsl.eAdd (Zku1.kld pv) (Zku1.kld lv)) EvmDsl.eCalldataSize) (F, []) =
      some (F, [if (if cds < (val F pv + val F lv) % 2 ^ 256 then 1 else 0) = 0 then 1 else 0]))
    {off len : Nat} (hoff : cw ctx.calldata (4 + 32 * k) = off)
    (hlen : cw ctx.calldata (off + 4) = len) (h32 : off < 2 ^ 32) (hcds : off + 36 + len ≤ cds)
    (hM : len ≤ M) (hcdsl : cds < 2 ^ 256) (G : Nat → UInt8) :
    EvmHoare zku1Prog.fns ctx rank hidden (Line w G []) (Line w (baMem off len pv lv G) []) R
      (Zku1.kBytesArg k pv lv M) := by
  have hl : len < 2 ^ 256 := hlen ▸ cw_lt _ _
  let F1 := upd G 352 (word off)
  let F2 := upd F1 lv (word len)
  have v1 : val F1 352 = off := val_upd_same _ _ (by omega)
  have v2 : val F2 352 = off := by rw [val_upd_apart _ _ (word_length _) (by omega), v1]
  have v2l : val F2 lv = len := val_upd_same _ _ hl
  have v3p : val (baMem off len pv lv G) pv = off + 36 := val_upd_same _ _ (by omega)
  have v3l : val (baMem off len pv lv G) lv = len := by
    rw [baMem, val_upd_apart _ _ (word_length _) (by omega), v2l]
  have s1 : krun cv cds ctx.calldata (Zku1.ksw kA (Zku1.kcd (EvmDsl.pushNat (4 + 32 * k)))) (G, []) =
      some (F1, []) := by rw [e1, hoff]
  have s4 : krun cv cds ctx.calldata
      (Zku1.ksw lv (Zku1.kcd (EvmDsl.eAdd (Zku1.kld kA) (EvmDsl.pushNat 4)))) (F1, []) =
      some (F2, []) := by rw [e4, v1, Nat.mod_eq_of_lt (by omega), hlen]
  have s6 : krun cv cds ctx.calldata (Zku1.ksw pv (EvmDsl.eAdd (Zku1.kld kA) (EvmDsl.pushNat 36)))
      (F2, []) = some (baMem off len pv lv G, []) := by
    rw [e6, v2, Nat.mod_eq_of_lt (by omega)]; rfl
  exact hoare_seq (krun_line hR hc s1)
    (hoare_seq (kneed_line hR hc (e2 F1) (by rw [v1]; exact lt_flag h32))
    (hoare_seq (kneed_line hR hc (e3 F1) (by rw [v1, Nat.mod_eq_of_lt (by omega)]; exact le_flag (by omega)))
    (hoare_seq (krun_line hR hc s4)
    (hoare_seq (kneed_line hR hc (e5 F2) (by rw [v2l]; exact le_flag hM))
    (hoare_seq (krun_line hR hc s6)
    (kneed_line hR hc (e7 _) (by rw [v3p, v3l, Nat.mod_eq_of_lt (by omega)]; exact le_flag (by omega))))))))

/-- `kBytesArg 2 kLP kLL kMaxLeaf`: the leaf bytes. -/
theorem ba_leaf (hR : HaltOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) {rank hidden : Nat}
    {off len : Nat} (hoff : cw ctx.calldata 68 = off) (hlen : cw ctx.calldata (off + 4) = len)
    (h32 : off < 2 ^ 32) (hcds : off + 36 + len ≤ cds) (hM : len ≤ kMaxLeaf) (hcdsl : cds < 2 ^ 256)
    (G : Nat → UInt8) :
    EvmHoare zku1Prog.fns ctx rank hidden (Line w G []) (Line w (baMem off len 384 416 G) []) R
      (Zku1.kBytesArg 2 kLP kLL kMaxLeaf) :=
  ba_line (k := 2) (pv := kLP) (lv := kLL) (M := kMaxLeaf) hR hc (by decide) (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hoff hlen h32 hcds hM hcdsl G

/-- `kBytesArg 3 kPTR kN (32 * kMaxPath)`: the siblings. -/
theorem ba_path (hR : HaltOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) {rank hidden : Nat}
    {off len : Nat} (hoff : cw ctx.calldata 100 = off) (hlen : cw ctx.calldata (off + 4) = len)
    (h32 : off < 2 ^ 32) (hcds : off + 36 + len ≤ cds) (hM : len ≤ 32 * kMaxPath)
    (hcdsl : cds < 2 ^ 256) (G : Nat → UInt8) :
    EvmHoare zku1Prog.fns ctx rank hidden (Line w G []) (Line w (baMem off len 320 288 G) []) R
      (Zku1.kBytesArg 3 kPTR kN (32 * kMaxPath)) :=
  ba_line (k := 3) (pv := kPTR) (lv := kN) (M := 32 * kMaxPath) hR hc (by decide) (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hoff hlen h32 hcds hM hcdsl G

theorem ti_v128 (cd : Bytes) (G : Nat → UInt8) : val (tiMem cd G) 128 = cw cd 4 := by
  rw [tiMem, val_upd_apart _ _ (word_length _) (by omega), val_upd_same _ _ (cw_lt _ _)]

theorem ti_v224 (cd : Bytes) (G : Nat → UInt8) : val (tiMem cd G) 224 = cw cd 36 := by
  rw [tiMem, val_upd_same _ _ (cw_lt _ _)]

theorem ba_apart {off len pv lv a : Nat} (G : Nat → UInt8) (h1 : a + 32 ≤ 352 ∨ 352 + 32 ≤ a)
    (h2 : a + 32 ≤ lv ∨ lv + 32 ≤ a) (h3 : a + 32 ≤ pv ∨ pv + 32 ≤ a) :
    val (baMem off len pv lv G) a = val G a := by
  rw [baMem, val_upd_apart _ _ (word_length _) h3, val_upd_apart _ _ (word_length _) h2,
    val_upd_apart _ _ (word_length _) h1]

theorem ba_pv {off len pv lv : Nat} (G : Nat → UInt8) (h : off + 36 < 2 ^ 256) :
    val (baMem off len pv lv G) pv = off + 36 := val_upd_same _ _ h

theorem ba_lv {off len pv lv : Nat} (G : Nat → UInt8) (h : len < 2 ^ 256)
    (hpl : lv + 32 ≤ pv ∨ pv + 32 ≤ lv) : val (baMem off len pv lv G) lv = len := by
  rw [baMem, val_upd_apart _ _ (word_length _) hpl, val_upd_same _ _ h]

theorem fee_line {ctx : CallContext} {R : Except Fault Frame.Exit → Prop} {w : World}
    (hR : HaltOk R) {cds : Nat} (hc : CtxVals ctx 0 cds) {rank hidden : Nat} (G : Nat → UInt8) :
    EvmHoare zku1Prog.fns ctx rank hidden (Line w G []) (Line w G []) R
      (Zku1.kneed (EvmDsl.eIsZero EvmDsl.eCallvalue)) :=
  kneed_line hR hc (show krun 0 cds ctx.calldata (EvmDsl.eIsZero EvmDsl.eCallvalue) (G, []) =
    some (G, [1]) from rfl) (by decide)

theorem min_line {ctx : CallContext} {R : Except Fault Frame.Exit → Prop} {w : World}
    (hR : HaltOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) {rank hidden : Nat} (n : Nat)
    (hn : n < 2 ^ 256) (h : n ≤ cds) (G : Nat → UInt8) :
    EvmHoare zku1Prog.fns ctx rank hidden (Line w G []) (Line w G []) R
      (Zku1.kneed (EvmDsl.eGe EvmDsl.eCalldataSize (EvmDsl.pushNat n))) := by
  have e : krun cv cds ctx.calldata (EvmDsl.eGe EvmDsl.eCalldataSize (EvmDsl.pushNat n)) (G, []) =
      some (G, [if (if cds < n % 2 ^ 256 then 1 else 0) = 0 then 1 else 0]) := by
    simp only [EvmDsl.eGe, EvmDsl.eIsZero, EvmDsl.eLt, EvmDsl.binOp, EvmDsl.unOp, EvmDsl.seqList,
      krun, krun_pushNat, Option.bind_some]
    rfl
  rw [Nat.mod_eq_of_lt hn] at e
  exact kneed_line hR hc e (le_flag h)

/-- `retWord a` returns the 32 bytes at `a`. -/
theorem ret_line {ctx : CallContext} {w : World} {cv cds : Nat} (hc : CtxVals ctx cv cds)
    {rank : Nat} {F : Nat → UInt8} {a : Nat} (ha : a < 2 ^ 256) {out : Bytes} (h : rd F a 32 = out) :
    EvmHoare zku1Prog.fns ctx rank 0 (Line w F []) (fun _ => False) (ViewExit out w)
      (Zku1.retWord a) := by
  have hR := viewExit_haltOk out w
  have r1 : krun cv cds ctx.calldata (EvmDsl.pushNat 32) (F, []) = some (F, [32]) := rfl
  have r2 : krun cv cds ctx.calldata (EvmDsl.pushNat a) (F, [32]) = some (F, [a, 32]) := by
    rw [krun_pushNat, Nat.mod_eq_of_lt ha]
  exact hoare_seq (krun_sound hR hc _ r1) (hoare_seq (krun_sound hR hc _ r2) (line_ret h))

/-- Memory after `kLeaf`. -/
def leafMem (cd : Bytes) (F : Nat → UInt8) : Nat → UInt8 :=
  let F1 := upd F 448 (word (lhdW (val F 128) (val F 224)))
  let F2 := upd F1 474 (cd.sliceD (val F1 384) (val F1 416) 0)
  upd F2 32 (word (Bytes.keccak (rd F2 448 ((val F2 416 + 26) % 2 ^ 256))).toNat)

set_option maxRecDepth 100000 in
theorem leaf_run (cv cds : Nat) (cd : Bytes) (F : Nat → UInt8) :
    krun cv cds cd Zku1.kLeaf (F, []) = some (leafMem cd F, []) := rfl

/-- The leaf routine's digest: `hashLeaf (.keccak 32)` of the tree and index words and the `kLL`
call-data bytes at `kLP`. -/
theorem leaf_hash (cd : Bytes) (F : Nat → UInt8) {t i p L : Nat} (ht : val F 128 = t)
    (hi : val F 224 = i) (hp : val F 384 = p) (hL : val F 416 = L) (ht' : t < 2 ^ 64)
    (hi' : i < 2 ^ 64) (hL' : L + 26 < 2 ^ 256) :
    rd (leafMem cd F) 32 32 = hashLeaf (.keccak 32) t i (cd.sliceD p L 0) := by
  let F1 := upd F 448 (word (lhdW (val F 128) (val F 224)))
  have a384 : val F1 384 = p := by rw [val_upd_apart _ _ (word_length _) (by omega), hp]
  have a416 : val F1 416 = L := by rw [val_upd_apart _ _ (word_length _) (by omega), hL]
  have b416 : val (upd F1 474 (cd.sliceD p L 0)) 416 = L := by
    rw [val, rd_upd_apart _ _ _ _ _ (by omega)]; exact a416
  simp only [leafMem]
  rw [a384, a416, b416, rd_upd_word, Nat.mod_eq_of_lt hL', Nat.add_comm, rd_split,
    rd_upd_apart _ _ _ _ _ (by omega), rd_upd_prefix _ _ _ _ (by rw [word_length]; omega),
    show 448 + 26 = 474 from rfl, rd_upd_prefix _ _ _ _ (by rw [sliceD_length]),
    List.take_of_length_le (show (cd.sliceD p L 0).length ≤ L by rw [sliceD_length]), ht, hi, word_lhdW ht' hi', word_keccak, hashLeaf,
    keccakDigest, Dsig.Emit.Duplex.keccak_hash, ite_eq_left (by decide), keccak256_take,
    List.take_left' (keccakHeader_length _ _ _ _ _)]

end Args

theorem node_route : ∃ L fb, zku1Prog.main = EvmDsl.selectorDispatch L fb ∧
    firstMatch (selVal "binHashNode(uint256,uint256,uint256,bytes32,bytes32)") L =
      some (Zku1.kPay hKNode) :=
  ⟨_, _, rfl, by unfold firstMatch; exact ite_eq_left rfl⟩

/-- `binHashNode`'s call data. -/
def nodeCall (tree lvl idx : Nat) (l r : Bytes) : Bytes :=
  Zku1.sel "binHashNode(uint256,uint256,uint256,bytes32,bytes32)" ++ Zku1.w32 tree ++
    Zku1.w32 lvl ++ Zku1.w32 idx ++ l ++ r

/-- **`binHashNode` of the emitted bytecode, on every input.** Run the bytes `EvmProg.compile`
returns for `zku1Prog` in Jaune from `pc = 0` with an empty stack and any memory, gas and world, on
the call data `selector ‖ tree ‖ level ‖ index ‖ left ‖ right` (three ABI words and two 32-byte
children) with zero value. The frame either halts exceptionally (out of gas, a stack limit) or
returns exactly `hashNode (.keccak 32) tree level index left right`, the binary system's Keccak
Merkle node at 32-byte digests, with the world unchanged; it never reverts. The caller's call
data discharges every hypothesis: tree, level and index below `2^64`, 32-byte children, no value. -/
theorem binHashNode_call (code : ByteArray) (hComp : zku1Prog.compile = .ok code)
    (ctx : CallContext) (hCode : ctx.code = code) (tree lvl idx : Nat) (l r : Bytes)
    (ht : tree < 2 ^ 64) (hlv : lvl < 2 ^ 64) (hi : idx < 2 ^ 64)
    (hl : l.length = 32) (hr : r.length = 32)
    (hcd : ctx.calldata = nodeCall tree lvl idx l r) (hval : ctx.value = 0)
    (s : Frame.State) (hEmpty : s.machine.stack = []) :
    ViewExit (hashNode (.keccak 32) tree lvl idx l r) s.world (Frame.run ⟨0, ctx, s⟩) := by
  have hlen : ctx.calldata.length = 164 := by
    simp [hcd, nodeCall, sel_length, w32_length, hl, hr]
  have hc : CtxVals ctx 0 164 := ⟨by rw [hval]; try rfl, by rw [hlen]; try rfl⟩
  have e4 : ctx.calldata.sliceD 4 32 0 = Zku1.w32 tree := by
    rw [hcd, nodeCall, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e36 : ctx.calldata.sliceD 36 32 0 = Zku1.w32 lvl := by
    rw [hcd, nodeCall, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e68 : ctx.calldata.sliceD 68 32 0 = Zku1.w32 idx := by
    rw [hcd, nodeCall, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      slice_skip, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e100 : ctx.calldata.sliceD 100 32 0 = l := by
    rw [hcd, nodeCall, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      slice_skip, slice_skip, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length, hl])
  have e132 : ctx.calldata.sliceD 132 32 0 = r := by
    rw [hcd, nodeCall, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_whole]
    all_goals (try simp [sel_length, w32_length, hl, hr])
  have c4 : cw ctx.calldata 4 = tree := by rw [cw, e4, toNat_w32 (by omega)]
  have c36 : cw ctx.calldata 36 = lvl := by rw [cw, e36, toNat_w32 (by omega)]
  have c68 : cw ctx.calldata 68 = idx := by rw [cw, e68, toNat_w32 (by omega)]
  have body := node_body (w := s.world) hc rfl (by rw [c4, c36, c68]; exact ⟨ht, hlv, hi⟩)
  rw [c4, c36, c68, e100, e132] at body
  refine Tactics.hoare_to_jaune_run hComp hCode viewExit_obs (fun _ f => f.elim)
    (main_line (viewExit_haltOk _ _) hc node_route (by decide) ?_ body) s hEmpty ⟨rfl, hEmpty⟩
  rw [hcd, nodeCall, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  exact selector_of _ _ (by simp [w32_length, hl, hr])

#assert_std_axioms binHashNode_call

/-! ## `binHashLeaf` -/

section Leaf
variable {ctx : CallContext} {w : World}

theorem leaf_body {cds : Nat} (hc : CtxVals ctx 0 cds) (h100 : 100 ≤ cds) (hcdsl : cds < 2 ^ 256)
    (h4 : cw ctx.calldata 4 < 2 ^ 64) (h36 : cw ctx.calldata 36 < 2 ^ 64) {off len : Nat}
    (hoff : cw ctx.calldata 68 = off) (hlen : cw ctx.calldata (off + 4) = len) (h32 : off < 2 ^ 32)
    (hin : off + 36 + len ≤ cds) (hM : len ≤ kMaxLeaf) (G : Nat → UInt8) :
    EvmHoare zku1Prog.fns ctx zku1Prog.fns.size 0 (Line w G []) (fun _ => False)
      (ViewExit (hashLeaf (.keccak 32) (cw ctx.calldata 4) (cw ctx.calldata 36)
        (ctx.calldata.sliceD (off + 36) len 0)) w) (Zku1.kPay hKLeaf) := by
  have hR := viewExit_haltOk (hashLeaf (.keccak 32) (cw ctx.calldata 4) (cw ctx.calldata 36)
    (ctx.calldata.sliceD (off + 36) len 0)) w
  have hl : len < 2 ^ 256 := hlen ▸ cw_lt _ _
  have out : rd (leafMem ctx.calldata (baMem off len 384 416 (tiMem ctx.calldata G))) 32 32 =
      hashLeaf (.keccak 32) (cw ctx.calldata 4) (cw ctx.calldata 36)
        (ctx.calldata.sliceD (off + 36) len 0) :=
    leaf_hash _ _ (by rw [ba_apart _ (by omega) (by omega) (by omega), ti_v128])
      (by rw [ba_apart _ (by omega) (by omega) (by omega), ti_v224]) (ba_pv _ (by omega))
      (ba_lv _ hl (by omega)) h4 h36 (by omega)
  exact hoare_seq (fee_line hR hc G) (hoare_seq (min_line hR hc 100 (by decide) h100 G)
    (hoare_seq (ti_line hR hc h4 h36 G) (hoare_seq (ba_leaf hR hc hoff hlen h32 hin hM hcdsl _)
    (hoare_seq (krun_line hR hc (leaf_run 0 cds _ _)) (ret_line hc (by decide) out)))))

end Leaf

theorem sel_ne {a b : String} (h : (abiSelector32 a).toNat ≠ (abiSelector32 b).toNat) :
    selVal a ≠ selVal b := by
  intro e
  have := congrArg U256.toNat e
  rw [selVal_eq, selVal_eq, U256.toNat_toU256_of_lt
      (Nat.lt_of_lt_of_le (abiSelector32 a).toNat_lt (by decide)),
    U256.toNat_toU256_of_lt (Nat.lt_of_lt_of_le (abiSelector32 b).toNat_lt (by decide))] at this
  exact h this

set_option maxRecDepth 100000 in
theorem sels_distinct :
    [(abiSelector32 "binHashNode(uint256,uint256,uint256,bytes32,bytes32)").toNat,
      (abiSelector32 "binHashLeaf(uint256,uint256,bytes)").toNat,
      (abiSelector32 "binPathRoot(uint256,uint256,bytes,bytes)").toNat,
      (abiSelector32 "binVerifyPath(uint256,uint256,bytes,bytes,bytes32)").toNat].Nodup := by
  decide

theorem leaf_route : ∃ L fb, zku1Prog.main = EvmDsl.selectorDispatch L fb ∧
    firstMatch (selVal "binHashLeaf(uint256,uint256,bytes)") L = some (Zku1.kPay hKLeaf) := by
  refine ⟨_, _, rfl, ?_⟩
  have d := sels_distinct
  simp only [List.nodup_cons, List.mem_cons, not_or] at d
  unfold firstMatch
  rw [ite_eq_right (sel_ne d.1.1)]
  unfold firstMatch
  exact ite_eq_left rfl

theorem abiEnc_one (a b : Nat) (d : Bytes) :
    Zku1.abiEnc [a, b] [Zku1.bytesArgOf d] =
      Zku1.w32 a ++ Zku1.w32 b ++ Zku1.w32 96 ++ Zku1.w32 d.length ++ Zku1.pad32 d := by
  simp [Zku1.abiEnc, Zku1.bytesArgOf]

theorem pad32_length (d : Bytes) : (Zku1.pad32 d).length = d.length + (32 - d.length % 32) % 32 := by
  simp [Zku1.pad32]

/-- `binHashLeaf`'s call data: the selector and the canonical ABI encoding of `(tree, index, leaf)`. -/
def leafCall (tree idx : Nat) (leaf : Bytes) : Bytes :=
  Zku1.sel "binHashLeaf(uint256,uint256,bytes)" ++ Zku1.abiEnc [tree, idx] [Zku1.bytesArgOf leaf]

/-- **`binHashLeaf` of the emitted bytecode, on every input.** Run the bytes `EvmProg.compile`
returns for `zku1Prog` in Jaune from `pc = 0` with an empty stack and any memory, gas and world, on
the canonical ABI call data of `binHashLeaf(tree, index, leaf)` with zero value. The frame either
halts exceptionally (out of gas, a stack limit) or returns exactly `hashLeaf (.keccak 32) tree index
leaf`, the binary system's Keccak Merkle leaf at 32-byte digests (domain `0x1A`, level `0`, the
leaf bytes as the payload), with the world unchanged; it never reverts. The caller's call data
discharges every hypothesis: tree and index below `2^64`, a leaf of at most `kMaxLeaf` bytes, no
value. -/
theorem binHashLeaf_call (code : ByteArray) (hComp : zku1Prog.compile = .ok code)
    (ctx : CallContext) (hCode : ctx.code = code) (tree idx : Nat) (leaf : Bytes)
    (ht : tree < 2 ^ 64) (hi : idx < 2 ^ 64) (hL : leaf.length ≤ kMaxLeaf)
    (hcd : ctx.calldata = leafCall tree idx leaf) (hval : ctx.value = 0)
    (s : Frame.State) (hEmpty : s.machine.stack = []) :
    ViewExit (hashLeaf (.keccak 32) tree idx leaf) s.world (Frame.run ⟨0, ctx, s⟩) := by
  have hL' : leaf.length ≤ 2048 := hL
  have hcd' : ctx.calldata = Zku1.sel "binHashLeaf(uint256,uint256,bytes)" ++ (Zku1.w32 tree ++
      (Zku1.w32 idx ++ (Zku1.w32 96 ++ (Zku1.w32 leaf.length ++ Zku1.pad32 leaf)))) := by
    rw [hcd, leafCall, abiEnc_one]; simp only [List.append_assoc]
  have hpad := pad32_length leaf
  have hlen : ctx.calldata.length = 132 + (Zku1.pad32 leaf).length := by
    simp [hcd', sel_length, w32_length]; omega
  have hc : CtxVals ctx 0 ctx.calldata.length := ⟨by rw [hval]; try rfl, Nat.mod_eq_of_lt (by omega)⟩
  have e4 : ctx.calldata.sliceD 4 32 0 = Zku1.w32 tree := by
    rw [hcd', slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e36 : ctx.calldata.sliceD 36 32 0 = Zku1.w32 idx := by
    rw [hcd', slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e68 : ctx.calldata.sliceD 68 32 0 = Zku1.w32 96 := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e100 : ctx.calldata.sliceD (96 + 4) 32 0 = Zku1.w32 leaf.length := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e132 : ctx.calldata.sliceD (96 + 36) leaf.length 0 = leaf := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, Zku1.pad32, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have c4 : cw ctx.calldata 4 = tree := by rw [cw, e4, toNat_w32 (by omega)]
  have c36 : cw ctx.calldata 36 = idx := by rw [cw, e36, toNat_w32 (by omega)]
  have c68 : cw ctx.calldata 68 = 96 := by rw [cw, e68, toNat_w32 (by decide)]
  have c100 : cw ctx.calldata (96 + 4) = leaf.length := by rw [cw, e100, toNat_w32 (by omega)]
  have body := leaf_body (w := s.world) hc (by omega) (by omega) (by rw [c4]; exact ht)
    (by rw [c36]; exact hi) c68 c100 (by decide) (by omega) hL
  rw [c4, c36, e132] at body
  refine Tactics.hoare_to_jaune_run hComp hCode viewExit_obs (fun _ f => f.elim)
    (main_line (viewExit_haltOk _ _) hc leaf_route (by omega) ?_ body) s hEmpty ⟨rfl, hEmpty⟩
  rw [hcd']
  exact selector_of _ _ (by simp [w32_length]; omega)

#assert_std_axioms binHashLeaf_call

/-! ## The single-leaf climb -/

open Dsig.Spine.BinPcsVerify (climbOne climb climbAll rootFromOpening increasing)

/-- One level of the bytecode's climb: the node at level `k + 1` over `c` and the `k`-th sibling,
`c` on the side bit `k` of `idx` names. -/
def cstep (tree idx : Nat) (sib : Nat → Bytes) (k : Nat) (c : Bytes) : Bytes :=
  if (idx >>> k) % 2 = 0 then hashNode (.keccak 32) tree (k + 1) (idx >>> (k + 1)) c (sib k)
  else hashNode (.keccak 32) tree (k + 1) (idx >>> (k + 1)) (sib k) c

/-- `k` levels of the climb from `d`. -/
def climbTo (tree idx : Nat) (sib : Nat → Bytes) : Nat → Bytes → Bytes
  | 0, d => d
  | k + 1, d => cstep tree idx sib k (climbTo tree idx sib k d)

theorem climbTo_congr (tree idx : Nat) {sib sib' : Nat → Bytes} (d : Bytes) :
    ∀ k, (∀ j, j < k → sib j = sib' j) → climbTo tree idx sib k d = climbTo tree idx sib' k d
  | 0, _ => rfl
  | k + 1, h => by
    simp only [climbTo, cstep]
    rw [climbTo_congr tree idx d k (fun j hj => h j (by omega)), h k (by omega)]

theorem climbAll_one (tree idx : Nat) (sib : Nat → Bytes) (d : Bytes) :
    ∀ rem k, idx >>> k < 2 ^ rem →
      ∃ m, climbAll (.keccak 32) tree rem (k + 1) [(2 ^ rem + (idx >>> k), climbTo tree idx sib k d)]
        ((List.range rem).map fun j => sib (k + j)) =
        some ([(m, climbTo tree idx sib (k + rem) d)], [])
  | 0, k, _ => ⟨_, rfl⟩
  | rem + 1, k, h => by
    have hsh : idx >>> (k + 1) = (idx >>> k) / 2 := by
      rw [Nat.shiftRight_succ]
    have h2 := Nat.pow_succ 2 rem
    have h' : idx >>> (k + 1) < 2 ^ rem := by
      rw [hsh]; generalize 2 ^ rem = P at *; generalize 2 ^ (rem + 1) = Q at *; omega
    obtain ⟨m, hm⟩ := climbAll_one tree idx sib d rem (k + 1) h'
    refine ⟨m, ?_⟩
    have hp : (2 ^ (rem + 1) + (idx >>> k)) / 2 = 2 ^ rem + (idx >>> (k + 1)) := by
      rw [hsh, h2]; generalize 2 ^ rem = P; omega
    have hpar : (2 ^ (rem + 1) + (idx >>> k)) % 2 = (idx >>> k) % 2 := by
      rw [h2]; generalize 2 ^ rem = P; omega
    have hsub : 2 ^ rem + (idx >>> (k + 1)) - 2 ^ rem = idx >>> (k + 1) :=
      Nat.add_sub_cancel_left _ _
    have hl : (List.range (rem + 1)).map (fun j => sib (k + j)) =
        sib k :: (List.range rem).map (fun j => sib (k + 1 + j)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [Nat.add_comm j 1, Nat.add_assoc]
    rw [hl, show k + (rem + 1) = k + 1 + rem by omega]
    simp only [climbAll, climb, climbOne, Option.map_some]
    rw [hp, hsub, hpar]
    have e : climbTo tree idx sib (k + 1) d = (if (idx >>> k) % 2 == 0 then
        hashNode (.keccak 32) tree (k + 1) (idx >>> (k + 1)) (climbTo tree idx sib k d) (sib k)
      else hashNode (.keccak 32) tree (k + 1) (idx >>> (k + 1)) (sib k) (climbTo tree idx sib k d)) := by
      simp only [climbTo, cstep]
      by_cases hb : (idx >>> k) % 2 = 0 <;> simp [hb]
    rw [← e, show k + 1 + 1 = k + 2 from rfl] at *
    exact hm

/-- **The single-leaf opening is the bit-by-bit climb.** For a tree of height `h < 64`, a leaf
index below `2^h` and `h` siblings, `rootFromOpening (.keccak 32)` of the one leaf `(idx, d)`
returns `climbTo` of `h` levels: at level `k + 1` the node `idx >>> (k + 1)` over the current digest
and sibling `k`, on the side bit `k` of `idx` names. -/
theorem rootFromOpening_one (tree h idx : Nat) (d : Bytes) (sib : Nat → Bytes) (hh : h < 64)
    (hi : idx < 2 ^ h) :
    rootFromOpening (.keccak 32) tree h [(idx, d)] ((List.range h).map sib) =
      some (climbTo tree idx sib h d) := by
  unfold rootFromOpening
  simp only [List.isEmpty_cons, List.map_cons, List.map_nil, increasing, Bool.not_true,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : h = 0
  · subst h0
    have : idx = 0 := by simpa using hi
    subst this
    simp [climbTo]
  · simp only [h0, ↓reduceIte]
    have hs : idx >>> h = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hi
    simp only [List.getLast?_singleton, Option.map_some, Option.getD_some, hs, ne_eq,
      not_true_eq_false, or_false, show ¬ 64 ≤ h by omega, ↓reduceIte]
    obtain ⟨m, hm⟩ := climbAll_one tree idx sib d h 0 (by simpa using hi)
    simp only [Nat.shiftRight_zero, Nat.zero_add] at hm
    rw [show (List.map (fun j => sib j) (List.range h)) = (List.range h).map sib from rfl] at hm
    rw [show climbTo tree idx sib 0 d = d from rfl] at hm
    rw [hm]
    rfl

/-! ## `fn 12`: the climb loop -/

def cs1 (G : Nat → UInt8) : Nat → UInt8 := upd G 160 (word ((val G 256 + 1) % 2 ^ 256))
def cs2 (G : Nat → UInt8) : Nat → UInt8 := upd G 192 (word (val G 224 >>> val G 160))
def cs3 (cd : Bytes) (G : Nat → UInt8) : Nat → UInt8 :=
  upd G 96 (word (cw cd ((val G 320 + (val G 256 <<< 5) % 2 ^ 256) % 2 ^ 256)))
def cs4 (G : Nat → UInt8) : Nat → UInt8 :=
  upd G 352 (word ((((val G 224 >>> val G 256) &&& 1) * (val G 32 ^^^ val G 96)) % 2 ^ 256))
def cs5 (G : Nat → UInt8) : Nat → UInt8 := upd G 64 (word (val G 32 ^^^ val G 352))
def cs6 (G : Nat → UInt8) : Nat → UInt8 := upd G 96 (word (val G 96 ^^^ val G 352))
def cs8 (G : Nat → UInt8) : Nat → UInt8 := upd G 256 (word (val G 160))

/-- Memory after one pass of `fKClimb`'s loop body. -/
def climbStep (cd : Bytes) (G : Nat → UInt8) : Nat → UInt8 :=
  cs8 (knodeMem (cs6 (cs5 (cs4 (cs3 cd (cs2 (cs1 G)))))))

/-- Memory after `kI := 0` and `i` passes of the loop body. -/
def climbMem (cd : Bytes) (F : Nat → UInt8) (i : Nat) : Nat → UInt8 :=
  Nat.repeat (climbStep cd) i (upd F 256 (word 0))

theorem climbMem_succ (cd : Bytes) (F : Nat → UInt8) (i : Nat) :
    climbMem cd F (i + 1) = climbStep cd (climbMem cd F i) := rfl

theorem fn12_lt : 12 < zku1Prog.fns.size := by decide

theorem fn12 : zku1Prog.fns[12]? = some fKClimb := rfl

theorem knode_apart (G : Nat → UInt8) {a : Nat} (h1 : a + 32 ≤ 32 ∨ 64 ≤ a) (h2 : a + 32 ≤ 448) :
    val (knodeMem G) a = val G a := by
  simp only [knodeMem]
  rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega),
    val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega)]

section Climb
variable {ctx : CallContext} {R : Except Fault Frame.Exit → Prop} {w : World}

theorem body_line (hR : HaltOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) {hidden : Nat}
    (G : Nat → UInt8) :
    EvmHoare zku1Prog.fns ctx 12 hidden (Line w G []) (Line w (climbStep ctx.calldata G) []) R
      (EvmDsl.seqList [
        Zku1.ksw kLVL (EvmDsl.eAdd (Zku1.kld kI) (EvmDsl.pushNat 1)),
        Zku1.ksw kPIDX (EvmDsl.eShr (Zku1.kld kIDX) (Zku1.kld kLVL)),
        Zku1.ksw kR (Zku1.kcd (EvmDsl.eAdd (Zku1.kld kPTR) (EvmDsl.eShl (Zku1.kld kI) (EvmDsl.pushNat 5)))),
        Zku1.ksw kA (EvmDsl.eMul (EvmDsl.eAnd (EvmDsl.eShr (Zku1.kld kIDX) (Zku1.kld kI)) (EvmDsl.pushNat 1))
          (EvmDsl.eXor (Zku1.kld kCUR) (Zku1.kld kR))),
        Zku1.ksw kL (EvmDsl.eXor (Zku1.kld kCUR) (Zku1.kld kA)),
        Zku1.ksw kR (EvmDsl.eXor (Zku1.kld kR) (Zku1.kld kA)),
        .callFn Zku1.fnKNode,
        Zku1.ksw kI (Zku1.kld kLVL)]) := by
  let cd := ctx.calldata
  exact hoare_seq (krun_line hR hc (show krun cv cds cd _ (G, []) = some (cs1 G, []) from rfl))
    (hoare_seq (krun_line hR hc (show krun cv cds cd _ (cs1 G, []) = some (cs2 (cs1 G), []) from rfl))
    (hoare_seq (krun_line hR hc (show krun cv cds cd _ (cs2 (cs1 G), []) =
      some (cs3 cd (cs2 (cs1 G)), []) from rfl))
    (hoare_seq (krun_line hR hc (show krun cv cds cd _ (cs3 cd (cs2 (cs1 G)), []) =
      some (cs4 (cs3 cd (cs2 (cs1 G))), []) from rfl))
    (hoare_seq (krun_line hR hc (show krun cv cds cd _ (cs4 (cs3 cd (cs2 (cs1 G))), []) =
      some (cs5 (cs4 (cs3 cd (cs2 (cs1 G)))), []) from rfl))
    (hoare_seq (krun_line hR hc (show krun cv cds cd _ (cs5 (cs4 (cs3 cd (cs2 (cs1 G)))), []) =
      some (cs6 (cs5 (cs4 (cs3 cd (cs2 (cs1 G))))), []) from rfl))
    (hoare_seq (call_knode fn10 hR hc (by decide) _)
    (krun_line hR hc (show krun cv cds cd _ (knodeMem (cs6 (cs5 (cs4 (cs3 cd (cs2 (cs1 G)))))), []) =
      some (climbStep cd G, []) from rfl))))))))

/-- The loop's counter and bound: after `i ≤ n` passes, `kI` holds `i` and `kN` still `n`. -/
theorem climbMem_count (cd : Bytes) (F : Nat → UInt8) {n : Nat} (hn : val F 288 = n)
    (hn' : n < 2 ^ 255) : ∀ i, i ≤ n → val (climbMem cd F i) 256 = i ∧ val (climbMem cd F i) 288 = n
  | 0, _ => by
    refine ⟨val_upd_same _ _ (by decide), ?_⟩
    show val (upd F 256 (word 0)) 288 = n
    rw [val_upd_apart _ _ (word_length _) (by omega), hn]
  | i + 1, hi => by
    obtain ⟨h1, h2⟩ := climbMem_count cd F hn hn' i (by omega)
    rw [climbMem_succ]
    generalize climbMem cd F i = G at h1 h2
    refine ⟨?_, ?_⟩
    · rw [climbStep, cs8, val_upd_same _ _ (val_lt _ _), knode_apart _ (by omega) (by omega), cs6,
        val_upd_apart _ _ (word_length _) (by omega), cs5, val_upd_apart _ _ (word_length _) (by omega),
        cs4, val_upd_apart _ _ (word_length _) (by omega), cs3, val_upd_apart _ _ (word_length _) (by omega),
        cs2, val_upd_apart _ _ (word_length _) (by omega), cs1, val_upd_same _ _ (Nat.mod_lt _ (by decide)),
        h1, Nat.mod_eq_of_lt (by omega)]
    · rw [climbStep, cs8, val_upd_apart _ _ (word_length _) (by omega), knode_apart _ (by omega) (by omega),
        cs6, val_upd_apart _ _ (word_length _) (by omega), cs5, val_upd_apart _ _ (word_length _) (by omega),
        cs4, val_upd_apart _ _ (word_length _) (by omega), cs3, val_upd_apart _ _ (word_length _) (by omega),
        cs2, val_upd_apart _ _ (word_length _) (by omega), cs1, val_upd_apart _ _ (word_length _) (by omega), h2]

/-- **`fn 12`**: from `kI` anything and `kN = n`, the loop runs `n` passes. -/
theorem kclimb_line (hR : HaltOk R) (hE : ∀ e, R (.error e)) {cv cds : Nat}
    (hc : CtxVals ctx cv cds) {hidden : Nat} (F : Nat → UInt8) {n : Nat} (hn : val F 288 = n)
    (hn' : n < 2 ^ 255) :
    EvmHoare zku1Prog.fns ctx 12 hidden (Line w F []) (Line w (climbMem ctx.calldata F n) []) R
      fKClimb.body := by
  let cd := ctx.calldata
  have cnt := climbMem_count cd F hn hn'
  have init : krun cv cds cd (Zku1.ksw kI (EvmDsl.pushNat 0)) (F, []) =
      some (climbMem cd F 0, []) := rfl
  have cond : ∀ G, krun cv cds cd (EvmDsl.eLt (Zku1.kld kI) (Zku1.kld kN)) (G, []) =
      some (G, [if val G 256 < val G 288 then 1 else 0]) := fun _ => rfl
  refine hoare_seq (Tactics.hoare_weaken (fun _ h => h) (fun s h => (⟨0, Nat.zero_le _, h⟩ :
    ∃ i, i ≤ n ∧ Line w (climbMem cd F i) [] s)) (fun _ h => h) (krun_line hR hc init)) ?_
  refine hoare_while hR hE (Ib := fun s => ∃ i, i < n ∧ Line w (climbMem cd F i) [] s)
    (fun s t ⟨i, hi, hs⟩ k e => ⟨i, hi, line_stable _ _ _ s t hs k e⟩) ?_ ?_
  · intro s ⟨i, hi, hs⟩
    have h := (krun_sound (fns := zku1Prog.fns) (rank := 12) (hidden := hidden) (w := w) hR hc _
      (cond (climbMem cd F i))) s hs
    revert h
    cases evalStmt zku1Prog.fns ctx 12 (EvmDsl.eLt (Zku1.kld kI) (Zku1.kld kN)) hidden s with
    | halt o => exact id
    | cont t =>
      intro ht
      rw [(cnt i hi).1, (cnt i hi).2] at ht
      exact branch_line (fun hne u hu => ⟨i, by simpa using hne, hu⟩)
        (fun h0 u hu => by
          have : i = n := by by_cases hlt : i < n <;> simp_all <;> omega
          subst this; exact hu) ht
  · intro s ⟨i, hi, hs⟩
    have h := (body_line (hidden := hidden) (w := w) hR hc (climbMem cd F i)) s hs
    revert h
    cases evalStmt zku1Prog.fns ctx 12 _ hidden s with
    | halt o => exact id
    | cont t => intro ht; exact ⟨i + 1, hi, by rw [climbMem_succ]; exact ht⟩

/-- A call of `fn 12`. -/
theorem call_kclimb (hR : HaltOk R) (hE : ∀ e, R (.error e)) {cv cds : Nat}
    (hc : CtxVals ctx cv cds) {rank hidden : Nat} (hrank : 12 < rank) (F : Nat → UInt8) {n : Nat}
    (hn : val F 288 = n) (hn' : n < 2 ^ 255) :
    EvmHoare zku1Prog.fns ctx rank hidden (Line w F []) (Line w (climbMem ctx.calldata F n) []) R
      (.callFn Zku1.fnKClimb) :=
  hoare_callFn hR hrank fn12 fun _ => kclimb_line hR hE hc F hn hn'

end Climb

theorem cs1_ap (G : Nat → UInt8) {b : Nat} (h : b + 32 ≤ 160 ∨ 192 ≤ b) : val (cs1 G) b = val G b :=
  val_upd_apart _ _ (word_length _) h
theorem cs2_ap (G : Nat → UInt8) {b : Nat} (h : b + 32 ≤ 192 ∨ 224 ≤ b) : val (cs2 G) b = val G b :=
  val_upd_apart _ _ (word_length _) h
theorem cs3_ap (cd : Bytes) (G : Nat → UInt8) {b : Nat} (h : b + 32 ≤ 96 ∨ 128 ≤ b) :
    val (cs3 cd G) b = val G b :=
  val_upd_apart _ _ (word_length _) h
theorem cs4_ap (G : Nat → UInt8) {b : Nat} (h : b + 32 ≤ 352 ∨ 384 ≤ b) : val (cs4 G) b = val G b :=
  val_upd_apart _ _ (word_length _) h
theorem cs5_ap (G : Nat → UInt8) {b : Nat} (h : b + 32 ≤ 64 ∨ 96 ≤ b) : val (cs5 G) b = val G b :=
  val_upd_apart _ _ (word_length _) h
theorem cs6_ap (G : Nat → UInt8) {b : Nat} (h : b + 32 ≤ 96 ∨ 128 ≤ b) : val (cs6 G) b = val G b :=
  val_upd_apart _ _ (word_length _) h
theorem cs8_ap (G : Nat → UInt8) {b : Nat} (h : b + 32 ≤ 256 ∨ 288 ≤ b) : val (cs8 G) b = val G b :=
  val_upd_apart _ _ (word_length _) h

theorem xor_lt {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : a ^^^ b < 2 ^ 256 :=
  Nat.xor_lt_two_pow ha hb

/-- **One pass of the loop body is one level of the climb**, and keeps the tree, index and
sibling pointer words. -/
theorem climbStep_spec (cd : Bytes) (G : Nat → UInt8) {i tree idx ptr : Nat} (hI : val G 256 = i)
    (hx : val G 224 = idx) (ht : val G 128 = tree) (hp : val G 320 = ptr) (hx' : idx < 2 ^ 64)
    (ht' : tree < 2 ^ 64) (hi' : i + 1 < 2 ^ 64) (hp' : ptr + 32 * i < 2 ^ 256) :
    rd (climbStep cd G) 32 32 = cstep tree idx (fun j => cd.sliceD (ptr + 32 * j) 32 0) i (rd G 32 32) ∧
      val (climbStep cd G) 224 = idx ∧ val (climbStep cd G) 128 = tree ∧
      val (climbStep cd G) 320 = ptr := by
  have pres : ∀ b, (b = 224 ∨ b = 128 ∨ b = 320) → val (climbStep cd G) b = val G b := by
    intro b hb
    rcases hb with rfl | rfl | rfl <;>
      simp (disch := omega) only [climbStep, cs8_ap, knode_apart, cs6_ap, cs5_ap, cs4_ap, cs3_ap,
        cs2_ap, cs1_ap]
  refine ⟨?_, by rw [pres _ (by omega), hx], by rw [pres _ (by omega), ht], by rw [pres _ (by omega), hp]⟩
  have hcur := val_lt G 32
  have e1 : val (cs1 G) 160 = i + 1 := by
    rw [cs1, val_upd_same _ _ (Nat.mod_lt _ (by decide)), hI, Nat.mod_eq_of_lt (by omega)]
  have e2 : val (cs2 (cs1 G)) 192 = idx >>> (i + 1) := by
    rw [cs2, val_upd_same _ _ (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (val_lt _ _)), e1,
      cs1_ap _ (by omega), hx]
  have e3 : val (cs3 cd (cs2 (cs1 G))) 96 = cw cd (ptr + 32 * i) := by
    rw [cs3, val_upd_same _ _ (cw_lt _ _)]
    simp (disch := omega) only [cs2_ap, cs1_ap]
    rw [hp, hI, Nat.shiftLeft_eq]
    congr 1
    omega
  let A := (((idx >>> i) &&& 1) * (val G 32 ^^^ cw cd (ptr + 32 * i))) % 2 ^ 256
  have e4 : val (cs4 (cs3 cd (cs2 (cs1 G)))) 352 = A := by
    rw [cs4, val_upd_same _ _ (Nat.mod_lt _ (by decide)), e3]
    simp (disch := omega) only [cs3_ap, cs2_ap, cs1_ap]
    rw [hx, hI]
  have e5 : val (cs5 (cs4 (cs3 cd (cs2 (cs1 G))))) 64 = val G 32 ^^^ A := by
    rw [cs5, val_upd_same _ _ (xor_lt (val_lt _ _) (val_lt _ _)), e4]
    simp (disch := omega) only [cs4_ap, cs3_ap, cs2_ap, cs1_ap]
  have e6 : val (cs6 (cs5 (cs4 (cs3 cd (cs2 (cs1 G)))))) 96 = cw cd (ptr + 32 * i) ^^^ A := by
    rw [cs6, val_upd_same _ _ (xor_lt (val_lt _ _) (val_lt _ _)), cs5_ap _ (by omega),
      cs5_ap _ (by omega), e4, cs4_ap _ (by omega), e3]
  have r64 : rd (cs6 (cs5 (cs4 (cs3 cd (cs2 (cs1 G)))))) 64 32 = word (val G 32 ^^^ A) := by
    rw [← e5, cs6, rd_upd_apart _ _ _ _ _ (by rw [word_length]; omega)]
    exact (word_toNat (rd_length _ _ _)).symm
  have r96 : rd (cs6 (cs5 (cs4 (cs3 cd (cs2 (cs1 G)))))) 96 32 = word (cw cd (ptr + 32 * i) ^^^ A) := by
    rw [← e6]
    exact (word_toNat (rd_length _ _ _)).symm
  have k128 : val (cs6 (cs5 (cs4 (cs3 cd (cs2 (cs1 G)))))) 128 = tree := by
    simp (disch := omega) only [cs6_ap, cs5_ap, cs4_ap, cs3_ap, cs2_ap, cs1_ap]; exact ht
  have k160 : val (cs6 (cs5 (cs4 (cs3 cd (cs2 (cs1 G)))))) 160 = i + 1 := by
    simp (disch := omega) only [cs6_ap, cs5_ap, cs4_ap, cs3_ap, cs2_ap]; exact e1
  have k192 : val (cs6 (cs5 (cs4 (cs3 cd (cs2 (cs1 G)))))) 192 = idx >>> (i + 1) := by
    simp (disch := omega) only [cs6_ap, cs5_ap, cs4_ap, cs3_ap]; exact e2
  have hsh : idx >>> (i + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx'
  rw [climbStep, cs8, rd_upd_apart _ _ _ _ _ (by rw [word_length]; omega),
    knode_hash _ k128 k160 k192 ht' hi' hsh, r64, r96, cstep]
  have wc : word (val G 32) = rd G 32 32 := word_toNat (rd_length _ _ _)
  have ws : word (cw cd (ptr + 32 * i)) = cd.sliceD (ptr + 32 * i) 32 0 := word_cw _ _
  have hA : A = (if (idx >>> i) % 2 = 0 then 0 else val G 32 ^^^ cw cd (ptr + 32 * i)) := by
    show (((idx >>> i) &&& 1) * _) % 2 ^ 256 = _
    rw [Nat.and_one_is_mod]
    by_cases hb : (idx >>> i) % 2 = 0
    · rw [hb, ite_eq_left rfl, Nat.zero_mul, Nat.zero_mod]
    · rw [show (idx >>> i) % 2 = 1 by omega, ite_eq_right (by decide), Nat.one_mul,
        Nat.mod_eq_of_lt (xor_lt (val_lt _ _) (cw_lt _ _))]
  rw [hA]
  by_cases hb : (idx >>> i) % 2 = 0
  · simp only [hb, ↓reduceIte, Nat.xor_zero, wc, ws]
  · simp only [hb, ↓reduceIte]
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_comm (val G 32), ← Nat.xor_assoc,
      Nat.xor_self, Nat.zero_xor, wc, ws]

/-- **`n` passes are `n` levels of the climb** from the digest at `kCUR`, with the siblings the
32-byte call-data words from `kPTR`. -/
theorem climbMem_spec (cd : Bytes) (F : Nat → UInt8) {n tree idx ptr : Nat} (hn : val F 288 = n)
    (hx : val F 224 = idx) (ht : val F 128 = tree) (hp : val F 320 = ptr) (hx' : idx < 2 ^ 64)
    (ht' : tree < 2 ^ 64) (hn' : n < 2 ^ 63) (hp' : ptr + 32 * n < 2 ^ 256) :
    ∀ i, i ≤ n → rd (climbMem cd F i) 32 32 =
        climbTo tree idx (fun j => cd.sliceD (ptr + 32 * j) 32 0) i (rd F 32 32) ∧
      val (climbMem cd F i) 224 = idx ∧ val (climbMem cd F i) 128 = tree ∧
      val (climbMem cd F i) 320 = ptr
  | 0, _ => by
    show rd (upd F 256 (word 0)) 32 32 = rd F 32 32 ∧ val (upd F 256 (word 0)) 224 = idx ∧
      val (upd F 256 (word 0)) 128 = tree ∧ val (upd F 256 (word 0)) 320 = ptr
    rw [rd_upd_apart _ _ _ _ _ (by rw [word_length]; omega), val_upd_apart _ _ (word_length _) (by omega),
      val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega)]
    exact ⟨rfl, hx, ht, hp⟩
  | i + 1, hi => by
    obtain ⟨r, a, b, c⟩ := climbMem_spec cd F hn hx ht hp hx' ht' hn' hp' i (by omega)
    have cnt := (climbMem_count cd F hn (by omega) i (by omega)).1
    obtain ⟨r', a', b', c'⟩ := climbStep_spec cd (climbMem cd F i) cnt a b c hx' ht' (by omega)
      (by have : 32 * i ≤ 32 * n := Nat.mul_le_mul_left _ (by omega); omega)
    rw [climbMem_succ]
    refine ⟨?_, a', b', c'⟩
    rw [r', r]
    rfl

theorem leaf_apart (cd : Bytes) (F : Nat → UInt8) {a : Nat} (h1 : a + 32 ≤ 32 ∨ 64 ≤ a)
    (h2 : a + 32 ≤ 448) : val (leafMem cd F) a = val F a := by
  simp only [leafMem]
  rw [val_upd_apart _ _ (word_length _) (by omega), val, rd_upd_apart _ _ _ _ _ (by omega)]
  exact val_upd_apart _ _ (word_length _) (by omega)

/-- Memory after `kPathRoot`. -/
def pathMem (cd : Bytes) (G : Nat → UInt8) (off1 lenL off2 lenP : Nat) : Nat → UInt8 :=
  let B := baMem off2 lenP 320 288 (baMem off1 lenL 384 416 (tiMem cd G))
  let S := upd B 288 (word (val B 288 >>> 5))
  climbMem cd (leafMem cd S) (val S 288)

theorem fn_lt : 12 < zku1Prog.fns.size ∧ 10 < zku1Prog.fns.size := by decide

section Path
variable {ctx : CallContext} {R : Except Fault Frame.Exit → Prop} {w : World}

/-- The arguments `kPathRoot` reads, as the call data gives them: tree and index words, the leaf
`bytes` at head word 2 and the sibling `bytes` (`32 h` bytes) at head word 3. -/
structure PathArgs (cd : Bytes) (cds off1 lenL off2 h : Nat) : Prop where
  tree_lt : cw cd 4 < 2 ^ 64
  idx_lt : cw cd 36 < 2 ^ h
  off1_eq : cw cd 68 = off1
  lenL_eq : cw cd (off1 + 4) = lenL
  off1_lt : off1 < 2 ^ 32
  leaf_in : off1 + 36 + lenL ≤ cds
  leaf_max : lenL ≤ kMaxLeaf
  off2_eq : cw cd 100 = off2
  lenP_eq : cw cd (off2 + 4) = 32 * h
  off2_lt : off2 < 2 ^ 32
  path_in : off2 + 36 + 32 * h ≤ cds
  height : h ≤ kMaxPath
  cds_lt : cds < 2 ^ 256

theorem PathArgs.idx64 {cd : Bytes} {cds off1 lenL off2 h : Nat} (a : PathArgs cd cds off1 lenL off2 h) :
    cw cd 36 < 2 ^ 64 :=
  Nat.lt_of_lt_of_le a.idx_lt (Nat.pow_le_pow_right (by decide) (by have := a.height; unfold kMaxPath at this; omega))

theorem path_line (hR : HaltOk R) (hE : ∀ e, R (.error e)) {cv cds : Nat}
    (hc : CtxVals ctx cv cds) {off1 lenL off2 h : Nat} (a : PathArgs ctx.calldata cds off1 lenL off2 h)
    (G : Nat → UInt8) :
    EvmHoare zku1Prog.fns ctx zku1Prog.fns.size 0 (Line w G [])
      (Line w (pathMem ctx.calldata G off1 lenL off2 (32 * h)) []) R Zku1.kPathRoot ∧
    rd (pathMem ctx.calldata G off1 lenL off2 (32 * h)) 32 32 =
      climbTo (cw ctx.calldata 4) (cw ctx.calldata 36)
        (fun j => ctx.calldata.sliceD (off2 + 36 + 32 * j) 32 0) h
        (hashLeaf (.keccak 32) (cw ctx.calldata 4) (cw ctx.calldata 36)
          (ctx.calldata.sliceD (off1 + 36) lenL 0)) := by
  let cd := ctx.calldata
  have hM : h ≤ 56 := a.height
  have hlL : lenL < 2 ^ 256 := a.lenL_eq ▸ cw_lt _ _
  let B1 := baMem off1 lenL 384 416 (tiMem cd G)
  let B := baMem off2 (32 * h) 320 288 B1
  let S := upd B 288 (word (val B 288 >>> 5))
  have vB288 : val B 288 = 32 * h := ba_lv _ (by omega) (by omega)
  have vS288 : val S 288 = h := by
    show val (upd B 288 (word (val B 288 >>> 5))) 288 = h
    rw [val_upd_same _ _ (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (val_lt _ _)), vB288,
      Nat.shiftRight_eq_div_pow]; omega
  have sap : ∀ b, b + 32 ≤ 288 ∨ 320 ≤ b → val S b = val B b := fun b hb =>
    val_upd_apart _ _ (word_length _) hb
  have vS128 : val S 128 = cw cd 4 := by
    rw [sap _ (by omega), ba_apart _ (by omega) (by omega) (by omega),
      ba_apart _ (by omega) (by omega) (by omega), ti_v128]
  have vS224 : val S 224 = cw cd 36 := by
    rw [sap _ (by omega), ba_apart _ (by omega) (by omega) (by omega),
      ba_apart _ (by omega) (by omega) (by omega), ti_v224]
  have vS384 : val S 384 = off1 + 36 := by
    rw [sap _ (by omega), ba_apart _ (by omega) (by omega) (by omega), ba_pv _ (by have := a.off1_lt; omega)]
  have vS416 : val S 416 = lenL := by
    rw [sap _ (by omega), ba_apart _ (by omega) (by omega) (by omega), ba_lv _ hlL (by omega)]
  have vS320 : val S 320 = off2 + 36 := by
    rw [sap _ (by omega), ba_pv _ (by have := a.off2_lt; omega)]
  have hpm : pathMem cd G off1 lenL off2 (32 * h) = climbMem cd (leafMem cd S) h := by
    show climbMem cd (leafMem cd S) (val S 288) = _
    rw [vS288]
  have hleaf := leaf_hash cd S vS128 vS224 vS384 vS416 a.tree_lt a.idx64
    (by have : lenL ≤ 2048 := a.leaf_max; omega)
  refine ⟨?_, ?_⟩
  · rw [hpm]
    have c1 : krun cv cds cd (EvmDsl.eIsZero (EvmDsl.eAnd (Zku1.kld kN) (EvmDsl.pushNat 31))) (B, []) =
        some (B, [if val B 288 &&& 31 = 0 then 1 else 0]) := rfl
    have s1 : krun cv cds cd (Zku1.ksw kN (EvmDsl.eShr (Zku1.kld kN) (EvmDsl.pushNat 5))) (B, []) =
        some (S, []) := rfl
    have c2 : krun cv cds cd (EvmDsl.eIsZero (EvmDsl.eShr (Zku1.kld kIDX) (Zku1.kld kN))) (S, []) =
        some (S, [if val S 224 >>> val S 288 = 0 then 1 else 0]) := rfl
    have n1 : (if val B 288 &&& 31 = 0 then 1 else 0) ≠ 0 := by
      rw [vB288, show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp
    have n2 : (if val S 224 >>> val S 288 = 0 then 1 else 0) ≠ 0 := by
      rw [vS224, vS288, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt a.idx_lt]; decide
    have l288 : val (leafMem cd S) 288 = h := by rw [leaf_apart _ _ (by omega) (by omega), vS288]
    exact hoare_seq (ti_line hR hc a.tree_lt a.idx64 G)
      (hoare_seq (ba_leaf hR hc a.off1_eq a.lenL_eq a.off1_lt a.leaf_in a.leaf_max a.cds_lt _)
      (hoare_seq (ba_path hR hc a.off2_eq a.lenP_eq a.off2_lt a.path_in (show 32 * h ≤ 32 * 56 by omega)
        a.cds_lt _)
      (hoare_seq (kneed_line hR hc c1 n1)
      (hoare_seq (krun_line hR hc s1)
      (hoare_seq (kneed_line hR hc c2 n2)
      (hoare_seq (krun_line hR hc (leaf_run cv cds cd S))
      (call_kclimb hR hE hc fn_lt.1 _ l288 (by omega))))))))
  · rw [hpm, ← hleaf]
    have := climbMem_spec cd (leafMem cd S) (n := h) (tree := cw cd 4) (idx := cw cd 36)
      (ptr := off2 + 36)
      (by rw [leaf_apart _ _ (by omega) (by omega), vS288])
      (by rw [leaf_apart _ _ (by omega) (by omega), vS224])
      (by rw [leaf_apart _ _ (by omega) (by omega), vS128])
      (by rw [leaf_apart _ _ (by omega) (by omega), vS320])
      a.idx64 a.tree_lt (by omega) (by have := a.off2_lt; omega) h (Nat.le_refl _)
    exact this.1

end Path

/-! ## `binPathRoot` and `binVerifyPath` -/

/-- Partial correctness of a call whose handler runs a loop: an exceptional halt, an internal
fault of the evaluator, or a successful return of exactly `out` with the world unchanged. It
excludes a revert. -/
def PathExit (out : Bytes) (w0 : World) : Except Fault Frame.Exit → Prop
  | .ok (.finished o t) => o = out ∧ t.world = w0
  | .ok (.halted _ _) => True
  | .ok (.reverted _ _) => False
  | .error _ => True

theorem pathExit_obs {out : Bytes} {w0 : World} (e₁ e₂ : Except Fault Frame.Exit)
    (h : ExitObsEq e₁ e₂) (h2 : PathExit out w0 e₂) : PathExit out w0 e₁ := by
  rcases e₁ with f₁ | x₁ <;> rcases e₂ with f₂ | x₂
  · trivial
  · cases x₂ <;> exact h.elim
  · cases x₁ <;> exact h.elim
  · cases x₁ <;> cases x₂ <;> first | exact h.elim | skip
    · exact ⟨h.1.trans h2.1, h.2.world.trans h2.2⟩
    · exact h2.elim
    · trivial

theorem view_path {out : Bytes} {w0 : World} (o : Except Fault Frame.Exit) (h : ViewExit out w0 o) :
    PathExit out w0 o := by
  rcases o with f | x
  · trivial
  · cases x <;> first | exact h | exact h.elim | trivial

theorem pathExit_haltOk (out : Bytes) (w0 : World) : HaltOk (PathExit out w0) := fun _ _ => trivial

theorem word_eq_w32 {v : Nat} (h : v < 2 ^ 256) : word v = Zku1.w32 v :=
  toNat_inj (by rw [word_length, w32_length]) (by rw [toNat_word h, toNat_w32 h])

section Handlers
variable {ctx : CallContext} {w : World}

theorem pathroot_body {cds : Nat} (hc : CtxVals ctx 0 cds) (h132 : 132 ≤ cds) {off1 lenL off2 h : Nat}
    (a : PathArgs ctx.calldata cds off1 lenL off2 h) (G : Nat → UInt8) :
    EvmHoare zku1Prog.fns ctx zku1Prog.fns.size 0 (Line w G []) (fun _ => False)
      (PathExit (climbTo (cw ctx.calldata 4) (cw ctx.calldata 36)
        (fun j => ctx.calldata.sliceD (off2 + 36 + 32 * j) 32 0) h
        (hashLeaf (.keccak 32) (cw ctx.calldata 4) (cw ctx.calldata 36)
          (ctx.calldata.sliceD (off1 + 36) lenL 0))) w) (Zku1.kPay hKPathRoot) := by
  have hR := pathExit_haltOk (climbTo (cw ctx.calldata 4) (cw ctx.calldata 36)
        (fun j => ctx.calldata.sliceD (off2 + 36 + 32 * j) 32 0) h
        (hashLeaf (.keccak 32) (cw ctx.calldata 4) (cw ctx.calldata 36)
          (ctx.calldata.sliceD (off1 + 36) lenL 0))) w
  obtain ⟨hp, hrd⟩ := path_line (w := w) hR (fun _ => trivial) hc a G
  exact hoare_seq (fee_line hR hc G) (hoare_seq (min_line hR hc 132 (by decide) h132 G)
    (hoare_seq hp (Tactics.hoare_weaken (fun _ h => h) (fun _ h => h) view_path
      (ret_line hc (by decide) hrd))))

theorem verify_body {cds : Nat} (hc : CtxVals ctx 0 cds) (h164 : 164 ≤ cds) {off1 lenL off2 h : Nat}
    (a : PathArgs ctx.calldata cds off1 lenL off2 h) (G : Nat → UInt8) :
    EvmHoare zku1Prog.fns ctx zku1Prog.fns.size 0 (Line w G []) (fun _ => False)
      (PathExit (Zku1.w32 (if ctx.calldata.sliceD 132 32 0 = climbTo (cw ctx.calldata 4)
          (cw ctx.calldata 36) (fun j => ctx.calldata.sliceD (off2 + 36 + 32 * j) 32 0) h
          (hashLeaf (.keccak 32) (cw ctx.calldata 4) (cw ctx.calldata 36)
            (ctx.calldata.sliceD (off1 + 36) lenL 0)) then 1 else 0)) w)
      (Zku1.kPay hKVerifyPath) := by
  let cd := ctx.calldata
  let root := climbTo (cw cd 4) (cw cd 36) (fun j => cd.sliceD (off2 + 36 + 32 * j) 32 0) h
    (hashLeaf (.keccak 32) (cw cd 4) (cw cd 36) (cd.sliceD (off1 + 36) lenL 0))
  have hR := pathExit_haltOk (Zku1.w32 (if cd.sliceD 132 32 0 = root then 1 else 0)) w
  obtain ⟨hp, hrd⟩ := path_line (w := w) hR (fun _ => trivial) hc a G
  let PM := pathMem cd G off1 lenL off2 (32 * h)
  have s1 : krun 0 cds cd (Zku1.ksw kL (EvmDsl.eEq (Zku1.kld kCUR) (Zku1.kcd (EvmDsl.pushNat 132))))
      (PM, []) = some (upd PM 64 (word (if val PM 32 = cw cd 132 then 1 else 0)), []) := rfl
  have hv : (if val PM 32 = cw cd 132 then 1 else 0) = (if cd.sliceD 132 32 0 = root then 1 else 0) := by
    have hrd' : rd PM 32 32 = root := hrd
    have iff : val PM 32 = cw cd 132 ↔ cd.sliceD 132 32 0 = root := by
      constructor
      · intro e; rw [← hrd']; exact (toNat_inj (by rw [sliceD_length, rd_length]) e.symm)
      · intro e; show Bytes.toNat (rd PM 32 32) = Bytes.toNat (cd.sliceD 132 32 0); rw [e, hrd']
    by_cases e : cd.sliceD 132 32 0 = root
    · simp only [e, iff.mpr e, ↓reduceIte]
    · have ne : ¬ val PM 32 = cw cd 132 := fun e' => e (iff.mp e')
      simp only [e, ne, ↓reduceIte]
  have out : rd (upd PM 64 (word (if val PM 32 = cw cd 132 then 1 else 0))) 64 32 =
      Zku1.w32 (if cd.sliceD 132 32 0 = root then 1 else 0) := by
    rw [rd_upd_word, hv, word_eq_w32 (by split <;> decide)]
  exact hoare_seq (fee_line hR hc G) (hoare_seq (min_line hR hc 164 (by decide) h164 G)
    (hoare_seq hp (hoare_seq (krun_line hR hc s1) (Tactics.hoare_weaken (fun _ h => h) (fun _ h => h)
      view_path (ret_line hc (by decide) out)))))

end Handlers

theorem abiEnc_two (a b : Nat) (d e : Bytes) :
    Zku1.abiEnc [a, b] [Zku1.bytesArgOf d, Zku1.bytesArgOf e] =
      Zku1.w32 a ++ Zku1.w32 b ++ Zku1.w32 128 ++ Zku1.w32 (128 + 32 + (Zku1.pad32 d).length) ++
        Zku1.w32 d.length ++ Zku1.pad32 d ++ Zku1.w32 e.length ++ Zku1.pad32 e := by
  simp [Zku1.abiEnc, Zku1.bytesArgOf]

theorem chunk_slice (path : Bytes) {j o : Nat} (hj : 32 * j + 32 ≤ path.length) (ho : o = 32 * j) :
    (Zku1.pad32 path).sliceD o 32 0 = (path.drop (32 * j)).take 32 := by
  subst ho
  rw [Zku1.pad32, List.sliceD, List.drop_append_of_le_length (by omega),
    List.takeD_eq_take _ (by simp; omega), List.take_append_of_le_length (by simp; omega)]

theorem slice_pad (d C : Bytes) {o n : Nat} (h : d.length = n) (ho : o = 0) :
    (Zku1.pad32 d ++ C).sliceD o n 0 = d := by
  rw [Zku1.pad32, List.append_assoc]; exact slice_head _ _ h ho

theorem pad32_exact {d : Bytes} {h : Nat} (hd : d.length = 32 * h) : (Zku1.pad32 d).length = 32 * h := by
  rw [pad32_length, hd, Nat.mul_mod_right, Nat.sub_zero, Nat.mod_self, Nat.add_zero]

/-- The `h` siblings of a path, 32 bytes each, from the leaf level up. -/
def pathChunks (path : Bytes) (h : Nat) : List Bytes :=
  (List.range h).map fun i => (path.drop (32 * i)).take 32

/-- `binPathRoot`'s call data: the selector and the canonical ABI encoding of
`(tree, index, leaf, path)`. -/
def pathCall (tree idx : Nat) (leaf path : Bytes) : Bytes :=
  Zku1.sel "binPathRoot(uint256,uint256,bytes,bytes)" ++
    Zku1.abiEnc [tree, idx] [Zku1.bytesArgOf leaf, Zku1.bytesArgOf path]

/-- `binVerifyPath`'s call data: the canonical ABI encoding of `(tree, index, leaf, path, root)`,
whose head is `tree, index, leaf offset, path offset, root` (`Zku1.callVerifyPath`). -/
def verifyCall (tree idx : Nat) (leaf path root : Bytes) : Bytes :=
  Zku1.sel "binVerifyPath(uint256,uint256,bytes,bytes,bytes32)" ++ Zku1.w32 tree ++ Zku1.w32 idx ++
    Zku1.w32 160 ++ Zku1.w32 (160 + 32 + (Zku1.pad32 leaf).length) ++ root ++
    Zku1.w32 leaf.length ++ Zku1.pad32 leaf ++ Zku1.w32 path.length ++ Zku1.pad32 path

theorem path_route : ∃ L fb, zku1Prog.main = EvmDsl.selectorDispatch L fb ∧
    firstMatch (selVal "binPathRoot(uint256,uint256,bytes,bytes)") L = some (Zku1.kPay hKPathRoot) := by
  refine ⟨_, _, rfl, ?_⟩
  have d := sels_distinct
  simp only [List.nodup_cons, List.mem_cons, not_or] at d
  unfold firstMatch
  rw [ite_eq_right (sel_ne d.1.2.1)]
  unfold firstMatch
  rw [ite_eq_right (sel_ne d.2.1.1)]
  unfold firstMatch
  exact ite_eq_left rfl

theorem verify_route : ∃ L fb, zku1Prog.main = EvmDsl.selectorDispatch L fb ∧
    firstMatch (selVal "binVerifyPath(uint256,uint256,bytes,bytes,bytes32)") L =
      some (Zku1.kPay hKVerifyPath) := by
  refine ⟨_, _, rfl, ?_⟩
  have d := sels_distinct
  simp only [List.nodup_cons, List.mem_cons, not_or] at d
  unfold firstMatch
  rw [ite_eq_right (sel_ne d.1.2.2.1)]
  unfold firstMatch
  rw [ite_eq_right (sel_ne d.2.1.2.1)]
  unfold firstMatch
  rw [ite_eq_right (sel_ne d.2.2.1.1)]
  unfold firstMatch
  exact ite_eq_left rfl

/-- **`binPathRoot` of the emitted bytecode, on every input.** Run the bytes `EvmProg.compile`
returns for `zku1Prog` in Jaune from `pc = 0` with an empty stack and any memory, gas and world, on
the canonical ABI call data of `binPathRoot(tree, index, leaf, path)` with zero value, where `path`
holds `h` 32-byte siblings from the leaf level up. The single-leaf opening
`rootFromOpening (.keccak 32) tree h [(index, hashLeaf (.keccak 32) tree index leaf)]` of those
siblings is `some root`, and the frame either halts exceptionally (out of gas, a stack limit),
stops on an internal fault of the evaluator (its loop fuel), or returns exactly `root` with the
world unchanged; it never reverts. The caller's call data discharges every hypothesis: tree below
`2^64`, a height of at most `kMaxPath`, an index below `2^h`, a leaf of at most `kMaxLeaf` bytes,
`32 h` path bytes, no value. -/
theorem binPathRoot_call (code : ByteArray) (hComp : zku1Prog.compile = .ok code)
    (ctx : CallContext) (hCode : ctx.code = code) (tree idx : Nat) (leaf path : Bytes) (h : Nat)
    (ht : tree < 2 ^ 64) (hh : h ≤ kMaxPath) (hi : idx < 2 ^ h) (hL : leaf.length ≤ kMaxLeaf)
    (hp : path.length = 32 * h) (hcd : ctx.calldata = pathCall tree idx leaf path)
    (hval : ctx.value = 0) (s : Frame.State) (hEmpty : s.machine.stack = []) :
    ∃ root, rootFromOpening (.keccak 32) tree h [(idx, hashLeaf (.keccak 32) tree idx leaf)]
        (pathChunks path h) = some root ∧ PathExit root s.world (Frame.run ⟨0, ctx, s⟩) := by
  have hL' : leaf.length ≤ 2048 := hL
  have hh' : h ≤ 56 := hh
  have hpP := pad32_exact hp
  have hpL := pad32_length leaf
  have hi' : idx < 2 ^ 64 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
  have hcd' : ctx.calldata = Zku1.sel "binPathRoot(uint256,uint256,bytes,bytes)" ++
      (Zku1.w32 tree ++ (Zku1.w32 idx ++ (Zku1.w32 128 ++
      (Zku1.w32 (128 + 32 + (Zku1.pad32 leaf).length) ++ (Zku1.w32 leaf.length ++
      (Zku1.pad32 leaf ++ (Zku1.w32 path.length ++ Zku1.pad32 path))))))) := by
    rw [hcd, pathCall, abiEnc_two]; simp only [List.append_assoc]
  have hlen : ctx.calldata.length = 196 + (Zku1.pad32 leaf).length + 32 * h := by
    rw [hcd']; simp [sel_length, w32_length, hpP]; omega
  have hc : CtxVals ctx 0 ctx.calldata.length := ⟨by rw [hval]; try rfl, Nat.mod_eq_of_lt (by omega)⟩
  have e4 : ctx.calldata.sliceD 4 32 0 = Zku1.w32 tree := by
    rw [hcd', slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e36 : ctx.calldata.sliceD 36 32 0 = Zku1.w32 idx := by
    rw [hcd', slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e68 : ctx.calldata.sliceD 68 32 0 = Zku1.w32 128 := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e100 : ctx.calldata.sliceD 100 32 0 = Zku1.w32 (128 + 32 + (Zku1.pad32 leaf).length) := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have eLl : ctx.calldata.sliceD (128 + 4) 32 0 = Zku1.w32 leaf.length := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have eLeaf : ctx.calldata.sliceD (128 + 36) leaf.length 0 = leaf := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_pad]
    all_goals (try simp [sel_length, w32_length])
  have ePl : ctx.calldata.sliceD (128 + 32 + (Zku1.pad32 leaf).length + 4) 32 0 =
      Zku1.w32 path.length := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_skip,
      slice_head]
    all_goals (try simp [sel_length, w32_length])
    all_goals omega
  have eSib : ∀ j, j < h → ctx.calldata.sliceD (128 + 32 + (Zku1.pad32 leaf).length + 36 + 32 * j) 32 0 =
      (path.drop (32 * j)).take 32 := by
    intro j hj
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_skip,
      slice_skip, chunk_slice path (j := j)]
    all_goals (try simp [sel_length, w32_length])
    all_goals (try omega)
  have c4 : cw ctx.calldata 4 = tree := by rw [cw, e4, toNat_w32 (by omega)]
  have c36 : cw ctx.calldata 36 = idx := by rw [cw, e36, toNat_w32 (by omega)]
  have hlt : 128 + 32 + (Zku1.pad32 leaf).length < 2 ^ 32 := by omega
  have args : PathArgs ctx.calldata ctx.calldata.length 128 leaf.length
      (128 + 32 + (Zku1.pad32 leaf).length) h :=
    { tree_lt := c4 ▸ ht, idx_lt := c36 ▸ hi,
      off1_eq := by rw [cw, e68, toNat_w32 (by decide)],
      lenL_eq := by rw [cw, eLl, toNat_w32 (by omega)],
      off1_lt := by decide, leaf_in := by omega, leaf_max := hL,
      off2_eq := by rw [cw, e100, toNat_w32 (by omega)],
      lenP_eq := by rw [cw, ePl, toNat_w32 (by omega), hp],
      off2_lt := hlt, path_in := by omega, height := hh, cds_lt := by omega }
  have body := pathroot_body (w := s.world) hc (by omega) args
  rw [c4, c36, eLeaf,
    climbTo_congr tree idx _ h (sib' := fun j => (path.drop (32 * j)).take 32) eSib] at body
  refine ⟨_, rootFromOpening_one tree h idx _ _ (by omega) hi, ?_⟩
  refine Tactics.hoare_to_jaune_run hComp hCode pathExit_obs (fun _ f => f.elim)
    (main_line (pathExit_haltOk _ _) hc path_route (by omega) ?_ body) s hEmpty ⟨rfl, hEmpty⟩
  rw [hcd']
  exact selector_of _ _ (by simp [w32_length]; omega)

#assert_std_axioms binPathRoot_call

/-- **`binVerifyPath` of the emitted bytecode, on every input.** Same setting as
`binPathRoot_call`, on the ABI call data of `binVerifyPath(tree, index, leaf, path, root)` with a
32-byte `root`: the single-leaf opening is `some r`, and the frame either halts exceptionally,
stops on the evaluator's loop fuel, or returns exactly the word `1` when `root = r` and `0`
otherwise, with the world unchanged; it never reverts. The caller's call data discharges every
hypothesis, as for `binPathRoot_call`, and a 32-byte root. -/
theorem binVerifyPath_call (code : ByteArray) (hComp : zku1Prog.compile = .ok code)
    (ctx : CallContext) (hCode : ctx.code = code) (tree idx : Nat) (leaf path root : Bytes) (h : Nat)
    (ht : tree < 2 ^ 64) (hh : h ≤ kMaxPath) (hi : idx < 2 ^ h) (hL : leaf.length ≤ kMaxLeaf)
    (hp : path.length = 32 * h) (hr : root.length = 32)
    (hcd : ctx.calldata = verifyCall tree idx leaf path root)
    (hval : ctx.value = 0) (s : Frame.State) (hEmpty : s.machine.stack = []) :
    ∃ r, rootFromOpening (.keccak 32) tree h [(idx, hashLeaf (.keccak 32) tree idx leaf)]
        (pathChunks path h) = some r ∧
      PathExit (Zku1.w32 (if root = r then 1 else 0)) s.world (Frame.run ⟨0, ctx, s⟩) := by
  have hL' : leaf.length ≤ 2048 := hL
  have hh' : h ≤ 56 := hh
  have hpP := pad32_exact hp
  have hpL := pad32_length leaf
  have hi' : idx < 2 ^ 64 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
  have hcd' : ctx.calldata = Zku1.sel "binVerifyPath(uint256,uint256,bytes,bytes,bytes32)" ++
      (Zku1.w32 tree ++ (Zku1.w32 idx ++ (Zku1.w32 160 ++
      (Zku1.w32 (160 + 32 + (Zku1.pad32 leaf).length) ++ (root ++ (Zku1.w32 leaf.length ++
      (Zku1.pad32 leaf ++ (Zku1.w32 path.length ++ Zku1.pad32 path)))))))) := by
    rw [hcd, verifyCall]; simp only [List.append_assoc]
  have hlen : ctx.calldata.length = 228 + (Zku1.pad32 leaf).length + 32 * h := by
    rw [hcd']; simp [sel_length, w32_length, hpP, hr]; omega
  have hc : CtxVals ctx 0 ctx.calldata.length := ⟨by rw [hval]; try rfl, Nat.mod_eq_of_lt (by omega)⟩
  have e4 : ctx.calldata.sliceD 4 32 0 = Zku1.w32 tree := by
    rw [hcd', slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e36 : ctx.calldata.sliceD 36 32 0 = Zku1.w32 idx := by
    rw [hcd', slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e68 : ctx.calldata.sliceD 68 32 0 = Zku1.w32 160 := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e100 : ctx.calldata.sliceD 100 32 0 = Zku1.w32 (160 + 32 + (Zku1.pad32 leaf).length) := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have eRoot : ctx.calldata.sliceD 132 32 0 = root := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length, hr])
  have eLl : ctx.calldata.sliceD (160 + 4) 32 0 = Zku1.w32 leaf.length := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length, hr])
  have eLeaf : ctx.calldata.sliceD (160 + 36) leaf.length 0 = leaf := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_skip,
      slice_pad]
    all_goals (try simp [sel_length, w32_length, hr])
  have ePl : ctx.calldata.sliceD (160 + 32 + (Zku1.pad32 leaf).length + 4) 32 0 =
      Zku1.w32 path.length := by
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_skip,
      slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length, hr])
    all_goals (try omega)
  have eSib : ∀ j, j < h → ctx.calldata.sliceD (160 + 32 + (Zku1.pad32 leaf).length + 36 + 32 * j) 32 0 =
      (path.drop (32 * j)).take 32 := by
    intro j hj
    rw [hcd', slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_skip, slice_skip,
      slice_skip, slice_skip, chunk_slice path (j := j)]
    all_goals (try simp [sel_length, w32_length, hr])
    all_goals (try omega)
  have c4 : cw ctx.calldata 4 = tree := by rw [cw, e4, toNat_w32 (by omega)]
  have c36 : cw ctx.calldata 36 = idx := by rw [cw, e36, toNat_w32 (by omega)]
  have hlt : 160 + 32 + (Zku1.pad32 leaf).length < 2 ^ 32 := by omega
  have args : PathArgs ctx.calldata ctx.calldata.length 160 leaf.length
      (160 + 32 + (Zku1.pad32 leaf).length) h :=
    { tree_lt := c4 ▸ ht, idx_lt := c36 ▸ hi,
      off1_eq := by rw [cw, e68, toNat_w32 (by decide)],
      lenL_eq := by rw [cw, eLl, toNat_w32 (by omega)],
      off1_lt := by decide, leaf_in := by omega, leaf_max := hL,
      off2_eq := by rw [cw, e100, toNat_w32 (by omega)],
      lenP_eq := by rw [cw, ePl, toNat_w32 (by omega), hp],
      off2_lt := hlt, path_in := by omega, height := hh, cds_lt := by omega }
  have body := verify_body (w := s.world) hc (by omega) args
  rw [c4, c36, eLeaf, eRoot,
    climbTo_congr tree idx _ h (sib' := fun j => (path.drop (32 * j)).take 32) eSib] at body
  refine ⟨_, rootFromOpening_one tree h idx _ _ (by omega) hi, ?_⟩
  refine Tactics.hoare_to_jaune_run hComp hCode pathExit_obs (fun _ f => f.elim)
    (main_line (pathExit_haltOk _ _) hc verify_route (by omega) ?_ body) s hEmpty ⟨rfl, hEmpty⟩
  rw [hcd']
  exact selector_of _ _ (by simp [w32_length]; omega)

#assert_std_axioms binVerifyPath_call

end Dreggference.Evm.Zku1KeccakCall
