import Dsig.Emit.Relations
import Dsig.Automata.DcborTreeAut
import Dsig.Emit.GuardrailDescriptor
import Dsig.Ir.LogUpBridge

/-! # `Dsig.ZkStripe.CallTree` — Descriptors of the three-hop agentic `ZkStripe` call tree

Three Lean-emitted descriptors, each proved here against `Sat` with in-circuit hiding width-16
`Poseidon2` binding for every private segment (credentials and redacted JSON spans):

0. **Salted `Poseidon2` segment commitment (`zkSegmentCommit`)**: every private segment `bs`
   (length `L ≥ 1`, bytes `< 256`) is packed in base `257` (`b + 1` per byte, `7` bytes per `Fp61`
   limb, `257^7 < p61`, injective across all byte lists and lengths by `zkPackSegmentLimbs_inj`)
   and absorbed in 8-limb (`56`-byte) blocks through width-16 `Poseidon2` over `p61` initialized
   with 4 blinding salt limbs (`244` bits). Both Hop 1 and Hop 3 prove this commitment in-circuit
   via the shared `perm` / `acc_bnd` tables and `seg_acc_step` / `acc_chain` / `seg_limbs` /
   `perm_chain` constraints (`zkSegmentBinding_sound`), so a dishonest prover cannot substitute
   different secret or PII bytes between signed transcript commitments and either proof.

1. **Hop 1, `zkstripe_json`**: byte-class JSON `DetVpa` (`zkstripeJsonVpaSpec`) with call-epoch
   stack tags, redaction confinement, a 256-row verified `(byte, zkstripeByteClass byte)` lookup
   table (`bclass`), and in-circuit `Poseidon2` commitment binding of every redacted span's raw
   bytes (`zkstripeJson_sound`, `zkstripeJson_commit_sound`).
   `falsifier theorem falsifier_json_substituted_redacted_span_rejected` shows that a quote-injection span has no
   satisfying witness under any salt, and substituting benign bytes cannot match its commitment.

2. **Hop 2, `zkstripe_policy`** (`compileCborTreeAutDescriptor zkPolicyAut 5 5`): the policy
   manifest schema as a bottom-up hedge automaton over `Dcbor.Cbor` (`zkstripePolicy_sat_iff`).
   Since Hop 2 has zero private segments, the receipt verifier evaluates `zkPolicyAut`
   deterministically on the public canonical dCBOR bytes rather than carrying a ZK proof.

3. **Hop 3, `zkstripe_exfil`** (`compileZkStripeExfilDescriptor 9 8 13 5`): `□ ¬ exfiltrate` over
   every 8-byte window of every guarded secret (credentials + redacted Hop-1 spans), with raw
   secret bytes stored once in `sec`, range-checked in `byte_rng`, window offsets bounded to `< 8`
   in `k_rng`, and every guarded secret bound in-circuit to its signed `Poseidon2` commitment
   (`zkstripeExfil_sound`, `zkstripeExfil_commit_sound`).
   `falsifier theorem falsifier_exfil_without_window_degree_leaks` and
   `falsifier theorem falsifier_exfil_substituted_secret_rejected` refute both window omission and secret-byte
   substitution against a leaked secret's commitment.
-/
namespace Dsig.ZkStripe

open Dsig.Piop
open Dsig.Ir
open Dsig.Emit
open Dsig.Emit.Guardrail
open Dsig.Automata

set_option autoImplicit false

/-! ## 0. Shared hiding `Poseidon2` segment commitment & circuit soundness -/

/-- Bytes packed per `Fp61` limb: `257^7 = 74,051,158,349,179,093 < p61`. -/
def zkSegChunkWidth : Nat := 7

/-- Packing radix: byte `b < 256` encodes as `b + 1 ∈ [1, 256]`, never `0`. -/
def zkSegBase : Nat := 257

/-- Log row count of the shared `perm` table (`32` `Poseidon2` blocks = up to `32` segments or
    `1792` bytes across all private segments in one hop). -/
def zkSegPermLogRows : Nat := 5

theorem zkSegBase_pow_lt : zkSegBase ^ zkSegChunkWidth < p61 := by decide

/-- Width-16 `Poseidon2` 12-to-4 compression on canonical `p61` residues (4 capacity zeros). -/
def zkPoseidon2Compress (ins : List Nat) : List Nat :=
  (Guardrail.permuteNat ((List.range 16).map fun i => if i < 12 then ins.getD i 0 % p61 else 0)).take 4

/-- Horner base-`257` packing of a byte chunk (`b + 1` per byte). -/
def zkPackChunk (bs : List Nat) : Nat :=
  bs.foldl (fun acc b => acc * zkSegBase + (b + 1)) 0

/-- Number of 7-byte limbs for a segment of length `len`. -/
def zkSegNumLimbs (len : Nat) : Nat :=
  (len + zkSegChunkWidth - 1) / zkSegChunkWidth

/-- Number of 8-limb (`56`-byte) `Poseidon2` blocks for a segment of length `len`. -/
def zkSegNumBlocks (len : Nat) : Nat :=
  (zkSegNumLimbs len + 7) / 8

/-- All packed limbs of a byte list `bs`. -/
def zkPackSegmentLimbs (bs : List Nat) : List Nat :=
  (List.range (zkSegNumLimbs bs.length)).map fun j =>
    zkPackChunk ((bs.drop (zkSegChunkWidth * j)).take zkSegChunkWidth)

/-- Hiding + binding 244-bit width-16 `Poseidon2` commitment to raw segment bytes `bs` blinded
    with 4 `Fp61` salt limbs. Absorbs `zkPackSegmentLimbs bs` in 8-limb blocks, initialized with
    `salt` on block `0` and chained via the 4-limb output on subsequent blocks. -/
def zkSegmentCommit (bs : List Nat) (salt : List Nat) : List Nat :=
  let limbs := zkPackSegmentLimbs bs
  let numBlocks := zkSegNumBlocks bs.length
  let initChain := (List.range 4).map fun k => salt.getD k 0 % p61
  (List.range numBlocks).foldl (fun chain b =>
    let data := (List.range 8).map fun lane => limbs.getD (8 * b + lane) 0
    zkPoseidon2Compress (data ++ chain)) initChain

/-! ### Packing bounds and global injectivity -/

private theorem zkPackChunk_snoc (bs : List Nat) (b : Nat) :
    zkPackChunk (bs ++ [b]) = zkPackChunk bs * zkSegBase + (b + 1) := by
  simp [zkPackChunk, List.foldl_append]

private theorem zkPackChunk_foldl_shift (a : Nat) : ∀ (bs : List Nat),
    bs.foldl (fun acc b => acc * zkSegBase + (b + 1)) a =
      a * zkSegBase ^ bs.length + zkPackChunk bs
  | [] => by simp [zkPackChunk]
  | b :: bs => by
    simp only [zkPackChunk, List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [zkPackChunk_foldl_shift (a * zkSegBase + (b + 1)) bs,
      zkPackChunk_foldl_shift (b + 1) bs, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc,
      Nat.add_assoc, Nat.mul_comm zkSegBase (zkSegBase ^ bs.length)]

private theorem zkPackChunk_cons (b : Nat) (bs : List Nat) :
    zkPackChunk (b :: bs) = (b + 1) * zkSegBase ^ bs.length + zkPackChunk bs := by
  simpa [zkPackChunk] using zkPackChunk_foldl_shift (b + 1) bs

theorem zkPackChunk_lt : ∀ (bs : List Nat), (∀ b ∈ bs, b < 256) →
    zkPackChunk bs < zkSegBase ^ bs.length
  | [], _ => by decide
  | b :: bs, hb => by
    rw [zkPackChunk_cons, List.length_cons, Nat.pow_succ]
    have h0 : b < 256 := hb b List.mem_cons_self
    have hRest := zkPackChunk_lt bs (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    have hmul : (b + 2) * zkSegBase ^ bs.length ≤ zkSegBase * zkSegBase ^ bs.length :=
      Nat.mul_le_mul_right _ (by unfold zkSegBase; omega)
    rw [Nat.mul_comm (zkSegBase ^ bs.length) zkSegBase]
    have hstep : (b + 1) * zkSegBase ^ bs.length + zkSegBase ^ bs.length = (b + 2) * zkSegBase ^ bs.length := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      have : 2 * zkSegBase ^ bs.length = zkSegBase ^ bs.length + zkSegBase ^ bs.length := by omega
      omega
    omega

theorem zkPackChunk_lt_p61 {bs : List Nat} (hlen : bs.length ≤ zkSegChunkWidth)
    (hb : ∀ b ∈ bs, b < 256) : zkPackChunk bs < p61 :=
  Nat.lt_trans (zkPackChunk_lt bs hb)
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < zkSegBase) hlen) zkSegBase_pow_lt)

theorem zkPackChunk_pos : ∀ {bs : List Nat}, bs ≠ [] → 0 < zkPackChunk bs
  | [], h => absurd rfl h
  | b :: bs, _ => by
    rw [zkPackChunk_cons]
    have hPow : 0 < zkSegBase ^ bs.length := Nat.pow_pos (by decide)
    have hMul : 1 * 1 ≤ (b + 1) * zkSegBase ^ bs.length := Nat.mul_le_mul (by omega) hPow
    omega

private theorem zkPackChunk_ge_pow : ∀ (bs : List Nat), bs ≠ [] →
    zkSegBase ^ (bs.length - 1) ≤ zkPackChunk bs
  | [], h => absurd rfl h
  | b :: bs, _ => by
    rw [zkPackChunk_cons, List.length_cons, Nat.add_sub_cancel]
    have hMul : 1 * zkSegBase ^ bs.length ≤ (b + 1) * zkSegBase ^ bs.length :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at hMul
    omega

private theorem zkPackChunk_len_eq {xs ys : List Nat}
    (hx : ∀ b ∈ xs, b < 256) (hy : ∀ b ∈ ys, b < 256)
    (heq : zkPackChunk xs = zkPackChunk ys) : xs.length = ys.length := by
  by_cases hlt : xs.length < ys.length
  · have hysNe : ys ≠ [] := by intro h; rw [h] at hlt; simp at hlt
    have h1 := zkPackChunk_lt xs hx
    have h2 := zkPackChunk_ge_pow ys hysNe
    have h3 : zkSegBase ^ xs.length ≤ zkSegBase ^ (ys.length - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < zkSegBase) (by omega)
    omega
  · by_cases hgt : ys.length < xs.length
    · have hxsNe : xs ≠ [] := by intro h; rw [h] at hgt; simp at hgt
      have h1 := zkPackChunk_lt ys hy
      have h2 := zkPackChunk_ge_pow xs hxsNe
      have h3 : zkSegBase ^ ys.length ≤ zkSegBase ^ (xs.length - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < zkSegBase) (by omega)
      omega
    · omega

/-- Global injectivity of base-`257` chunk packing (across all byte lists, without assuming equal
    lengths): because every digit `b + 1 ∈ [1, 256]` is nonzero, both length and every byte are
    uniquely recovered. -/
theorem zkPackChunk_inj : ∀ (xs ys : List Nat),
    (∀ b ∈ xs, b < 256) → (∀ b ∈ ys, b < 256) →
    zkPackChunk xs = zkPackChunk ys → xs = ys
  | [], ys, hx, hy, heq => by
    have hl := zkPackChunk_len_eq hx hy heq
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hl
  | x :: xs, ys, hx, hy, heq => by
    have hl := zkPackChunk_len_eq hx hy heq
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [zkPackChunk_cons, zkPackChunk_cons, hl] at heq
      have hxsLt := zkPackChunk_lt xs (fun b hb => hx b (List.mem_cons_of_mem _ hb))
      have hysLt := zkPackChunk_lt ys (fun b hb => hy b (List.mem_cons_of_mem _ hb))
      rw [hl] at hxsLt
      have hPowPos : 0 < zkSegBase ^ ys.length := Nat.pow_pos (by decide)
      have hDiv : x + 1 = y + 1 := by
        have hd := congrArg (· / zkSegBase ^ ys.length) heq
        rw [Nat.mul_comm (x + 1) _, Nat.mul_comm (y + 1) _,
          Nat.mul_add_div hPowPos, Nat.mul_add_div hPowPos,
          Nat.div_eq_of_lt hxsLt, Nat.div_eq_of_lt hysLt, Nat.add_zero, Nat.add_zero] at hd
        exact hd
      have hMod : zkPackChunk xs = zkPackChunk ys := by
        have hm := congrArg (· % zkSegBase ^ ys.length) heq
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hxsLt, Nat.mod_eq_of_lt hysLt] at hm
        exact hm
      have hTail := zkPackChunk_inj xs ys
        (fun b hb => hx b (List.mem_cons_of_mem _ hb))
        (fun b hb => hy b (List.mem_cons_of_mem _ hb))
        hMod
      rw [show x = y by omega, hTail]

theorem zkPackSegmentLimbs_inj {xs ys : List Nat}
    (hx : ∀ b ∈ xs, b < 256) (hy : ∀ b ∈ ys, b < 256)
    (heq : zkPackSegmentLimbs xs = zkPackSegmentLimbs ys) : xs = ys := by
  have hNum : zkSegNumLimbs xs.length = zkSegNumLimbs ys.length := by
    have hl := congrArg List.length heq
    simpa [zkPackSegmentLimbs] using hl
  have hChunk : ∀ j < zkSegNumLimbs xs.length,
      (xs.drop (zkSegChunkWidth * j)).take zkSegChunkWidth =
      (ys.drop (zkSegChunkWidth * j)).take zkSegChunkWidth := by
    intro j hj
    have hjy : j < zkSegNumLimbs ys.length := hNum ▸ hj
    have hg := congrArg (fun l => l[j]?) heq
    simp only [zkPackSegmentLimbs, List.getElem?_map, List.getElem?_range hj,
      List.getElem?_range hjy, Option.map_some, Option.some.injEq] at hg
    exact zkPackChunk_inj _ _
      (fun b hb => hx b (List.mem_of_mem_drop (List.mem_of_mem_take hb)))
      (fun b hb => hy b (List.mem_of_mem_drop (List.mem_of_mem_take hb)))
      hg
  apply List.ext_getElem?
  intro i
  have ho : i % zkSegChunkWidth < zkSegChunkWidth := Nat.mod_lt i (by decide)
  have hjo : zkSegChunkWidth * (i / zkSegChunkWidth) + i % zkSegChunkWidth = i :=
    Nat.div_add_mod i zkSegChunkWidth
  by_cases hj : i / zkSegChunkWidth < zkSegNumLimbs xs.length
  · have hc := congrArg (fun l => l[i % zkSegChunkWidth]?) (hChunk (i / zkSegChunkWidth) hj)
    simp only [List.getElem?_take, ho, ↓reduceIte, List.getElem?_drop, hjo] at hc
    exact hc
  · have hix : xs.length ≤ i := by
      unfold zkSegNumLimbs zkSegChunkWidth at hj
      omega
    have hiy : ys.length ≤ i := by
      rw [hNum] at hj
      unfold zkSegNumLimbs zkSegChunkWidth at hj
      omega
    rw [List.getElem?_eq_none hix, List.getElem?_eq_none hiy]

/-! ### Shared `Poseidon2` permutation row soundness (self-contained over `GuardrailDescriptor`) -/

section Poseidon2RowSound

private theorem fp_ofNat_val (x : Fp61) : Fp61.ofNat x.val = x :=
  Fp61.ext (Nat.mod_eq_of_lt x.isLt)

private theorem fp1_mul (x : Fp61) : CommRingOps.mul (Fp61.ofNat 1) x = x :=
  LawfulCommRing.one_mul x

private theorem fp_ofNat_mod (a : Nat) : Fp61.ofNat (a % p61) = Fp61.ofNat a :=
  Fp61.ext (Nat.mod_mod a p61)

private theorem fp_ofNat_mul (a b : Nat) :
    CommRingOps.mul (Fp61.ofNat a) (Fp61.ofNat b) = Fp61.ofNat (a * b) := by
  apply Fp61.ext
  show (a % p61 * (b % p61)) % p61 = (a * b) % p61
  rw [← Nat.mul_mod]

private def p2FpOps : PermOps Fp61 where
  zero := Fp61.ofNat 0
  add := CommRingOps.add
  scale c x := CommRingOps.mul (Fp61.ofNat c) x
  addConst x c := CommRingOps.add x (Fp61.ofNat c)
  sbox _ x := CommRingOps.mul (CommRingOps.mul x x) x

private structure PermLinHom {α β : Type} (O : PermOps α) (O' : PermOps β) (f : α → β) : Prop where
  zero : f O.zero = O'.zero
  add : ∀ a b, f (O.add a b) = O'.add (f a) (f b)
  scale : ∀ c a, f (O.scale c a) = O'.scale c (f a)
  addConst : ∀ a c, f (O.addConst a c) = O'.addConst (f a) c

private theorem at_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (s : List α) (i : Nat) :
    at_ O' (s.map f) i = f (at_ O s i) := by
  unfold at_
  rw [← h.zero, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[i]? <;> rfl

private theorem mds4_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (a b c d : α) :
    (mds4 O a b c d).map f = mds4 O' (f a) (f b) (f c) (f d) := by
  simp only [mds4, List.map, h.add, h.scale]

private theorem matExternal_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (s : List α) :
    (matExternal O s).map f = matExternal O' (s.map f) := by
  simp only [matExternal, List.map_map]
  have hB : ((List.range 4).flatMap fun b =>
      mds4 O' (at_ O' (s.map f) (4 * b)) (at_ O' (s.map f) (4 * b + 1))
        (at_ O' (s.map f) (4 * b + 2)) (at_ O' (s.map f) (4 * b + 3))) =
      ((List.range 4).flatMap fun b =>
        mds4 O (at_ O s (4 * b)) (at_ O s (4 * b + 1))
          (at_ O s (4 * b + 2)) (at_ O s (4 * b + 3))).map f := by
    rw [List.map_flatMap]
    simp only [at_map h, mds4_map h]
  rw [hB]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, h.add, at_map h]
  congr 1
  rw [← at_map h]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, h.add]

private theorem foldl_add_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) :
    ∀ (s : List α) (z : α), f (s.foldl O.add z) = (s.map f).foldl O'.add (f z)
  | [], _ => rfl
  | x :: xs, z => by
    simp only [List.foldl, List.map]
    rw [foldl_add_map h xs, h.add]

private theorem matInternal_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (s : List α) :
    (matInternal O s).map f = matInternal O' (s.map f) := by
  simp only [matInternal, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  split <;> simp only [h.add, h.scale, at_map h, foldl_add_map h, h.zero]

private theorem fullRound_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (hs : ∀ n a, f (O.sbox n a) = O'.sbox n (f a))
    (tag : String) (rc : Nat → Nat → Nat) (s : List α) (r : Nat) :
    (fullRound O tag rc s r).map f = fullRound O' tag rc (s.map f) r := by
  unfold fullRound
  rw [matExternal_map h, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, hs, h.addConst, at_map h]

private theorem partialRound_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (hs : ∀ n a, f (O.sbox n a) = O'.sbox n (f a))
    (s : List α) (r : Nat) :
    (partialRound O s r).map f = partialRound O' (s.map f) r := by
  unfold partialRound
  rw [matInternal_map h, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  split <;> simp only [hs, h.addConst, at_map h]

private theorem foldl_map_comm {α β γ : Type} {f : α → β} (g : List α → γ → List α) (g' : List β → γ → List β)
    (hg : ∀ s r, (g s r).map f = g' (s.map f) r) :
    ∀ (rs : List γ) (s : List α), (rs.foldl g s).map f = rs.foldl g' (s.map f)
  | [], _ => rfl
  | r :: rs, s => by
    simp only [List.foldl]
    rw [foldl_map_comm g g' hg rs, hg]

private theorem permute_map {α β : Type} {O : PermOps α} {O' : PermOps β} {f : α → β}
    (h : PermLinHom O O' f) (hs : ∀ n a, f (O.sbox n a) = O'.sbox n (f a))
    (s : List α) : (permute O s).map f = permute O' (s.map f) := by
  unfold permute
  simp only
  rw [foldl_map_comm _ _ (fun s r => fullRound_map h hs "g" rcExtTerm s r),
    foldl_map_comm _ _ (fun s r => partialRound_map h hs s r),
    foldl_map_comm _ _ (fun s r => fullRound_map h hs "f" rcExtInit s r),
    matExternal_map h]

private theorem val_linHom : PermLinHom p2FpOps natOps Fp61.val where
  zero := rfl
  add _ _ := rfl
  scale c a := by
    show (Fp61.mul (Fp61.ofNat c) a).val = (c * a.val) % p61
    rw [Fp61.mul_val]
    exact Nat.mod_mul_mod c a.val p61
  addConst a c := by
    show (Fp61.add a (Fp61.ofNat c)).val = (a.val + c) % p61
    rw [Fp61.add_val]
    exact Nat.add_mod_mod a.val c p61

private theorem permute_fp_val (s : List Fp61) :
    (permute p2FpOps s).map Fp61.val = permuteNat (s.map Fp61.val) :=
  permute_map val_linHom (fun _ _ => rfl) s

private def evalLinTerms (env : String → Fp61) : List (String × Nat) → Fp61
  | [] => CommRingOps.zero
  | (m, c) :: rest => CommRingOps.add (CommRingOps.mul (Fp61.ofNat c) (env m)) (evalLinTerms env rest)

private def evalLinFp (env : String → Fp61) (l : Lin) : Fp61 :=
  CommRingOps.add (Fp61.ofNat l.const) (evalLinTerms env l.terms)

private theorem evalLinTerms_addTerm (env : String → Fp61) :
    ∀ (ts : List (String × Nat)) (n : String) (c : Nat),
      evalLinTerms env (Lin.addTerm ts n c) =
        CommRingOps.add (evalLinTerms env ts) (CommRingOps.mul (Fp61.ofNat c) (env n))
  | [], n, c => by
    simp only [Lin.addTerm, evalLinTerms, fp_ofNat_mod]
    rw [LawfulCommRing.add_zero, LawfulCommRing.zero_add]
  | (m, d) :: rest, n, c => by
    unfold Lin.addTerm
    split
    · rename_i hmn
      subst hmn
      simp only [evalLinTerms, fp_ofNat_mod]
      rw [Fp61.ofNat_add_ring d c, LawfulCommRing.right_distrib, LawfulCommRing.add_assoc,
        LawfulCommRing.add_comm (CommRingOps.mul (Fp61.ofNat c) (env m)),
        ← LawfulCommRing.add_assoc]
    · simp only [evalLinTerms, evalLinTerms_addTerm env rest n c, LawfulCommRing.add_assoc]

private theorem evalLinTerms_foldAdd (env : String → Fp61) :
    ∀ (ys xs : List (String × Nat)),
      evalLinTerms env (ys.foldl (fun ts t => Lin.addTerm ts t.1 t.2) xs) =
        CommRingOps.add (evalLinTerms env xs) (evalLinTerms env ys)
  | [], xs => by simp only [List.foldl, evalLinTerms, LawfulCommRing.add_zero]
  | (n, c) :: ys, xs => by
    simp only [List.foldl, evalLinTerms_foldAdd env ys, evalLinTerms_addTerm, evalLinTerms,
      LawfulCommRing.add_assoc]

private theorem evalLinTerms_scale (env : String → Fp61) (c : Nat) :
    ∀ ts : List (String × Nat),
      evalLinTerms env (ts.map fun t => (t.1, (c * t.2) % p61)) =
        CommRingOps.mul (Fp61.ofNat c) (evalLinTerms env ts)
  | [] => by simp only [List.map, evalLinTerms, LawfulCommRing.mul_zero]
  | (m, d) :: rest => by
    simp only [List.map, evalLinTerms, evalLinTerms_scale env c rest, fp_ofNat_mod, ← fp_ofNat_mul,
      LawfulCommRing.left_distrib, LawfulCommRing.mul_assoc]

private theorem evalLinFp_linHom (env : String → Fp61) : PermLinHom linOps p2FpOps (evalLinFp env) where
  zero := by
    show CommRingOps.add (Fp61.ofNat 0) CommRingOps.zero = Fp61.ofNat 0
    exact LawfulCommRing.add_zero _
  add a b := by
    show evalLinFp env (Lin.add a b) = CommRingOps.add (evalLinFp env a) (evalLinFp env b)
    simp only [evalLinFp, Lin.add, fp_ofNat_mod, evalLinTerms_foldAdd]
    rw [Fp61.ofNat_add_ring a.const b.const]
    exact LawfulCommRing.add_add_add_comm (Fp61.ofNat a.const) (Fp61.ofNat b.const)
      (evalLinTerms env a.terms) (evalLinTerms env b.terms)
  scale c a := by
    show evalLinFp env (Lin.scale c a) = CommRingOps.mul (Fp61.ofNat c) (evalLinFp env a)
    simp only [evalLinFp, Lin.scale, fp_ofNat_mod, ← fp_ofNat_mul, evalLinTerms_scale,
      LawfulCommRing.left_distrib]
  addConst a c := by
    show evalLinFp env (Lin.addConst a c) = CommRingOps.add (evalLinFp env a) (Fp61.ofNat c)
    simp only [evalLinFp, Lin.addConst, fp_ofNat_mod]
    rw [Fp61.ofNat_add_ring a.const c, LawfulCommRing.add_assoc,
      LawfulCommRing.add_comm (Fp61.ofNat c), ← LawfulCommRing.add_assoc]

private theorem evalLinFp_ofCol (env : String → Fp61) (s : String) :
    evalLinFp env (Lin.ofCol s) = env s := by
  simp only [evalLinFp, Lin.ofCol, evalLinTerms]
  change CommRingOps.add CommRingOps.zero
    (CommRingOps.add (CommRingOps.mul CommRingOps.one (env s)) CommRingOps.zero) = env s
  rw [LawfulCommRing.zero_add, LawfulCommRing.add_zero, LawfulCommRing.one_mul]

private def fsum (env : String → Fp61) (xs : List EmitExpr) : Fp61 :=
  xs.foldr (fun e acc => CommRingOps.add (evalEmitExpr env e) acc) CommRingOps.zero

private theorem evalEmitAdd_eq (env : String → Fp61) : ∀ xs, evalEmitAdd env xs = fsum env xs
  | [] => rfl
  | e :: es => by
    show CommRingOps.add (evalEmitExpr env e) (evalEmitAdd env es) = _
    rw [evalEmitAdd_eq env es]; rfl

private theorem fsum_append (env : String → Fp61) :
    ∀ xs ys : List EmitExpr, fsum env (xs ++ ys) = CommRingOps.add (fsum env xs) (fsum env ys)
  | [], ys => by
    simp only [List.nil_append, fsum, List.foldr]
    exact (LawfulCommRing.zero_add _).symm
  | x :: xs, ys => by
    simp only [List.cons_append, fsum, List.foldr]
    rw [← fsum, fsum_append env xs ys, LawfulCommRing.add_assoc]; rfl

private theorem fsum_lin_terms (env : String → Fp61) :
    ∀ ts : List (String × Nat),
      fsum env ((ts.filter fun t => decide (t.2 ≠ 0)).map fun t =>
        if t.2 = 1 then EmitExpr.col t.1 else EmitExpr.mul [.const t.2, .col t.1]) =
      evalLinTerms env ts
  | [] => rfl
  | (m, c) :: rest => by
    have ih := fsum_lin_terms env rest
    by_cases hc0 : c = 0
    · subst hc0
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, evalLinTerms, ih]
      change _ = CommRingOps.add (CommRingOps.mul CommRingOps.zero (env m)) _
      rw [LawfulCommRing.zero_mul, LawfulCommRing.zero_add]
    · simp only [List.filter_cons, ne_eq, hc0, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, evalLinTerms]
      change CommRingOps.add (evalEmitExpr env (if c = 1 then EmitExpr.col m else EmitExpr.mul [.const c, .col m]))
        (fsum env _) = _
      rw [ih]
      by_cases hc1 : c = 1
      · subst hc1
        simp only [↓reduceIte, evalEmitExpr]
        change CommRingOps.add (env m) _ = CommRingOps.add (CommRingOps.mul CommRingOps.one (env m)) _
        rw [LawfulCommRing.one_mul]
      · simp only [hc1, ↓reduceIte]
        change CommRingOps.add (CommRingOps.mul (Fp61.ofNat c) (CommRingOps.mul (env m) CommRingOps.one)) _ = _
        rw [LawfulCommRing.mul_one]

private theorem evalEmitExpr_toExpr (env : String → Fp61) (l : Lin) :
    evalEmitExpr env l.toExpr = evalLinFp env l := by
  let rawTs := (l.terms.filter fun t => decide (t.2 ≠ 0)).map fun t =>
    if t.2 = 1 then EmitExpr.col t.1 else EmitExpr.mul [.const t.2, .col t.1]
  let items := if l.const = 0 then rawTs else rawTs ++ [EmitExpr.const l.const]
  have hEval : evalEmitExpr env l.toExpr = fsum env items := by
    have hTo : l.toExpr = match items with | [] => .const 0 | [x] => x | xs => .add xs := rfl
    rw [hTo]
    cases items with
    | nil => rfl
    | cons a tl =>
      cases tl with
      | nil =>
        show evalEmitExpr env a = CommRingOps.add (evalEmitExpr env a) CommRingOps.zero
        rw [LawfulCommRing.add_zero]
      | cons b rest =>
        show evalEmitAdd env (a :: b :: rest) = fsum env (a :: b :: rest)
        exact evalEmitAdd_eq env _
  rw [hEval]
  dsimp only [items, rawTs]
  by_cases hc : l.const = 0
  · simp only [hc, ↓reduceIte, fsum_lin_terms, evalLinFp]
    change _ = CommRingOps.add CommRingOps.zero _
    rw [LawfulCommRing.zero_add]
  · simp only [hc, ↓reduceIte, fsum_append, fsum_lin_terms, evalLinFp]
    change CommRingOps.add _ (CommRingOps.add (Fp61.ofNat l.const) CommRingOps.zero) = _
    rw [LawfulCommRing.add_zero, LawfulCommRing.add_comm]

private abbrev sboxFullStep (tag : String) (rc : Nat → Nat → Nat)
    (acc : List Lin × List (String × Lin)) (r : Nat) : List Lin × List (String × Lin) :=
  let ins := (List.range 16).map fun i => Lin.addConst (acc.1.getD i Lin.zero) (rc r i)
  let names := (List.range 16).map fun i => s!"{tag}{r}_{i}"
  (matExternal linOps (names.map Lin.ofCol), acc.2 ++ names.zip ins)

private abbrev sboxPartStep (acc : List Lin × List (String × Lin)) (r : Nat) :
    List Lin × List (String × Lin) :=
  let x := Lin.addConst (acc.1.getD 0 Lin.zero) (rcInternal r)
  let name := s!"p{r}"
  (matInternal linOps ((List.range 16).map fun i =>
    if i = 0 then Lin.ofCol name else acc.1.getD i Lin.zero), acc.2 ++ [(name, x)])

private theorem foldl_sboxFull (env : String → Fp61) (tag : String) (rc : Nat → Nat → Nat) :
    ∀ (rs : List Nat) (st : List Lin) (sched : List (String × Lin)) (fpSt : List Fp61),
      st.map (evalLinFp env) = fpSt →
      (∀ nx ∈ (rs.foldl (sboxFullStep tag rc) (st, sched)).2,
        env nx.1 = p2FpOps.sbox nx.1 (evalLinFp env nx.2)) →
      (rs.foldl (sboxFullStep tag rc) (st, sched)).1 = rs.foldl (fullRound linOps tag rc) st ∧
      (rs.foldl (sboxFullStep tag rc) (st, sched)).1.map (evalLinFp env) =
        rs.foldl (fullRound p2FpOps tag rc) fpSt
  | [], st, _, fpSt, hEq, _ => ⟨rfl, hEq⟩
  | r :: rs, st, sched, fpSt, hEq, hSat => by
    have hMono : ∀ (l : List Nat) (a : List Lin × List (String × Lin)) (p : String × Lin),
        p ∈ a.2 → p ∈ (l.foldl (sboxFullStep tag rc) a).2 := by
      intro l
      induction l with
      | nil => intro _ _ hp; exact hp
      | cons r' rs' ih => intro a p hp; exact ih _ p (List.mem_append_left _ hp)
    have hStep1 : (sboxFullStep tag rc (st, sched) r).1 = fullRound linOps tag rc st r := by
      simp only [fullRound, List.map_map]; rfl
    have hStepFp : (sboxFullStep tag rc (st, sched) r).1.map (evalLinFp env) =
        fullRound p2FpOps tag rc fpSt r := by
      simp only [fullRound]
      rw [matExternal_map (evalLinFp_linHom env), List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hi16 : i < 16 := List.mem_range.mp hi
      simp only [Function.comp, evalLinFp_ofCol]
      have hMem : (s!"{tag}{r}_{i}", Lin.addConst (st.getD i Lin.zero) (rc r i)) ∈
          (sboxFullStep tag rc (st, sched) r).2 := by
        apply List.mem_append_right
        have hZip : (s!"{tag}{r}_{i}", Lin.addConst (st.getD i Lin.zero) (rc r i)) =
            (((List.range 16).map fun i => s!"{tag}{r}_{i}").zip
              ((List.range 16).map fun i => Lin.addConst (st.getD i Lin.zero) (rc r i)))[i]'(by simp [hi16]) := by
          simp
        rw [hZip]
        exact List.getElem_mem _
      have hS := hSat _ (hMono rs _ _ hMem)
      dsimp only at hS
      rw [hS]
      change p2FpOps.sbox _ (evalLinFp env (linOps.addConst (at_ linOps st i) (rc r i))) = _
      rw [(evalLinFp_linHom env).addConst, ← at_map (evalLinFp_linHom env) st i, hEq]
    have ih := foldl_sboxFull env tag rc rs (sboxFullStep tag rc (st, sched) r).1
      (sboxFullStep tag rc (st, sched) r).2 (fullRound p2FpOps tag rc fpSt r) hStepFp hSat
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, ← hStep1]
    exact ih

private theorem foldl_sboxPart (env : String → Fp61) :
    ∀ (rs : List Nat) (st : List Lin) (sched : List (String × Lin)) (fpSt : List Fp61),
      st.map (evalLinFp env) = fpSt →
      (∀ nx ∈ (rs.foldl sboxPartStep (st, sched)).2,
        env nx.1 = p2FpOps.sbox nx.1 (evalLinFp env nx.2)) →
      (rs.foldl sboxPartStep (st, sched)).1 = rs.foldl (partialRound linOps) st ∧
      (rs.foldl sboxPartStep (st, sched)).1.map (evalLinFp env) =
        rs.foldl (partialRound p2FpOps) fpSt
  | [], st, _, fpSt, hEq, _ => ⟨rfl, hEq⟩
  | r :: rs, st, sched, fpSt, hEq, hSat => by
    have hMono : ∀ (l : List Nat) (a : List Lin × List (String × Lin)) (p : String × Lin),
        p ∈ a.2 → p ∈ (l.foldl sboxPartStep a).2 := by
      intro l
      induction l with
      | nil => intro _ _ hp; exact hp
      | cons r' rs' ih => intro a p hp; exact ih _ p (List.mem_append_left _ hp)
    have hStep1 : (sboxPartStep (st, sched) r).1 = partialRound linOps st r := by
      simp only [partialRound]; rfl
    have hStepFp : (sboxPartStep (st, sched) r).1.map (evalLinFp env) =
        partialRound p2FpOps fpSt r := by
      simp only [partialRound]
      rw [matInternal_map (evalLinFp_linHom env), List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp]
      split
      · rw [evalLinFp_ofCol]
        have hMem : (s!"p{r}", Lin.addConst (st.getD 0 Lin.zero) (rcInternal r)) ∈
            (sboxPartStep (st, sched) r).2 :=
          List.mem_append_right _ List.mem_cons_self
        have hS := hSat _ (hMono rs _ _ hMem)
        dsimp only at hS
        rw [hS]
        change p2FpOps.sbox _ (evalLinFp env (linOps.addConst (at_ linOps st 0) (rcInternal r))) = _
        rw [(evalLinFp_linHom env).addConst, ← at_map (evalLinFp_linHom env) st 0, hEq]
      · rw [← hEq]
        exact (at_map (evalLinFp_linHom env) st i).symm
    have ih := foldl_sboxPart env rs (sboxPartStep (st, sched) r).1
      (sboxPartStep (st, sched) r).2 (partialRound p2FpOps fpSt r) hStepFp hSat
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, ← hStep1]
    exact ih

private theorem sboxSched_mono_full (tag : String) (rc : Nat → Nat → Nat) :
    ∀ (rs : List Nat) (a : List Lin × List (String × Lin)) (p : String × Lin),
      p ∈ a.2 → p ∈ (rs.foldl (sboxFullStep tag rc) a).2
  | [], _, _, hp => hp
  | _ :: rs, _, p, hp => sboxSched_mono_full tag rc rs _ p (List.mem_append_left _ hp)

private theorem sboxSched_mono_part :
    ∀ (rs : List Nat) (a : List Lin × List (String × Lin)) (p : String × Lin),
      p ∈ a.2 → p ∈ (rs.foldl sboxPartStep a).2
  | [], _, _, hp => hp
  | _ :: rs, _, p, hp => sboxSched_mono_part rs _ p (List.mem_append_left _ hp)

private theorem ringPow_three (x : Fp61) :
    ringPow x 3 = CommRingOps.mul (CommRingOps.mul x x) x := by
  show CommRingOps.mul x (CommRingOps.mul x (CommRingOps.mul x CommRingOps.one)) = _
  rw [LawfulCommRing.mul_one, LawfulCommRing.mul_assoc]

/-- Width-16 `Poseidon2` permutation row soundness: satisfying every S-box gate in
    `Guardrail.sboxSchedule` forces `Guardrail.outputExprs` to equal `zkPoseidon2Compress` of
    the 12 rate inputs `in_0 .. in_11`. -/
theorem zkPoseidon2_perm_sound (env : String → Fp61)
    (hSbox : ∀ nx ∈ sboxSchedule,
      CommRingOps.sub (env nx.1) (ringPow (evalEmitExpr env nx.2.toExpr) 3) = Fp61.ofNat 0) :
    (outputExprs.map fun e => (evalEmitExpr env e).val) =
      zkPoseidon2Compress ((List.range 12).map fun i => (env (inputName i)).val) := by
  have hS : ∀ nx ∈ sboxSchedule, env nx.1 = p2FpOps.sbox nx.1 (evalLinFp env nx.2) := by
    intro nx hnx
    have h0 := LawfulCommRing.eq_of_sub_eq_zero (hSbox nx hnx)
    rw [evalEmitExpr_toExpr, ringPow_three] at h0
    exact h0
  let a0 : List Lin × List (String × Lin) := (matExternal linOps symbolicInput, [])
  let a1 := (List.range fullHalf).foldl (sboxFullStep "f" rcExtInit) a0
  let a2 := (List.range partialRounds).foldl sboxPartStep a1
  let a3 := (List.range fullHalf).foldl (sboxFullStep "g" rcExtTerm) a2
  have hS3 : ∀ nx ∈ a3.2, env nx.1 = p2FpOps.sbox nx.1 (evalLinFp env nx.2) := hS
  have hS2 : ∀ nx ∈ a2.2, env nx.1 = p2FpOps.sbox nx.1 (evalLinFp env nx.2) :=
    fun nx hnx => hS3 nx (sboxSched_mono_full "g" rcExtTerm _ a2 nx hnx)
  have hS1 : ∀ nx ∈ a1.2, env nx.1 = p2FpOps.sbox nx.1 (evalLinFp env nx.2) :=
    fun nx hnx => hS2 nx (sboxSched_mono_part _ a1 nx hnx)
  have h0 : a0.1.map (evalLinFp env) = matExternal p2FpOps (symbolicInput.map (evalLinFp env)) :=
    matExternal_map (evalLinFp_linHom env) symbolicInput
  obtain ⟨h1st, h1fp⟩ := foldl_sboxFull env "f" rcExtInit (List.range fullHalf) a0.1 a0.2 _ h0 hS1
  obtain ⟨h2st, h2fp⟩ := foldl_sboxPart env (List.range partialRounds) a1.1 a1.2 _ h1fp hS2
  obtain ⟨h3st, h3fp⟩ := foldl_sboxFull env "g" rcExtTerm (List.range fullHalf) a2.1 a2.2 _ h2fp hS3
  have hPermLin : a3.1 = permute linOps symbolicInput := by
    show a3.1 = _; rw [h3st, h2st, h1st]; rfl
  have hPermFp : (permute linOps symbolicInput).map (evalLinFp env) =
      permute p2FpOps (symbolicInput.map (evalLinFp env)) := by
    rw [← hPermLin]; exact h3fp
  have hOut : outputExprs.map (evalEmitExpr env) = (permute p2FpOps (symbolicInput.map (evalLinFp env))).take 4 := by
    unfold outputExprs outputForms
    rw [List.map_map]
    have hCong : ((permute linOps symbolicInput).take 4).map (evalEmitExpr env ∘ Lin.toExpr) =
        ((permute linOps symbolicInput).take 4).map (evalLinFp env) :=
      List.map_congr_left fun l _ => evalEmitExpr_toExpr env l
    rw [hCong, List.map_take, hPermFp]
  have hVal : (outputExprs.map fun e => (evalEmitExpr env e).val) =
      (permuteNat ((symbolicInput.map (evalLinFp env)).map Fp61.val)).take 4 := by
    have : (outputExprs.map fun e => (evalEmitExpr env e).val) =
        (outputExprs.map (evalEmitExpr env)).map Fp61.val := by rw [List.map_map]; rfl
    rw [this, hOut, List.map_take, permute_fp_val]
  rw [hVal]
  unfold zkPoseidon2Compress
  congr 2
  rw [List.map_map]
  unfold symbolicInput
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp]
  by_cases hi12 : i < 12
  · simp only [poseidonRate, hi12, ↓reduceIte, evalLinFp_ofCol]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi12]
    simp only [Option.map_some, Option.getD_some]
    exact (Nat.mod_eq_of_lt (env (inputName i)).isLt).symm
  · simp only [poseidonRate, hi12, ↓reduceIte]
    show (evalLinFp env Lin.zero).val = 0
    have hz : evalLinFp env Lin.zero = Fp61.ofNat 0 := (evalLinFp_linHom env).zero
    rw [hz]; rfl

end Poseidon2RowSound

/-! ### Shared commitment tables, gates, buses, and generic soundness theorem -/

def zkAccBndTable (logBytes : Nat) : EmitTable :=
  { name := "acc_bnd"
    logRows := 1
    columns := [
      .preprocessedValues "pos" [0, 1 <<< logBytes],
      .preprocessedValues "push" [1, 0],
      .preprocessedValues "pop" [0, 1],
      .committed "acc"
    ] }

def zkPermTable (logPerm : Nat) : EmitTable :=
  { name := "perm"
    logRows := logPerm
    columns :=
      [.preprocessedIndex "idx",
       .pubCol "is_last_blk",
       .pubCol "is_chain_src",
       .pubCol "is_chain_dst"] ++
      (List.range 8).map (fun lane => .pubCol s!"pop_in_{lane}") ++
      (List.range 8).map (fun lane => .pubCol s!"pad_in_{lane}") ++
      (List.range 4).map (fun k => .pubCol s!"h{k}") ++
      (Guardrail.names "in" Guardrail.poseidonRate).map EmitColumn.committed ++
      Guardrail.sboxSchedule.map fun nx => EmitColumn.committed nx.1 }

def zkCommitGates (byteTable liveCol byteCol : String) : List EmitPolyGate :=
  [
    mkBoolGate s!"{byteTable}_cend_bool" byteTable "is_cend",
    { name := "seg_acc_step"
      table := byteTable
      expr := .mul [
        .col liveCol,
        .sub (.col "acc_out")
          (.add [
            .mul [.sub (.const 1) (.col "is_cstart"), .mul [.const zkSegBase, .col "acc_in"]],
            .col byteCol,
            .const 1
          ])
      ] },
    mkBoolGate "perm_chain_src_bool" "perm" "is_chain_src",
    mkBoolGate "perm_chain_dst_bool" "perm" "is_chain_dst"
  ] ++
  (List.range 8).map (fun lane => mkBoolGate s!"perm_pop_in_{lane}_bool" "perm" s!"pop_in_{lane}") ++
  Guardrail.sboxGates "perm" ++
  (List.range 8).map (fun lane =>
    { name := s!"pad_in_{lane}"
      table := "perm"
      expr := .mul [.col s!"pad_in_{lane}", .col s!"in_{lane}"] }) ++
  (List.range 4).map fun k =>
    { name := s!"commit_{k}"
      table := "perm"
      expr := .mul [.col "is_last_blk", .sub (Guardrail.outputExprs.getD k (.const 0)) (.col s!"h{k}")] }

def zkAccChainBus (byteTable : String) : EmitLinMemBus :=
  { name := "acc_chain"
    terms := [
      { op := "push", table := byteTable, multiplicity := .const 1,
        tuple := [.add [.col "i", .const 1], .col "acc_out"] },
      { op := "pop", table := byteTable, multiplicity := .const 1,
        tuple := [.col "i", .col "acc_in"] },
      { op := "push", table := "acc_bnd", multiplicity := .col "push",
        tuple := [.col "pos", .col "acc"] },
      { op := "pop", table := "acc_bnd", multiplicity := .col "pop",
        tuple := [.col "pos", .col "acc"] }
    ] }

def zkSegLimbsBus (byteTable : String) : EmitLinMemBus :=
  { name := "seg_limbs"
    terms :=
      { op := "push", table := byteTable, multiplicity := .col "is_cend",
        tuple := [.col "seg_blk", .col "seg_lane", .col "acc_out"] } ::
      (List.range 8).map fun lane =>
        { op := "pop", table := "perm", multiplicity := .col s!"pop_in_{lane}",
          tuple := [.col "idx", .const lane, .col s!"in_{lane}"] } }

def zkPermChainBus : EmitLinMemBus :=
  { name := "perm_chain"
    terms := [
      { op := "push", table := "perm", multiplicity := .col "is_chain_src",
        tuple := .add [.col "idx", .const 1] :: Guardrail.outputExprs },
      { op := "pop", table := "perm", multiplicity := .col "is_chain_dst",
        tuple := .col "idx" :: (List.range 4).map fun k => .col s!"in_{8 + k}" }
    ] }

def zkCommitBuses (byteTable : String) : List EmitLinMemBus :=
  [zkAccChainBus byteTable, zkSegLimbsBus byteTable, zkPermChainBus]

/-! ### Generic in-circuit segment commitment soundness theorem -/

/-- A committed private segment span inside a byte table: row range `[start, start + len)` mapped
    to `perm` rows `[blk0, blk0 + zkSegNumBlocks len)`. -/
structure SegSpanSpec where
  start : Nat
  len : Nat
  blk0 : Nat

/-- Public layout invariants established by the verifier when populating the commitment public
    columns for a segment span `sp`. -/
structure ValidSegLayout (byteTable liveCol : String) (N P : Nat)
    (pub : TableAssignment) (sp : SegSpanSpec) (commit : List Nat) : Prop where
  len_pos : 0 < sp.len
  in_rows : sp.start + sp.len ≤ N
  in_perm : sp.blk0 + zkSegNumBlocks sp.len ≤ P
  commit_len : commit.length = 4
  commit_lt : ∀ x ∈ commit, x < p61
  live_on : ∀ r, sp.start ≤ r → r < sp.start + sp.len → pub byteTable liveCol r = Fp61.ofNat 1
  cstart_on : ∀ r, sp.start ≤ r → r < sp.start + sp.len →
    pub byteTable "is_cstart" r = Fp61.ofNat (if (r - sp.start) % zkSegChunkWidth == 0 then 1 else 0)
  cend_on : ∀ j, j < zkSegNumLimbs sp.len →
    let rEnd := min (sp.start + zkSegChunkWidth * (j + 1)) (sp.start + sp.len) - 1
    pub byteTable "is_cend" rEnd = Fp61.ofNat 1 ∧
    pub byteTable "seg_blk" rEnd = Fp61.ofNat (sp.blk0 + j / 8) ∧
    pub byteTable "seg_lane" rEnd = Fp61.ofNat (j % 8)
  cend_unique : ∀ r, r < N → pub byteTable "is_cend" r = Fp61.ofNat 1 →
    ∀ j, j < zkSegNumLimbs sp.len →
      pub byteTable "seg_blk" r = Fp61.ofNat (sp.blk0 + j / 8) →
      pub byteTable "seg_lane" r = Fp61.ofNat (j % 8) →
      r = min (sp.start + zkSegChunkWidth * (j + 1)) (sp.start + sp.len) - 1
  pop_in_on : ∀ b, b < zkSegNumBlocks sp.len → ∀ lane, lane < 8 →
    pub "perm" s!"pop_in_{lane}" (sp.blk0 + b) =
      Fp61.ofNat (if 8 * b + lane < zkSegNumLimbs sp.len then 1 else 0)
  pad_in_on : ∀ b, b < zkSegNumBlocks sp.len → ∀ lane, lane < 8 →
    pub "perm" s!"pad_in_{lane}" (sp.blk0 + b) =
      Fp61.ofNat (if 8 * b + lane < zkSegNumLimbs sp.len then 0 else 1)
  chain_src_on : ∀ b, b + 1 < zkSegNumBlocks sp.len →
    pub "perm" "is_chain_src" (sp.blk0 + b) = Fp61.ofNat 1
  chain_dst_on : ∀ b, 1 ≤ b → b < zkSegNumBlocks sp.len →
    pub "perm" "is_chain_dst" (sp.blk0 + b) = Fp61.ofNat 1
  last_blk_on : pub "perm" "is_last_blk" (sp.blk0 + zkSegNumBlocks sp.len - 1) = Fp61.ofNat 1
  h_on : ∀ k, k < 4 → pub "perm" s!"h{k}" (sp.blk0 + zkSegNumBlocks sp.len - 1) = Fp61.ofNat (commit.getD k 0)

private theorem linmem_pop_mem_push {d : CanonicalDescriptor} {pub w : TableAssignment}
    {bus : EmitLinMemBus} {pushes pops : List (List Fp61)}
    (hSat : linmemBusSat d pub w bus = true)
    (hPush : collectLinMemOp d pub w "push" bus.terms = some pushes)
    (hPop : collectLinMemOp d pub w "pop" bus.terms = some pops)
    {tup : List Fp61} (hMem : tup ∈ pops) : tup ∈ pushes := by
  unfold linmemBusSat at hSat
  rw [hPush, hPop] at hSat
  simp only [Bool.and_eq_true] at hSat
  have hCount : pushes.count tup = pops.count tup := by
    have hAll := List.all_eq_true.mp hSat.2 tup (List.mem_append_right _ hMem)
    exact of_decide_eq_true hAll
  have hPos : 0 < pops.count tup := List.count_pos_iff.mpr hMem
  exact List.count_pos_iff.mp (hCount ▸ hPos)

private theorem linmem_collect_mem {d : CanonicalDescriptor} {pub w : TableAssignment}
    {term : EmitLinMemTerm} {tbl : EmitTable}
    (hTbl : d.tables.find? (fun t => t.name == term.table) = some tbl)
    {tups : List (List Fp61)} (hCol : linmemTermCollect d pub w term = some tups) :
    ∀ t, t ∈ tups ↔
      ∃ r < 1 <<< tbl.logRows,
        evalEmitExpr (evalEmitColAt (d := d) pub w tbl r) term.multiplicity = Fp61.ofNat 1 ∧
        evalEmitTuple (evalEmitColAt (d := d) pub w tbl r) term.tuple = t := by
  unfold linmemTermCollect at hCol
  rw [hTbl] at hCol
  dsimp only at hCol
  split at hCol
  · rename_i hAll
    have hEq := Option.some.inj hCol
    subst hEq
    intro t
    simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨r, ⟨hr, hm⟩, rfl⟩
      exact ⟨r, hr, hm, rfl⟩
    · rintro ⟨r, hr, hm, rfl⟩
      exact ⟨r, ⟨hr, hm⟩, rfl⟩
  · cases hCol

private theorem collectLinMemOp_mem {d : CanonicalDescriptor} {pub w : TableAssignment}
    {wantOp : String} : ∀ {terms : List EmitLinMemTerm} {out : List (List Fp61)},
    collectLinMemOp d pub w wantOp terms = some out →
    ∀ t, t ∈ out ↔
      ∃ term ∈ terms, term.op = wantOp ∧ ∃ tups, linmemTermCollect d pub w term = some tups ∧ t ∈ tups
  | [], out, h => by
    simp only [collectLinMemOp, Option.some.injEq] at h
    subst h; simp
  | term :: rest, out, h => by
    unfold collectLinMemOp at h
    cases h1 : linmemTermCollect d pub w term with
    | none => simp [h1] at h
    | some tups =>
      cases h2 : collectLinMemOp d pub w wantOp rest with
      | none => simp [h1, h2] at h
      | some restOut =>
        simp only [h1, h2] at h
        have ih := collectLinMemOp_mem h2
        intro t
        by_cases hop : term.op = wantOp
        · simp only [hop, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [List.mem_append, ih]
          constructor
          · rintro (ht | ⟨tm, htm, hto, ts, htc, htt⟩)
            · exact ⟨term, List.mem_cons_self, hop, tups, h1, ht⟩
            · exact ⟨tm, List.mem_cons_of_mem _ htm, hto, ts, htc, htt⟩
          · rintro ⟨tm, htm, hto, ts, htc, htt⟩
            rcases List.mem_cons.mp htm with rfl | htm
            · rw [h1] at htc; exact Or.inl (Option.some.inj htc ▸ htt)
            · exact Or.inr ⟨tm, htm, hto, ts, htc, htt⟩
        · simp only [beq_eq_false_iff_ne.mpr hop, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [ih]
          constructor
          · rintro ⟨tm, htm, hto, ts, htc, htt⟩
            exact ⟨tm, List.mem_cons_of_mem _ htm, hto, ts, htc, htt⟩
          · rintro ⟨tm, htm, hto, ts, htc, htt⟩
            rcases List.mem_cons.mp htm with rfl | htm
            · exact absurd hto hop
            · exact ⟨tm, htm, hto, ts, htc, htt⟩

private theorem linmem_some_of_sat {d : CanonicalDescriptor} {pub w : TableAssignment}
    {bus : EmitLinMemBus} (hSat : linmemBusSat d pub w bus = true) :
    ∃ pushes pops,
      collectLinMemOp d pub w "push" bus.terms = some pushes ∧
      collectLinMemOp d pub w "pop" bus.terms = some pops := by
  unfold linmemBusSat at hSat
  cases h1 : collectLinMemOp d pub w "push" bus.terms with
  | none => simp [h1] at hSat
  | some pushes =>
    cases h2 : collectLinMemOp d pub w "pop" bus.terms with
    | none => simp [h1, h2] at hSat
    | some pops => exact ⟨pushes, pops, rfl, rfl⟩

private theorem collectLinMemOp_term_some {d : CanonicalDescriptor} {pub w : TableAssignment}
    {wantOp : String} : ∀ {terms : List EmitLinMemTerm} {out : List (List Fp61)},
    collectLinMemOp d pub w wantOp terms = some out →
    ∀ term ∈ terms, ∃ tups, linmemTermCollect d pub w term = some tups
  | [], _, _, _, h => absurd h List.not_mem_nil
  | term :: rest, out, h, tm, htm => by
    unfold collectLinMemOp at h
    cases h1 : linmemTermCollect d pub w term with
    | none => simp [h1] at h
    | some tups =>
      cases h2 : collectLinMemOp d pub w wantOp rest with
      | none => simp [h1, h2] at h
      | some restOut =>
        rcases List.mem_cons.mp htm with rfl | htm
        · exact ⟨tups, h1⟩
        · exact collectLinMemOp_term_some h2 tm htm

private theorem perm_col_eval {d : CanonicalDescriptor} {logPerm : Nat}
    (pub w : TableAssignment) (b : Nat) :
    (evalEmitColAt (d := d) pub w (zkPermTable logPerm) b "idx" = Fp61.ofNat b) ∧
    (evalEmitColAt (d := d) pub w (zkPermTable logPerm) b "is_last_blk" = pub "perm" "is_last_blk" b) ∧
    (evalEmitColAt (d := d) pub w (zkPermTable logPerm) b "is_chain_src" = pub "perm" "is_chain_src" b) ∧
    (evalEmitColAt (d := d) pub w (zkPermTable logPerm) b "is_chain_dst" = pub "perm" "is_chain_dst" b) ∧
    (∀ l < 8, evalEmitColAt (d := d) pub w (zkPermTable logPerm) b s!"pop_in_{l}" = pub "perm" s!"pop_in_{l}" b) ∧
    (∀ l < 8, evalEmitColAt (d := d) pub w (zkPermTable logPerm) b s!"pad_in_{l}" = pub "perm" s!"pad_in_{l}" b) ∧
    (∀ k < 4, evalEmitColAt (d := d) pub w (zkPermTable logPerm) b s!"h{k}" = pub "perm" s!"h{k}" b) ∧
    (∀ i < 12, evalEmitColAt (d := d) pub w (zkPermTable logPerm) b (inputName i) = w "perm" (inputName i) b) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro l hl; match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  · intro l hl; match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  · intro k hk; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl

/-- Generic in-circuit segment commitment soundness: if a descriptor satisfies the shared
    `zkCommitGates` and `zkCommitBuses` over a byte table `bt` (`logBytes` rows, committed bytes
    `< 256` on live rows) and `perm` (`logPerm` rows), then for every valid public segment layout
    `sp` with commitment `commit`, the raw bytes of `sp` in `bt` commit to `commit` under the
    4-limb blinding salt committed in `perm` row `sp.blk0`. -/
theorem zkSegmentBinding_sound
    {d : CanonicalDescriptor} {pub w : TableAssignment}
    {bt : EmitTable} {byteTable liveCol byteCol : String} {logPerm : Nat}
    (hBt : d.tables.find? (fun t => t.name == byteTable) = some bt)
    (_hBtName : bt.name = byteTable)
    (hAccBnd : d.tables.find? (fun t => t.name == "acc_bnd") = some (zkAccBndTable bt.logRows))
    (hPerm : d.tables.find? (fun t => t.name == "perm") = some (zkPermTable logPerm))
    (hNlt : 1 <<< bt.logRows < p61)
    (hPlt : 1 <<< logPerm < p61)
    (hColI : ∀ r, evalEmitColAt (d := d) pub w bt r "i" = Fp61.ofNat r)
    (hColLive : ∀ r, evalEmitColAt (d := d) pub w bt r liveCol = pub byteTable liveCol r)
    (hColByte : ∀ r, evalEmitColAt (d := d) pub w bt r byteCol = w byteTable byteCol r)
    (hColCstart : ∀ r, evalEmitColAt (d := d) pub w bt r "is_cstart" = pub byteTable "is_cstart" r)
    (hColCend : ∀ r, evalEmitColAt (d := d) pub w bt r "is_cend" = pub byteTable "is_cend" r)
    (hColBlk : ∀ r, evalEmitColAt (d := d) pub w bt r "seg_blk" = pub byteTable "seg_blk" r)
    (hColLane : ∀ r, evalEmitColAt (d := d) pub w bt r "seg_lane" = pub byteTable "seg_lane" r)
    (hColAccIn : ∀ r, evalEmitColAt (d := d) pub w bt r "acc_in" = w byteTable "acc_in" r)
    (hColAccOut : ∀ r, evalEmitColAt (d := d) pub w bt r "acc_out" = w byteTable "acc_out" r)
    (hGates : ∀ g ∈ zkCommitGates byteTable liveCol byteCol, polyGateSat d pub w g = true)
    (hBuses : ∀ b ∈ zkCommitBuses byteTable, linmemBusSat d pub w b = true)
    {sp : SegSpanSpec} {commit : List Nat}
    (hLay : ValidSegLayout byteTable liveCol (1 <<< bt.logRows) (1 <<< logPerm) pub sp commit)
    (hBytesLt : ∀ r, sp.start ≤ r → r < sp.start + sp.len → (w byteTable byteCol r).val < 256) :
    let spanBytes := (List.range sp.len).map fun o => (w byteTable byteCol (sp.start + o)).val
    let salt := (List.range 4).map fun k => (w "perm" (inputName (8 + k)) sp.blk0).val
    zkSegmentCommit spanBytes salt = commit := by
  -- 1. `acc_chain`: `acc_in[r + 1] = acc_out[r]` for every `r + 1 < N`.
  have hAccChain : ∀ r, r + 1 < 1 <<< bt.logRows → w byteTable "acc_in" (r + 1) = w byteTable "acc_out" r := by
    intro r hr
    have hSat := hBuses (zkAccChainBus byteTable) (by simp [zkCommitBuses])
    obtain ⟨pushes, pops, hPush, hPop⟩ := linmem_some_of_sat hSat
    let popTerm : EmitLinMemTerm :=
      { op := "pop", table := byteTable, multiplicity := .const 1,
        tuple := [.col "i", .col "acc_in"] }
    have hPopTerm : popTerm ∈ (zkAccChainBus byteTable).terms := by
      simp [zkAccChainBus, popTerm]
    obtain ⟨popTups, hPopCol⟩ := collectLinMemOp_term_some hPop popTerm hPopTerm
    have hInPop : [Fp61.ofNat (r + 1), w byteTable "acc_in" (r + 1)] ∈ pops := by
      rw [collectLinMemOp_mem hPop]
      refine ⟨popTerm, hPopTerm, rfl, popTups, hPopCol, ?_⟩
      rw [linmem_collect_mem hBt hPopCol]
      refine ⟨r + 1, hr, rfl, ?_⟩
      simp only [popTerm, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, hColI, hColAccIn]
    have hInPush := linmem_pop_mem_push hSat hPush hPop hInPop
    rw [collectLinMemOp_mem hPush] at hInPush
    obtain ⟨tm, htm, hto, ts, htc, htt⟩ := hInPush
    simp only [zkAccChainBus, List.mem_cons, List.not_mem_nil, or_false] at htm
    rcases htm with rfl | rfl | rfl | rfl
    · rw [linmem_collect_mem hBt htc] at htt
      obtain ⟨ρ, hρ, _, htEq⟩ := htt
      simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, evalEmitAdd,
        hColI, hColAccOut, LawfulCommRing.add_zero, List.cons.injEq, and_true] at htEq
      have hρEq : ρ + 1 = r + 1 := fp61_ofNat_inj_lt (by omega) (by omega)
        ((Fp61.ofNat_add_ring ρ 1).trans htEq.1)
      have hρr : ρ = r := by omega
      subst hρr
      exact htEq.2.symm
    · dsimp only at hto; exact absurd hto (by decide)
    · rw [linmem_collect_mem hAccBnd htc] at htt
      obtain ⟨ρ, hρ, hmul, htEq⟩ := htt
      have hρ0 : ρ = 0 := by
        have h2 : ρ < 2 := hρ
        match ρ, h2 with
        | 0, _ => rfl
        | 1, _ =>
          have : evalEmitExpr (evalEmitColAt (d := d) pub w (zkAccBndTable bt.logRows) 1) (.col "push") = Fp61.ofNat 0 := rfl
          rw [this] at hmul; cases hmul
      subst hρ0
      simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, List.cons.injEq, and_true] at htEq
      have h0 : evalEmitColAt (d := d) pub w (zkAccBndTable bt.logRows) 0 "pos" = Fp61.ofNat 0 := rfl
      rw [h0] at htEq
      have := fp61_ofNat_inj_lt (by decide) (by omega) htEq.1
      omega
    · dsimp only at hto; exact absurd hto (by decide)
  -- 2. `seg_acc_step` on every row of `sp`.
  have hAccStep : ∀ r, sp.start ≤ r → r < sp.start + sp.len →
      w byteTable "acc_out" r =
        CommRingOps.add
          (CommRingOps.mul
            (CommRingOps.sub (Fp61.ofNat 1) (pub byteTable "is_cstart" r))
            (CommRingOps.mul (Fp61.ofNat zkSegBase) (w byteTable "acc_in" r)))
          (CommRingOps.add (w byteTable byteCol r) (Fp61.ofNat 1)) := by
    intro r hr1 hr2
    let stepGate : EmitPolyGate :=
      { name := "seg_acc_step", table := byteTable,
        expr := .mul [.col liveCol, .sub (.col "acc_out")
          (.add [.mul [.sub (.const 1) (.col "is_cstart"), .mul [.const zkSegBase, .col "acc_in"]],
            .col byteCol, .const 1])] }
    have hGateMem : stepGate ∈ zkCommitGates byteTable liveCol byteCol := by
      simp [zkCommitGates, stepGate]
    have hG := hGates stepGate hGateMem
    unfold polyGateSat at hG
    rw [hBt] at hG
    have hr := beq_iff_eq.mp (List.all_eq_true.mp hG r (List.mem_range.mpr (by have := hLay.in_rows; omega)))
    simp only [stepGate, evalEmitExpr, evalEmitMul, evalEmitAdd, hColLive, hColAccOut, hColCstart,
      hColAccIn, hColByte, LawfulCommRing.mul_one, LawfulCommRing.add_zero] at hr
    rw [hLay.live_on r hr1 hr2, fp1_mul] at hr
    exact LawfulCommRing.eq_of_sub_eq_zero hr
  -- 3. Chunk packing induction: at end of chunk `j`, `acc_out[rEnd] = Fp61.ofNat (zkPackChunk chunk_j)`.
  have hChunkAcc : ∀ j, j < zkSegNumLimbs sp.len →
      let r0 := sp.start + zkSegChunkWidth * j
      let cLen := min zkSegChunkWidth (sp.start + sp.len - r0)
      let bs := (List.range cLen).map fun o => (w byteTable byteCol (r0 + o)).val
      w byteTable "acc_out" (r0 + cLen - 1) = Fp61.ofNat (zkPackChunk bs) := by
    intro j hj
    dsimp only
    have hCLenPos : 0 < min zkSegChunkWidth (sp.start + sp.len - (sp.start + zkSegChunkWidth * j)) := by
      unfold zkSegNumLimbs zkSegChunkWidth at hj
      dsimp only [zkSegChunkWidth]
      omega
    have hInd : ∀ m, 1 ≤ m → m ≤ min zkSegChunkWidth (sp.start + sp.len - (sp.start + zkSegChunkWidth * j)) →
        w byteTable "acc_out" (sp.start + zkSegChunkWidth * j + m - 1) =
          Fp61.ofNat (zkPackChunk ((List.range m).map fun o =>
            (w byteTable byteCol (sp.start + zkSegChunkWidth * j + o)).val)) := by
      intro m hm1 hm2
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          simp only [Nat.add_sub_cancel, Nat.add_zero, List.range_one, List.map_singleton,
            zkPackChunk, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
          have hr1 : sp.start ≤ sp.start + zkSegChunkWidth * j := by omega
          have hr2 : sp.start + zkSegChunkWidth * j < sp.start + sp.len := by omega
          rw [hAccStep _ hr1 hr2, hLay.cstart_on _ hr1 hr2]
          have hMod0 : (sp.start + zkSegChunkWidth * j - sp.start) % zkSegChunkWidth = 0 := by
            rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_right zkSegChunkWidth j
          simp only [hMod0, beq_self_eq_true, ↓reduceIte, LawfulCommRing.sub_self,
            LawfulCommRing.zero_mul, LawfulCommRing.zero_add]
          rw [Fp61.ofNat_add_ring, fp_ofNat_val]
        | succ m' =>
          have hPrev := ih (by omega) (by omega)
          have hPrevIdx : sp.start + zkSegChunkWidth * j + (m' + 1) - 1 =
              sp.start + zkSegChunkWidth * j + m' := by omega
          have hCurIdx : sp.start + zkSegChunkWidth * j + (m' + 1 + 1) - 1 =
              sp.start + zkSegChunkWidth * j + m' + 1 := by omega
          rw [hPrevIdx] at hPrev
          rw [hCurIdx]
          have hr1 : sp.start ≤ sp.start + zkSegChunkWidth * j + m' + 1 := by omega
          have hr2 : sp.start + zkSegChunkWidth * j + m' + 1 < sp.start + sp.len := by omega
          have hrN : sp.start + zkSegChunkWidth * j + m' + 1 < 1 <<< bt.logRows := by
            have := hLay.in_rows; omega
          rw [hAccStep _ hr1 hr2, hLay.cstart_on _ hr1 hr2]
          have hModNe : ((sp.start + zkSegChunkWidth * j + m' + 1 - sp.start) % zkSegChunkWidth == 0) = false := by
            have hSub : sp.start + zkSegChunkWidth * j + m' + 1 - sp.start = zkSegChunkWidth * j + (m' + 1) := by omega
            have hSmall : m' + 1 < zkSegChunkWidth := by omega
            rw [hSub, Nat.mul_add_mod, Nat.mod_eq_of_lt hSmall]
            exact beq_eq_false_iff_ne.mpr (by omega)
          rw [hModNe]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hSub10 : CommRingOps.sub (Fp61.ofNat 1) (Fp61.ofNat 0) = Fp61.ofNat 1 := by decide
          rw [hSub10, fp1_mul, hAccChain _ hrN, hPrev, fp_ofNat_mul, Nat.mul_comm zkSegBase]
          have hRhs : List.range (m' + 1 + 1) = List.range (m' + 1) ++ [m' + 1] := List.range_succ
          rw [hRhs, List.map_append, List.map_singleton, zkPackChunk_snoc]
          have hIdxEq : sp.start + zkSegChunkWidth * j + m' + 1 = sp.start + zkSegChunkWidth * j + (m' + 1) := by omega
          rw [hIdxEq, Fp61.ofNat_add_ring, Fp61.ofNat_add_ring, fp_ofNat_val]
    exact hInd _ hCLenPos (Nat.le_refl _)
  -- 4. `seg_limbs`: every active `(blk, lane)` of `perm` receives its packed limb.
  have hPermLimb : ∀ b, b < zkSegNumBlocks sp.len → ∀ lane, lane < 8 →
      let spanBytes := (List.range sp.len).map fun o => (w byteTable byteCol (sp.start + o)).val
      (w "perm" (inputName lane) (sp.blk0 + b)).val = (zkPackSegmentLimbs spanBytes).getD (8 * b + lane) 0 := by
    intro b hb lane hlane
    dsimp only
    let spanBytes := (List.range sp.len).map fun o => (w byteTable byteCol (sp.start + o)).val
    have hSpanLen : spanBytes.length = sp.len := by simp [spanBytes]
    by_cases hAct : 8 * b + lane < zkSegNumLimbs sp.len
    · -- Active lane: popped via `seg_limbs`.
      have hSat := hBuses (zkSegLimbsBus byteTable) (by simp [zkCommitBuses])
      obtain ⟨pushes, pops, hPush, hPop⟩ := linmem_some_of_sat hSat
      let popTerm : EmitLinMemTerm :=
        { op := "pop", table := "perm", multiplicity := .col s!"pop_in_{lane}",
          tuple := [.col "idx", .const lane, .col s!"in_{lane}"] }
      have hPopTerm : popTerm ∈ (zkSegLimbsBus byteTable).terms := by
        simp only [zkSegLimbsBus, List.mem_cons, List.mem_map, List.mem_range]
        exact Or.inr ⟨lane, hlane, rfl⟩
      obtain ⟨popTups, hPopCol⟩ := collectLinMemOp_term_some hPop popTerm hPopTerm
      have hPermRow : sp.blk0 + b < 1 <<< logPerm := by have := hLay.in_perm; omega
      have hPermEval := perm_col_eval (d := d) (logPerm := logPerm) pub w (sp.blk0 + b)
      have hPopMul : evalEmitExpr (evalEmitColAt (d := d) pub w (zkPermTable logPerm) (sp.blk0 + b))
          (.col s!"pop_in_{lane}") = Fp61.ofNat 1 := by
        show evalEmitColAt pub w _ _ _ = _
        rw [hPermEval.2.2.2.2.1 lane hlane, hLay.pop_in_on b hb lane hlane]
        simp [hAct]
      have hInName : s!"in_{lane}" = inputName lane := rfl
      have hInPop : [Fp61.ofNat (sp.blk0 + b), Fp61.ofNat lane, w "perm" (inputName lane) (sp.blk0 + b)] ∈ pops := by
        rw [collectLinMemOp_mem hPop]
        refine ⟨popTerm, hPopTerm, rfl, popTups, hPopCol, ?_⟩
        rw [linmem_collect_mem hPerm hPopCol]
        refine ⟨sp.blk0 + b, hPermRow, hPopMul, ?_⟩
        simp only [popTerm, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr,
          hPermEval.1, hInName, hPermEval.2.2.2.2.2.2.2 lane (by omega)]
      have hInPush := linmem_pop_mem_push hSat hPush hPop hInPop
      rw [collectLinMemOp_mem hPush] at hInPush
      obtain ⟨tm, htm, hto, ts, htc, htt⟩ := hInPush
      simp only [zkSegLimbsBus, List.mem_cons, List.mem_map, List.mem_range] at htm
      rcases htm with rfl | ⟨l', _, rfl⟩
      · rw [linmem_collect_mem hBt htc] at htt
        obtain ⟨r, hr, hCend, htEq⟩ := htt
        simp only [evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr, hColCend, hColBlk,
          hColLane, hColAccOut, List.cons.injEq, and_true] at hCend htEq
        let j := 8 * b + lane
        have hjDiv : j / 8 = b := by omega
        have hjMod : j % 8 = lane := by omega
        have hReq := hLay.cend_unique r hr hCend j hAct (hjDiv ▸ htEq.1) (hjMod ▸ htEq.2.1)
        have hEndEq : min (sp.start + zkSegChunkWidth * (j + 1)) (sp.start + sp.len) - 1 =
            sp.start + zkSegChunkWidth * j +
              min zkSegChunkWidth (sp.start + sp.len - (sp.start + zkSegChunkWidth * j)) - 1 := by
          have hMul : zkSegChunkWidth * (j + 1) = zkSegChunkWidth * j + zkSegChunkWidth :=
            Nat.mul_succ zkSegChunkWidth j
          have hJlt : zkSegChunkWidth * j < sp.len := by
            unfold zkSegNumLimbs zkSegChunkWidth at hAct
            unfold zkSegChunkWidth
            omega
          omega
        rw [hReq, hEndEq] at htEq
        have hAcc := hChunkAcc j hAct
        rw [hAcc] at htEq
        have hSlice : ((List.range (min zkSegChunkWidth (sp.start + sp.len - (sp.start + zkSegChunkWidth * j)))).map
            fun o => (w byteTable byteCol (sp.start + zkSegChunkWidth * j + o)).val) =
            (spanBytes.drop (zkSegChunkWidth * j)).take zkSegChunkWidth := by
          apply List.ext_getElem?
          intro o
          simp only [List.getElem?_map, List.getElem?_take, List.getElem?_drop, spanBytes]
          by_cases ho : o < min zkSegChunkWidth (sp.start + sp.len - (sp.start + zkSegChunkWidth * j))
          · have ho1 : o < zkSegChunkWidth := by omega
            have ho2 : zkSegChunkWidth * j + o < sp.len := by omega
            simp only [ho1, ↓reduceIte, List.getElem?_range ho, List.getElem?_range ho2,
              Option.map_some, Nat.add_assoc]
          · by_cases ho1 : o < zkSegChunkWidth
            · have hle1 : (List.range (min zkSegChunkWidth (sp.start + sp.len - (sp.start + zkSegChunkWidth * j)))).length ≤ o := by
                rw [List.length_range]; omega
              have hle2 : (List.range sp.len).length ≤ zkSegChunkWidth * j + o := by
                rw [List.length_range]; omega
              simp only [ho1, ↓reduceIte, List.getElem?_eq_none hle1, List.getElem?_eq_none hle2, Option.map_none]
            · have hle1 : (List.range (min zkSegChunkWidth (sp.start + sp.len - (sp.start + zkSegChunkWidth * j)))).length ≤ o := by
                rw [List.length_range]; omega
              simp only [ho1, ↓reduceIte, List.getElem?_eq_none hle1, Option.map_none]
        rw [hSlice] at htEq
        have hChunkLt : zkPackChunk ((spanBytes.drop (zkSegChunkWidth * j)).take zkSegChunkWidth) < p61 := by
          refine zkPackChunk_lt_p61 (by simp only [List.length_take, List.length_drop]; exact Nat.min_le_left _ _) ?_
          intro x hx
          have hxM := List.mem_of_mem_drop (List.mem_of_mem_take hx)
          obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hxM
          exact hBytesLt _ (by omega) (by have := List.mem_range.mp ho; omega)
        have hValEq : (w "perm" (inputName lane) (sp.blk0 + b)).val =
            zkPackChunk ((spanBytes.drop (zkSegChunkWidth * j)).take zkSegChunkWidth) := by
          have := congrArg Fp61.val htEq.2.2
          simp only [Fp61.ofNat, Nat.mod_eq_of_lt hChunkLt] at this
          exact this.symm
        rw [hValEq, List.getD_eq_getElem?_getD]
        have hLimbAt : (zkPackSegmentLimbs spanBytes)[8 * b + lane]? =
            some (zkPackChunk ((spanBytes.drop (zkSegChunkWidth * j)).take zkSegChunkWidth)) := by
          unfold zkPackSegmentLimbs
          rw [hSpanLen, List.getElem?_map, List.getElem?_range hAct, Option.map_some]
        rw [hLimbAt]; rfl
      · dsimp only at hto; exact absurd hto (by decide)
    · -- Padding lane: forced to `0` by `pad_in_{lane}` gate.
      let padGate : EmitPolyGate :=
        { name := s!"pad_in_{lane}", table := "perm",
          expr := .mul [.col s!"pad_in_{lane}", .col s!"in_{lane}"] }
      have hGateMem : padGate ∈ zkCommitGates byteTable liveCol byteCol := by
        simp only [zkCommitGates, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨lane, hlane, rfl⟩)
      have hG := hGates padGate hGateMem
      unfold polyGateSat at hG
      rw [hPerm] at hG
      have hPermRow : sp.blk0 + b < 1 <<< logPerm := by have := hLay.in_perm; omega
      have hGr := beq_iff_eq.mp (List.all_eq_true.mp hG (sp.blk0 + b) (List.mem_range.mpr hPermRow))
      have hPermEval := perm_col_eval (d := d) (logPerm := logPerm) pub w (sp.blk0 + b)
      have hInName : s!"in_{lane}" = inputName lane := rfl
      simp only [padGate, evalEmitExpr, evalEmitMul, LawfulCommRing.mul_one,
        hPermEval.2.2.2.2.2.1 lane hlane, hInName, hPermEval.2.2.2.2.2.2.2 lane (by omega)] at hGr
      rw [hLay.pad_in_on b hb lane hlane] at hGr
      simp only [hAct, ↓reduceIte] at hGr
      rw [fp1_mul] at hGr
      have hZero : (w "perm" (inputName lane) (sp.blk0 + b)).val = 0 := congrArg Fp61.val hGr
      rw [hZero, List.getD_eq_getElem?_getD]
      have hNone : (zkPackSegmentLimbs spanBytes)[8 * b + lane]? = none := by
        apply List.getElem?_eq_none
        simp only [zkPackSegmentLimbs, List.length_map, List.length_range, hSpanLen]
        omega
      rw [hNone]; rfl
  -- 5. `sboxGates`: every `perm` row computes `zkPoseidon2Compress`.
  have hPermRowOut : ∀ b, b < zkSegNumBlocks sp.len →
      (outputExprs.map fun e => (evalEmitExpr (evalEmitColAt (d := d) pub w (zkPermTable logPerm) (sp.blk0 + b)) e).val) =
        zkPoseidon2Compress ((List.range 12).map fun i => (w "perm" (inputName i) (sp.blk0 + b)).val) := by
    intro b hb
    have hRow : sp.blk0 + b < 1 <<< logPerm := by have := hLay.in_perm; omega
    have hPermEval := perm_col_eval (d := d) (logPerm := logPerm) pub w (sp.blk0 + b)
    have hSbox : ∀ nx ∈ sboxSchedule,
        CommRingOps.sub (evalEmitColAt (d := d) pub w (zkPermTable logPerm) (sp.blk0 + b) nx.1)
          (ringPow (evalEmitExpr (evalEmitColAt (d := d) pub w (zkPermTable logPerm) (sp.blk0 + b)) nx.2.toExpr) 3) =
        Fp61.ofNat 0 := by
      intro nx hnx
      let sboxGate : EmitPolyGate :=
        { name := s!"sbox_{nx.1}", table := "perm",
          expr := .sub (.col nx.1) (.pow nx.2.toExpr 3) }
      have hGMem : sboxGate ∈ zkCommitGates byteTable liveCol byteCol := by
        simp only [zkCommitGates, Guardrail.sboxGates, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨nx, hnx, rfl⟩))
      have hG := hGates sboxGate hGMem
      unfold polyGateSat at hG
      rw [hPerm] at hG
      exact beq_iff_eq.mp (List.all_eq_true.mp hG (sp.blk0 + b) (List.mem_range.mpr hRow))
    have hS := zkPoseidon2_perm_sound (evalEmitColAt (d := d) pub w (zkPermTable logPerm) (sp.blk0 + b)) hSbox
    rw [hS]
    apply congrArg zkPoseidon2Compress
    apply List.map_congr_left
    intro i hi
    rw [hPermEval.2.2.2.2.2.2.2 i (List.mem_range.mp hi)]
  -- 6. `perm_chain`: row `sp.blk0 + b + 1` receives row `sp.blk0 + b`'s output in `in_8..11`.
  have hPermChain : ∀ b, b + 1 < zkSegNumBlocks sp.len →
      ((List.range 4).map fun k => (w "perm" (inputName (8 + k)) (sp.blk0 + b + 1)).val) =
        (outputExprs.map fun e =>
          (evalEmitExpr (evalEmitColAt (d := d) pub w (zkPermTable logPerm) (sp.blk0 + b)) e).val) := by
    intro b hb
    have hSat := hBuses zkPermChainBus (by simp [zkCommitBuses])
    obtain ⟨pushes, pops, hPush, hPop⟩ := linmem_some_of_sat hSat
    let popTerm : EmitLinMemTerm :=
      { op := "pop", table := "perm", multiplicity := .col "is_chain_dst",
        tuple := .col "idx" :: (List.range 4).map fun k => .col s!"in_{8 + k}" }
    have hPopTerm : popTerm ∈ zkPermChainBus.terms := by simp [zkPermChainBus, popTerm]
    obtain ⟨popTups, hPopCol⟩ := collectLinMemOp_term_some hPop popTerm hPopTerm
    have hRow1 : sp.blk0 + (b + 1) < 1 <<< logPerm := by have := hLay.in_perm; omega
    have hPE1 := perm_col_eval (d := d) (logPerm := logPerm) pub w (sp.blk0 + (b + 1))
    have hPopMul : evalEmitExpr (evalEmitColAt (d := d) pub w (zkPermTable logPerm) (sp.blk0 + (b + 1)))
        (.col "is_chain_dst") = Fp61.ofNat 1 := by
      show evalEmitColAt pub w _ _ _ = _
      rw [hPE1.2.2.2.1, hLay.chain_dst_on (b + 1) (by omega) hb]
    have hInPop : (Fp61.ofNat (sp.blk0 + (b + 1)) ::
        (List.range 4).map fun k => w "perm" (inputName (8 + k)) (sp.blk0 + (b + 1))) ∈ pops := by
      rw [collectLinMemOp_mem hPop]
      refine ⟨popTerm, hPopTerm, rfl, popTups, hPopCol, ?_⟩
      rw [linmem_collect_mem hPerm hPopCol]
      refine ⟨sp.blk0 + (b + 1), hRow1, hPopMul, ?_⟩
      simp only [popTerm, evalEmitTuple, List.map_cons, evalEmitExpr, hPE1.1, List.map_map]
      congr 1
    have hInPush := linmem_pop_mem_push hSat hPush hPop hInPop
    rw [collectLinMemOp_mem hPush] at hInPush
    obtain ⟨tm, htm, hto, ts, htc, htt⟩ := hInPush
    simp only [zkPermChainBus, List.mem_cons, List.not_mem_nil, or_false] at htm
    rcases htm with rfl | rfl
    · rw [linmem_collect_mem hPerm htc] at htt
      obtain ⟨r, hr, _, htEq⟩ := htt
      have hrP : r < 1 <<< logPerm := hr
      have hPEr := perm_col_eval (d := d) (logPerm := logPerm) pub w r
      simp only [evalEmitTuple, List.map_cons, evalEmitExpr, evalEmitAdd, hPEr.1,
        LawfulCommRing.add_zero, List.cons.injEq] at htEq
      have hrEq : r + 1 = sp.blk0 + (b + 1) := fp61_ofNat_inj_lt (by omega) (by omega)
        ((Fp61.ofNat_add_ring r 1).trans htEq.1)
      have hrb : r = sp.blk0 + b := by omega
      subst hrb
      have hAdd : sp.blk0 + b + 1 = sp.blk0 + (b + 1) := by omega
      rw [hAdd]
      have hMap := congrArg (List.map Fp61.val) htEq.2.symm
      simpa [List.map_map, Function.comp_def] using hMap
    · dsimp only at hto; exact absurd hto (by decide)
  -- 7. Induction over blocks `0 .. zkSegNumBlocks sp.len`.
  let spanBytes := (List.range sp.len).map fun o => (w byteTable byteCol (sp.start + o)).val
  let salt := (List.range 4).map fun k => (w "perm" (inputName (8 + k)) sp.blk0).val
  let stepChain (chain : List Nat) (b : Nat) : List Nat :=
    let data := (List.range 8).map fun lane => (zkPackSegmentLimbs spanBytes).getD (8 * b + lane) 0
    zkPoseidon2Compress (data ++ chain)
  have hBlockFold : ∀ m, 1 ≤ m → m ≤ zkSegNumBlocks sp.len →
      (List.range m).foldl stepChain ((List.range 4).map fun k => salt.getD k 0 % p61) =
        (outputExprs.map fun e =>
          (evalEmitExpr (evalEmitColAt (d := d) pub w (zkPermTable logPerm) (sp.blk0 + (m - 1))) e).val) := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp only [Nat.sub_self, Nat.add_zero]
        have hOut0 := hPermRowOut 0 (by omega)
        rw [Nat.add_zero] at hOut0
        rw [hOut0]
        show zkPoseidon2Compress _ = zkPoseidon2Compress _
        apply congrArg zkPoseidon2Compress
        apply List.ext_getElem?
        intro i
        by_cases hi12 : i < 12
        · by_cases hi8 : i < 8
          · rw [List.getElem?_append_left (by simp [hi8])]
            simp only [List.getElem?_map, List.getElem?_range hi8, List.getElem?_range hi12,
              Option.map_some, Option.some.injEq]
            have hL := hPermLimb 0 (by omega) i hi8
            rw [Nat.add_zero] at hL
            exact hL.symm
          · rw [List.getElem?_append_right (by simp; omega)]
            have hik : i - 8 < 4 := by omega
            simp only [List.length_map, List.length_range, List.getElem?_map,
              List.getElem?_range hik, List.getElem?_range hi12, Option.map_some, Option.some.injEq]
            have hGet : salt.getD (i - 8) 0 = (w "perm" (inputName (8 + (i - 8))) sp.blk0).val := by
              rw [List.getD_eq_getElem?_getD]
              simp only [salt, List.getElem?_map, List.getElem?_range hik, Option.map_some, Option.getD_some]
            rw [hGet, Nat.mod_eq_of_lt (w "perm" _ _).isLt, show 8 + (i - 8) = i by omega]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      | succ m' =>
        rw [List.range_succ (n := m' + 1), List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hPrev := ih (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hPrev ⊢
        rw [hPrev]
        have hOutM := hPermRowOut (m' + 1) (by omega)
        rw [hOutM]
        show zkPoseidon2Compress _ = zkPoseidon2Compress _
        apply congrArg zkPoseidon2Compress
        have hCh := hPermChain m' (by omega)
        apply List.ext_getElem?
        intro i
        by_cases hi12 : i < 12
        · by_cases hi8 : i < 8
          · rw [List.getElem?_append_left (by simp [hi8])]
            simp only [List.getElem?_map, List.getElem?_range hi8, List.getElem?_range hi12,
              Option.map_some, Option.some.injEq]
            exact (hPermLimb (m' + 1) (by omega) i hi8).symm
          · rw [List.getElem?_append_right (by simp; omega)]
            have hik : i - 8 < 4 := by omega
            simp only [List.length_map, List.length_range, List.getElem?_map,
              List.getElem?_range hi12, Option.map_some]
            have hGet := congrArg (fun l => l[i - 8]?) hCh.symm
            simp only [List.getElem?_map, List.getElem?_range hik, Option.map_some] at hGet
            rw [hGet, Option.some.injEq, show 8 + (i - 8) = i by omega, Nat.add_assoc]
        · have hOutLen : outputExprs.length = 4 := by decide
          rw [List.getElem?_eq_none (by simp [hOutLen]; omega),
            List.getElem?_eq_none (by simp; omega)]
  -- 8. `commit_0..3`: final block output equals `commit`.
  have hNumBlkPos : 1 ≤ zkSegNumBlocks sp.len := by
    have := hLay.len_pos; unfold zkSegNumBlocks zkSegNumLimbs zkSegChunkWidth; omega
  have hSpanLen : spanBytes.length = sp.len := by simp [spanBytes]
  show zkSegmentCommit spanBytes salt = commit
  unfold zkSegmentCommit
  rw [hSpanLen]
  have hFold := hBlockFold (zkSegNumBlocks sp.len) hNumBlkPos (Nat.le_refl _)
  rw [hFold]
  have hLastRow : sp.blk0 + (zkSegNumBlocks sp.len - 1) = sp.blk0 + zkSegNumBlocks sp.len - 1 := by omega
  rw [hLastRow]
  have hRowLt : sp.blk0 + zkSegNumBlocks sp.len - 1 < 1 <<< logPerm := by have := hLay.in_perm; omega
  have hPE := perm_col_eval (d := d) (logPerm := logPerm) pub w (sp.blk0 + zkSegNumBlocks sp.len - 1)
  have hOutLen : outputExprs.length = 4 := by decide
  apply List.ext_getElem?
  intro k
  by_cases hk : k < 4
  · let commitGate : EmitPolyGate :=
      { name := s!"commit_{k}", table := "perm",
        expr := .mul [.col "is_last_blk", .sub (outputExprs.getD k (.const 0)) (.col s!"h{k}")] }
    have hGMem : commitGate ∈ zkCommitGates byteTable liveCol byteCol := by
      simp only [zkCommitGates, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨k, hk, rfl⟩
    have hG := hGates commitGate hGMem
    unfold polyGateSat at hG
    rw [hPerm] at hG
    have hGr := beq_iff_eq.mp (List.all_eq_true.mp hG _ (List.mem_range.mpr hRowLt))
    simp only [commitGate, evalEmitExpr, evalEmitMul, LawfulCommRing.mul_one, hPE.2.1,
      hPE.2.2.2.2.2.2.1 k hk] at hGr
    rw [hLay.last_blk_on, fp1_mul, hLay.h_on k hk] at hGr
    have hEq := LawfulCommRing.eq_of_sub_eq_zero hGr
    have hElem : commit[k]'(hLay.commit_len.symm ▸ hk) < p61 := hLay.commit_lt _ (List.getElem_mem _)
    have hGetC : commit.getD k 0 = commit[k]'(hLay.commit_len.symm ▸ hk) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hLay.commit_len.symm ▸ hk), Option.getD_some]
    rw [hGetC] at hEq
    have hOutAt : outputExprs.getD k (.const 0) = outputExprs[k]'(hOutLen.symm ▸ hk) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hOutLen.symm ▸ hk), Option.getD_some]
    rw [hOutAt] at hEq
    rw [List.getElem?_map, List.getElem?_eq_getElem (hOutLen.symm ▸ hk),
      List.getElem?_eq_getElem (hLay.commit_len.symm ▸ hk), Option.map_some, Option.some.injEq]
    have hVal := congrArg Fp61.val hEq
    simpa [Fp61.ofNat, Nat.mod_eq_of_lt hElem] using hVal
  · rw [List.getElem?_eq_none (by simp [hOutLen]; omega),
      List.getElem?_eq_none (by rw [hLay.commit_len]; omega)]

/-! ## 1. Hop 1: byte-class JSON `DetVpa` with redaction-bounded escapes & `Poseidon2` binding -/

/-- Byte to character class. `1 {`, `2 }`, `3 [`, `4 ]`, `5 "`, `6 \`, `7` ASCII letter, `8 ,`,
    `9 :`, `10` digit, `11` other printable ASCII, `12` JSON whitespace, `13` anything else (no
    transition consumes it). Class `0` is never produced by a byte: it marks padding rows. -/
def zkstripeByteClass (b : Nat) : Nat :=
  if b == 0x7B then 1
  else if b == 0x7D then 2
  else if b == 0x5B then 3
  else if b == 0x5D then 4
  else if b == 0x22 then 5
  else if b == 0x5C then 6
  else if b == 0x2C then 8
  else if b == 0x3A then 9
  else if 0x30 ≤ b && b ≤ 0x39 then 10
  else if (0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A) then 7
  else if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D then 12
  else if 0x21 ≤ b && b ≤ 0x7E then 11
  else 13

/-- Classes that may appear in a string body without changing state. -/
def zkStringBodyClasses : List Nat := [1, 2, 3, 4, 7, 8, 9, 10, 11, 12]

/-- Classes that may follow a backslash (`\"`, `\\`, `\n`/`\u`/..., `\/`). -/
def zkEscapeClasses : List Nat := [5, 6, 7, 11]

/-- States: `0` outside strings, `1` string body, `2` escape opened in clear text, `3` escape
    opened inside a redacted span. Clear transitions never read or enter `3`; redacted
    transitions only read `1` or `3`, never close a string and never touch the stack. -/
def zkstripeJsonVpaSpec : DetVpaConfinementSpec where
  initState := 0
  acceptState := 0
  padTrans := ⟨0, 0, 0, 0, 0, 0, 0⟩
  transitions :=
    [⟨0, 1, 0, 0, 1, 0, 1⟩, ⟨0, 3, 0, 0, 1, 0, 2⟩, ⟨0, 2, 0, 0, 0, 1, 1⟩, ⟨0, 4, 0, 0, 0, 1, 2⟩,
     ⟨0, 5, 0, 1, 0, 0, 0⟩] ++
    ([0, 7, 8, 9, 10, 11, 12].map fun c => ⟨0, c, 0, 0, 0, 0, 0⟩) ++
    (zkStringBodyClasses.map fun c => ⟨1, c, 0, 1, 0, 0, 0⟩) ++
    [⟨1, 6, 0, 2, 0, 0, 0⟩, ⟨1, 5, 0, 0, 0, 0, 0⟩] ++
    (zkEscapeClasses.map fun c => ⟨2, c, 0, 1, 0, 0, 0⟩) ++
    (zkStringBodyClasses.map fun c => ⟨1, c, 1, 1, 0, 0, 0⟩) ++
    [⟨1, 6, 1, 3, 0, 0, 0⟩] ++
    (zkEscapeClasses.map fun c => ⟨3, c, 1, 1, 0, 0, 0⟩)

theorem zkstripeJsonVpaSpec_length : zkstripeJsonVpaSpec.transitions.length = 43 := by decide

theorem zkstripeJsonVpaSpec_wf : zkstripeJsonVpaSpec.WF := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro t ht
  have hCheck : zkstripeJsonVpaSpec.transitions.all (fun tr =>
      decide (tr.st < p61 ∧ tr.ch < p61 ∧ (tr.red = 0 ∨ tr.red = 1) ∧ tr.nxt < p61 ∧
        (tr.call = 0 ∨ tr.call = 1) ∧ (tr.ret = 0 ∨ tr.ret = 1) ∧
        tr.call + tr.ret ≤ 1 ∧ tr.ssym < p61)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hCheck t ht)

/-- Base `DetVpa` descriptor (without the `Poseidon2` commitment extension). -/
def zkstripeJsonBaseDescriptor : CanonicalDescriptor :=
  compileDetVpaDescriptor zkstripeJsonVpaSpec 8 6 8

/-- Preprocessed `(byte, zkstripeByteClass byte)` lookup table for redacted bytes. -/
def zkstripeJsonByteClassTable : EmitTable :=
  { name := "bclass"
    logRows := 8
    columns := [
      .preprocessedIndex "b",
      .preprocessedValues "cls" ((List.range 256).map zkstripeByteClass),
      .committed "m"
    ] }

def zkstripeJsonByteClassPull : EmitLogUpPull :=
  { name := "byte_class"
    source := "tok"
    target := "bclass"
    selector := .col "red"
    multiplicity := "m"
    sourceTuple := [.col "byte", .col "ch"]
    targetTuple := [.col "b", .col "cls"] }

private def extendTokTable (t : EmitTable) : EmitTable :=
  if t.name == "tok" then
    { t with columns := t.columns ++ [
        .pubCol "is_cstart", .pubCol "is_cend", .pubCol "seg_blk", .pubCol "seg_lane",
        .committed "byte", .committed "acc_in", .committed "acc_out"
      ] }
  else t

/-- 256 bytes, 64 transition rows, mate gaps up to 256, 256-row verified byte-class table, and
    32-block hiding `Poseidon2` commitment binding for all redacted spans. -/
def zkstripeJsonDescriptor : CanonicalDescriptor :=
  let base := zkstripeJsonBaseDescriptor
  { tables := base.tables.map extendTokTable ++
      [zkstripeJsonByteClassTable, zkAccBndTable 8, zkPermTable zkSegPermLogRows]
    polyGates := base.polyGates ++ [mkBoolGate "red_bool" "tok" "red"] ++ zkCommitGates "tok" "red" "byte"
    logupPulls := base.logupPulls ++ [zkstripeJsonByteClassPull]
    linmemBuses := base.linmemBuses ++ zkCommitBuses "tok"
    beforeBounds := base.beforeBounds
    keccakCalls := [] }

private def zkJsonBaseTokTable : EmitTable :=
  { name := "tok"
    logRows := 8
    columns := [
      .preprocessedIndex "i",
      .committed "ch",
      .pubCol "red",
      .pubCol "pub_ch",
      .committed "st",
      .committed "nxt",
      .committed "depth",
      .committed "call",
      .committed "ret",
      .committed "ssym",
      .committed "mate"
    ] }

private def zkJsonTokTable : EmitTable :=
  extendTokTable zkJsonBaseTokTable

private theorem find_json_tok :
    zkstripeJsonDescriptor.tables.find? (fun t => t.name == "tok") = some zkJsonTokTable := rfl
private theorem find_json_bclass :
    zkstripeJsonDescriptor.tables.find? (fun t => t.name == "bclass") = some zkstripeJsonByteClassTable := rfl
private theorem find_json_acc_bnd :
    zkstripeJsonDescriptor.tables.find? (fun t => t.name == "acc_bnd") = some (zkAccBndTable 8) := rfl
private theorem find_json_perm :
    zkstripeJsonDescriptor.tables.find? (fun t => t.name == "perm") = some (zkPermTable zkSegPermLogRows) := rfl

set_option maxRecDepth 200000 in
/-- Projection: every satisfying assignment of the commitment-bound `zkstripeJsonDescriptor`
    satisfies the underlying `DetVpa` descriptor `zkstripeJsonBaseDescriptor`. -/
theorem zkstripeJson_sat_base (pub wit : TableAssignment)
    (hSat : Sat zkstripeJsonDescriptor pub wit) :
    Sat zkstripeJsonBaseDescriptor pub wit := by
  obtain ⟨hGates, hPulls, hBuses, hBef⟩ := hSat
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    have hg' := hGates g (List.mem_append_left _ (List.mem_append_left _ hg))
    simp only [zkstripeJsonBaseDescriptor, compileDetVpaDescriptor, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact hg'
  · intro p hp
    have hp' := hPulls p (List.mem_append_left _ hp)
    simp only [zkstripeJsonBaseDescriptor, compileDetVpaDescriptor, List.mem_singleton] at hp
    subst hp
    exact hp'
  · intro b hb
    have hb' := hBuses b (List.mem_append_left _ hb)
    simp only [zkstripeJsonBaseDescriptor, compileDetVpaDescriptor, List.mem_cons,
      List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact hb'
  · intro b hb
    have hb' := hBef b hb
    simp only [zkstripeJsonBaseDescriptor, compileDetVpaDescriptor, List.mem_singleton] at hb
    subst hb
    exact hb'

theorem zkstripeJson_sound (pub wit : TableAssignment)
    (hSat : Sat zkstripeJsonDescriptor pub wit) :
    DetVpaRunSpec zkstripeJsonVpaSpec 8 pub wit :=
  compileDetVpaDescriptor_sound zkstripeJsonVpaSpec zkstripeJsonVpaSpec_wf 8 6 8 (by decide) pub wit
    (zkstripeJson_sat_base pub wit hSat)

/-- On every redacted row `r`, `byte_class` forces `tok.byte[r] < 256` and
    `tok.ch[r] = zkstripeByteClass (tok.byte[r])`. -/
theorem zkstripeJson_redacted_byte_class (pub wit : TableAssignment)
    (hSat : Sat zkstripeJsonDescriptor pub wit) {r : Nat} (hr : r < 256)
    (hRed : pub "tok" "red" r = Fp61.ofNat 1) :
    (wit "tok" "byte" r).val < 256 ∧
    wit "tok" "ch" r = Fp61.ofNat (zkstripeByteClass (wit "tok" "byte" r).val) := by
  have hPull := hSat.2.1 zkstripeJsonByteClassPull (by simp [zkstripeJsonDescriptor])
  obtain ⟨b, hb, hTup, _⟩ := logupPullSat_sound_row
    (d := zkstripeJsonDescriptor) (p := zkstripeJsonByteClassPull)
    (src := zkJsonTokTable) (tgt := zkstripeJsonByteClassTable)
    find_json_tok find_json_bclass (by decide) hPull r hr hRed
  have hb256 : b < 256 := hb
  simp only [zkstripeJsonByteClassPull, evalEmitTuple, List.map, evalEmitExpr,
    List.cons.injEq, and_true] at hTup
  have hB : evalEmitColAt (d := zkstripeJsonDescriptor) pub wit zkstripeJsonByteClassTable b "b" =
      Fp61.ofNat b := rfl
  have hCls : evalEmitColAt (d := zkstripeJsonDescriptor) pub wit zkstripeJsonByteClassTable b "cls" =
      Fp61.ofNat (zkstripeByteClass b) := by
    show Fp61.ofNat ((((List.range 256).map zkstripeByteClass)[b]?).getD 0) = _
    rw [List.getElem?_map, List.getElem?_range hb256, Option.map_some, Option.getD_some]
  have hByte : evalEmitColAt (d := zkstripeJsonDescriptor) pub wit zkJsonTokTable r "byte" =
      wit "tok" "byte" r := rfl
  have hCh : evalEmitColAt (d := zkstripeJsonDescriptor) pub wit zkJsonTokTable r "ch" =
      wit "tok" "ch" r := rfl
  rw [hB, hCls, hByte, hCh] at hTup
  have hVal : (wit "tok" "byte" r).val = b := by
    have hv := congrArg Fp61.val hTup.1.symm
    have hblt : b < p61 := by unfold p61; omega
    simpa [Fp61.ofNat, Nat.mod_eq_of_lt hblt] using hv
  exact ⟨hVal ▸ hb256, hTup.2.symm.trans (by rw [hVal])⟩

/-- **In-circuit `Poseidon2` commitment binding for Hop 1 (`zkstripe_json`)**: for every redacted
    span `sp` with public commitment `commit`, the committed raw bytes in `tok.byte` are valid
    bytes `< 256`, match `zkstripeByteClass` in `tok.ch`, and hash to `commit` under the 4-limb
    blinding salt committed in `perm` row `sp.blk0`. -/
theorem zkstripeJson_commit_sound (pub wit : TableAssignment)
    (hSat : Sat zkstripeJsonDescriptor pub wit)
    {sp : SegSpanSpec} {commit : List Nat}
    (hLay : ValidSegLayout "tok" "red" 256 (1 <<< zkSegPermLogRows) pub sp commit) :
    let spanBytes := (List.range sp.len).map fun o => (wit "tok" "byte" (sp.start + o)).val
    let salt := (List.range 4).map fun k => (wit "perm" (inputName (8 + k)) sp.blk0).val
    (∀ o < sp.len,
      (wit "tok" "byte" (sp.start + o)).val < 256 ∧
      wit "tok" "ch" (sp.start + o) = Fp61.ofNat (zkstripeByteClass (wit "tok" "byte" (sp.start + o)).val)) ∧
    zkSegmentCommit spanBytes salt = commit := by
  have hEach : ∀ r, sp.start ≤ r → r < sp.start + sp.len →
      (wit "tok" "byte" r).val < 256 ∧
      wit "tok" "ch" r = Fp61.ofNat (zkstripeByteClass (wit "tok" "byte" r).val) :=
    fun r hr1 hr2 =>
      zkstripeJson_redacted_byte_class pub wit hSat (by have := hLay.in_rows; omega) (hLay.live_on r hr1 hr2)
  refine ⟨fun o ho => hEach (sp.start + o) (by omega) (by omega), ?_⟩
  exact zkSegmentBinding_sound (d := zkstripeJsonDescriptor) (pub := pub) (w := wit)
    (bt := zkJsonTokTable) (byteTable := "tok") (liveCol := "red") (byteCol := "byte")
    (logPerm := zkSegPermLogRows)
    find_json_tok rfl find_json_acc_bnd find_json_perm (by decide) (by decide)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun g hg => hSat.1 g (by simp only [zkstripeJsonDescriptor, List.mem_append]; exact Or.inr hg))
    (fun b hb => hSat.2.2.1 b (by simp only [zkstripeJsonDescriptor, List.mem_append]; exact Or.inr hb))
    hLay (fun r hr1 hr2 => (hEach r hr1 hr2).1)

theorem zk_spec_redacted :
    ∀ t ∈ zkstripeJsonVpaSpec.transitions, t.red = 1 →
      (t.st = 1 ∨ t.st = 3) ∧ (t.nxt = 1 ∨ t.nxt = 3) ∧ t.call = 0 ∧ t.ret = 0 := by
  decide

theorem zk_spec_clear :
    ∀ t ∈ zkstripeJsonVpaSpec.transitions, t.red = 0 → t.st ≠ 3 ∧ t.nxt ≠ 3 := by
  decide

theorem zk_spec_clear_det :
    ∀ t₁ ∈ zkstripeJsonVpaSpec.transitions, ∀ t₂ ∈ zkstripeJsonVpaSpec.transitions,
      t₁.red = 0 → t₂.red = 0 → t₁.st = t₂.st → t₁.ch = t₂.ch → t₁ = t₂ := by
  decide

theorem zk_spec_small : ∀ t ∈ zkstripeJsonVpaSpec.transitions,
    t.st < 4 ∧ t.ch < 14 ∧ t.red < 2 ∧ t.nxt < 4 ∧ t.call < 2 ∧ t.ret < 2 ∧ t.ssym < 3 := by
  decide

private theorem ofNat_eq_small {a b : Nat} (ha : a < 16) (hb : b < 16)
    (h : Fp61.ofNat a = Fp61.ofNat b) : a = b :=
  fp61_ofNat_inj_lt (by unfold p61; omega) (by unfold p61; omega) h

private theorem zk_row (pub wit : TableAssignment) (hSat : Sat zkstripeJsonDescriptor pub wit)
    (r : Nat) (hr : r < 1 <<< 8) :
    ∃ t ∈ zkstripeJsonVpaSpec.transitions,
      wit "tok" "st" r = Fp61.ofNat t.st ∧ wit "tok" "ch" r = Fp61.ofNat t.ch ∧
      pub "tok" "red" r = Fp61.ofNat t.red ∧ wit "tok" "nxt" r = Fp61.ofNat t.nxt ∧
      wit "tok" "call" r = Fp61.ofNat t.call ∧ wit "tok" "ret" r = Fp61.ofNat t.ret :=
  let ⟨_, hDelta, _⟩ := zkstripeJson_sound pub wit hSat
  let ⟨t, ht, hSt, hCh, hRed, hNxt, hCall, hRet, _⟩ := hDelta r hr
  ⟨t, ht, hSt, hCh, hRed, hNxt, hCall, hRet⟩

theorem zkstripeJson_redacted_interior (pub wit : TableAssignment)
    (hSat : Sat zkstripeJsonDescriptor pub wit) (r : Nat) (hr : r < 1 <<< 8)
    (hRed : pub "tok" "red" r = Fp61.ofNat 1) :
    (wit "tok" "st" r = Fp61.ofNat 1 ∨ wit "tok" "st" r = Fp61.ofNat 3) ∧
    (wit "tok" "nxt" r = Fp61.ofNat 1 ∨ wit "tok" "nxt" r = Fp61.ofNat 3) ∧
    wit "tok" "call" r = Fp61.ofNat 0 ∧ wit "tok" "ret" r = Fp61.ofNat 0 := by
  obtain ⟨t, ht, hSt, _, hR, hNxt, hCall, hRet⟩ := zk_row pub wit hSat r hr
  have hs := zk_spec_small t ht
  have hRed1 : t.red = 1 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hRed)
  obtain ⟨hS, hN, hC, hT⟩ := zk_spec_redacted t ht hRed1
  refine ⟨?_, ?_, by rw [hCall, hC], by rw [hRet, hT]⟩
  · rcases hS with h | h <;> rw [hSt, h] <;> simp
  · rcases hN with h | h <;> rw [hNxt, h] <;> simp

theorem zkstripeJson_redaction_exit (pub wit : TableAssignment)
    (hSat : Sat zkstripeJsonDescriptor pub wit) (r : Nat) (hr : r + 1 < 1 <<< 8)
    (hRed : pub "tok" "red" r = Fp61.ofNat 1) (hClear : pub "tok" "red" (r + 1) = Fp61.ofNat 0) :
    wit "tok" "st" (r + 1) = Fp61.ofNat 1 := by
  obtain ⟨_, _, _, _, hStep, _⟩ := zkstripeJson_sound pub wit hSat
  obtain ⟨t, ht, _, _, hR, hNxt, _, _⟩ := zk_row pub wit hSat r (by omega)
  obtain ⟨u, hu, hSu, _, hRu, _, _, _⟩ := zk_row pub wit hSat (r + 1) hr
  have hts := zk_spec_small t ht
  have hus := zk_spec_small u hu
  have hT1 : t.red = 1 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hRed)
  have hU0 : u.red = 0 := ofNat_eq_small (by omega) (by omega) (hRu.symm.trans hClear)
  have hLink : t.nxt = u.st :=
    ofNat_eq_small (by omega) (by omega) (hNxt.symm.trans ((hStep r hr).1.symm.trans hSu))
  have hN := (zk_spec_redacted t ht hT1).2.1
  have hU3 := (zk_spec_clear u hu hU0).1
  have hu1 : u.st = 1 := by omega
  rw [hSu, hu1]

theorem zkstripeJson_redaction_entry (pub wit : TableAssignment)
    (hSat : Sat zkstripeJsonDescriptor pub wit) (r : Nat) (hr : r + 1 < 1 <<< 8)
    (hClear : pub "tok" "red" r = Fp61.ofNat 0) (hRed : pub "tok" "red" (r + 1) = Fp61.ofNat 1) :
    wit "tok" "st" (r + 1) = Fp61.ofNat 1 := by
  obtain ⟨_, _, _, _, hStep, _⟩ := zkstripeJson_sound pub wit hSat
  obtain ⟨t, ht, _, _, hR, hNxt, _, _⟩ := zk_row pub wit hSat r (by omega)
  obtain ⟨u, hu, hSu, _, hRu, _, _, _⟩ := zk_row pub wit hSat (r + 1) hr
  have hts := zk_spec_small t ht
  have hus := zk_spec_small u hu
  have hT0 : t.red = 0 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hClear)
  have hU1 : u.red = 1 := ofNat_eq_small (by omega) (by omega) (hRu.symm.trans hRed)
  have hLink : t.nxt = u.st :=
    ofNat_eq_small (by omega) (by omega) (hNxt.symm.trans ((hStep r hr).1.symm.trans hSu))
  have hN3 := (zk_spec_clear t ht hT0).2
  have hS := (zk_spec_redacted u hu hU1).1
  have hu1 : u.st = 1 := by omega
  rw [hSu, hu1]

theorem zkstripeJson_clear_deterministic (pub wit : TableAssignment)
    (hSat : Sat zkstripeJsonDescriptor pub wit) (r : Nat) (hr : r < 1 <<< 8)
    (hClear : pub "tok" "red" r = Fp61.ofNat 0) :
    ∃ t ∈ zkstripeJsonVpaSpec.transitions, t.red = 0 ∧
      wit "tok" "st" r = Fp61.ofNat t.st ∧ pub "tok" "pub_ch" r = Fp61.ofNat t.ch ∧
      wit "tok" "nxt" r = Fp61.ofNat t.nxt ∧
      wit "tok" "call" r = Fp61.ofNat t.call ∧ wit "tok" "ret" r = Fp61.ofNat t.ret ∧
      ∀ u ∈ zkstripeJsonVpaSpec.transitions, u.red = 0 → u.st = t.st → u.ch = t.ch → u = t := by
  obtain ⟨hPT, _⟩ := zkstripeJson_sound pub wit hSat
  obtain ⟨t, ht, hSt, hCh, hR, hNxt, hCall, hRet⟩ := zk_row pub wit hSat r hr
  have hts := zk_spec_small t ht
  have hT0 : t.red = 0 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hClear)
  refine ⟨t, ht, hT0, hSt, (hPT r hr hClear).symm.trans hCh, hNxt, hCall, hRet, ?_⟩
  intro u hu hu0 hus huc
  exact zk_spec_clear_det u hu t ht hu0 hT0 hus huc

set_option maxRecDepth 200000 in
/-- `theorem` (`falsifier_json_substituted_redacted_span_rejected`):
    1. Entering a redacted span from a clear byte (state `1` via `zkstripeJson_redaction_entry`)
       with an unescaped quote (`0x22`, class `5`) has NO satisfying witness under ANY salt or
       commitment (the `byte_class` table forces `ch = 5` and no redacted transition from state `1`
       reads class `5`).
    2. Substituting benign ASCII (`0x61` = `'a'`) under the same zero salt cannot satisfy
       `zkstripeJsonDescriptor` against the public commitment of `[0x22]`. -/
theorem falsifier_json_substituted_redacted_span_rejected :
    let zeroSalt : List Nat := [0, 0, 0, 0]
    let quoteCommit := zkSegmentCommit [0x22] zeroSalt
    (∀ pub wit : TableAssignment, ∀ sp : SegSpanSpec,
      ValidSegLayout "tok" "red" 256 (1 <<< zkSegPermLogRows) pub sp quoteCommit →
      0 < sp.start → sp.len = 1 →
      pub "tok" "red" (sp.start - 1) = Fp61.ofNat 0 →
      wit "tok" "byte" sp.start = Fp61.ofNat 0x22 →
      ¬ Sat zkstripeJsonDescriptor pub wit) ∧
    (∀ pub wit : TableAssignment, ∀ sp : SegSpanSpec,
      ValidSegLayout "tok" "red" 256 (1 <<< zkSegPermLogRows) pub sp quoteCommit →
      sp.len = 1 →
      wit "tok" "byte" sp.start = Fp61.ofNat 0x61 →
      (∀ k < 4, wit "perm" (inputName (8 + k)) sp.blk0 = Fp61.ofNat 0) →
      ¬ Sat zkstripeJsonDescriptor pub wit) := by
  have hCommitNe : zkSegmentCommit [0x61] [0, 0, 0, 0] ≠ zkSegmentCommit [0x22] [0, 0, 0, 0] := by
    decide
  have hNoSt1Quote : ∀ t ∈ zkstripeJsonVpaSpec.transitions, t.st = 1 → t.red = 1 → t.ch ≠ 5 := by decide
  refine ⟨fun pub wit sp hLay hPos hLen hPrevClear hByte hSat => ?_,
          fun pub wit sp hLay hLen hByte hSalt hSat => ?_⟩
  · have hIn : sp.start < 256 := by have := hLay.in_rows; omega
    have hRed := hLay.live_on sp.start (Nat.le_refl _) (by omega)
    have hEntry : wit "tok" "st" sp.start = Fp61.ofNat 1 := by
      have hPrev : (sp.start - 1) + 1 = sp.start := by omega
      have hE := zkstripeJson_redaction_entry pub wit hSat (sp.start - 1) (by omega) hPrevClear (hPrev.symm ▸ hRed)
      rwa [hPrev] at hE
    have hBc := (zkstripeJson_redacted_byte_class pub wit hSat hIn hRed).2
    rw [hByte] at hBc
    have hCh5 : wit "tok" "ch" sp.start = Fp61.ofNat 5 := hBc
    obtain ⟨t, ht, hSt, hCh, hR, _, _, _⟩ := zk_row pub wit hSat sp.start hIn
    have hs := zk_spec_small t ht
    have hS1 : t.st = 1 := ofNat_eq_small (by omega) (by omega) (hSt.symm.trans hEntry)
    have hR1 : t.red = 1 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hRed)
    have hC5 : t.ch = 5 := ofNat_eq_small (by omega) (by omega) (hCh.symm.trans hCh5)
    exact hNoSt1Quote t ht hS1 hR1 hC5
  · have hBind := (zkstripeJson_commit_sound pub wit hSat hLay).2
    have hBytesEq : ((List.range sp.len).map fun o => (wit "tok" "byte" (sp.start + o)).val) = [0x61] := by
      rw [hLen]
      simp only [List.range_one, List.map_singleton, Nat.add_zero, hByte]
      rfl
    have hSaltEq : ((List.range 4).map fun k => (wit "perm" (inputName (8 + k)) sp.blk0).val) = [0, 0, 0, 0] := by
      have h0 := hSalt 0 (by decide)
      have h1 := hSalt 1 (by decide)
      have h2 := hSalt 2 (by decide)
      have h3 := hSalt 3 (by decide)
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, h0, h1, h2, h3]
      rfl
    rw [hBytesEq, hSaltEq] at hBind
    exact hCommitNe hBind

/-! ## 2. Hop 2: policy manifest schema as a `CborTreeAut` -/

def kV : List UInt8 := [0x76]
def kCap : List UInt8 := [0x63, 0x61, 0x70]
def kKinds : List UInt8 := [0x6B, 0x69, 0x6E, 0x64, 0x73]
def kSameCustomer : List UInt8 :=
  [0x73, 0x61, 0x6D, 0x65, 0x5F, 0x63, 0x75, 0x73, 0x74, 0x6F, 0x6D, 0x65, 0x72]
def kRefund : List UInt8 := [0x72, 0x65, 0x66, 0x75, 0x6E, 0x64]
def kWebhook : List UInt8 := [0x77, 0x65, 0x62, 0x68, 0x6F, 0x6F, 0x6B]

/-- Upper bound (exclusive) on a policy cap, in minor currency units. -/
def zkPolicyCapBound : Nat := 16777216

/-- Leaf classes: `1 "v"`, `2 "cap"`, `3 "kinds"`, `4 "same_customer"`, `5 "refund"`,
    `6 "webhook"`, `7` other text, `8` uint in `[2, 2^24)` or `0`, `9` uint `1`, `10` anything else. -/
def zkPolicyLeafClass : Dcbor.Cbor → Nat
  | .text b =>
    if b == kV then 1
    else if b == kCap then 2
    else if b == kKinds then 3
    else if b == kSameCustomer then 4
    else if b == kRefund then 5
    else if b == kWebhook then 6
    else 7
  | .uint n => if n == 1 then 9 else if n < zkPolicyCapBound then 8 else 10
  | _ => 10

/-- Manifest `{"v": 1, "cap": <uint < 2^24>, "kinds": [<"refund" | "webhook">, distinct, >= 1],
    "same_customer": 1}` in canonical key order. -/
def zkPolicyAut : CborTreeAut where
  numQ := 13
  numH := 5
  numLeafSym := 11
  acc := fun q => q == 12
  leafClass := zkPolicyLeafClass
  leafDelta := fun s => if s < 11 then some s else none
  hstartArr := 0
  hstepArr := fun h q =>
    if q == 5 then (if h == 0 then some 1 else if h == 2 then some 3 else none)
    else if q == 6 then (if h == 0 then some 2 else if h == 1 then some 3 else none)
    else none
  hfinalArr := fun h => if h == 1 || h == 2 || h == 3 then some 11 else none
  hstartMap := 0
  hstepMap := fun h qk qv =>
    if h == 0 && qk == 1 && qv == 9 then some 1
    else if h == 1 && qk == 2 && (qv == 8 || qv == 9) then some 2
    else if h == 2 && qk == 3 && qv == 11 then some 3
    else if h == 3 && qk == 4 && qv == 9 then some 4
    else none
  hfinalMap := fun h => if h == 4 then some 12 else none

theorem zkPolicyLeafClass_lt (v : Dcbor.Cbor) : zkPolicyLeafClass v < 11 := by
  cases v with
  | text b => simp only [zkPolicyLeafClass]; repeat' split <;> try omega
  | uint n => simp only [zkPolicyLeafClass]; repeat' split <;> try omega
  | _ => simp [zkPolicyLeafClass]

private theorem opt_lt_of_all {o : Option Nat} {n : Nat} (h : o.all (· < n) = true) :
    ∀ x, o = some x → x < n := by
  intro x hx
  subst hx
  simpa using h

theorem zkPolicyAut_wf : zkPolicyAut.WF := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, zkPolicyLeafClass_lt, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∀ s < 11, (zkPolicyAut.leafDelta s).all (· < 13) = true := by decide
    exact fun s hs => opt_lt_of_all (h s hs)
  · have h : ∀ h < 5, ∀ q < 13, (zkPolicyAut.hstepArr h q).all (· < 5) = true := by decide
    exact fun hh hhl q hq => opt_lt_of_all (h hh hhl q hq)
  · have h : ∀ h < 5, (zkPolicyAut.hfinalArr h).all (· < 13) = true := by decide
    exact fun hh hhl => opt_lt_of_all (h hh hhl)
  · have h : ∀ h < 5, ∀ qk < 13, ∀ qv < 13, (zkPolicyAut.hstepMap h qk qv).all (· < 5) = true := by
      decide
    exact fun hh hhl qk hqk qv hqv => opt_lt_of_all (h hh hhl qk hqk qv hqv)
  · have h : ∀ h < 5, (zkPolicyAut.hfinalMap h).all (· < 13) = true := by decide
    exact fun hh hhl => opt_lt_of_all (h hh hhl)

theorem zkPolicyAut_bounded : zkPolicyAut.BoundedFp61 :=
  ⟨zkPolicyAut_wf, by decide, by decide, by decide⟩

/-- 32 linearized steps, 32 transition rows. -/
def zkstripePolicyDescriptor : CanonicalDescriptor :=
  compileCborTreeAutDescriptor zkPolicyAut 5 5

theorem zkstripePolicy_sat_iff (v : Dcbor.Cbor)
    (hFit : (linearizeCborFrom zkPolicyAut 0 v).length ≤ 1 <<< 5) :
    (∃ w : TableAssignment, Sat zkstripePolicyDescriptor (cborTreePub zkPolicyAut 5 v) w) ↔
      acceptsCbor zkPolicyAut v = true :=
  compileCborTreeAutDescriptor_sat_iff zkPolicyAut zkPolicyAut_bounded 5 5 (by decide) (by decide) v hFit

/-- The sample manifest of the demo and the KAT: cap `5000`, both kinds. -/
def zkSamplePolicy : Dcbor.Cbor :=
  .map [(.text kV, .uint 1), (.text kCap, .uint 5000),
        (.text kKinds, .array [.text kRefund, .text kWebhook]), (.text kSameCustomer, .uint 1)]

theorem zkSamplePolicy_accepted : acceptsCbor zkPolicyAut zkSamplePolicy = true := by decide
theorem zkSamplePolicy_fits : (linearizeCborFrom zkPolicyAut 0 zkSamplePolicy).length = 19 := by decide

theorem zkPolicy_rejects_huge_cap :
    acceptsCbor zkPolicyAut
      (.map [(.text kV, .uint 1), (.text kCap, .uint zkPolicyCapBound),
             (.text kKinds, .array [.text kRefund]), (.text kSameCustomer, .uint 1)]) = false := by
  decide

theorem zkPolicy_rejects_missing_same_customer :
    acceptsCbor zkPolicyAut
      (.map [(.text kV, .uint 1), (.text kCap, .uint 5000), (.text kKinds, .array [.text kRefund])]) = false := by
  decide

theorem zkPolicy_rejects_repeated_kind :
    acceptsCbor zkPolicyAut
      (.map [(.text kV, .uint 1), (.text kCap, .uint 5000),
             (.text kKinds, .array [.text kRefund, .text kRefund]), (.text kSameCustomer, .uint 1)]) = false := by
  decide

/-! ## 3. Hop 3: `□ ¬ exfiltrate` over every outbound window, bound to `Poseidon2` commitments -/

def exfilOutTable (logOut : Nat) : EmitTable :=
  { name := "out", logRows := logOut, columns := [.preprocessedIndex "i", .pubCol "ob", .committed "m"] }

def exfilSecTable (logSec : Nat) : EmitTable :=
  { name := "sec", logRows := logSec
    columns := [
      .preprocessedIndex "i",
      .pubCol "sid", .pubCol "pos", .pubCol "slive",
      .pubCol "is_cstart", .pubCol "is_cend", .pubCol "seg_blk", .pubCol "seg_lane",
      .committed "sb", .committed "m", .committed "acc_in", .committed "acc_out"
    ] }

def exfilWinTable (logWin : Nat) : EmitTable :=
  { name := "win", logRows := logWin
    columns := [.pubCol "wsid", .pubCol "woff", .pubCol "wstart", .pubCol "wlive", .committed "m"] }

def exfilChkTable (logWin : Nat) : EmitTable :=
  { name := "chk", logRows := logWin
    columns := [.committed "live", .committed "sid", .committed "off", .committed "start",
                .committed "k", .committed "ov", .committed "sv", .committed "inv"] }

def exfilByteRngTable : EmitTable :=
  { name := "byte_rng", logRows := 8, columns := [.preprocessedIndex "b", .committed "m"] }

def exfilKRngTable : EmitTable :=
  { name := "k_rng", logRows := 3, columns := [.preprocessedIndex "k", .committed "m"] }

def exfilWindowCover : EmitLogUpPull :=
  { name := "window_cover", source := "chk", target := "win", selector := .col "live", multiplicity := "m"
    sourceTuple := [.col "sid", .col "off", .col "start"]
    targetTuple := [.col "wsid", .col "woff", .col "wstart"] }

def exfilOutByte : EmitLogUpPull :=
  { name := "out_byte", source := "chk", target := "out", selector := .col "live", multiplicity := "m"
    sourceTuple := [.add [.col "start", .col "k"], .col "ov"], targetTuple := [.col "i", .col "ob"] }

def exfilSecretByte : EmitLogUpPull :=
  { name := "secret_byte", source := "chk", target := "sec", selector := .col "live", multiplicity := "m"
    sourceTuple := [.col "sid", .add [.col "off", .col "k"], .const 1, .col "sv"]
    targetTuple := [.col "sid", .col "pos", .col "slive", .col "sb"] }

def exfilSecretByteRange : EmitLogUpPull :=
  { name := "secret_byte_range", source := "sec", target := "byte_rng",
    selector := .col "slive", multiplicity := "m",
    sourceTuple := [.col "sb"], targetTuple := [.col "b"] }

def exfilKInChunk : EmitLogUpPull :=
  { name := "k_in_chunk", source := "chk", target := "k_rng",
    selector := .col "live", multiplicity := "m",
    sourceTuple := [.col "k"], targetTuple := [.col "k"] }

/-- Tables: `out` (public outbound bytes), `sec` (raw guarded secret bytes stored once per secret,
    packed into base-257 limbs and hashed in `perm`), `win` (enumerated windows `(wsid, woff, wstart)`),
    `chk` (one mismatch witness `k < 8` per window), `byte_rng` (`0..255`), `k_rng` (`0..7`),
    `acc_bnd`, and `perm` (width-16 `Poseidon2` commitment verification). -/
def compileZkStripeExfilDescriptor (logOut logSec logWin logPerm : Nat) : CanonicalDescriptor :=
  { tables := [
      exfilOutTable logOut, exfilSecTable logSec, exfilWinTable logWin, exfilChkTable logWin,
      exfilByteRngTable, exfilKRngTable, zkAccBndTable logSec, zkPermTable logPerm
    ]
    polyGates := [
      mkBoolGate "wlive_bool" "win" "wlive",
      { name := "window_degree"
        table := "win"
        expr := .sub (.col "m") (.col "wlive") },
      mkBoolGate "chk_live_bool" "chk" "live",
      { name := "window_differs"
        table := "chk"
        expr := .mul [.col "live", .sub (.mul [.sub (.col "ov") (.col "sv"), .col "inv"]) (.const 1)] },
      mkBoolGate "slive_bool" "sec" "slive"
    ] ++ zkCommitGates "sec" "slive" "sb"
    logupPulls := [exfilWindowCover, exfilOutByte, exfilSecretByte, exfilSecretByteRange, exfilKInChunk]
    linmemBuses := zkCommitBuses "sec"
    beforeBounds := []
    keccakCalls := [] }

/-- 512 outbound bytes, 256 raw guarded secret bytes, 8192 windows, 32 `Poseidon2` blocks. -/
def zkstripeExfilDescriptor : CanonicalDescriptor :=
  compileZkStripeExfilDescriptor 9 8 13 zkSegPermLogRows

/-- Reverse direction of a `Shape B` pull: a target row whose multiplicity is `1`, when every
    target multiplicity is `0` or `1`, is matched by an active source row. -/
theorem logupPullSat_target_row {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {p : EmitLogUpPull} {src tgt : EmitTable}
    (hSrc : d.tables.find? (fun t => t.name == p.source) = some src)
    (hTgt : d.tables.find? (fun t => t.name == p.target) = some tgt)
    (hTgtLt : (1 <<< tgt.logRows) < p61)
    (hSat : logupPullSat d pub w p = true)
    (hMulBool : ∀ j < 1 <<< tgt.logRows,
      evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity) = Fp61.ofNat 0 ∨
      evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity) = Fp61.ofNat 1)
    (j : Nat) (hj : j < 1 <<< tgt.logRows)
    (hOne : evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity) = Fp61.ofNat 1)
    (hNoExtra : p.extraSources = [] := by rfl) :
    ∃ r < 1 <<< src.logRows,
      evalEmitExpr (evalEmitColAt pub w src r) p.selector = Fp61.ofNat 1 ∧
      evalEmitTuple (evalEmitColAt pub w src r) p.sourceTuple =
        evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple := by
  rw [logupPullSat_eq_one hSrc hTgt hNoExtra] at hSat
  dsimp only at hSat
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hSat
  let selF (i : Nat) := evalEmitExpr (evalEmitColAt pub w src i) p.selector
  let tupS (i : Nat) := evalEmitTuple (evalEmitColAt pub w src i) p.sourceTuple
  let multT (k : Nat) := evalEmitExpr (evalEmitColAt pub w tgt k) (.col p.multiplicity)
  let tupT (k : Nat) := evalEmitTuple (evalEmitColAt pub w tgt k) p.targetTuple
  let srcEntries := (List.range (1 <<< src.logRows)).map fun i => (selF i, tupS i)
  let tgtEntries := (List.range (1 <<< tgt.logRows)).map fun k => (multT k, tupT k)
  have hSrcBool : ∀ i ∈ List.range (1 <<< src.logRows), selF i = Fp61.ofNat 0 ∨ selF i = Fp61.ofNat 1 := by
    intro i hi
    have hb := hSat.1 (selF i, tupS i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
    simpa only [Bool.or_eq_true, beq_iff_eq] using hb
  have hMemJ : (multT j, tupT j) ∈ srcEntries ++ tgtEntries :=
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  have hWeightEq : tupleWeightSum srcEntries (tupT j) = tupleWeightSum tgtEntries (tupT j) :=
    hSat.2 (multT j, tupT j) hMemJ
  have hTgtSum := tupleWeightSum_bool_map multT tupT (List.range (1 <<< tgt.logRows)) (tupT j)
    (fun k hk => hMulBool k (List.mem_range.mp hk))
  let filt := (List.range (1 <<< tgt.logRows)).filter (fun k => multT k == Fp61.ofNat 1 && tupT k == tupT j)
  have hCntPos : 1 ≤ filt.length := by
    have hm : j ∈ filt := List.mem_filter.mpr
      ⟨List.mem_range.mpr hj, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hOne, beq_self_eq_true _⟩⟩
    cases hf : filt with
    | nil => rw [hf] at hm; cases hm
    | cons _ _ => simp
  have hCntLe : filt.length ≤ 1 <<< tgt.logRows := by
    have hl := List.length_filter_le
      (fun k => multT k == Fp61.ofNat 1 && tupT k == tupT j) (List.range (1 <<< tgt.logRows))
    rwa [List.length_range] at hl
  have hSrcNz : tupleWeightSum srcEntries (tupT j) ≠ Fp61.ofNat 0 := by
    rw [hWeightEq, hTgtSum]
    intro hZero
    have := fp61_ofNat_inj_lt (by omega : filt.length < p61) (by decide : 0 < p61) hZero
    omega
  cases hFind : (List.range (1 <<< src.logRows)).find?
      (fun i => tupS i == tupT j && !(selF i == Fp61.ofNat 0)) with
  | some r =>
    have hMem := List.mem_range.mp (List.mem_of_find?_eq_some hFind)
    have hPred := (List.find?_eq_some_iff_append.mp hFind).1
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hPred
    refine ⟨r, hMem, ?_, hPred.1⟩
    rcases hSrcBool r (List.mem_range.mpr hMem) with h0 | h1
    · exact absurd h0 hPred.2
    · exact h1
  | none =>
    exfalso
    apply hSrcNz
    apply tupleWeightSum_zero_of_no_match
    intro e he hEqT
    rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
    have hNo := List.find?_eq_none.mp hFind i hi
    rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hNo
    exact Decidable.byContradiction fun hNe => hNo ⟨hEqT, hNe⟩

private theorem fp61_ne_of_sub_mul_eq_one {a b c : Fp61}
    (h : CommRingOps.mul (CommRingOps.sub a b) c = Fp61.ofNat 1) : a ≠ b := by
  intro hab
  subst hab
  rw [LawfulCommRing.sub_self, LawfulCommRing.zero_mul] at h
  exact absurd h (by decide)

/-- **`□ ¬ exfiltrate`.** For every window `w` the verifier enumerated (`wlive = 1`), there exist
    an offset `k < 8`, a live secret byte row `s` of the same secret at `pos = woff + k`, and an
    outbound row `j = wstart + k` whose public byte differs from the committed secret byte. -/
theorem zkstripeExfil_sound (logOut logSec logWin logPerm : Nat) (hWin : 1 <<< logWin < p61)
    (pub wit : TableAssignment)
    (hSat : Sat (compileZkStripeExfilDescriptor logOut logSec logWin logPerm) pub wit)
    (w : Nat) (hw : w < 1 <<< logWin) (hLive : pub "win" "wlive" w = Fp61.ofNat 1) :
    ∃ k < 8, ∃ j < 1 <<< logOut, ∃ s < 1 <<< logSec,
      pub "sec" "sid" s = pub "win" "wsid" w ∧
      pub "sec" "slive" s = Fp61.ofNat 1 ∧
      pub "sec" "pos" s = CommRingOps.add (pub "win" "woff" w) (Fp61.ofNat k) ∧
      Fp61.ofNat j = CommRingOps.add (pub "win" "wstart" w) (Fp61.ofNat k) ∧
      pub "out" "ob" j ≠ wit "sec" "sb" s := by
  obtain ⟨hGates, hPulls, _, _⟩ := hSat
  have hWBool : ((List.range (1 <<< logWin)).all fun r =>
      CommRingOps.mul (pub "win" "wlive" r)
        (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "win" "wlive" r)) CommRingOps.one)
        == Fp61.ofNat 0) = true := hGates _ List.mem_cons_self
  have hDeg : ((List.range (1 <<< logWin)).all fun r =>
      CommRingOps.sub (wit "win" "m" r) (pub "win" "wlive" r) == Fp61.ofNat 0) = true :=
    hGates _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hDiff : ((List.range (1 <<< logWin)).all fun r =>
      CommRingOps.mul (wit "chk" "live" r)
        (CommRingOps.mul
          (CommRingOps.sub
            (CommRingOps.mul (CommRingOps.sub (wit "chk" "ov" r) (wit "chk" "sv" r))
              (CommRingOps.mul (wit "chk" "inv" r) CommRingOps.one))
            (Fp61.ofNat 1))
          CommRingOps.one) == Fp61.ofNat 0) = true :=
    hGates _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hM : ∀ r < 1 <<< logWin, wit "win" "m" r = pub "win" "wlive" r := fun r hr =>
    LawfulCommRing.eq_of_sub_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp hDeg r (List.mem_range.mpr hr)))
  have hMulBool : ∀ r < 1 <<< logWin,
      wit "win" "m" r = Fp61.ofNat 0 ∨ wit "win" "m" r = Fp61.ofNat 1 := by
    intro r hr
    rw [hM r hr]
    exact fp61_bool_of_mul_sub_one (beq_iff_eq.mp (List.all_eq_true.mp hWBool r (List.mem_range.mpr hr)))
  obtain ⟨r, hr, hSel, hTupCover⟩ := logupPullSat_target_row
    (d := compileZkStripeExfilDescriptor logOut logSec logWin logPerm)
    (p := exfilWindowCover)
    (src := exfilChkTable logWin) (tgt := exfilWinTable logWin)
    rfl rfl hWin (hPulls _ List.mem_cons_self) hMulBool w hw ((hM w hw).trans hLive)
  have hLiveR : wit "chk" "live" r = Fp61.ofNat 1 := hSel
  have hCover : [wit "chk" "sid" r, wit "chk" "off" r, wit "chk" "start" r] =
      [pub "win" "wsid" w, pub "win" "woff" w, pub "win" "wstart" w] := hTupCover
  have hDr := beq_iff_eq.mp (List.all_eq_true.mp hDiff r (List.mem_range.mpr hr))
  rw [hLiveR] at hDr
  rcases fp61_mul2_eq_zero hDr with h1 | hSub
  · exact absurd h1 (by decide)
  have hProd := LawfulCommRing.eq_of_sub_eq_zero hSub
  rw [LawfulCommRing.mul_one] at hProd
  have hNe := fp61_ne_of_sub_mul_eq_one hProd
  obtain ⟨j, hj, hTupOut, _⟩ := logupPullSat_sound_row
    (d := compileZkStripeExfilDescriptor logOut logSec logWin logPerm)
    (p := exfilOutByte)
    (src := exfilChkTable logWin) (tgt := exfilOutTable logOut)
    rfl rfl hWin (hPulls _ (List.mem_cons_of_mem _ List.mem_cons_self)) r hr hSel
  obtain ⟨s, hs, hTupSec, _⟩ := logupPullSat_sound_row
    (d := compileZkStripeExfilDescriptor logOut logSec logWin logPerm)
    (p := exfilSecretByte)
    (src := exfilChkTable logWin) (tgt := exfilSecTable logSec)
    rfl rfl hWin (hPulls _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) r hr hSel
  obtain ⟨k, hk, hTupK, _⟩ := logupPullSat_sound_row
    (d := compileZkStripeExfilDescriptor logOut logSec logWin logPerm)
    (p := exfilKInChunk)
    (src := exfilChkTable logWin) (tgt := exfilKRngTable)
    rfl rfl hWin (hPulls _ (by simp [compileZkStripeExfilDescriptor])) r hr hSel
  have hOut : [Fp61.ofNat j, pub "out" "ob" j] =
      [CommRingOps.add (wit "chk" "start" r) (CommRingOps.add (wit "chk" "k" r) CommRingOps.zero),
       wit "chk" "ov" r] := hTupOut
  have hSec : [pub "sec" "sid" s, pub "sec" "pos" s, pub "sec" "slive" s, wit "sec" "sb" s] =
      [wit "chk" "sid" r,
       CommRingOps.add (wit "chk" "off" r) (CommRingOps.add (wit "chk" "k" r) CommRingOps.zero),
       Fp61.ofNat 1, wit "chk" "sv" r] := hTupSec
  have hK : [Fp61.ofNat k] = [wit "chk" "k" r] := hTupK
  simp only [List.cons.injEq, and_true] at hCover hOut hSec hK
  obtain ⟨hSid, hOff, hStart⟩ := hCover
  obtain ⟨hJ, hOb⟩ := hOut
  obtain ⟨hSs, hPos, hSl, hSb⟩ := hSec
  refine ⟨k, hk, j, hj, s, hs, hSs.trans hSid, hSl, ?_, ?_, ?_⟩
  · rw [hPos, LawfulCommRing.add_zero, hOff, ← hK]
  · rw [hJ, LawfulCommRing.add_zero, hStart, ← hK]
  · rw [hOb, hSb]; exact hNe

/-- **In-circuit `Poseidon2` commitment binding for Hop 3 (`zkstripe_exfil`)**: every guarded secret
    span `sp` in `sec` consists of valid bytes `< 256` and hashes to its signed public `Poseidon2`
    commitment `commit` under the 4-limb blinding salt committed in `perm` row `sp.blk0`. -/
theorem zkstripeExfil_commit_sound (logOut logSec logWin logPerm : Nat)
    (hSecLt : 1 <<< logSec < p61) (hPermLt : 1 <<< logPerm < p61)
    (pub wit : TableAssignment)
    (hSat : Sat (compileZkStripeExfilDescriptor logOut logSec logWin logPerm) pub wit)
    {sp : SegSpanSpec} {commit : List Nat}
    (hLay : ValidSegLayout "sec" "slive" (1 <<< logSec) (1 <<< logPerm) pub sp commit) :
    let secretBytes := (List.range sp.len).map fun o => (wit "sec" "sb" (sp.start + o)).val
    let salt := (List.range 4).map fun k => (wit "perm" (inputName (8 + k)) sp.blk0).val
    (∀ o < sp.len, (wit "sec" "sb" (sp.start + o)).val < 256) ∧
    zkSegmentCommit secretBytes salt = commit := by
  have hRng : ∀ r, sp.start ≤ r → r < sp.start + sp.len → (wit "sec" "sb" r).val < 256 := by
    intro r hr1 hr2
    have hPull := hSat.2.1 exfilSecretByteRange (by simp [compileZkStripeExfilDescriptor])
    have hrSec : r < 1 <<< (exfilSecTable logSec).logRows := by
      change r < 1 <<< logSec
      have := hLay.in_rows; omega
    obtain ⟨b, hb, hTup, _⟩ := logupPullSat_sound_row
      (d := compileZkStripeExfilDescriptor logOut logSec logWin logPerm)
      (p := exfilSecretByteRange)
      (src := exfilSecTable logSec) (tgt := exfilByteRngTable)
      rfl rfl hSecLt hPull r hrSec (hLay.live_on r hr1 hr2)
    have hb256 : b < 256 := hb
    have hEq : [Fp61.ofNat b] = [wit "sec" "sb" r] := hTup
    simp only [List.cons.injEq, and_true] at hEq
    have hv := congrArg Fp61.val hEq.symm
    have hblt : b < p61 := by unfold p61; omega
    have hVal : (wit "sec" "sb" r).val = b := by simpa [Fp61.ofNat, Nat.mod_eq_of_lt hblt] using hv
    exact hVal ▸ hb256
  refine ⟨fun o ho => hRng (sp.start + o) (by omega) (by omega), ?_⟩
  exact zkSegmentBinding_sound (d := compileZkStripeExfilDescriptor logOut logSec logWin logPerm)
    (pub := pub) (w := wit)
    (bt := exfilSecTable logSec) (byteTable := "sec") (liveCol := "slive") (byteCol := "sb")
    (logPerm := logPerm)
    rfl rfl rfl rfl hSecLt hPermLt
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun g hg => hSat.1 g (by simp only [compileZkStripeExfilDescriptor, List.mem_append]; exact Or.inr hg))
    (fun b hb => hSat.2.2.1 b hb)
    hLay hRng

/-- The exfiltration descriptor with the non-omission pin `window_degree` dropped. -/
def mutantNoWindowDegreeExfil : CanonicalDescriptor :=
  let d := compileZkStripeExfilDescriptor 1 1 1 1
  { d with polyGates := d.polyGates.filter (fun g => g.name != "window_degree") }

/-- Outbound body `[7, 7]`, secret `[7]` committed under zero salt: both windows `(0, 0, 0)` and
    `(0, 0, 1)` contain the secret verbatim. -/
def exfilLeakPub : TableAssignment :=
  let h := zkSegmentCommit [7] [0, 0, 0, 0]
  fun tbl col r =>
    if tbl == "out" && col == "ob" then Fp61.ofNat 7
    else if tbl == "sec" then
      if r == 0 then
        if col == "slive" || col == "is_cstart" || col == "is_cend" then Fp61.ofNat 1
        else Fp61.ofNat 0
      else if col == "sid" then Fp61.ofNat 1048576
      else Fp61.ofNat 0
    else if tbl == "win" then
      if col == "wstart" then Fp61.ofNat r
      else if col == "wlive" then Fp61.ofNat 1
      else Fp61.ofNat 0
    else if tbl == "perm" && r == 0 then
      if col == "is_last_blk" || col == "pop_in_0" then Fp61.ofNat 1
      else if col == "pad_in_1" || col == "pad_in_2" || col == "pad_in_3" ||
              col == "pad_in_4" || col == "pad_in_5" || col == "pad_in_6" || col == "pad_in_7" then
        Fp61.ofNat 1
      else if col == "h0" then Fp61.ofNat (h.getD 0 0)
      else if col == "h1" then Fp61.ofNat (h.getD 1 0)
      else if col == "h2" then Fp61.ofNat (h.getD 2 0)
      else if col == "h3" then Fp61.ofNat (h.getD 3 0)
      else Fp61.ofNat 0
    else Fp61.ofNat 0

private abbrev exfilLeakSpan : SegSpanSpec := ⟨0, 1, 0⟩

set_option maxRecDepth 200000 in
private theorem exfilLeakLayout :
    ValidSegLayout "sec" "slive" 2 2 exfilLeakPub exfilLeakSpan (zkSegmentCommit [7] [0, 0, 0, 0]) where
  len_pos := by decide
  in_rows := by decide
  in_perm := by decide
  commit_len := by decide
  commit_lt := by decide
  live_on := fun r h1 h2 => by
    dsimp only [exfilLeakSpan] at h1 h2
    have hr : r = 0 := by omega
    subst hr; rfl
  cstart_on := fun r h1 h2 => by
    dsimp only [exfilLeakSpan] at h1 h2
    have hr : r = 0 := by omega
    subst hr; rfl
  cend_on := fun j hj => by
    dsimp only [exfilLeakSpan, zkSegNumLimbs, zkSegChunkWidth] at hj
    have hj0 : j = 0 := by omega
    subst hj0; exact ⟨rfl, rfl, rfl⟩
  cend_unique := fun r hr hCend j hj _ _ => by
    dsimp only [exfilLeakSpan, zkSegNumLimbs, zkSegChunkWidth] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    match r, hr with
    | 0, _ => rfl
    | 1, _ => exact absurd hCend (by decide)
  pop_in_on := fun b hb lane hl => by
    dsimp only [exfilLeakSpan, zkSegNumBlocks, zkSegNumLimbs, zkSegChunkWidth] at hb
    have hb0 : b = 0 := by omega
    subst hb0
    match lane, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  pad_in_on := fun b hb lane hl => by
    dsimp only [exfilLeakSpan, zkSegNumBlocks, zkSegNumLimbs, zkSegChunkWidth] at hb
    have hb0 : b = 0 := by omega
    subst hb0
    match lane, hl with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  chain_src_on := fun b hb => by
    dsimp only [exfilLeakSpan, zkSegNumBlocks, zkSegNumLimbs, zkSegChunkWidth] at hb
    omega
  chain_dst_on := fun b h1 h2 => by
    dsimp only [exfilLeakSpan, zkSegNumBlocks, zkSegNumLimbs, zkSegChunkWidth] at h2
    omega
  last_blk_on := rfl
  h_on := fun k hk => by match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

set_option maxRecDepth 200000 in
/-- `theorem` (`falsifier_exfil_substituted_secret_rejected`): when outbound `[7, 7]` leaks secret
    `[7]` committed as `zkSegmentCommit [7] [0, 0, 0, 0]`:
    1. No witness whose committed secret byte is `[7]` can satisfy `compileZkStripeExfilDescriptor`
       under ANY salt (exfiltration mismatch).
    2. No witness substituting fake secret byte `[8]` (under zero salt) can satisfy
       `compileZkStripeExfilDescriptor` against `[7]`'s commitment (in-circuit `Poseidon2`
       binding rejects the substituted byte). -/
theorem falsifier_exfil_substituted_secret_rejected :
    (∀ anyWit : TableAssignment, anyWit "sec" "sb" 0 = Fp61.ofNat 7 →
      ¬ Sat (compileZkStripeExfilDescriptor 1 1 1 1) exfilLeakPub anyWit) ∧
    (∀ anyWit : TableAssignment,
      anyWit "sec" "sb" 0 = Fp61.ofNat 8 →
      (∀ k < 4, anyWit "perm" (inputName (8 + k)) 0 = Fp61.ofNat 0) →
      ¬ Sat (compileZkStripeExfilDescriptor 1 1 1 1) exfilLeakPub anyWit) := by
  have hCommitNe : zkSegmentCommit [8] [0, 0, 0, 0] ≠ zkSegmentCommit [7] [0, 0, 0, 0] := by
    decide
  refine ⟨fun anyWit hSb hSat => ?_, fun anyWit hSb hSalt hSat => ?_⟩
  · obtain ⟨k, hk, j, hj, s, hs, _, hSl, hPos, hJ, hNe⟩ :=
      zkstripeExfil_sound 1 1 1 1 (by decide) exfilLeakPub anyWit hSat 0 (by decide) rfl
    have hs0 : s = 0 := by
      match s, hs with
      | 0, _ => rfl
      | 1, _ => exact absurd hSl (by decide)
    subst hs0
    have hk0 : k = 0 := by
      have h : Fp61.ofNat 0 = Fp61.ofNat k := by
        calc Fp61.ofNat 0 = exfilLeakPub "sec" "pos" 0 := rfl
          _ = CommRingOps.add (Fp61.ofNat 0) (Fp61.ofNat k) := hPos
          _ = Fp61.ofNat k := LawfulCommRing.zero_add _
      exact (fp61_ofNat_inj_lt (by decide) (by unfold p61; omega) h).symm
    subst hk0
    have hj0 : j = 0 := by
      have h : Fp61.ofNat j = Fp61.ofNat 0 := by
        rw [hJ]; exact LawfulCommRing.add_zero _
      exact fp61_ofNat_inj_lt (by unfold p61; omega) (by decide) h
    subst hj0
    exact hNe (hSb.symm ▸ rfl)
  · have hBind := (zkstripeExfil_commit_sound 1 1 1 1 (by decide) (by decide)
      exfilLeakPub anyWit hSat exfilLeakLayout).2
    have hBytesEq : ((List.range 1).map fun o => (anyWit "sec" "sb" (0 + o)).val) = [8] := by
      simp only [List.range_one, List.map_singleton, Nat.add_zero, hSb]; rfl
    have hSaltEq : ((List.range 4).map fun k => (anyWit "perm" (inputName (8 + k)) 0).val) = [0, 0, 0, 0] := by
      have h0 := hSalt 0 (by decide)
      have h1 := hSalt 1 (by decide)
      have h2 := hSalt 2 (by decide)
      have h3 := hSalt 3 (by decide)
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, h0, h1, h2, h3]
      rfl
    rw [hBytesEq, hSaltEq] at hBind
    exact hCommitNe hBind

/-- Evaluate all 150 `Poseidon2` S-box outputs on 12 rate inputs. -/
private def traceSboxes (ins : List Nat) : List (String × Nat) :=
  let init := matExternal natOps ((List.range 16).map fun i => if i < 12 then ins.getD i 0 % p61 else 0)
  let stepFull (tag : String) (rc : Nat → Nat → Nat) (acc : List Nat × List (String × Nat)) (r : Nat) :=
    let out := (List.range 16).map fun i =>
      let x := (acc.1.getD i 0 + rc r i) % p61
      (x * x % p61) * x % p61
    let names := (List.range 16).map fun i => s!"{tag}{r}_{i}"
    (matExternal natOps out, acc.2 ++ names.zip out)
  let stepPart (acc : List Nat × List (String × Nat)) (r : Nat) :=
    let x := (acc.1.getD 0 0 + rcInternal r) % p61
    let y := (x * x % p61) * x % p61
    let s' := (List.range 16).map fun i => if i == 0 then y else acc.1.getD i 0
    (matInternal natOps s', acc.2 ++ [(s!"p{r}", y)])
  let a1 := (List.range fullHalf).foldl (stepFull "f" rcExtInit) (init, [])
  let a2 := (List.range partialRounds).foldl stepPart a1
  let a3 := (List.range fullHalf).foldl (stepFull "g" rcExtTerm) a2
  a3.2

/-- Exfil descriptor with both `window_degree` and `perm` S-box gates factored out for fast
    kernel refutation of omitting `window_degree` (full `perm` satisfaction is checked by
    `dsig-satcheck` in `crates/dsig-satkat/kat/zkstripe.txt`). -/
def mutantNoWindowDegreeExfilLite : CanonicalDescriptor :=
  { tables := [exfilOutTable 1, exfilSecTable 1, exfilWinTable 1, exfilChkTable 1, exfilByteRngTable, exfilKRngTable]
    polyGates := [
      mkBoolGate "wlive_bool" "win" "wlive",
      mkBoolGate "chk_live_bool" "chk" "live",
      { name := "window_differs"
        table := "chk"
        expr := .mul [.col "live", .sub (.mul [.sub (.col "ov") (.col "sv"), .col "inv"]) (.const 1)] },
      mkBoolGate "slive_bool" "sec" "slive"
    ]
    logupPulls := [exfilWindowCover, exfilOutByte, exfilSecretByte, exfilSecretByteRange, exfilKInChunk]
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [] }

/-- `theorem` (`falsifier_exfil_without_window_degree_leaks`): dropping `window_degree` admits a witness
    committing the real leaked secret `[7]` by leaving every window uncovered (`win.m = 0`,
    `chk.live = 0`), while the real descriptor rejects every witness for `[7]`. -/
theorem falsifier_exfil_without_window_degree_leaks :
    let leakWit : TableAssignment := fun tbl col r =>
      if tbl == "sec" && col == "sb" && r == 0 then Fp61.ofNat 7
      else if tbl == "byte_rng" && col == "m" && r == 7 then Fp61.ofNat 1
      else Fp61.ofNat 0
    checkSatBool mutantNoWindowDegreeExfilLite exfilLeakPub leakWit = true ∧
    (∀ anyWit : TableAssignment, anyWit "sec" "sb" 0 = Fp61.ofNat 7 →
      ¬ Sat (compileZkStripeExfilDescriptor 1 1 1 1) exfilLeakPub anyWit) := by
  refine ⟨by decide +kernel, falsifier_exfil_substituted_secret_rejected.1⟩

-- Schema, gate-degree, unit-numerator, canonical dCBOR well-formedness, and wire round-trip
-- validation for `zkstripeJsonDescriptor`, `zkstripePolicyDescriptor`, and `zkstripeExfilDescriptor`
-- are enforced by `dsig-emit`'s `descriptorArtifact` at emission time (and by `dsig-piop`'s loader).

/-! ## 4. Emission list and known-answer vectors -/

-- `zkstripeExfilDescriptor` is not emitted: `dsig-zkstripe` synthesizes the outbound request from
-- a closed template instead of scanning it (`Dsig.Automata.SemiringNfa` shows what a raw window
-- scan misses).
def zkstripeDescriptors : List (String × CanonicalDescriptor) := [
  ("zkstripe_json", zkstripeJsonDescriptor),
  ("zkstripe_policy", zkstripePolicyDescriptor)
]

private def optNat : Option Nat → String
  | some n => toString n
  | none => "-"

private def segCommitKatLine (label : String) (bs : List Nat) (salt : List Nat) : String :=
  let h := zkSegmentCommit bs salt
  s!"seg_commit {label} {byteListToHexLower (bs.map UInt8.ofNat)} " ++
  s!"{salt.getD 0 0} {salt.getD 1 0} {salt.getD 2 0} {salt.getD 3 0} " ++
  s!"{h.getD 0 0} {h.getD 1 0} {h.getD 2 0} {h.getD 3 0}"

def zkstripeKatLines : List String :=
  let ops := linearizeCborFrom zkPolicyAut 0 zkSamplePolicy
  let outs := (evalStepOps zkPolicyAut ops []).getD []
  let emailBytes := "jane.doe@example.com".toUTF8.data.toList.map UInt8.toNat
  let long60Bytes := (List.range 60).map fun i => 0x30 + (i % 64)
  ["# Lean-computed known-answer vectors (written by `lake exe dsig-emit`; do not edit)."] ++
  zkstripeDescriptors.map (fun (name, d) =>
    let (bytes, pin) := descriptorCborBytesAndPin d
    s!"pin {name} {bytes.size} {pin}") ++
  [segCommitKatLine "email" emailBytes [11, 22, 33, 44],
   segCommitKatLine "multi_block_60" long60Bytes [101, 202, 303, 404]] ++
  (List.range 256).map (fun b => s!"byteclass {b} {zkstripeByteClass b}") ++
  [s!"policy_cbor {byteListToHexLower (Dcbor.enc zkSamplePolicy)}"] ++
  (ops.zipIdx.map fun (op, i) =>
    s!"policy_op {i} {op.tag} {op.sym} {optNat op.in1} {optNat op.in2} {optNat op.in3} {outs[i]?.getD 0}") ++
  [s!"policy_accepts {if acceptsCbor zkPolicyAut zkSamplePolicy then 1 else 0}"]

end Dsig.ZkStripe
