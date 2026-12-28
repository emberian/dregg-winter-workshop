-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.KernelBountyReads
import PanZk.Zkvm.SolanaSquaredBook.RulesAccount
import PanZk.Zkvm.ProofFission.Lane
import PanZk.Zkvm.SemBookLookFree
import Dsig.Tooth

/-!
# What an accepted run of the books `ssq_kernel_fund`, `ssq_kernel_pay`, `ssq_kernel_refund` says

For every run in the semantics of the book (`BookSem`) from region `0` with status `0`:

* `fundBook_sound` (`FundSaid`): the four arguments are the digest of some terms (`Terms.digest`, the first 32 bytes of the
  engine's `digest50` of them); the commitment before is of a kernel's digest, its weight, a principal and a bounty; the one after
  is of the same kernel and weight with what is paid in added to each, and nothing wraps; the account gains the sum.
* `payBook_sound`, `refundBook_sound` (`ReleaseSaid`): `lamports` leave the principal and are no more than it, or leave the bounty,
  which keeps `reward` for each unit of the kernel's weight; and the transaction's digest is of the bounty account and, right after
  it, an account made under the ed25519 key of the owner (for a refund of the sponsor) that the terms name.

Not here: the book `ssq_kernel_improve`; that the ledger settles a transaction only with a leg of each account it touches; that
the account made under a key needs that key's signature, which is so until its holder gives it another key; whom the transaction's
exits pay; and that the weight is the kernel's (the commitment before says it, and the book copies it).
-/

namespace PanZk.Zkvm.KernelBountyLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemBookLookFree
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.MosaicLeg (Wire packOutsGo)
open PanZk.Zkvm.ProofFission.Book (Below wp_mulW low high)
open PanZk.Zkvm.MlDsaBook (vs vs_length wordByte IsPerm)
open PanZk.Bushel.GuardedWallet (frame digest50)
open PanZk.Bushel.PqSmartWallet (le)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-! ## Statements -/

/-- The bytes of a digest's four words. -/
def dgBytes (d : Dg) : Bytes := bytesOf (fun i => d.words.getD i 0#64) 32

/-- The terms of a kernel bounty contract (`bounty::KernelTerms`). -/
structure Terms where
  owner : Bytes
  sponsor : Bytes
  /-- reward, given, the weights of a product, a row, a shifted term and a lookup, most steps, most nodes, number -/
  nums : List Word

def Terms.reward (t : Terms) : Word := t.nums.getD 0 0#64

/-- The message whose `digest50` is `KernelTerms::digest`. -/
def Terms.message (t : Terms) : Bytes :=
  frame "solana-squared.vk.kernel-bounty/v1".toUTF8.data.toList ++ [t.owner, t.sponsor, t.nums.flatMap fun w => (List.range 8).map (wordByte w)].flatMap frame

def Terms.digest (t : Terms) : Dg := frameDigest t.message

/-- Two keys, nine numbers; some weight, some steps and some nodes (`KernelTerms::fits`). -/
structure Terms.Fits (t : Terms) : Prop where
  owner : t.owner.length = 32
  sponsor : t.sponsor.length = 32
  nums : t.nums.length = 9
  weighs : t.nums.getD 2 0#64 ||| t.nums.getD 3 0#64 ||| (t.nums.getD 4 0#64 ||| t.nums.getD 5 0#64) ≠ 0#64
  steps : t.nums.getD 6 0#64 ≠ 0#64
  nodes : t.nums.getD 7 0#64 ≠ 0#64

/-- `KernelContract::commitment_at_weight` of the kernel with the digest `kernel`. -/
def commitment (H : Comp) (kernel : Dg) (weight principal bounty : Word) : Dg :=
  H (H kernel ⟨weight, 0#64, 0#64, 0#64⟩) ⟨0#64, principal, bounty, 0#64⟩

/-- The digest `d` is of that contract, by blocks that were hashed. -/
def Commits (H : Comp) (Q : Asked) (d kernel : Dg) (weight principal bounty : Word) : Prop :=
  d = commitment H kernel weight principal bounty ∧ Q kernel ⟨weight, 0#64, 0#64, 0#64⟩ ∧
    Q (H kernel ⟨weight, 0#64, 0#64, 0#64⟩) ⟨0#64, principal, bounty, 0#64⟩

/-- A contract's commitment, once its two blocks were hashed. -/
theorem commits_of {H : Comp} {Q : Asked} {kernel : Dg} {weight principal bounty : Word} (q : Q kernel ⟨weight, 0#64, 0#64, 0#64⟩)
    (q' : Q (H kernel ⟨weight, 0#64, 0#64, 0#64⟩) ⟨0#64, principal, bounty, 0#64⟩) :
    Commits H Q (commitment H kernel weight principal bounty) kernel weight principal bounty := ⟨rfl, q, q'⟩

/-- The verifier key of the ed25519 signer with the 32 bytes `pk` (`vk_of(&VkDesc::Signer(pk))`). -/
def signerVk (pk : Bytes) : Dg := frameDigest (frame "solana-squared.vk.signer/v1".toUTF8.data.toList ++ [pk].flatMap frame)

/-- What an accepted funding says: the commitment before, the arguments, the commitment after, the outputs. -/
def FundSaid (H : Comp) (Q : Asked) (pre args post : Dg) (outs : List Word) : Prop :=
  ∃ (t : Terms) (kernel : Dg) (weight principal bounty p b : Word) (place : List Word),
    t.Fits ∧ args = t.digest ∧ Commits H Q pre kernel weight principal bounty ∧ Commits H Q post kernel weight (principal + p) (bounty + b) ∧
    (principal + p).toNat = principal.toNat + p.toNat ∧ (bounty + b).toNat = bounty.toNat + b.toNat ∧ (p + b).toNat = p.toNat + b.toNat ∧
    (principal + p).toNat < lim ∧ (bounty + b).toNat < lim ∧ (p + b).toNat < lim ∧
    place.length = 14 ∧ outs = [0#64, p + b, 0#64] ++ place

/-- The transaction with the digest `tx` touches the account `key` and right after it an account that the signer `pk` made. -/
def Consented (H : Comp) (Q : Asked) (tx key : Dg) (pk : Bytes) : Prop :=
  ∃ salt due first : Dg, Q salt due ∧
    ChainIn H Q Dg.zero (homeOf false (signerVk pk) Dg.zero first 0#64) ∧
    ChainIn H Q Dg.zero [H salt due, key, chain H (homeOf false (signerVk pk) Dg.zero first 0#64)] ∧
    tx = chain H [H salt due, key, chain H (homeOf false (signerVk pk) Dg.zero first 0#64)]

/-- What an accepted payment to the owner (`sponsor = false`) or refund to the sponsor says. -/
def ReleaseSaid (H : Comp) (Q : Asked) (sponsor : Bool) (pre args post : Dg) (outs : List Word) : Prop :=
  ∃ (t : Terms) (kernel : Dg) (weight principal bounty lamports principal' bounty' : Word) (place : List Word),
    t.Fits ∧ args = t.digest ∧ Commits H Q pre kernel weight principal bounty ∧ Commits H Q post kernel weight principal' bounty' ∧
    principal.toNat < lim ∧ bounty.toNat < lim ∧ lamports.toNat < lim ∧
    (if sponsor then principal' = principal ∧ bounty.toNat = bounty'.toNat + lamports.toNat ∧ t.reward.toNat * weight.toNat ≤ bounty'.toNat
      else bounty' = bounty ∧ principal.toNat = principal'.toNat + lamports.toNat) ∧
    place.length = 14 ∧ Consented H Q (dgAt place 0) (dgAt place 6) (if sponsor then t.sponsor else t.owner) ∧
    outs = [0#64, 0#64 - lamports, 0#64] ++ place

/-! ## Strings in the tape -/

/-- The chunks of `L` and their masks say each of its bytes. -/
def Spelled (L : Bytes) : Bool :=
  (List.range L.length).all fun i => (packChunksLE L).zipIdx.any fun c =>
    c.2 == i / 8 && (wordByte (w64 c.1.2) (i % 8) == 0xff && wordByte (w64 c.1.1) (i % 8) == L.getD i 0)

theorem framed_shift (mem : Heap) (p k i : Nat) : framed mem (p + k) i = framed mem p (8 * k + i) := by
  unfold framed byteOf
  rw [show (8 * k + i) / 8 = k + i / 8 by omega, show (8 * k + i) % 8 = i % 8 by omega]
  show wordByte (tape mem (p + k + i / 8)) _ = wordByte (tape mem (p + (k + i / 8))) _
  rw [Nat.add_assoc]

theorem seg_get (mem : Heap) (p a n i : Nat) (h : i < (seg mem p a n).length) : (seg mem p a n)[i] = framed mem p (a + i) := by
  simp [seg]

theorem spelled_seg {mem : Heap} {p : Nat} {L : Bytes} (ok : Spelled L = true)
    (h : ∀ c ∈ (packChunksLE L).zipIdx, tape mem (p + 1 + c.2) &&& w64 c.1.2 = w64 c.1.1) : seg mem p 8 L.length = L := by
  apply List.ext_getElem (seg_length _ _ _ _)
  intro i h1 h2
  have := List.all_eq_true.1 ok i (List.mem_range.2 h2)
  obtain ⟨c, hc, e⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have w := h c hc
  rw [seg_get, show 8 + i = 8 * 1 + i by omega, ← framed_shift]
  show wordByte (tape mem (p + 1 + i / 8)) (i % 8) = _
  rw [← e1, ← wordByte_and _ (w64 c.1.2) _ e2, w, e3]
  simp [List.getD_eq_getElem?_getD, h2]

def termsLabel : Bytes := "solana-squared.vk.kernel-bounty/v1".toUTF8.toList
def signerLabel : Bytes := "solana-squared.vk.signer/v1".toUTF8.toList

theorem termsLabel_ok : Spelled termsLabel = true ∧ termsLabel.length = 34 ∧ termsLabel = "solana-squared.vk.kernel-bounty/v1".toUTF8.data.toList := by decide +kernel
theorem signerLabel_ok : Spelled signerLabel = true ∧ signerLabel.length = 27 ∧ signerLabel = "solana-squared.vk.signer/v1".toUTF8.data.toList := by decide +kernel

theorem le_word : (List.range 8).map (wordByte (w64 34)) = le 8 34 ∧ (List.range 8).map (wordByte (w64 32)) = le 8 32 ∧
    (List.range 8).map (wordByte (w64 72)) = le 8 72 ∧ (List.range 8).map (wordByte (w64 27)) = le 8 27 := by decide +kernel

/-- Eight bytes of a frame as a word. -/
def wordOf (mem : Heap) (p a : Nat) : Word :=
  let s := 8 * (a % 8)
  if s = 0 then tape mem (p + a / 8) else tape mem (p + a / 8) >>> s ||| tape mem (p + a / 8 + 1) <<< (64 - s)

theorem wordOf_bytes (mem : Heap) (p a t : Nat) (ht : t < 8) : wordByte (wordOf mem p a) t = framed mem p (a + t) := by
  unfold wordOf framed byteOf
  dsimp only
  apply MlDsaBook.uint8_eq_of_testBit
  intro k hk
  rw [MlDsaBook.wordByte_testBit, MlDsaBook.wordByte_testBit, decide_eq_true hk, Bool.true_and, Bool.true_and]
  split
  · next h => rw [show (a + t) / 8 = a / 8 by omega, show (a + t) % 8 = t by omega]
  · next h =>
    rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, decide_eq_true (show 8 * t + k < 64 by omega), Bool.true_and]
    by_cases l : a % 8 + t < 8
    · rw [decide_eq_true (show 8 * t + k < 64 - 8 * (a % 8) by omega), show (a + t) / 8 = a / 8 by omega,
        show 8 * ((a + t) % 8) + k = 8 * (a % 8) + (8 * t + k) by omega]
      simp
    · rw [decide_eq_false (show ¬ 8 * t + k < 64 - 8 * (a % 8) by omega), show p + (a + t) / 8 = p + a / 8 + 1 by omega,
        show 8 * ((a + t) % 8) + k = 8 * t + k - (64 - 8 * (a % 8)) by omega, BitVec.getLsbD_of_ge _ _ (by omega)]
      simp

theorem word_ext {v w : Word} (h : ∀ t, t < 8 → wordByte v t = wordByte w t) : v = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun b : UInt8 => b.toNat.testBit (i % 8)) (h (i / 8) (by omega))
  simp only [MlDsaBook.wordByte_testBit, decide_eq_true (Nat.mod_lt i (show 0 < 8 by decide)), Bool.true_and, Nat.div_add_mod] at this
  exact this

theorem seg_wordOf (mem : Heap) (p a : Nat) : seg mem p a 8 = (List.range 8).map (wordByte (wordOf mem p a)) :=
  seg_word fun t ht => wordOf_bytes mem p a t ht

/-- `m` numbers of a frame. -/
theorem seg_nums (mem : Heap) (p : Nat) : ∀ (m a : Nat), seg mem p a (8 * m) =
    ((List.range m).map fun j => wordOf mem p (a + 8 * j)).flatMap fun w => (List.range 8).map (wordByte w)
  | 0, a => rfl
  | m + 1, a => by
    rw [Nat.mul_succ, seg_add, seg_nums mem p m a, List.range_succ (n := m), List.map_append, List.flatMap_append, seg_wordOf, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Four words read at byte `a` are the 32 bytes there. -/
theorem four_bytes {mem : Heap} {p a : Nat} {x y z w : Word} (hx : x = wordOf mem p a) (hy : y = wordOf mem p (a + 8)) (hz : z = wordOf mem p (a + 16))
    (hw : w = wordOf mem p (a + 24)) : dgBytes ⟨x, y, z, w⟩ = seg mem p a 32 := by
  subst hx hy hz hw
  unfold dgBytes bytesOf seg
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  unfold byteOf
  have at_ : ∀ b, b = a + 8 * (i / 8) → wordByte (wordOf mem p b) (i % 8) = framed mem p (a + i) := by
    rintro b rfl
    rw [wordOf_bytes _ _ _ _ (Nat.mod_lt _ (by decide)), show a + 8 * (i / 8) + i % 8 = a + i by omega]
  have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] at at_ ⊢ <;> exact at_ _ (by omega)

/-! ## Rules of the entries' pieces -/

section
variable {H : Comp} {Q : Asked} {book : SemBook} {K : BookContracts book} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- The words that `readWords` returns at byte `a` of the frame at word `p`. -/
theorem readFrame_bwp {x : Wire} {p a : Nat} (m : Nat) (hx : x.id < n) (vx : V x.id = w64 (8 * p + a)) (hp : p + a + 8 * m < 2 ^ 60) :
    SemBWP mem sponge CallOk V g true n es (readWords x m) (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = m ∧
      ∀ j, j < m → (vs V o).getD j 0#64 = wordOf mem p (a + 8 * j)) := by
  refine (readWords_bwp m hx).weaken ?_
  intro o _ _ _ ⟨l, bo, lo, ho⟩
  refine ⟨l, bo, lo, fun j hj => word_ext fun t ht => ?_⟩
  rw [ho rfl j hj t ht, vx, framed_at mem (by omega), wordOf_bytes _ _ _ _ ht, Nat.add_assoc]

theorem wordFrame_bwp {x : Wire} {p : Nat} (a : Nat) (hx : x.id < n) (vx : V x.id = w64 (8 * p)) (hp : p + a < 2 ^ 60) :
    SemBWP mem sponge CallOk V g true n es (wordAt x a) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = wordOf mem p a) := by
  refine (wordAt_bwp a hx).weaken ?_
  intro o _ _ _ ⟨l, bo, ho⟩
  refine ⟨l, bo, word_ext fun t ht => ?_⟩
  rw [ho rfl t ht, vx, ← MlDsaBook.w64_add, framed_at mem hp, wordOf_bytes _ _ _ _ ht]

theorem shl3 {p : Nat} (hp : p < 2 ^ 60) : w64 p <<< (3 : UInt8).toNat = w64 (8 * p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, show (3 : UInt8).toNat = 3 from rfl, w64, w64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show p < 2 ^ 64 by omega)]
  congr 1; omega

/-- The frame of the terms, field by field. -/
theorem seg_terms (mem : Heap) (p : Nat) : seg mem p 0 202 = seg mem p 0 8 ++ (seg mem p 8 34 ++ (seg mem p 42 8 ++ (seg mem p 50 32 ++
    (seg mem p 82 8 ++ (seg mem p 90 32 ++ (seg mem p 122 8 ++ seg mem p 130 72)))))) :=
  (seg_add mem p 0 8 194).trans <| congrArg (fun l => seg mem p 0 8 ++ l) <|
  (seg_add mem p 8 34 160).trans <| congrArg (fun l => seg mem p 8 34 ++ l) <|
  (seg_add mem p 42 8 152).trans <| congrArg (fun l => seg mem p 42 8 ++ l) <|
  (seg_add mem p 50 32 120).trans <| congrArg (fun l => seg mem p 50 32 ++ l) <|
  (seg_add mem p 82 8 112).trans <| congrArg (fun l => seg mem p 82 8 ++ l) <|
  (seg_add mem p 90 32 80).trans <| congrArg (fun l => seg mem p 90 32 ++ l) <| seg_add mem p 122 8 72

/-- The frame of a signer's key, field by field. -/
theorem seg_signer (mem : Heap) (p : Nat) : seg mem p 0 75 = seg mem p 0 8 ++ (seg mem p 8 27 ++ (seg mem p 35 8 ++ seg mem p 43 32)) :=
  (seg_add mem p 0 8 67).trans <| congrArg (fun l => seg mem p 0 8 ++ l) <|
  (seg_add mem p 8 27 40).trans <| congrArg (fun l => seg mem p 8 27 ++ l) <| seg_add mem p 35 8 32

/-- A rule for the first two operations of a program, as `SemBWP.step`. -/
theorem step₂ {gVal : Bool} {α β γ : Type} {m : SemM α} {k : α → SemM β} {f : β → SemM γ} {P : β → Nat → ESt → Prop} {Goal : γ → Nat → ESt → Prop}
    (hm : SemBWP mem sponge CallOk V g gVal n es (m >>= k) P)
    (hk : ∀ b n₁ es₁, n ≤ n₁ → P b n₁ es₁ → SemBWP mem sponge CallOk V g gVal n₁ es₁ (f b) Goal) :
    SemBWP mem sponge CallOk V g gVal n es (m >>= fun a => k a >>= f) Goal := by
  rw [← bind_assoc]
  exact hm.step hk

/-- **The terms' frame.** -/
theorem checkTerms_bwp (h₂ : K 2 = sponge12C) {W : Wire} {p : Nat} (hp : p < 2 ^ 50) (hW : W.id < n) (vW : V W.id = w64 p) (h10 : 10 ≤ n) :
    SemBWP mem sponge (ContractCallOk K mem) V g true n es (checkTerms W) (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 8 ∧
      ∃ t : Terms, t.Fits ∧ DW.v V (dwAt 6) = t.digest ∧ t.owner = seg mem p 50 32 ∧ t.sponsor = seg mem p 90 32 ∧
        (vs V o).getD 0 0#64 = t.reward) := by
  unfold checkTerms
  dsimp only [dwAt]
  mstep P hP
  have vP : V P.id = w64 (8 * p) := by rw [hP, vW, shl3 (by omega)]
  refine (load_bwp (by widx)).step ?_
  intro a₀ _ _ _ ⟨_, ba, ha⟩
  refine (lit_bwp 34).step ?_
  intro c₀ _ _ _ ⟨_, bc, hc⟩
  mstep _u e0
  refine (plus_bwp 1 (by widx)).step ?_
  intro W1 _ _ _ ⟨_, bW1, vW1⟩
  refine (expectAligned_bwp "solana-squared.vk.kernel-bounty/v1" (p := p + 1) ?_ bW1 (by rw [vW1, vW, ← MlDsaBook.w64_add])).step ?_
  · have := termsLabel_ok.2.1; unfold termsLabel at this; omega
  intro _ _ _ _ ⟨_, label⟩
  refine (wordFrame_bwp (p := p) 42 (by widx) vP (by omega)).step ?_
  intro a₁ _ _ _ ⟨_, ba1, ha1⟩
  refine (lit_bwp 32).step ?_
  intro c₁ _ _ _ ⟨_, bc1, hc1⟩
  mstep _u e1
  refine (wordFrame_bwp (p := p) 82 (by widx) vP (by omega)).step ?_
  intro a₂ _ _ _ ⟨_, ba2, ha2⟩
  refine (lit_bwp 32).step ?_
  intro c₂ _ _ _ ⟨_, bc2, hc2⟩
  mstep _u e2
  refine (wordFrame_bwp (p := p) 122 (by widx) vP (by omega)).step ?_
  intro a₃ _ _ _ ⟨_, ba3, ha3⟩
  refine (lit_bwp 72).step ?_
  intro c₃ _ _ _ ⟨_, bc3, hc3⟩
  mstep _u e3
  refine (lit_bwp 202).step ?_
  intro len _ _ _ ⟨_, blen, hlen⟩
  refine (hashFrame_bwp h₂ (by widx) blen).step ?_
  intro dg _ _ _ ⟨_, bdg, hdg⟩
  refine (sameD_bwp ⟨by widx, by widx, by widx, by widx⟩ bdg).step ?_
  intro _ _ _ _ ⟨_, same⟩
  refine (plus_bwp 130 (by widx)).step ?_
  intro q _ _ _ ⟨_, bq, hq⟩
  refine (readFrame_bwp (p := p) (a := 130) 8 bq (by rw [hq, vP, ← MlDsaBook.w64_add]) (by omega)).step ?_
  intro ns _ _ _ ⟨_, bns, lns, hns⟩
  refine (lit_bwp 0).step ?_
  intro z _ _ _ ⟨_, bz, hz⟩
  match ns, lns with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
    have b0 := bns x0 (by simp)
    have b1 := bns x1 (by simp)
    have b2 := bns x2 (by simp)
    have b3 := bns x3 (by simp)
    have b4 := bns x4 (by simp)
    have b5 := bns x5 (by simp)
    have b6 := bns x6 (by simp)
    have b7 := bns x7 (by simp)
    dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    mstep o1 ho1
    mstep o2 ho2
    mstep any hany
    mstep _u f1
    mstep _u f2
    mstep _u f3
    have hz : V z.id = 0#64 := hz
    have v := fun j hj => hns j hj
    refine .pure fun _ _ _ => ⟨by omega, ?_, rfl, ⟨seg mem p 50 32, seg mem p 90 32, (List.range 9).map fun j => wordOf mem p (130 + 8 * j)⟩,
      ⟨seg_length _ _ _ _, seg_length _ _ _ _, by simp, ?_, ?_, ?_⟩, ?_, rfl, rfl, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro e
      rw [hany, ho1, ho2, hz, show V x2.id = _ from v 2 (by decide), show V x3.id = _ from v 3 (by decide), show V x4.id = _ from v 4 (by decide),
        show V x5.id = _ from v 5 (by decide)] at f1
      have e' : _ ||| _ ||| (_ ||| _) = 0#64 := e
      rw [show (wordOf mem p (130 + 8 * 2) ||| wordOf mem p (130 + 8 * 3) ||| (wordOf mem p (130 + 8 * 4) ||| wordOf mem p (130 + 8 * 5))) = 0#64 from e'] at f1
      exact absurd f1 (by decide)
    · intro e
      rw [hz, show V x6.id = _ from v 6 (by decide), show wordOf mem p (130 + 8 * 6) = 0#64 from e] at f2
      exact absurd f2 (by decide)
    · intro e
      rw [hz, show V x7.id = _ from v 7 (by decide), show wordOf mem p (130 + 8 * 7) = 0#64 from e] at f3
      exact absurd f3 (by decide)
    · show DW.v V (dwAt 6) = _
      rw [show DW.v V (dwAt 6) = _ from same rfl, hdg rfl, vW, hlen, show (w64 202).toNat = 202 from rfl, msgBytes_tape mem (by omega)]
      unfold Terms.digest Terms.message
      congr 1
      rw [← termsLabel_ok.2.2, seg_terms]
      have s0 : seg mem p 0 8 = le 8 34 := by
        rw [show 0 = 8 * 0 from rfl, seg_aligned, Nat.add_zero, ← le_word.1, ← hc, ← e0, ha rfl, vW, wordFrom_tape mem (by omega), Nat.add_zero]
      have s1 : seg mem p 8 34 = termsLabel := by
        have := spelled_seg (mem := mem) (p := p) termsLabel_ok.1 (label rfl)
        rwa [termsLabel_ok.2.1] at this
      have s2 : seg mem p 42 8 = le 8 32 := by rw [seg_wordOf, ← ha1, e1, hc1]; exact le_word.2.1
      have s3 : seg mem p 82 8 = le 8 32 := by rw [seg_wordOf, ← ha2, e2, hc2]; exact le_word.2.1
      have s4 : seg mem p 122 8 = le 8 72 := by rw [seg_wordOf, ← ha3, e3, hc3]; exact le_word.2.2.1
      have s5 : seg mem p 130 72 = ((List.range 9).map fun j => wordOf mem p (130 + 8 * j)).flatMap fun w => (List.range 8).map (wordByte w) :=
        seg_nums mem p 9 130
      have l5 := seg_length mem p 130 72
      rw [s5] at l5
      rw [s0, s1, s2, s3, s4, s5]
      simp only [frame, List.flatMap_cons, List.flatMap_nil, List.append_nil, termsLabel_ok.2.1, seg_length, l5, List.append_assoc]
    · exact v 0 (by decide)

/-- **The commitment of a contract.** -/
theorem kernelCommitment_bwp (hs : IsComp H Q sponge) {inner : DW} {weight principal bounty z : Wire} (hi : inner.Lt n) (hw : weight.id < n)
    (hp : principal.id < n) (hb : bounty.id < n) (hz : z.id < n) (vz : V z.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (kernelCommitment inner weight principal bounty z) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      Commits H Q (o.v V) (inner.v V) (V weight.id) (V principal.id) (V bounty.id)) := by
  unfold kernelCommitment
  refine (hashD_bwp hs hi ⟨hw, hz, hz, hz⟩).step ?_
  intro name _ _ l₁ ⟨_, bn, hn⟩
  refine (hashD_bwp hs bn ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩).weaken ?_
  intro o _ _ _ ⟨_, bo, ho⟩
  obtain ⟨e1, q1⟩ := hn rfl
  obtain ⟨e2, q2⟩ := ho rfl
  refine ⟨by omega, bo, ?_⟩
  simp only [DW.v, vz] at e1 q1 e2 q2 ⊢
  rw [e1] at e2 q2
  rw [e2]
  exact commits_of q1 q2

/-- **The account of a signer.** -/
theorem signerHome_bwp (hs : IsComp H Q sponge) (h₂ : K 2 = sponge12C) {W z : Wire} {pk first : DW} {p : Nat} (hp : p < 2 ^ 50) (hW : W.id < n)
    (vW : V W.id = w64 p) (hpk : pk.Lt n) (hf : first.Lt n) (hz : z.id < n) (vz : V z.id = 0#64) :
    SemBWP mem sponge (ContractCallOk K mem) V g true n es (signerHome W pk first z) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      o.v V = chain H (homeOf false (signerVk (dgBytes (pk.v V))) Dg.zero (first.v V) 0#64) ∧
      ChainIn H Q Dg.zero (homeOf false (signerVk (dgBytes (pk.v V))) Dg.zero (first.v V) 0#64)) := by
  unfold signerHome
  dsimp only
  mstep P hP
  have vP : V P.id = w64 (8 * p) := by rw [hP, vW, shl3 (by omega)]
  refine (load_bwp (by widx)).step ?_
  intro a₀ _ _ _ ⟨_, ba, ha⟩
  refine (lit_bwp 27).step ?_
  intro c₀ _ _ _ ⟨_, bc, hc⟩
  mstep _u e0
  refine (plus_bwp 1 (by widx)).step ?_
  intro W1 _ _ _ ⟨_, bW1, vW1⟩
  refine (expectAligned_bwp "solana-squared.vk.signer/v1" (p := p + 1) ?_ bW1 (by rw [vW1, vW, ← MlDsaBook.w64_add])).step ?_
  · have := signerLabel_ok.2.1; unfold signerLabel at this; omega
  intro _ _ _ _ ⟨_, label⟩
  refine (wordFrame_bwp (p := p) 35 (by widx) vP (by omega)).step ?_
  intro a₁ _ _ _ ⟨_, ba1, ha1⟩
  refine (lit_bwp 32).step ?_
  intro c₁ _ _ _ ⟨_, bc1, hc1⟩
  mstep _u e1
  refine (plus_bwp 43 (by widx)).step ?_
  intro q _ _ _ ⟨_, bq, hq⟩
  refine (readFrame_bwp (p := p) (a := 43) 4 bq (by rw [hq, vP, ← MlDsaBook.w64_add]) (by omega)).step ?_
  intro ns _ _ l₁ ⟨_, bns, lns, hns⟩
  match ns, lns with
  | [x0, x1, x2, x3], _ =>
    have bx : DW.Lt (dwOfList [x0, x1, x2, x3] z) _ := ⟨bns x0 (by simp), bns x1 (by simp), bns x2 (by simp), bns x3 (by simp)⟩
    refine (sameD_bwp bx (hpk.mono (by omega))).step ?_
    intro _ _ _ _ ⟨_, same⟩
    refine (lit_bwp 75).step ?_
    intro len _ _ _ ⟨_, blen, hlen⟩
    refine (hashFrame_bwp h₂ (by widx) blen).step ?_
    intro vk _ _ _ ⟨_, bvk, hvk⟩
    refine (lit_bwp 5).step ?_
    intro five _ _ _ ⟨_, b5, h5⟩
    have bz : ∀ {m}, n ≤ m → DW.Lt (⟨z, z, z, z⟩ : DW) m := fun h => ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    refine (chainM_bwp hs _ (bz (by omega)) ?_).weaken ?_
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact bvk.mono (by omega)
      · exact bz (by omega)
      · exact hf.mono (by omega)
      · exact ⟨b5, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    intro o _ _ _ ⟨_, bo, ho⟩
    obtain ⟨eo, qo⟩ := ho rfl
    have ezero : DW.v V ⟨z, z, z, z⟩ = Dg.zero := dw0 vz
    have epk : dgBytes (pk.v V) = seg mem p 43 32 := by
      rw [← same rfl]
      exact four_bytes (hns 0 (by decide)) (hns 1 (by decide)) (hns 2 (by decide)) (hns 3 (by decide))
    have evk : vk.v V = signerVk (dgBytes (pk.v V)) := by
      rw [hvk rfl, vW, hlen, show (w64 75).toNat = 75 from rfl, msgBytes_tape mem (by omega), epk]
      unfold signerVk
      congr 1
      rw [← signerLabel_ok.2.2, seg_signer]
      have s0 : seg mem p 0 8 = le 8 27 := by
        rw [show 0 = 8 * 0 from rfl, seg_aligned, Nat.add_zero, ← le_word.2.2.2, ← hc, ← e0, ha rfl, vW, wordFrom_tape mem (by omega), Nat.add_zero]
      have s1 : seg mem p 8 27 = signerLabel := by
        have := spelled_seg (mem := mem) (p := p) signerLabel_ok.1 (label rfl)
        rwa [signerLabel_ok.2.1] at this
      have s2 : seg mem p 35 8 = le 8 32 := by rw [seg_wordOf, ← ha1, e1, hc1]; exact le_word.2.1
      rw [s0, s1, s2]
      simp only [frame, List.flatMap_cons, List.flatMap_nil, List.append_nil, signerLabel_ok.2.1, seg_length, List.append_assoc]
    have elist : ([vk, ⟨z, z, z, z⟩, first, ⟨five, z, z, z⟩] : List DW).map (DW.v V) = homeOf false (signerVk (dgBytes (pk.v V))) Dg.zero (first.v V) 0#64 := by
      simp only [List.map_cons, List.map_nil, evk, ezero, homeOf]
      simp only [DW.v, h5, vz]
      rfl
    rw [ezero, elist] at eo qo
    exact ⟨by omega, bo, eo, qo⟩

/-- **The holder's consent.** -/
theorem consented_bwp (hs : IsComp H Q sponge) {tx key holder salt due : DW} {z : Wire} (ht : tx.Lt n) (hk : key.Lt n) (hh : holder.Lt n) (hsa : salt.Lt n)
    (hd : due.Lt n) (hz : z.id < n) (vz : V z.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (consented tx key holder salt due z) (fun _ n' _ => n ≤ n' ∧ Q (salt.v V) (due.v V) ∧
      ChainIn H Q Dg.zero [H (salt.v V) (due.v V), key.v V, holder.v V] ∧ tx.v V = chain H [H (salt.v V) (due.v V), key.v V, holder.v V]) := by
  unfold consented
  refine (hashD_bwp hs hsa hd).step ?_
  intro a _ _ l₁ ⟨_, ba, ha⟩
  refine (chainM_bwp hs [a, key, holder] (x := ⟨z, z, z, z⟩) ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩ ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ba
    · exact hk.mono l₁
    · exact hh.mono l₁
  intro o _ _ l₂ ⟨_, bo, ho⟩
  refine (sameD_bwp (ht.mono (by omega)) bo).weaken ?_
  intro _ _ _ _ ⟨_, same⟩
  obtain ⟨ea, qa⟩ := ha rfl
  obtain ⟨eo, qo⟩ := ho rfl
  rw [dw0 vz] at eo qo
  simp only [List.map_cons, List.map_nil, ea] at eo qo
  exact ⟨by omega, qa, qo, (same rfl).trans eo⟩

/-- **What a state book returns.** -/
theorem packResult_bwp {post : DW} {gain z : Wire} {place : List Wire} (hp : post.Lt n) (hg : gain.id < n) (hz : z.id < n) (vz : V z.id = 0#64)
    (hl : Below place n) (len : place.length = 14) :
    SemBWP mem sponge CallOk V g true n es (packResult post gain place z) (fun o _ _ => recAt mem (mem (V o.id)).1 = post.v V ∧
      (List.range 17).map (spineWord mem (mem (V o.id)).2) = [0#64, V gain.id, 0#64] ++ vs V place) := by
  unfold packResult
  refine (allocD_bwp hp).step ?_
  intro root _ _ l₁ ⟨_, br, hr⟩
  refine (packOutsGo_rule ([z, gain, z] ++ place).reverse [] (fun w hw => ?_) (by omega) fun _ j hj => absurd hj (by simp)).step ?_
  · rw [List.mem_reverse] at hw
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hw
    rcases hw with rfl | rfl | rfl | hw
    · omega
    · omega
    · omega
    · exact Nat.lt_of_lt_of_le (hl w hw) l₁
  intro outs _ _ _ ⟨_, bo, ho⟩
  refine (bwp_consAllocW (f := root.fromHashPtr) (by widx) (by widx)).step ?_
  intro ret _ _ _ ⟨_, _, hm, _⟩
  refine .pure fun _ _ _ => ?_
  have hm := hm rfl
  dsimp only [W.fromConsPtr, W.fromHashPtr] at hm ⊢
  rw [hm]
  refine ⟨hr rfl, ?_⟩
  have e : vs V ([z, gain, z] ++ place).reverse.reverse ++ [] = [0#64, V gain.id, 0#64] ++ vs V place := by simp [vs, vz]
  have ho := ho rfl
  rw [e] at ho
  refine List.ext_getElem (by simp [vs, len]) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, ho i h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- The fourteen words of the place. -/
theorem place_bwp : SemBWP mem sponge CallOk V g true n es ((List.range 14).mapM fun i => do load (← lit i)) (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 14 ∧
    vs V o = (List.range 14).map (tape mem)) := by
  refine (mapM_bwp (P := fun (i : Nat) v => v = tape mem i) (List.range 14) (Nat.le_refl _) ?_).weaken ?_
  · intro i hi m es le
    refine (load_lit i (by have := List.mem_range.1 hi; omega)).weaken ?_
    intro o _ _ _ ⟨l, bo, ho⟩
    exact ⟨l, bo, ho rfl⟩
  · intro o _ _ _ ⟨l, bo, lo, ho⟩
    refine ⟨l, bo, by simpa using lo, list_eq (by rw [vs_length, lo]; simp) fun i => ?_⟩
    by_cases h : i < 14
    · rw [ho i i (by simp [h])]
      simp [List.getD_eq_getElem?_getD, h]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [vs_length, lo]; simpa using h), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simpa using h)]

end

theorem add_fits {a b : Word} (ha : a.toNat < lim) (hb : b.toNat < lim) : (a + b).toNat = a.toNat + b.toNat := by
  have : lim = 2 ^ 62 := rfl
  rw [BitVec.toNat_add]; omega

theorem sub_fits {a b : Word} (h : b.toNat ≤ a.toNat) : a.toNat = (a - b).toNat + b.toNat := by
  have := a.isLt; have := b.isLt
  rw [BitVec.toNat_sub]; omega

/-! ## The entries -/

section
variable {H : Comp} {Q : Asked} {book : SemBook} {sponge : SpongeRel}

/-- What the entry's contract says of a run: the carried words are the commitment before and the arguments. -/
def saidC (P : Dg → Dg → Dg → List Word → Prop) : RegionContract := fun mem _ _ cs ret =>
  P (dgAt cs 0) (dgAt cs 4) (recAt mem (mem ret).1) ((List.range 17).map (spineWord mem (mem ret).2))

theorem fundEntry_region (hs : IsComp H Q sponge) (K : BookContracts book) (h₀ : K 0 = saidC (FundSaid H Q)) (h₂ : K 2 = sponge12C) (name : String) :
    RegionSatisfiesContract book sponge K (SemM.regionC 0 name 1 8 fundEntry) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have epre : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have earg : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  rw [h₀]
  unfold saidC
  rw [← epre, ← earg]
  unfold fundEntry
  refine (lit_bwp 0).step ?_
  intro z _ _ _ ⟨_, bz, hz⟩
  have vz : V z.id = 0#64 := hz
  refine place_bwp.step ?_
  intro place _ _ _ ⟨_, bpl, lpl, hpl⟩
  refine step₂ (loadRoot_lit 14 (by decide)) ?_
  intro inner _ _ _ ⟨_, bin, _⟩
  refine step₂ (load_lit 18 (by decide)) ?_
  intro weight _ _ _ ⟨_, bw, _⟩
  refine step₂ (load_lit 19 (by decide)) ?_
  intro principal _ _ _ ⟨_, bp, _⟩
  refine step₂ (load_lit 20 (by decide)) ?_
  intro bounty _ _ _ ⟨_, bb, _⟩
  refine step₂ (load_lit 21 (by decide)) ?_
  intro addP _ _ _ ⟨_, bap, _⟩
  refine step₂ (load_lit 22 (by decide)) ?_
  intro addB _ _ _ ⟨_, bab, _⟩
  refine (lit_bwp 24).step ?_
  intro W _ _ _ ⟨_, bW, hW⟩
  refine (checkTerms_bwp h₂ (p := 24) (by decide) bW hW (by omega)).step ?_
  intro _ _ _ _ ⟨_, _, _, t, fits, digest, _, _, _⟩
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, s1⟩
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, s2⟩
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, s3⟩
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, s4⟩
  refine (kernelCommitment_bwp hs (bin.mono (by omega)) (by widx) (by widx) (by widx) (by widx) vz).step ?_
  intro pre _ _ _ ⟨_, bpre, cpre⟩
  refine (sameD_bwp ⟨by wlt, by wlt, by wlt, by wlt⟩ bpre).step ?_
  intro _ _ _ _ ⟨_, same⟩
  mstep p' hp'
  mstep b' hb'
  mstep gain hgain
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, s5⟩
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, s6⟩
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, s7⟩
  refine (kernelCommitment_bwp hs (bin.mono (by omega)) (by widx) (by widx) (by widx) (by widx) vz).step ?_
  intro post _ _ _ ⟨_, bpost, cpost⟩
  refine (packResult_bwp bpost (by widx) (by widx) vz (fun w hw => Nat.lt_of_lt_of_le (bpl w hw) (by omega)) lpl).weaken ?_
  intro ret _ _ _ ⟨eret, eout⟩
  have s1 := s1 rfl; have s2 := s2 rfl; have s3 := s3 rfl; have s4 := s4 rfl; have s5 := s5 rfl; have s6 := s6 rfl; have s7 := s7 rfl
  rw [hp'] at cpost s5
  rw [hb'] at cpost s6
  rw [hgain] at s7 eout
  rw [eret, eout, same rfl]
  exact ⟨t, _, _, _, _, _, _, _, fits, digest, cpre, cpost, add_fits s1 s3, add_fits s2 s4, add_fits s3 s4, s5, s6, s7, by rw [vs_length, lpl], rfl⟩

theorem releaseEntry_region (hs : IsComp H Q sponge) (sponsor : Bool) (K : BookContracts book) (h₀ : K 0 = saidC (ReleaseSaid H Q sponsor))
    (h₂ : K 2 = sponge12C) (name : String) :
    RegionSatisfiesContract book sponge K (SemM.regionC 0 name 1 8 (releaseEntry sponsor)) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have epre : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have earg : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  rw [h₀]
  unfold saidC
  rw [← epre, ← earg]
  unfold releaseEntry
  refine (lit_bwp 0).step ?_
  intro z _ _ _ ⟨_, bz, hz⟩
  have vz : V z.id = 0#64 := hz
  refine place_bwp.step ?_
  intro place _ _ _ ⟨_, bpl, lpl, hpl⟩
  refine step₂ (loadRoot_lit 14 (by decide)) ?_
  intro inner _ _ _ ⟨_, bin, _⟩
  refine step₂ (load_lit 18 (by decide)) ?_
  intro weight _ _ _ ⟨_, bw, _⟩
  refine step₂ (load_lit 19 (by decide)) ?_
  intro principal _ _ _ ⟨_, bp, _⟩
  refine step₂ (load_lit 20 (by decide)) ?_
  intro bounty _ _ _ ⟨_, bb, _⟩
  refine step₂ (load_lit 21 (by decide)) ?_
  intro lamports _ _ _ ⟨_, bla, _⟩
  refine step₂ (loadRoot_lit 22 (by decide)) ?_
  intro salt _ _ _ ⟨_, bsa, _⟩
  refine step₂ (loadRoot_lit 26 (by decide)) ?_
  intro due _ _ _ ⟨_, bdu, _⟩
  refine (lit_bwp 32).step ?_
  intro W _ _ _ ⟨_, bW, hW⟩
  refine (checkTerms_bwp h₂ (p := 32) (by decide) bW hW (by omega)).step ?_
  intro ts _ _ _ ⟨_, bts, lts, t, fits, digest, own, spo, rew⟩
  refine (lit_bwp _).step ?_
  intro at_ _ _ _ ⟨_, bat, hat⟩
  refine (readFrame_bwp (p := 32) (a := if sponsor then 90 else 50) 4 bat hat (by cases sponsor <;> decide)).step ?_
  intro hold _ _ _ ⟨_, bho, lho, hho⟩
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, s1⟩
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, s2⟩
  refine (amountM_bwp (by widx)).step ?_
  intro _ _ _ _ ⟨_, s3⟩
  refine (kernelCommitment_bwp hs (bin.mono (by omega)) (by widx) (by widx) (by widx) (by widx) vz).step ?_
  intro pre _ _ _ ⟨_, bpre, cpre⟩
  refine (sameD_bwp ⟨by wlt, by wlt, by wlt, by wlt⟩ bpre).step ?_
  intro _ n₁ _ _ ⟨_, same⟩
  -- what leaves, and from where
  have join : ∀ {α β : Type} (x y : SemM α) (f : α → SemM β), (if sponsor = true then x >>= f else y >>= f) = (if sponsor = true then x else y) >>= f := by
    intro α β x y f
    cases sponsor <;> rfl
  dsimp only
  rw [join]
  refine (SemBWP.weaken (P := fun (o : Wire × Wire) n' _ => n₁ ≤ n' ∧ o.1.id < n' ∧ o.2.id < n' ∧
      (if sponsor then V o.1.id = V principal.id ∧ (V bounty.id).toNat = (V o.2.id).toNat + (V lamports.id).toNat ∧ t.reward.toNat * (V weight.id).toNat ≤ (V o.2.id).toNat
        else V o.2.id = V bounty.id ∧ (V principal.id).toNat = (V o.1.id).toNat + (V lamports.id).toNat)) ?_ (fun _ _ _ _ h => h)).step ?_
  · cases sponsor
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold payOut
      mstep _u le1
      mstep rest hrest
      refine .pure fun _ _ _ => ⟨by omega, by widx, by widx, rfl, ?_⟩
      dsimp only
      rw [hrest]
      exact sub_fits le1
    · simp only [↓reduceIte]
      unfold refundOut
      mstep _u le1
      mstep rest hrest
      have br : (ts[0]?.getD z).id < n₁ := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact Nat.lt_of_lt_of_le (bts _ (List.getElem_mem _)) (by omega)
      have er : V (ts[0]?.getD z).id = t.reward := by
        rw [← rew, List.getElem?_eq_getElem (by omega), Option.getD_some]
        simp [vs, List.getD_eq_getElem?_getD, show 0 < ts.length by omega]
      refine (SemBWP.of_semWP (wp_mulW (Nat.lt_of_lt_of_le br (by omega)) (by widx))).step ?_
      intro x _ _ _ ⟨_, ⟨_, _⟩, x₁, x₂⟩
      mstep _u hi0
      mstep _u le2
      refine .pure fun _ _ _ => ⟨by omega, by widx, by widx, rfl, ?_, ?_⟩
      · dsimp only
        rw [hrest]
        exact sub_fits le1
      · dsimp only
        rw [x₂, vz, er, high] at hi0
        rw [x₁, er, low, BitVec.toNat_ofNat] at le2
        have lt := Nat.mul_lt_mul'' t.reward.isLt (V weight.id).isLt
        have h := congrArg BitVec.toNat hi0
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod] at h
        have q : t.reward.toNat * (V weight.id).toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul lt
        rw [Nat.mod_eq_of_lt q] at h
        rwa [Nat.mod_eq_of_lt (by omega)] at le2
  rintro ⟨p', b'⟩ _ _ _ ⟨_, bp', bb', moved⟩
  dsimp only at bp' bb' moved ⊢
  refine (lit_bwp 76).step ?_
  intro W2 _ _ _ ⟨_, bW2, hW2⟩
  refine step₂ (loadRoot_lit 96 (by decide)) ?_
  intro first _ _ _ ⟨_, bfi, _⟩
  match hold, lho with
  | [h0, h1, h2, h3], _ =>
    match place, lpl with
    | [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], _ =>
      have bh : DW.Lt (dwOfList [h0, h1, h2, h3] z) _ := ⟨bho h0 (by simp), bho h1 (by simp), bho h2 (by simp), bho h3 (by simp)⟩
      refine (signerHome_bwp hs h₂ (p := 76) (by decide) (by widx) hW2 (bh.mono (by omega)) bfi (by widx) vz).step ?_
      intro home _ _ _ ⟨_, bhome, ehome, qhome⟩
      have btx : DW.Lt (dwOfList ([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13].take 4) z) _ :=
        ⟨bpl q0 (by simp), bpl q1 (by simp), bpl q2 (by simp), bpl q3 (by simp)⟩
      have bkey : DW.Lt (dwOfList (([q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13].drop 6).take 4) z) _ :=
        ⟨bpl q6 (by simp), bpl q7 (by simp), bpl q8 (by simp), bpl q9 (by simp)⟩
      refine (consented_bwp hs (btx.mono (by omega)) (bkey.mono (by omega)) bhome (bsa.mono (by omega)) (bdu.mono (by omega)) (by widx) vz).step ?_
      intro _ _ _ _ ⟨_, qs, qt, et⟩
      mstep gain hgain
      refine (kernelCommitment_bwp hs (bin.mono (by omega)) (by widx) (by widx) (by widx) (by widx) vz).step ?_
      intro post _ _ _ ⟨_, bpost, cpost⟩
      refine (packResult_bwp bpost (by widx) (by widx) vz (fun w hw => Nat.lt_of_lt_of_le (bpl w hw) (by omega)) rfl).weaken ?_
      intro ret _ _ _ ⟨eret, eout⟩
      rw [hgain, vz] at eout
      rw [eret, eout, same rfl]
      have holder : dgBytes (DW.v V (dwOfList [h0, h1, h2, h3] z)) = if sponsor then t.sponsor else t.owner := by
        have := four_bytes (hho 0 (by decide)) (hho 1 (by decide)) (hho 2 (by decide)) (hho 3 (by decide))
        rw [own, spo]
        cases sponsor <;> exact this
      rw [holder] at ehome qhome
      rw [ehome] at qt et
      exact ⟨t, _, _, _, _, _, _, _, vs V [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], fits, digest, cpre, cpost, s1 rfl, s2 rfl, s3 rfl, moved, rfl, ⟨_, _, _, qs, qhome, qt, et⟩, rfl⟩

end

/-! ## The books -/

section
variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-- The contracts of a book of one entry and the sponge. -/
def contractsOf (P : Dg → Dg → Dg → List Word → Prop) : Nat → RegionContract
  | 0 => saidC P
  | 1 => perm12C
  | 2 => sponge12C
  | _ => fun _ _ _ _ _ => True

theorem spongeBook_regions {P : Dg → Dg → Dg → List Word → Prop} {name : String} {entry : SemM Wire} (hp : IsPerm sponge)
    (he : RegionSatisfiesContract (spongeBook name entry) sponge (contractsOf P) (SemM.regionC 0 name 1 8 entry)) :
    ∀ src ∈ (spongeBook name entry).srcs, RegionSatisfiesContract (spongeBook name entry) sponge (contractsOf P) src := by
  intro src hm
  simp only [spongeBook, ← SemM.regionC_eq_regionCF, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact he
  · exact perm12_region hp _ rfl
  · exact sponge12_region _ rfl rfl

theorem fundBook_anchors : checkBookAnchors fundBook 0 = true :=
  checkBookAnchors_of_noLook _ _ (by decide +kernel) (by decide +kernel)
theorem payBook_anchors : checkBookAnchors payBook 0 = true :=
  checkBookAnchors_of_noLook _ _ (by decide +kernel) (by decide +kernel)
theorem refundBook_anchors : checkBookAnchors refundBook 0 = true :=
  checkBookAnchors_of_noLook _ _ (by decide +kernel) (by decide +kernel)

/-- **An accepted run of `ssq_kernel_fund`.** -/
theorem fundBook_sound (hs : IsComp H Q sponge) (hp : IsPerm sponge) (mem : Heap) (rec : SRec) (sem : BookSem fundBook mem sponge rec)
    (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    FundSaid H Q (dgAt rec.carry 0) (dgAt rec.carry 4) (recAt mem (mem rec.ret).1) ((List.range 17).map (spineWord mem (mem rec.ret).2)) :=
  prove_sembook_sound fundBook 0 fundBook_anchors sponge (contractsOf (FundSaid H Q))
    (spongeBook_regions hp (fundEntry_region hs _ rfl rfl _)) mem rec sem entry ok

/-- **An accepted run of `ssq_kernel_pay`.** -/
theorem payBook_sound (hs : IsComp H Q sponge) (hp : IsPerm sponge) (mem : Heap) (rec : SRec) (sem : BookSem payBook mem sponge rec)
    (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    ReleaseSaid H Q false (dgAt rec.carry 0) (dgAt rec.carry 4) (recAt mem (mem rec.ret).1) ((List.range 17).map (spineWord mem (mem rec.ret).2)) :=
  prove_sembook_sound payBook 0 payBook_anchors sponge (contractsOf (ReleaseSaid H Q false))
    (spongeBook_regions hp (releaseEntry_region hs false _ rfl rfl _)) mem rec sem entry ok

/-- **An accepted run of `ssq_kernel_refund`.** -/
theorem refundBook_sound (hs : IsComp H Q sponge) (hp : IsPerm sponge) (mem : Heap) (rec : SRec) (sem : BookSem refundBook mem sponge rec)
    (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    ReleaseSaid H Q true (dgAt rec.carry 0) (dgAt rec.carry 4) (recAt mem (mem rec.ret).1) ((List.range 17).map (spineWord mem (mem rec.ret).2)) :=
  prove_sembook_sound refundBook 0 refundBook_anchors sponge (contractsOf (ReleaseSaid H Q true))
    (spongeBook_regions hp (releaseEntry_region hs true _ rfl rfl _)) mem rec sem entry ok

/-! ## What they refuse -/

theorem commits_inj (nb : ¬ Broken H Q) {d k k' : Dg} {w w' p p' b b' : Word} (h : Commits H Q d k w p b) (h' : Commits H Q d k' w' p' b') :
    k = k' ∧ w = w' ∧ p = p' ∧ b = b' := by
  obtain ⟨e, q1, q2⟩ := h
  obtain ⟨e', q1', q2'⟩ := h'
  obtain ⟨a, c⟩ := block_inj nb q2 q2' (e.symm.trans e')
  obtain ⟨x, y⟩ := block_inj nb q1 q1' a
  simp only [Dg.mk.injEq, true_and, and_true] at c y
  exact ⟨x, y, c.1, c.2⟩

/-- No payment to the owner takes more than the principal in the commitment before. -/
#tooth pay_over_principal_refused :
    ∀ {H : Comp} {Q : Asked} {pre args post kernel : Dg} {weight principal bounty lamports : Word} {place : List Word}, ¬ Broken H Q →
      Commits H Q pre kernel weight principal bounty → principal.toNat < lamports.toNat → lamports.toNat < lim →
      ¬ ReleaseSaid H Q false pre args post ([0#64, 0#64 - lamports, 0#64] ++ place) := by
  rintro H Q pre args post kernel weight principal bounty lamports place nb before more small
    ⟨t, k, w, p, b, l, p', b', pl, _, _, cpre, _, _, _, lsmall, moved, _, _, outs⟩
  obtain ⟨-, -, rfl, -⟩ := commits_inj nb before cpre
  simp only [Bool.false_eq_true, ↓reduceIte] at moved
  have e : 0#64 - lamports = 0#64 - l := by
    have := congrArg (fun x : List Word => x.getD 1 0#64) outs
    simpa using this
  have : lamports = l := by
    have := congrArg (fun x : Word => 0#64 - x) e
    simpa using this
  subst this
  omega

/-- A refund that leaves less than `reward` for each unit of the weight in the commitment before shows other terms, with another reward,
of the same digest. -/
#tooth refund_into_prizes_collides :
    ∀ {H : Comp} {Q : Asked} {pre post kernel : Dg} {t : Terms} {weight principal bounty lamports : Word} {place : List Word}, ¬ Broken H Q →
      Commits H Q pre kernel weight principal bounty → lamports.toNat < lim →
      bounty.toNat < t.reward.toNat * weight.toNat + lamports.toNat →
      ReleaseSaid H Q true pre t.digest post ([0#64, 0#64 - lamports, 0#64] ++ place) →
      ∃ u : Terms, u.Fits ∧ u.digest = t.digest ∧ u.reward ≠ t.reward := by
  rintro H Q pre post kernel t weight principal bounty lamports place nb before small less
    ⟨u, k, w, p, b, l, p', b', pl, ufits, dig, cpre, _, _, _, lsmall, moved, _, _, outs⟩
  obtain ⟨-, rfl, -, rfl⟩ := commits_inj nb before cpre
  simp only [↓reduceIte] at moved
  have e : 0#64 - lamports = 0#64 - l := by
    have := congrArg (fun x : List Word => x.getD 1 0#64) outs
    simpa using this
  have : lamports = l := by
    have := congrArg (fun x : Word => 0#64 - x) e
    simpa using this
  subst this
  refine ⟨u, ufits, dig.symm, fun same => ?_⟩
  rw [same] at moved
  omega

/-- A transaction in which the accounts after the bounty account are other ones than any the holder made is refused. -/
#tooth release_without_holder_refused :
    ∀ {H : Comp} {Q : Asked} {tx key other salt due : Dg} {pk : Bytes}, ¬ Broken H Q → ChainIn H Q Dg.zero [H salt due, key, other] →
      tx = chain H [H salt due, key, other] → (∀ first, other ≠ chain H (homeOf false (signerVk pk) Dg.zero first 0#64)) →
      ¬ Consented H Q tx key pk := by
  rintro H Q tx key other salt due pk nb asked rfl no ⟨s, d, first, _, _, asked', e⟩
  have := chain_eq nb asked asked' e
  simp only [List.cons.injEq, and_true] at this
  exact no first this.2.2

end

#assert_std_axioms fundBook_sound payBook_sound refundBook_sound pay_over_principal_refused refund_into_prizes_collides release_without_holder_refused

end PanZk.Zkvm.KernelBountyLeg
