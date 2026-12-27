-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanExitPath
import SolanaLift.Vault.CleanBudget
import SolanaLift.Vault.CleanPosts
import SolanaLift.Vault.CleanReserve

/-!
# The exit path that OP_CLAIM_EXIT checked

Read the three slices of each Keccak call. The runtime supplies the byte hash,
the book its word implementation. Agreement of those hashes on the leaf and node
layouts is explicit. No assumption about paths or about hash injectivity is needed.
-/

namespace SolanaLift.Vault.Clean.ClaimPath
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit OrderFill Budget
open PanZk.Zkvm.SolanaSquared.Book (Dg ExitV3 kLeaf kNode keccakF24 w64)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def shown (g : GuestMem) (D : Nat) : ExitV3 :=
  ⟨dgOf g (.ofNat (D + cxMint)), (wAt g (.ofNat (D + cxAmount))).toBitVec,
   (wAt g (.ofNat (D + cxDecimals))).toBitVec, dgOf g (.ofNat (D + cxRecipient)),
   dgOf g (.ofNat (D + cxCallHash))⟩

def sibling (g : GuestMem) (D j : Nat) : Dg := dgOf g (.ofNat (D + cxSiblings + 32 * j))

def leafBytes (v : Dg) (i : UInt64) (x : ExitV3) : List UInt8 :=
  tagB "SSQEXIT3" ++ dgB v ++ leB 8 i ++ dgB x.mint ++ leB 8 ⟨x.amount⟩ ++
    leB 8 ⟨x.decimals⟩ ++ dgB x.recipient ++ dgB x.callHash

def Compatible (K : List UInt8 → Nat → UInt64) : Prop :=
  (∀ v i x, K4 K (leafBytes v i x) = kLeaf keccakF24 v (w64 i.toNat) x) ∧
  (∀ a b, K4 K (tagB "SSQENOD3" ++ dgB a ++ dgB b) = kNode keccakF24 a b)

private theorem three {a b c : E × E} {A B C : UInt64 × UInt64} {m : GuestMem}
    (e : ∀ x, Keeps [(slices, 192)] m x → (a.1.val x = some A.1 ∧ a.2.val x = some A.2) ∧
      (b.1.val x = some B.1 ∧ b.2.val x = some B.2) ∧ (c.1.val x = some C.1 ∧ c.2.val x = some C.2)) :
    ∀ (j : Nat) (x : E × E) (y : UInt64 × UInt64), [a, b, c][j]? = some x → [A, B, C][j]? = some y →
      ∀ q, Keeps [(slices, 192)] m q → x.1.val q = some y.1 ∧ x.2.val q = some y.2 := by
  intro j x y hx hy q k
  match j, hx, hy with
  | 0, hx, hy => cases hx; cases hy; exact (e q k).1
  | 1, hx, hy => cases hx; cases hy; exact (e q k).2.1
  | 2, hx, hy => cases hx; cases hy; exact (e q k).2.2
  | j + 3, hx, _ => simp at hx

variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g m u : GuestMem} {D n d j : Nat} {ix : UInt64} {leafD : Dg}

structure Level (g : GuestMem) (D : Nat) (ix : UInt64) (leafD : Dg) (m : GuestMem) (j : Nat) : Prop where
  flat : Flat m
  found : Found g m
  tag : wd m (nameAt 1) = some (word "SSQENOD3")
  level : wd m cLevel = some (.ofNat j)
  index : wd m cIdx = some (.ofNat (ix.toNat / 2 ^ j))
  ptr : wd m cSibPtr = some (.ofNat (D + cxSiblings + 32 * j))
  root : dgOf m (.ofNat cDigest1) = ExitPath.climb keccakF24 ix.toNat leafD (sibling g D) j

def nodeStep := Stm.all [stepA, stepB, stepC]

theorem one_node (T : Tidy S) (H : Hashes S K) (C : Compatible K) (lo : input ≤ D) (hi : D < 2 ^ 40)
    (L : Level g D ix leafD m j) (small : j < 11)
    (run : nodeStep.eval S statements (n + 1) d m = .ok u) :
    dgOf u (.ofNat cDigest1) = ExitPath.climb keccakF24 ix.toNat leafD (sibling g D) (j + 1) := by
  let p := D + cxSiblings + 32 * j
  have far : input ≤ p ∧ p + 32 < 2 ^ 41 := by unfold p cxSiblings; omega
  have ptr : ∀ x, Keeps [(slices, 192)] m x → (at_ cSibPtr).val x = some (.ofNat p) :=
    fun _ k => at_keeps k L.flat (by decide) (by decide) L.ptr
  unfold nodeStep stepA stepB stepC at run
  obtain ⟨a, r1, r⟩ := all_ok run
  obtain ⟨b, r2, r3⟩ := all_ok r
  obtain ⟨k1, a1, -⟩ := slices_ok _ 0 [(.ofNat (nameAt 1), 8), (.ofNat cDigest1, 32), (.ofNat p, 32)] rfl (by simp)
    (three fun x k => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨ptr x k, rfl⟩⟩) m a (.refl L.flat) r1
  let z := ix.toNat / 2 ^ j
  have zn : z < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ix.toNat_lt
  have bit : (UInt64.ofNat z &&& 1 = 0) ↔ z % 2 = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_and, lit_toNat zn, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
    rfl
  have tv : (eq (.bin .and (at_ cIdx) 1) 0).val a = some ((UInt64.ofNat z &&& 1) == 0) := by
    show (((at_ cIdx).val a).bind fun x => some (x &&& 1)).bind (fun x => some (evalJcc64 .eq x 0)) = _
    rw [at_keeps k1 L.flat (by decide) (by decide) L.index]; rfl
  have fin : ∀ (A B : UInt64 × UInt64), Keeps [(slices, 192)] m b →
      (∀ (i : Nat) (y : UInt64 × UInt64), [(.ofNat (nameAt 1), 8), A, B][i]? = some y →
        b.load .b8 (.ofNat slices + .ofNat (16 * (0 + i))) = some y.1 ∧
        b.load .b8 (.ofNat slices + .ofNat (16 * (0 + i) + 8)) = some y.2) →
      dgOf u (.ofNat cDigest1) = K4 K (tagB "SSQENOD3" ++ (bytesAt b A.1 A.2.toNat ++ bytesAt b B.1 B.2.toNat)) := by
    intro A B k args
    obtain ⟨h, -⟩ := keccak_ok T H k.flat (out := cDigest1) (by decide)
      (l := [(.ofNat (nameAt 1), 8), A, B]) (fun i x hx => by simpa using args i x hx) (k := 3) rfl r3
    have tag := (k.wd L.flat (p := nameAt 1) (by decide) (by decide)).trans L.tag
    rw [h]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show (8 : UInt64).toNat = 8 from rfl, bytes_word, wAt_load k.flat tag]; rfl
  have nodeB : ∀ {x : GuestMem}, Keeps [(slices, 192)] m x →
      bytesAt x (.ofNat cDigest1) (32 : UInt64).toNat = dgB (ExitPath.climb keccakF24 ix.toNat leafD (sibling g D) j) := by
    intro x k
    rw [show (32 : UInt64).toNat = 32 from rfl, k.bytes (by decide) (by decide), bytes_dg, L.root]
  have sibB : ∀ {x : GuestMem}, Keeps [(slices, 192)] m x →
      bytesAt x (.ofNat p) (32 : UInt64).toNat = dgB (sibling g D j) := by
    intro x k
    rw [show (32 : UInt64).toNat = 32 from rfl, Found.bytes (Found.trans L.found (slices_found k))
      (by rw [lit_toNat (by omega)]; exact far), bytes_dg]; rfl
  rw [ExitPath.climb, ExitPath.ordered]
  rcases unless_ok r2 with ⟨t, rfl⟩ | ⟨t, r2⟩
  · rw [tv] at t
    have h := bit.mp (by simpa using t)
    rw [ite_eq_left h, fin _ _ k1 a1, nodeB k1, sibB k1, ← List.append_assoc, C.2]; rfl
  · rw [tv] at t
    have h : z % 2 ≠ 0 := fun hz => by simp [bit.mpr hz] at t
    obtain ⟨k2, a2, -⟩ := slices_ok _ 0 [(.ofNat (nameAt 1), 8), (.ofNat p, 32), (.ofNat cDigest1, 32)] rfl (by simp)
      (three fun x k => ⟨⟨rfl, rfl⟩, ⟨ptr x k, rfl⟩, ⟨rfl, rfl⟩⟩) a b k1 r2
    rw [ite_eq_right h, fin _ _ k2 a2, nodeB k2, sibB k2, ← List.append_assoc, C.2]; rfl

private theorem next (T : Tidy S) (H : Hashes S K) (C : Compatible K) (lo : input ≤ D) (hi : D < 2 ^ 40)
    (L : Level g D ix leafD m j) (small : j < 11)
    (run : stepBody.eval S statements (n + 1) d m = .ok u) :
    Level g D ix leafD u (j + 1) := by
  have level := (Budget.advance T L.flat L.level run).2
  obtain ⟨a, hash, rest⟩ := Tail.cut [stepA, stepB, stepC] [stepD, stepE, inc] run
  have root := one_node T H C lo hi L small hash
  have k := foot_keeps T _ _ _ _ (show nodeStep.foot = some _ from rfl) _ _ L.flat hash
  obtain ⟨b, shift, rest⟩ := all_ok rest
  obtain ⟨c, move, bump⟩ := all_ok rest
  obtain ⟨z, vz, wz, k1⟩ := put_word (p := cIdx) (e := .bin .rsh (at_ cIdx) 1) (by decide) k.flat shift
  obtain ⟨y, vy, wy, k2⟩ := put_word (p := cSibPtr) (e := at_ cSibPtr + 32) (by decide) k1.flat move
  obtain ⟨_, _, _, k3⟩ := put_word (p := cLevel) (e := at_ cLevel + 1) (by decide) k2.flat bump
  change ((at_ cIdx).val a).bind (fun x => some (x >>> (1 &&& 63))) = some z at vz
  change ((at_ cSibPtr).val b).bind (fun x => some (x + 32)) = some y at vy
  rw [at_keeps k L.flat (by decide) (by decide +kernel) L.index] at vz
  rw [at_val, k1.wd k.flat (by decide) (by decide), k.wd L.flat (by decide) (by decide +kernel), L.ptr] at vy
  cases vz; cases vy
  have whole := foot_keeps T _ _ _ _ (show stepBody.foot = some _ from rfl) _ _ L.flat run
  refine ⟨k3.flat, Found.trans L.found ⟨_, by decide +kernel, whole⟩, ?_, level, ?_, ?_, ?_⟩
  · exact (whole.wd L.flat (by decide) (by decide +kernel)).trans L.tag
  · rw [k3.wd k2.flat (by decide) (by decide), k2.wd k1.flat (by decide) (by decide), wz]
    have lt := ix.toNat_lt
    apply congrArg some
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, lit_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) lt),
      lit_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) lt), Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, Nat.pow_succ]
    rfl
  · rw [k3.wd k2.flat (by decide) (by decide), wy, Nat.mul_succ, ← Nat.add_assoc]
    exact congrArg some (ofNat_add _ 32)
  · rw [k3.dg (by decide) (by decide), k2.dg (by decide) (by decide), k1.dg (by decide) (by decide), root]

theorem loop_root (T : Tidy S) (H : Hashes S K) (C : Compatible K) (lo : input ≤ D) (hi : D < 2 ^ 40)
    (L : Level g D ix leafD m j) (small : j < 11)
    (run : (Stm.loop stepBody levelTest).eval S statements n d m = .ok u) :
    dgOf u (.ofNat cDigest1) = ExitPath.climb keccakF24 ix.toNat leafD (sibling g D) exitDepth := by
  induction n generalizing m j with
  | zero => cases run
  | succ n ih =>
    obtain ⟨v, r, z⟩ := Res.bind_ok (show (stepBody.eval S statements (n + 1) d m).bind
      (fun q => match levelTest.val q with
      | none => Res.no
      | some true => (Stm.loop stepBody levelTest).eval S statements n d q
      | some false => .ok q) = .ok u from run)
    have L' := next T H C lo hi L small r
    split at z
    · cases z
    · rename_i test
      obtain ⟨x, y, hx, hy, lt⟩ := lt_held test
      cases hy
      rw [at_val, L'.level] at hx
      cases hx
      rw [lit_toNat (by omega), lit_toNat (by decide)] at lt
      exact ih L' lt z
    · rename_i test
      cases z
      obtain ⟨x, y, hx, hy, le⟩ := lt_false test
      cases hy
      rw [at_val, L'.level] at hx
      cases hx
      rw [lit_toNat (by decide), lit_toNat (by omega)] at le
      change 11 ≤ j + 1 at le
      exact (show j + 1 = exitDepth by unfold exitDepth; omega) ▸ L'.root

private theorem leaf_layout (g : GuestMem) (D : Nat) (v : Dg) :
    tagB "SSQEXIT3" ++ dgB v ++ bytesAt g (.ofNat (D + cxExitIdx)) 120 =
      leafBytes v (wAt g (.ofNat (D + cxExitIdx))) (shown g D) := by
  rw [show (120 : Nat) = 8 + 32 + 8 + 8 + 32 + 32 from rfl, bytes_add,
    bytes_add, bytes_add, bytes_add, bytes_add, bytes_word, bytes_dg, bytes_word, bytes_word, bytes_dg, bytes_dg]
  simp only [ofNat_add, Nat.add_assoc, List.append_assoc]
  rfl

private theorem start (T : Tidy S) (H : Hashes S K) (C : Compatible K) (F : Flat g) (f : Found g m)
    (lo : input ≤ D) (hi : D < 2 ^ 40) {V : Nat} (vlo : input ≤ V) (vhi : V < 2 ^ 40)
    (vault : wd m cVault = some (.ofNat V)) (data : wd g dataAt = some (.ofNat D))
    (read : wd g (D + cxExitIdx) = some ix)
    (run : exitMerkleRootF.eval S statements (n + 1) d m = .ok u) :
    dgOf u (.ofNat cDigest1) = ExitPath.climb keccakF24 ix.toNat
      (kLeaf keccakF24 (dgOf g (.ofNat (V + aKey))) (w64 ix.toNat) (shown g D)) (sibling g D) exitDepth := by
  have fm : Flat m := by obtain ⟨_, _, k⟩ := f; exact k.flat
  unfold exitMerkleRootF at run
  obtain ⟨a, domain, r⟩ := all_ok run
  obtain ⟨b, hashed, r⟩ := all_ok r
  obtain ⟨c, tag, r⟩ := all_ok r
  obtain ⟨e, idx, r⟩ := all_ok r
  obtain ⟨p, ptr, r⟩ := all_ok r
  obtain ⟨q, zero, loop⟩ := all_ok r
  obtain ⟨x, hx, name, ka⟩ := put_word (p := nameAt 0) (by decide) fm domain
  cases hx
  have fa := Found.trans f (show Found m a from ⟨_, by decide, ka⟩)
  have kb := foot_keeps T _ _ _ _ (show Budget.leaf.foot = some _ from rfl) _ _ ka.flat hashed
  have fb := Found.trans fa (show Found a b from ⟨_, by decide +kernel, kb⟩)
  have dat {w : GuestMem} (fw : Found g w) : (at_ dataAt).val w = some (.ofNat D) := by
    rw [at_val, wd, fw.load F (by unfold Given; decide)]
    exact data
  have vv (w : GuestMem) (kw : Keeps [(slices, 192)] a w) :
      (at_ cVault + lit aKey).val w = some (.ofNat (V + aKey)) := by
    show ((at_ cVault).val w).bind (fun x => some (x + .ofNat aKey)) = _
    rw [at_val, kw.wd ka.flat (by decide) (by decide), ka.wd fm (by decide) (by decide), vault,
      Option.bind_some, ofNat_add]
  have dd {w : GuestMem} (fw : Found g w) (o : Nat) : (ixd + lit o).val w = some (.ofNat (D + o)) := by
    show ((at_ dataAt).val w).bind (fun x => some (x + .ofNat o)) = _
    rw [dat fw, Option.bind_some, ofNat_add]
  obtain ⟨s, ks, digest⟩ := hash_ok H ka.flat (out := cDigest1)
    (V := [(.ofNat (nameAt 0), 8), (.ofNat (V + aKey), 32), (.ofNat (D + cxExitIdx), 120)]) rfl (by decide)
    (three fun w kw => ⟨⟨rfl, rfl⟩, ⟨vv w kw, rfl⟩, ⟨dd (Found.trans fa (slices_found kw)) _, rfl⟩⟩) hashed
  have fs := Found.trans fa (slices_found ks)
  have root := dgOf_load kb.flat digest
  have name' := (ks.wd ka.flat (p := nameAt 0) (by decide) (by decide)).trans name
  have ev : dgOf b (.ofNat cDigest1) =
      kLeaf keccakF24 (dgOf g (.ofNat (V + aKey))) (w64 ix.toNat) (shown g D) := by
    have v : aKey = 8 := rfl
    have o : cxExitIdx = 9 := rfl
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, UInt64.reduceToNat] at root
    rw [bytes_word, wAt_load ks.flat name',
      Found.bytes fs (a := .ofNat (V + aKey)) (n := 32) (by rw [lit_toNat (by omega)]; omega),
      Found.bytes fs (a := .ofNat (D + cxExitIdx)) (n := 120) (by rw [lit_toNat (by omega)]; omega),
      bytes_dg, ← List.append_assoc] at root
    rw [root, ← C.1, ← wAt_load F read, ← leaf_layout]
    rfl
  obtain ⟨x, hx, word, kc⟩ := put_word (p := nameAt 1) (by decide) kb.flat tag
  cases hx
  have fc := Found.trans fb (show Found b c from ⟨_, by decide, kc⟩)
  obtain ⟨i, vi, wi, ke⟩ := put_word (p := cIdx) (e := w8 ixd cxExitIdx) (by decide) kc.flat idx
  change ((at_ dataAt).val c).bind (fun x => c.load .b8 (x + off (.ofNat cxExitIdx))) = _ at vi
  rw [dat fc, Option.bind_some, ofNat_off _ (by decide), fc.load F (by
    left; rw [lit_toNat (by unfold cxExitIdx; omega)]; omega)] at vi
  cases vi.symm.trans read
  have fe := Found.trans fc (show Found c e from ⟨_, by decide, ke⟩)
  obtain ⟨y, vy, wy, kp⟩ := put_word (p := cSibPtr) (e := ixd + lit cxSiblings) (by decide) ke.flat ptr
  cases vy.symm.trans (dd fe cxSiblings)
  obtain ⟨z, vz, wz, kq⟩ := put_word (p := cLevel) (e := 0) (by decide) kp.flat zero
  cases vz
  refine loop_root T H C lo hi (j := 0)
    ⟨kq.flat, Found.trans (Found.trans fe ⟨_, by decide, kp⟩) ⟨_, by decide, kq⟩, ?_, wz, ?_, ?_, ?_⟩ (by decide) loop
  · rw [kq.wd kp.flat (by decide) (by decide), kp.wd ke.flat (by decide) (by decide),
      ke.wd kc.flat (by decide) (by decide), word]
  · rw [kq.wd kp.flat (by decide) (by decide), kp.wd ke.flat (by decide) (by decide), wi,
      Nat.pow_zero, Nat.div_one, UInt64.ofNat_toNat]
  · rw [kq.wd kp.flat (by decide) (by decide), wy, Nat.mul_zero, Nat.add_zero]
  · rw [kq.dg (by decide) (by decide), kp.dg (by decide) (by decide), ke.dg (by decide) (by decide),
      kc.dg (by decide) (by decide), ev, ExitPath.climb]

private def first := claimExit.list.take 25
private def after := claimExit.list.drop 27
private def cmp := same 411 32 (lit cDigest1) (at_ cOutbox) 0 (aData + obMerkleRoot)

private theorem text : claimExit = Stm.all (first ++ .call fExitRoot :: cmp :: after) := by decide +kernel

open AccountScan Watch in
private def ready (s : AccountScan.St) : Bool :=
  let count := HV.old 1 (aData + obExitsCount)
  decide (cellAt s.cells .b8 cVault = some (.ptr 0 0)) &&
  decide (cellAt s.cells .b8 cOutbox = some (.ptr 1 0)) &&
  s.facts.any (fun f => decide ((JmpCond.lt, HV.ix cxExitIdx, count) = f)) &&
  s.facts.any (fun f => decide ((JmpCond.le, count, HV.lit (.ofNat maxExits)) = f)) &&
  decide (cellAt s.cells .b8 cAmount = some (.ix cxAmount))

open AccountScan Watch in
private theorem first_scan : [4, 5, 8].all (fun c =>
    ends (vault c (some 0) [] (.ix cxAmount) [] [(1, aData + obExitsCount)] false) statements
      (Stm.all first) ready) = true := by decide +kernel

def index (g : GuestMem) (D : Nat) := AccountScan.num g (D + cxExitIdx)
def count (g : GuestMem) (ob : Nat) := AccountScan.num g (ob + (aData + obExitsCount))

/-- A successful OP_CLAIM_EXIT checked this opening of the outbox. For SOL
the amount in the leaf is also the actual decrease of the vault's lamports. -/
theorem claim_verified {g₀ : GuestMem} {c l : Nat} {A L : Nat → Nat}
    (T : AccountScan.Calls S) (H : Hashes S K) (C : Compatible K) (B : Began g₀ g c A L D l)
    (v : IsVault g (D + l) (A 0)) (r : Dispatched S g m opClaimExit) :
    ExitPath.Verified keccakF24 (dgOf g (.ofNat (A 0 + aKey))) (dgOf g (.ofNat (A 1 + (aData + obMerkleRoot))))
      (count g (A 1)) (index g D) (shown g D) (sibling g D) ∧
    (PaysLamports g D → lamportsOf m (A 0) + (shown g D).amount.toNat = lamportsOf g (A 0)) := by
  have hc := r.counts B
  have h0 : 0 < c := by have := (r.count B).1; omega
  have h1 : 1 < c := by have := (r.count B).1; omega
  have debit := (clean_vault_sol_reserve_accounting_sound T B r h0 v).claim rfl rfl
  cases r with
  | claimExit run =>
    rw [text] at run
    obtain ⟨a, pre, rest⟩ := Tail.cut first (.call fExitRoot :: cmp :: after) run
    obtain ⟨b, call, rest⟩ := all_ok rest
    obtain ⟨_, compare, -⟩ := all_cut (a := cmp) (l := after) (by decide +kernel) rest
    obtain ⟨n, d, eval⟩ := Runs.called_claim (b := exitMerkleRootF) rfl (Runs.one call)
    obtain ⟨s, ok, inv⟩ := Watch.ran T B h0 v pre (List.all_eq_true.mp first_scan c hc)
      (fun _ h => by cases h; exact ⟨h0, rfl⟩) (fun _ h => by cases h) (fun _ h => by cases h) Watch.ix_amt
    simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨pv, po⟩, less⟩, fit⟩, amt⟩ := ok
    obtain ⟨_, hl, el⟩ := List.any_eq_true.mp less
    obtain ⟨_, hf, ef⟩ := List.any_eq_true.mp fit
    rw [← of_decide_eq_true el] at hl
    rw [← of_decide_eq_true ef] at hf
    obtain ⟨ix, cnt, rd, ct, lt⟩ := (inv.core.facts _ _ _ hl).2.2
    obtain ⟨cnt', max, ct', mx, le⟩ := (inv.core.facts _ _ _ hf).2.2
    change wd g (D + cxExitIdx) = some ix at rd
    change wd g (A 1 + (aData + obExitsCount)) = some cnt at ct
    change wd g (A 1 + (aData + obExitsCount)) = some cnt' at ct'
    cases ct.symm.trans ct'
    change max = .ofNat maxExits at mx
    subst max
    obtain ⟨x, vx⟩ := inv.core.cell_there pv
    obtain ⟨_, _, ex⟩ := inv.core.cell pv vx
    change x = .ofNat (A 0 + 0) at ex
    subst x
    obtain ⟨y, vy⟩ := inv.core.cell_there po
    obtain ⟨_, _, ey⟩ := inv.core.cell po vy
    change y = .ofNat (A 1 + 0) at ey
    subst y
    have ki := foot_keeps T.tidy.tidy _ _ _ _ (show (Stm.all first).foot = some _ from rfl) _ _ B.flat pre
    have fa : Found g a := ⟨_, by decide +kernel, ki⟩
    have kb := foot_keeps T.tidy.tidy _ _ _ _ (show exitMerkleRootF.foot = some _ from rfl) _ _ ki.flat eval
    have fb := Found.trans fa (show Found a b from ⟨_, by decide +kernel, kb⟩)
    have ob : (at_ cOutbox).val b = some (.ofNat (A 1)) := at_keeps kb ki.flat (by decide) (by decide +kernel) vy
    have low := B.walked.low
    have high := B.walked.high
    have l0 := B.walked.walk.low 0 h0
    have t0 := B.walked.walk.top 0 h0
    have l1 := B.walked.walk.low 1 h1
    have t1 := B.walked.walk.top 1 h1
    have climbed := start T.tidy.tidy H C B.flat fa (by omega) (by omega) (V := A 0) (by omega) (by omega) vx B.walked.data rd eval
    have sameRoot : dgOf b (.ofNat cDigest1) = dgOf g (.ofNat (A 1 + (aData + obMerkleRoot))) := by
      apply Life.dg4_congr
      intro j hj
      obtain ⟨z, hz, hy⟩ := (same_words compare).2 j hj
      change b.load .b8 (.ofNat cDigest1 + off (.ofNat (0 + 8 * j))) = some z at hz
      rw [Nat.zero_add, off_nat (by omega)] at hz
      have off' : aData + obMerkleRoot + 8 * j < 32768 := by unfold aData obMerkleRoot; omega
      change ((at_ cOutbox).val b).bind
        (fun x => b.load .b8 (x + off (.ofNat (aData + obMerkleRoot + 8 * j)))) = some z at hy
      rw [ob, Option.bind_some, ofNat_off _ off', fb.load B.flat (by
        left; rw [lit_toNat (by omega)]; omega), ← Nat.add_assoc] at hy
      rw [ofNat_add, ofNat_add]
      rw [ofNat_add] at hz
      exact (wAt_load kb.flat hz).trans (wAt_load B.flat hy).symm
    constructor
    · rw [index, count, AccountScan.num_of rd, AccountScan.num_of ct]
      exact ⟨by simpa [evalJcc64, UInt64.lt_iff_toNat_lt] using lt,
        by simpa [evalJcc64, UInt64.le_iff_toNat_le, maxExits] using le, climbed.symm.trans sameRoot⟩
    · intro paid
      obtain ⟨value, hv⟩ := inv.core.cell_there amt
      have ha : wd g (D + cxAmount) = some value := inv.core.cell amt hv
      obtain ⟨_, enough, eq, -⟩ := debit.1 paid
      have size : (shown g D).amount.toNat = AccountScan.num g (D + cxAmount) := by
        unfold shown
        rw [wAt_load B.flat ha, AccountScan.num_of ha]
        rfl
      rw [size, eq, Nat.sub_add_cancel enough]

#assert_std_axioms one_node loop_root claim_verified

end SolanaLift.Vault.Clean.ClaimPath
