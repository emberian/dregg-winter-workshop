-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanRoots
import SolanaLift.Vault.CleanDispatch
import SolanaLift.Vault.Given

/-!
# The verification key pin in the clean vault

Check 309 binds the decider, the verification key and the vault address to
the vault's stored digest. The hash contract is parameterized by the
runtime's Keccak function.
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit OrderFill RootProof

set_option autoImplicit false
set_option maxRecDepth 6000

/-- Bytes committed by `SSQVVK01` in a settlement. -/
def receiptKeyBytes (g : GuestMem) (r : Nat) : List UInt8 :=
  leB 8 (Kit.word "SSQVVK01") ++ bytesAt g (.ofNat (r + aOwner)) 32 ++
    bytesAt g (.ofNat (r + (aData + 8))) 32 ++ bytesAt g (.ofNat (r + (aData + 136))) 32

private def slicesVk : List (E × E) :=
  [(lit (nameAt 0), 8), (acct 2 + lit aOwner, 32), (acct 2 + lit (aData + 8), 32),
    (acct 2 + lit (aData + 136), 32)]

private def sliceWords (r : Nat) : List (UInt64 × UInt64) :=
  [(.ofNat (nameAt 0), 8), (.ofNat (r + aOwner), 32), (.ofNat (r + (aData + 8)), 32),
    (.ofNat (r + (aData + 136)), 32)]

private theorem slice_words {g u : GuestMem} {r : Nat}
    (P : Points g (table + 8 * 2) (.ofNat r)) (F : Flat g) (f : Found g u)
    (j : Nat) (x : E × E) (y : UInt64 × UInt64)
    (hx : slicesVk[j]? = some x) (hy : (sliceWords r)[j]? = some y) :
    x.1.val u = some y.1 ∧ x.2.val u = some y.2 := by
  have addr : ∀ o, (acct 2 + lit o).val u = some (.ofNat (r + o)) := by
    intro o
    show ((at_ (table + 8 * 2)).val u).bind (fun a => some (a + .ofNat o)) = _
    rw [sees_val f F P.sees, P.val, Option.bind_some, ofNat_add]
  match j, hx, hy with
  | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
  | 1, hx, hy => cases hx; cases hy; exact ⟨addr aOwner, rfl⟩
  | 2, hx, hy => cases hx; cases hy; exact ⟨addr (aData + 8), rfl⟩
  | 3, hx, hy => cases hx; cases hy; exact ⟨addr (aData + 136), rfl⟩
  | j + 4, hx, _ => simp [slicesVk] at hx

private theorem key_bytes {g u : GuestMem} {r : Nat}
    (lo : input ≤ r) (hi : r < 2 ^ 40) (F : Flat u) (f : Found g u)
    (tag : wd u (nameAt 0) = some (Kit.word "SSQVVK01")) :
    ((sliceWords r).flatMap fun x => bytesAt u x.1 x.2.toNat) = receiptKeyBytes g r := by
  have read : ∀ o, o < 32768 → bytesAt u (.ofNat (r + o)) 32 = bytesAt g (.ofNat (r + o)) 32 := by
    intro o ho
    apply Found.bytes f
    rw [lit_toNat (by omega)]
    omega
  have domain : bytesAt u (.ofNat (nameAt 0)) 8 = leB 8 (Kit.word "SSQVVK01") := by
    rw [bytes_word, wAt_load F tag]
  simp only [sliceWords, List.flatMap_cons, List.flatMap_nil, List.append_nil, UInt64.reduceToNat,
    domain, receiptKeyBytes, List.append_assoc]
  rw [read _ (by decide), read _ (by decide), read _ (by decide)]

open PanZk.Zkvm.SolanaSquared.Book (Dg)

/-- A leaf can occupy either side at each of three levels. The sibling is
an arbitrary digest. Only the actual receipt supplies the starting leaf. -/
def vkParent (K : List UInt8 → Nat → UInt64) (a b : List UInt8) : Prop :=
  ∃ s : Dg, b = tagB "SSQVKS03" ++ dgB (K4 K a) ++ dgB s ∨
            b = tagB "SSQVKS03" ++ dgB s ++ dgB (K4 K a)

def VkOpening (K : List UInt8 → Nat → UInt64) (leaf root : List UInt8) : Prop :=
  root = leaf ∨ ∃ a b, vkParent K leaf a ∧ vkParent K a b ∧ vkParent K b root

def ApprovedKey (K : List UInt8 → Nat → UInt64) (g : GuestMem) (A : Nat → Nat) : Prop :=
  ∃ root, VkOpening K (receiptKeyBytes g (A 2)) root ∧
    ∀ j, j < 4 → wd g (A 1 + (aData + v3VkHash + 8 * j)) = some (K root j)

section
variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {m u : GuestMem} {n d : Nat}

private def HasDigest (K : List UInt8 → Nat → UInt64) (m : GuestMem) (a : List UInt8) : Prop :=
  ∀ i, i < 4 → m.load .b8 (.ofNat cDigest1 + .ofNat (8 * i)) = some (K a i)

private theorem choose {t : Test} {a b : Stm}
    (e : (Stm.ite t a b).eval S statements (n + 1) d m = .ok u) :
    a.eval S statements (n + 1) d m = .ok u ∨ b.eval S statements (n + 1) d m = .ok u := by
  change (match t.val m with
    | none => Res.no
    | some true => a.eval S statements (n + 1) d m
    | some false => b.eval S statements (n + 1) d m) = _ at e
  split at e
  · cases e
  · exact .inl e
  · exact .inr e

private theorem pair_hash {a b : E} {x y : UInt64}
    (F : Flat m) (H : Hashes S K) (tag : wd m (nameAt 0) = some (word "SSQVKS03"))
    (va : ∀ w, Keeps [(slices, 192)] m w → a.val w = some x)
    (vb : ∀ w, Keeps [(slices, 192)] m w → b.val w = some y)
    (e : (hash (lit cDigest1) [(lit (nameAt 0), 8), (a, 32), (b, 32)]).eval S statements (n + 1) d m = .ok u) :
    ∃ w, Keeps [(slices, 192)] m w ∧
      HasDigest K u (tagB "SSQVKS03" ++ dgB (dgOf w x) ++ dgB (dgOf w y)) := by
  obtain ⟨w, k, dig⟩ := hash_ok H F (V := [(.ofNat (nameAt 0), 8), (x, 32), (y, 32)]) rfl (by show 3 ≤ 12; decide)
    (by
      intro j p q hp hq z kz
      match j, hp, hq with
      | 0, hp, hq => cases hp; cases hq; exact ⟨rfl, rfl⟩
      | 1, hp, hq => cases hp; cases hq; exact ⟨va z kz, rfl⟩
      | 2, hp, hq => cases hp; cases hq; exact ⟨vb z kz, rfl⟩
      | j + 3, hp, _ => simp at hp) e
  have t := (k.wd F (p := nameAt 0) (by decide) (by decide)).trans tag
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, UInt64.reduceToNat] at dig
  rw [bytes_word, wAt_load k.flat t, bytes_dg, bytes_dg, ← List.append_assoc] at dig
  exact ⟨w, k, dig⟩

private theorem node_ok {a : List UInt8} {p : UInt64} {j : Nat}
    (T : Tidy S) (H : Hashes S K) (F : Flat m)
    (tag : wd m (nameAt 0) = some (word "SSQVKS03"))
    (prog : wd m idAt = some p) (dig : HasDigest K m a)
    (e : (vkNode j).eval S statements (n + 1) d m = .ok u) :
    Flat u ∧ wd u (nameAt 0) = some (word "SSQVKS03") ∧ wd u idAt = some p ∧
      ∃ b, vkParent K a b ∧ HasDigest K u b := by
  have kept := foot_keeps T _ _ _ _ (show (vkNode j).foot = some ((vkNode 0).foot.getD []) from rfl) _ _ F e
  refine ⟨kept.flat, (kept.wd F (by decide) (by decide +kernel)).trans tag,
    (kept.wd F (by decide) (by decide +kernel)).trans prog, ?_⟩
  have ptr : ∀ w, Keeps [(slices, 192)] m w → (vkSibling j).val w = some (p - .ofNat (96 - 32*j)) := by
    intro w k
    show ((at_ idAt).val w).bind (fun x => some (x - .ofNat (96 - 32*j))) = _
    rw [at_val, k.wd F (by decide) (by decide), prog, Option.bind_some]
  have sameD : ∀ w, Keeps [(slices, 192)] m w → dgOf w (.ofNat cDigest1) = K4 K a := by
    intro w k
    rw [k.dg (by decide) (by decide)]
    exact dgOf_load F (x := K a) dig
  rcases choose e with left | right
  · obtain ⟨w, k, h⟩ := pair_hash F H tag (a := lit cDigest1) (x := .ofNat cDigest1) (fun _ _ => rfl) ptr left
    rw [sameD w k] at h
    exact ⟨_, ⟨_, .inl rfl⟩, h⟩
  · obtain ⟨w, k, h⟩ := pair_hash F H tag (b := lit cDigest1) (y := .ofNat cDigest1) ptr (fun _ _ => rfl) right
    rw [sameD w k] at h
    exact ⟨_, ⟨_, .inr rfl⟩, h⟩

private theorem path_ok {leaf : List UInt8} {p : UInt64}
    (T : Tidy S) (H : Hashes S K) (F : Flat m) (prog : wd m idAt = some p) (dig : HasDigest K m leaf)
    (e : vkPath.eval S statements (n + 1) d m = .ok u) :
    ∃ root, VkOpening K leaf root ∧ HasDigest K u root := by
  rcases choose e with lone | path
  · rw [(same_words lone).1]
    exact ⟨leaf, .inl rfl, dig⟩
  obtain ⟨_, check, path⟩ := all_ok path
  rw [(must_ok check).2] at path
  obtain ⟨m₁, t, path⟩ := all_ok path
  obtain ⟨_, hv, tag, k⟩ := put_word (p := nameAt 0) (by decide) F t
  cases hv
  have d₁ : HasDigest K m₁ leaf := by
    intro i hi
    rw [k.load F (by
      have : cDigest1 < 2 ^ 40 := by decide
      rw [add_small (by rw [lit_toNat (by decide)]; omega), lit_toNat (by decide)]
      intro w hw
      cases List.mem_singleton.mp hw
      right
      exact Nat.le_trans (show nameAt 0 + 8 ≤ cDigest1 by decide) (Nat.le_add_right _ _))]
    exact dig i hi
  obtain ⟨_, e₁, path⟩ := all_ok path
  obtain ⟨_, e₂, e₃⟩ := all_ok path
  obtain ⟨f₂, t₂, p₂, a, ha, da⟩ := node_ok T H k.flat tag ((k.wd F (by decide) (by decide)).trans prog) d₁ e₁
  obtain ⟨f₃, t₃, p₃, b, hb, db⟩ := node_ok T H f₂ t₂ p₂ da e₂
  obtain ⟨_, _, _, c, hc, dc⟩ := node_ok T H f₃ t₃ p₃ db e₃
  exact ⟨c, .inr ⟨a, b, ha, hb, hc⟩, dc⟩
end

/-- The vault reads the pin from its input accounts before either is modified. -/
theorem settled_vk {S : Runtime} {K : List UInt8 → Nat → UInt64}
    {g0 g m : GuestMem} {A L : Nat → Nat} {n d c D l : Nat}
    (T : Tidy S) (H : Hashes S K) (B : Began g0 g c A L D l)
    (r : settle.eval S statements (n + 1) d g = .ok m) :
    ApprovedKey K g A := by
  obtain ⟨u, h, _⟩ := splitAtChecks r
  have count := counted (r := 300) (N := 7) T checks_quiet B h (by decide) (by decide +kernel)
  subst c
  have v := B.walked.acct_points (i := 1) (by decide)
  have p := B.walked.acct_points (i := 2) (by decide)
  have row : Stm.all (putName 0 "SSQVVK01" :: hash (lit cDigest1) slicesVk :: vkPath ::
      same 309 32 (lit cDigest1) (acct 1) 0 (aData + v3VkHash) ::
      checks.list.drop 13) ∈ checks.atoms := by decide +kernel
  obtain ⟨g₁, g₂, f, F, e⟩ := atoms_held T checks_quiet B.flat h row
  obtain ⟨m₁, e₁, e⟩ := all_ok e
  obtain ⟨m₂, e₂, e⟩ := all_ok e
  obtain ⟨m₄, path, e⟩ := all_ok e
  obtain ⟨_, e₃, _⟩ := all_cut (l := checks.list.drop 13) (by decide +kernel) e
  obtain ⟨x, hx, tag, k₁⟩ := put_word (p := nameAt 0) (by decide) F e₁
  cases hx
  have f₁ := Found.trans f (show Found g₁ m₁ from ⟨_, by decide +kernel, k₁⟩)
  have k₂ := foot_keeps T _ _ _ _ (show (hash (lit cDigest1) slicesVk).foot = some _ from rfl)
      _ _ k₁.flat e₂
  have f₂ := Found.trans f₁ (show Found m₁ m₂ from ⟨_, by decide +kernel, k₂⟩)
  obtain ⟨m₃, k₃, digest⟩ := hash_ok H k₁.flat (V := sliceWords (A 2)) rfl (by decide)
    (fun j x y hx hy u ku => slice_words p B.flat (Found.trans f₁ (slices_found ku)) j x y hx hy) e₂
  have tag' := (k₃.wd k₁.flat (p := nameAt 0) (by decide) (by decide)).trans tag
  have hi := B.walked.high
  have top := B.walked.walk.top 2 (by decide)
  have lo := B.walked.walk.low 2 (by decide)
  rw [key_bytes (by omega) (by omega) k₃.flat (Found.trans f₁ (slices_found k₃)) tag'] at digest
  have prog : wd m₂ idAt = some (.ofNat (D + l)) := by
    rw [wd, f₂.load B.flat (by unfold Given; decide)]
    exact B.walked.prog
  obtain ⟨root, opening, result⟩ := path_ok T H k₂.flat prog digest path
  have k₄ := foot_keeps T _ _ _ _ (show vkPath.foot = some _ from rfl) _ _ k₂.flat path
  have f₄ := Found.trans f₂ (show Found m₂ m₄ from ⟨_, by decide +kernel, k₄⟩)
  refine ⟨root, opening, fun j hj => ?_⟩
  obtain ⟨y, dy, vy⟩ := (same_words e₃).2 j hj
  change m₄.load .b8 (.ofNat cDigest1 + off (.ofNat (0 + 8 * j))) = some y at dy
  rw [Nat.zero_add, off_nat (by omega), result j hj] at dy
  have off : aData + v3VkHash + 8 * j < 32768 := by simp only [aData, v3VkHash]; omega
  rw [w8, acct, sees_val f₄ B.flat (v.sees_ld .b8 off), v.ld, ofNat_off _ off] at vy
  exact vy.trans dy.symm

section
variable {S : Runtime} {g₀ g : GuestMem} {A L : Nat → Nat} {c D l : Nat}

/-- The instruction's first byte is the word that the dispatch reads. -/
theorem input_tag (F : Flat g₀) (B : Began g₀ g c A L D l) (w : Walks S g₀ g) :
    g₀.load .b1 (.ofNat D) = wd g tagAt := by
  obtain ⟨n, u, tag, runs, byte, kept, final⟩ := w
  obtain ⟨_, _, _, _, _, before, _⟩ := walked F runs
  have data := (kept.wd before.flat (p := dataAt) (by decide) (by decide)).symm.trans B.walked.data
  rw [w1, ixd, ld_at data, off_zero, UInt64.add_zero] at byte
  have := B.walked.low
  have := B.walked.high
  rw [input_same F before (by omega) (by omega)] at byte
  rw [at_val] at final
  exact byte.trans final.symm

private theorem input_roots (F : Flat g₀) (B : Began g₀ g c A L D l)
    {i o : Nat} (hi : i < c) (ho : o < 32000) :
    rootWords g (A i) o = rootWords g₀ (A i) o := by
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.1 hj
  have := B.walked.walk.top i hi
  have := B.walked.walk.low i hi
  have := B.walked.high
  have ad : aData = 88 := rfl
  unfold wd
  rw [input_same F B.kept (by omega) (by omega)]

private theorem input_key (B : Began g₀ g 7 A L D l) :
    receiptKeyBytes g (A 2) = receiptKeyBytes g₀ (A 2) := by
  have := B.walked.walk.top 2 (by decide)
  have := B.walked.walk.low 2 (by decide)
  have := B.walked.high
  have bytes : ∀ o, o < 32768 →
      bytesAt g (.ofNat (A 2 + o)) 32 = bytesAt g₀ (.ofNat (A 2 + o)) 32 := by
    intro o ho
    apply B.kept.bytes
    · rw [lit_toNat (by omega)]
      intro x hx
      cases List.mem_singleton.1 hx
      right
      have : heap + 1200 ≤ input := by decide
      exact Nat.le_trans this (by omega)
    · rw [lit_toNat (by omega)]
      omega
  rw [receiptKeyBytes, receiptKeyBytes, bytes aOwner (by decide),
    bytes (aData + 8) (by decide), bytes (aData + 136) (by decide)]

end

/-- Machine-level settlement, including the opcode, key pin, receipt and
root update at the actual VM input and output addresses. For opcode 3 the
ordinary System and memory contracts also suffice to conclude that dispatch
ended immediately after the handler. -/
theorem accepted_receipt {out : Assembled} {h : SyscallHandler}
    {S : Runtime} {K : List UInt8 → Nat → UInt64} {vm v : VmState} {k : Nat}
    (b : build = .ok out) (hs : Answers h S) (V : Entry vm) (F : Flat vm.mem)
    (T : Tidy' S) (Y : SystemDoes S) (H : Hashes S K)
    (run : Accepts out.prog h k vm v) :
    ∃ g c A L D l, Began vm.mem g c A L D l ∧ Walks S vm.mem g ∧
      (vm.mem.load .b1 (.ofNat D) = some 3 →
        c = 7 ∧ SettledRoots g v.mem A ∧
        rootWords vm.mem (A 2) 168 = rootWords vm.mem (A 1) v3StateRoot ∧
        rootWords v.mem (A 1) v3StateRoot = rootWords vm.mem (A 2) 200 ∧
        rootWords vm.mem (A 2) 168 ≠ rootWords v.mem (A 1) v3StateRoot ∧
        ApprovedKey K vm.mem A) := by
  obtain ⟨g, c, A, L, D, l, op, m, B, w, t, act, finish⟩ :=
    main_dispatched F (clean_accepted b hs V run)
  refine ⟨g, c, A, L, D, l, B, w, fun code => ?_⟩
  have tag : UInt64.ofNat op = 3 :=
    Option.some.inj (t.symm.trans ((input_tag F B w).symm.trans code))
  cases act with
  | settle r =>
    obtain ⟨rfl, roots⟩ := settled_roots T Y B r
    have final := finish (roots.tag.trans t)
    rw [final, ← input_roots F B (i := 2) (o := 168) (by decide) (by decide),
      ← input_roots F B (i := 1) (o := v3StateRoot) (by decide) (by decide),
      ← input_roots F B (i := 2) (o := 200) (by decide) (by decide)]
    refine ⟨rfl, roots, roots.matched, roots.stored, roots.no_replay.1, ?_⟩
    obtain ⟨root, opening, pin⟩ := settled_vk T.tidy H B r
    rw [input_key B] at opening
    refine ⟨root, opening, fun j hj => ?_⟩
    specialize pin j hj
    have := B.walked.walk.top 1 (by decide)
    have := B.walked.walk.low 1 (by decide)
    have := B.walked.high
    have ad : aData = 88 := rfl
    have vk : v3VkHash = 136 := rfl
    unfold wd at pin
    rw [input_same F B.kept (by omega) (by omega)] at pin
    exact pin
  | _ => exact absurd tag (by decide)


/-- A configured tree records its leaves and all the inputs hashed to construct it.
A one-key vault uses a single leaf. For two to eight keys the wire encoder fills
the eight positions by repeating the last key. -/
inductive VkTree (K : List UInt8 → Nat → UInt64) :
    List UInt8 → List (List UInt8) → List (List UInt8) → Prop where
  | leaf (b : List UInt8) (size : b.length = 104) : VkTree K b [b] [b]
  | fork {a b la lb ia ib} (l : VkTree K a la ia) (r : VkTree K b lb ib) :
      VkTree K (tagB "SSQVKS03" ++ dgB (K4 K a) ++ dgB (K4 K b)) (la ++ lb)
        ((tagB "SSQVKS03" ++ dgB (K4 K a) ++ dgB (K4 K b)) :: (ia ++ ib))

/-- Construct both supported shapes directly from receipt key bytes. -/
theorem vk_trees (K : List UInt8 → Nat → UInt64) (g : GuestMem) (r : Nat → Nat) :
    let key := fun i => receiptKeyBytes g (r i)
    VkTree K (key 0) [key 0] [key 0] ∧
    ∃ root inputs, VkTree K root [key 0, key 1, key 2, key 3, key 4, key 5, key 6, key 7] inputs := by
  have leaf := fun i => VkTree.leaf (K := K) (receiptKeyBytes g (r i)) (by simp [receiptKeyBytes, leB_length, bytesAt])
  have tree := VkTree.fork (VkTree.fork (VkTree.fork (leaf 0) (leaf 1)) (VkTree.fork (leaf 2) (leaf 3)))
    (VkTree.fork (VkTree.fork (leaf 4) (leaf 5)) (VkTree.fork (leaf 6) (leaf 7)))
  exact ⟨leaf 0, _, _, tree⟩

/-- Every prefix of the opening starts at the actual receipt. -/
inductive VkReach (K : List UInt8 → Nat → UInt64) (key : List UInt8) : List UInt8 → Prop where
  | start : VkReach K key key
  | step {x y} (p : VkReach K key x) (edge : vkParent K x y) : VkReach K key y

private theorem descend {K : List UInt8 → Nat → UInt64} {key root b : List UInt8}
    {keys inputs : List (List UInt8)} (size : key.length = 104)
    (tree : VkTree K root keys inputs) (path : VkReach K key b) (eq : K4 K root = K4 K b) :
    key ∈ keys ∨ ∃ x ∈ inputs, ∃ y, VkReach K key y ∧ x ≠ y ∧ K4 K x = K4 K y := by
  induction tree generalizing b with
  | leaf a len =>
    by_cases same : a = b
    · subst b
      cases path with
      | start => exact .inl (by simp)
      | step p edge =>
        obtain ⟨s, h | h⟩ := edge <;> simp [h, tagB, leB_length, dgB_length] at len
    · exact .inr ⟨a, by simp, b, path, same, eq⟩
  | @fork a c la lc ia ic l r il ir =>
    by_cases same : tagB "SSQVKS03" ++ dgB (K4 K a) ++ dgB (K4 K c) = b
    · subst b
      cases path with
      | start => simp [tagB, leB_length, dgB_length] at size
      | @step x _ p edge =>
        obtain ⟨s, h | h⟩ := edge
        · obtain ⟨h, _⟩ := List.append_inj' h (by simp [dgB_length])
          have d := dgB_inj (List.append_inj' h rfl).2
          rcases il p d with mem | ⟨u, hu, v, hv⟩
          · exact .inl (List.mem_append_left _ mem)
          · exact .inr ⟨u, List.mem_cons_of_mem _ (List.mem_append_left _ hu), v, hv⟩
        · have d := dgB_inj (List.append_inj' h (by simp [dgB_length])).2
          rcases ir p d with mem | ⟨u, hu, v, hv⟩
          · exact .inl (List.mem_append_right _ mem)
          · exact .inr ⟨u, List.mem_cons_of_mem _ (List.mem_append_right _ hu), v, hv⟩
    · exact .inr ⟨_, List.mem_cons_self, b, path, same, eq⟩

/-- Membership or a specific pair of distinct inputs with the same four digest
words, one from the configured tree and one reachable from the receipt. -/
theorem approved_member {K : List UInt8 → Nat → UInt64} {g : GuestMem} {A : Nat → Nat}
    {root : List UInt8} {keys inputs : List (List UInt8)}
    (pin : ApprovedKey K g A) (tree : VkTree K root keys inputs)
    (stored : ∀ j, j < 4 → wd g (A 1 + (aData + v3VkHash + 8 * j)) = some (K root j)) :
    receiptKeyBytes g (A 2) ∈ keys ∨ ∃ x ∈ inputs, ∃ y,
      VkReach K (receiptKeyBytes g (A 2)) y ∧ x ≠ y ∧ K4 K x = K4 K y := by
  obtain ⟨b, path, words⟩ := pin
  refine descend (b := b) (by simp [receiptKeyBytes, leB_length, bytesAt]) tree ?_
    (Life.dg4_congr fun j hj => Option.some.inj ((stored j hj).symm.trans (words j hj)))
  rcases path with rfl | ⟨a, c, ha, hc, hb⟩
  · exact .start
  · exact .step (.step (.step .start ha) hc) hb

#assert_std_axioms vk_trees approved_member settled_vk accepted_receipt
end SolanaLift.Vault.Clean
