-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.QuorumSpec
import PanZk.Zkvm.MlDsaBook.ShakeBridge

/-!
# From the verified device list to the wallet's approvals

For a keyset already in the commitment, the compression queries identify the
thresholds and the device at each signed position. A poster authorizes exactly
the requested position. For a replacement keyset, every four-word device name
decodes to 32 bytes, independently of whether it signed.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp Asked ChainIn chain chain_eq Broken w64)
open PanZk.Zkvm.MlDsaBook (arrBytes arrBytes_length dgB_arrBytes_32)
open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Bushel.PqSmartWallet (Bytes Approval Keyset quorum distinct signedBy)
open PanZk.Bushel.GuardedWallet (KeysetFits Policy)
open PanZk.Bushel.PqQuorumWallet (dgB pq signedBytes KeysetIn keysetBlocks)

set_option autoImplicit false

private theorem names_get {names : List Bytes} {i : Nat} {dev : Dg}
    (h : (names.flatMap fun x => [dgB x])[i]? = some dev) :
    ∃ name, names[i]? = some name ∧ dgB name = dev := by
  induction names generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨x, rfl, Option.some.inj h⟩
    | succ j => exact ih (i := j) h

private theorem collect_signatures {ks : Keyset} {msg : Bytes} (idxs : List Nat)
    (nodup : idxs.Nodup)
    (signed : ∀ i ∈ idxs, ∃ name a, ks.devices[i]? = some name ∧ pq.sv name msg a = true) :
    ∃ ap : Approval, ap.map Prod.fst = idxs ∧ distinct idxs = true ∧ ap.all (signedBy pq.sv ks msg) = true := by
  induction idxs with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons i is ih =>
    obtain ⟨hn, nd⟩ := List.nodup_cons.mp nodup
    obtain ⟨name, a, hi, hsig⟩ := signed i List.mem_cons_self
    obtain ⟨ap, hidx, hd, hs⟩ := ih nd (fun j hj => signed j (List.mem_cons_of_mem _ hj))
    refine ⟨(i, a) :: ap, by simp [hidx], ?_, ?_⟩
    · have hfalse : is.contains i = false :=
        Bool.eq_false_iff.mpr fun h => hn (List.contains_iff_mem.mp h)
      simp only [distinct, hfalse, hd, Bool.not_false, Bool.and_self]
    · rw [List.all_cons, hs, Bool.and_true]
      simp only [signedBy, hi, hsig]

variable {H : Comp} {Q : Asked} {goal d : Dg} {n need far a b : Word}

/-- Both thresholds come from the committed header. The caller chooses the freeze
threshold for a freeze and the ordinary threshold for every other device move. -/
theorem SignedList.devices {ks : Keyset}
    (h : SignedList H Q n (H Dg.zero ⟨a, b, n, 0#64⟩) goal 0#64 need d far false)
    (nb : ¬ Broken H Q) (hq : Q Dg.zero ⟨a, b, n, 0#64⟩)
    (fits : KeysetFits ks 32) (asked : KeysetIn H Q ks) (eq : goal = chain H (keysetBlocks ks)) :
    a.toNat = ks.k ∧ b.toNat = ks.freezeK ∧ ∃ ap, quorum pq.sv ks (signedBytes d) need.toNat ap = true := by
  obtain ⟨ds, _, hds, heq, is, nd, hn, hs⟩ := h
  have hi : ChainIn H Q Dg.zero (⟨a, b, n, 0#64⟩ :: ds) := ⟨hq, hds⟩
  have blocks := chain_eq nb hi asked (heq.trans eq)
  simp only [keysetBlocks, List.cons.injEq, Dg.mk.injEq] at blocks
  obtain ⟨⟨rfl, rfl, _, _⟩, rfl⟩ := blocks
  refine ⟨by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits.1],
    by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits.2.1], ?_⟩
  have verified : ∀ i ∈ is, ∃ name sig, ks.devices[i]? = some name ∧ pq.sv name (signedBytes d) sig = true := by
    intro i hmem
    obtain ⟨dev, there, ok⟩ := (hs i hmem).2
    obtain ⟨name, atI, he⟩ := names_get there
    obtain ⟨sig, hv⟩ := ok name (fits.2.2.2 name (List.mem_of_getElem? atI)) he
    exact ⟨name, sig, atI, hv⟩
  obtain ⟨ap, hap, hd, hsigs⟩ := collect_signatures is nd verified
  have hlen : ap.length = is.length := by simpa only [List.length_map] using congrArg List.length hap
  refine ⟨ap, ?_⟩
  simp only [quorum, Bool.and_eq_true, decide_eq_true_eq, hap, hlen]
  exact ⟨⟨by simpa using hn, hd⟩, hsigs⟩

/-- A one-of-one approval for the poster at the exact position requested. -/
theorem SignedList.poster {P : Policy}
    (h : SignedList H Q n Dg.zero goal 0#64 1#64 d far true)
    (nb : ¬ Broken H Q) (fits : P.Fits 32)
    (asked : ChainIn H Q Dg.zero (P.posters.flatMap fun x => [dgB x]))
    (eq : goal = chain H (P.posters.flatMap fun x => [dgB x])) :
    ∃ pk ap, P.posters[far.toNat]? = some pk ∧ quorum pq.sv ⟨[pk], 1, 1⟩ (signedBytes d) 1 ap = true := by
  obtain ⟨ds, _, hds, heq, is, _, hn, hs⟩ := h
  have blocks := chain_eq nb hds asked (heq.trans eq)
  subst ds
  cases is with
  | nil => exact absurd hn (by decide)
  | cons i _ =>
    obtain ⟨hp, dev, there, ok⟩ := hs i List.mem_cons_self
    obtain ⟨name, atI, he⟩ := names_get there
    obtain ⟨sig, hv⟩ := ok name (fits.2.1.2 name (List.mem_of_getElem? atI)) he
    refine ⟨name, [(0, sig)], by rw [← hp rfl]; exact atI, ?_⟩
    simp [quorum, distinct, signedBy, hv]

/-- Reuse the signature book's byte order by reading the two cells of a digest. -/
private theorem device_bytes (x : Dg) : ∃ name : Bytes, name.length = 32 ∧ dgB name = x := by
  let mem : Heap := fun p => if p = 0#64 then (x.a, x.b) else (x.c, x.d)
  refine ⟨arrBytes mem 0#64 32, arrBytes_length _ _ _, ?_⟩
  rw [dgB_arrBytes_32]
  rfl

private theorem names_of_blocks : ∀ ds : List Dg,
    ∃ names : List Bytes, names.length = ds.length ∧ (∀ name ∈ names, name.length = 32) ∧
      (names.flatMap fun x => [dgB x]) = ds
  | [] => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | x :: xs => by
    obtain ⟨name, hl, hx⟩ := device_bytes x
    obtain ⟨names, hlen, hw, he⟩ := names_of_blocks xs
    refine ⟨name :: names, by simp [hlen], ?_, by simp [hx, he]⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hl
    · exact hw y hy

/-- The replacement devices need no signatures. Their widths and both quorum
thresholds nevertheless have to be valid, and all blocks have to be queried. -/
theorem SignedList.newKeys {keys : Dg}
    (h : SignedList H Q n (H Dg.zero ⟨a, b, n, 0#64⟩) keys 0#64 0#64 d 0#64 false)
    (ha : 1#64 ≤ a) (han : a ≤ n) (hb : 1#64 ≤ b) (hbn : b ≤ n)
    (hq : Q Dg.zero ⟨a, b, n, 0#64⟩) :
    ∃ ks : Keyset, ks.wellFormed = true ∧ KeysetFits ks 32 ∧ KeysetIn H Q ks ∧ keys = chain H (keysetBlocks ks) := by
  obtain ⟨ds, hd, hi, eq, _⟩ := h
  obtain ⟨names, hlen, hw, he⟩ := names_of_blocks ds
  have hn := hlen.trans hd
  let ks : Keyset := ⟨names, a.toNat, b.toNat⟩
  have blocks : keysetBlocks ks = ⟨a, b, n, 0#64⟩ :: ds := by
    simp only [ks, keysetBlocks, he, hn, w64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl : names.length < 256 ^ 8 := by rw [hn]; exact n.isLt
  refine ⟨ks, ?_, ⟨a.isLt, b.isLt, hl, hw⟩, ?_, ?_⟩
  · simp only [ks, Keyset.wellFormed, decide_eq_true_eq, hn]
    exact ⟨ha, han, hb, hbn⟩
  · rw [KeysetIn, blocks]
    exact ⟨hq, hi⟩
  · rw [blocks]
    exact eq.symm

theorem NewKeys.sound {keys : Dg} (h : NewKeys H Q keys d) :
    ∃ ks : Keyset, ks.wellFormed = true ∧ KeysetFits ks 32 ∧ KeysetIn H Q ks ∧ keys = chain H (keysetBlocks ks) := by
  obtain ⟨_, ha, han, hb, hbn, hq, hs⟩ := h
  exact hs.newKeys ha han hb hbn hq

#assert_std_axioms SignedList.devices SignedList.poster SignedList.newKeys NewKeys.sound

end PanZk.Zkvm.WalletBook
