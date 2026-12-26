-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Sig

/-!
# Whole-book soundness of `MlDsaBook` and bridge to `PqQuorumWalletBook.Shows`

* `mldsaRegions_satisfy`: every region in `mldsaSrcs` (`1`–`16`) satisfies its `RegionContract`
  when the host contract table agrees on regions 1–16 and its hash port satisfies `IsPerm`.
* `mldsaBook`: standalone 17-region `SemBook` (entry region `0` checks the root table via `zeta`
  and delegates to `sig` region `16`), with `checkBookAnchors mldsaBook 0 = true`
  (`mldsaBook_anchors_ok`). `mldsaBook_sound_at` ties verification to both input buffers.
  `mldsaBook_sound` and `mldsaBook_opens_device` give the corresponding wallet statements.
* `mldsaBook_quorum_shows` and `mldsaBook_quorum_escapes_frozen_vault`: a quorum of distinct
  device verifications in `BookSem mldsaBook` yields a FIPS 204 byte `Approval` establishing
  `PqQuorumWallet.Shows H Q pq d` and frozen-vault exit via
  `mldsa_wallet_escapes_frozen_vault_zero_l1_change`.
-/

namespace PanZk.Zkvm.MlDsaBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp Asked Native Vault legOf)
open PanZk.Zkvm.SolanaSquared (Key VkAccount L2State)
open PanZk.Bushel.PqSmartWallet (Bytes DecSig Keyset Approval quorum mldsa65Decoded distinct)
open PanZk.Bushel.GuardedWallet (Policy State KeysetFits)
open PanZk.Bushel.PqQuorumWallet (dgB deviceName opened pq signedBytes Stands Steps Shows
  BookMade OutIn outLeg out_shows quorum_steps mldsa_wallet_escapes_frozen_vault_zero_l1_change)

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## All 16 ML-DSA-65 regions for any host `SemBook` -/

/-- Contract table for regions `1`–`16` (`mldsaSrcs`). -/
def mldsaRegionContract : Nat → RegionContract
  | 1 => spongeC
  | 2 => zetaC
  | 3 => nttC
  | 4 => nttsC
  | 5 => rangeC
  | 6 => chalC
  | 7 => unpackC
  | 8 => fieldC
  | 9 => expandC
  | 10 => blockC
  | 11 => rejectC
  | 12 => ballC
  | 13 => hintC
  | 14 => rowC
  | 15 => multC
  | 16 => sigC
  | _ => fun _ _ _ _ _ => True

/-- Every region in `mldsaSrcs` (`1`–`16`) satisfies its contract in any `SemBook` whose contract
table `K` agrees with `mldsaRegionContract` on `1`–`16` and whose hash port satisfies `IsPerm`. -/
theorem mldsaRegions_satisfy {book : SemBook} {sponge : SpongeRel} (hp : IsPerm sponge)
    (K : BookContracts book) (hK : ∀ r, 1 ≤ r → r ≤ 16 → K r = mldsaRegionContract r) :
    ∀ src ∈ mldsaSrcs, RegionSatisfiesContract book sponge K src := by
  have h1 : K 1 = spongeC := hK 1 (by decide) (by decide)
  have h2 : K 2 = zetaC := hK 2 (by decide) (by decide)
  have h3 : K 3 = nttC := hK 3 (by decide) (by decide)
  have h4 : K 4 = nttsC := hK 4 (by decide) (by decide)
  have h5 : K 5 = rangeC := hK 5 (by decide) (by decide)
  have h6 : K 6 = chalC := hK 6 (by decide) (by decide)
  have h7 : K 7 = unpackC := hK 7 (by decide) (by decide)
  have h8 : K 8 = fieldC := hK 8 (by decide) (by decide)
  have h9 : K 9 = expandC := hK 9 (by decide) (by decide)
  have h10 : K 10 = blockC := hK 10 (by decide) (by decide)
  have h11 : K 11 = rejectC := hK 11 (by decide) (by decide)
  have h12 : K 12 = ballC := hK 12 (by decide) (by decide)
  have h13 : K 13 = hintC := hK 13 (by decide) (by decide)
  have h14 : K 14 = rowC := hK 14 (by decide) (by decide)
  have h15 : K 15 = multC := hK 15 (by decide) (by decide)
  have h16 : K 16 = sigC := hK 16 (by decide) (by decide)
  have cons {x : SemSrc} {xs : List SemSrc}
      (head : RegionSatisfiesContract book sponge K x)
      (tail : ∀ src ∈ xs, RegionSatisfiesContract book sponge K src) :
      ∀ src ∈ x :: xs, RegionSatisfiesContract book sponge K src := by
    intro src hsrc
    rcases List.mem_cons.mp hsrc with rfl | h
    · exact head
    · exact tail src h
  unfold mldsaSrcs
  refine cons (sponge_region hp K h1) ?_
  refine cons (zeta_region K h2) ?_
  refine cons (ntt_region K h3) ?_
  refine cons (ntts_region K h3 h4 h5) ?_
  refine cons (range_region K h5) ?_
  refine cons (chal_region K h6) ?_
  refine cons (unpack_region K h7 h8) ?_
  refine cons (field_region K h8) ?_
  refine cons (expand_region K h1 h9 h10) ?_
  refine cons (block_region K h10 h11) ?_
  refine cons (reject_region K h11) ?_
  refine cons (ball_region K h12) ?_
  refine cons (hint_region K h13) ?_
  refine cons (row_region K h7 h13 h14 h15) ?_
  refine cons (mult_region K h15) ?_
  refine cons (sig_region K h1 h4 h6 h9 h12 h14 h16) ?_
  intro _ h
  exact False.elim (List.not_mem_nil h)

/-! ## Standalone ML-DSA-65 verification book (`mldsaBook`) -/

/-- Entry region `0` of `mldsaBook`: verifies the NTT root table at `arg1` via `cZeta`, then
verifies the ML-DSA-65 signature at `arg0` for carried `(dev, d)` via `cSig`. -/
def mldsaEntryProg : SemM (W .u64) := do
  let b ← arg0W
  let roots ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let first ← consReadW roots.toConsPtr
  requireEqW first.1 one
  let kz ← constW cZeta
  let top ← constW 128#64
  let _ ← callW kz roots zero [top]
  let ks ← constW cSig
  let _ ← callW ks b roots (carried 0 8)
  pure zero

def mldsaEntrySrc : SemSrc := SemM.regionC 0 "mldsa_entry" 1 8 mldsaEntryProg

/-- Standalone 17-region `SemBook` verifying a FIPS 204 ML-DSA-65 signature over `signedBytes d`
for a key whose device name matches `dev`. -/
def mldsaBook : SemBook where
  name := "mldsa65_verify_v1"
  hashKind := .turboShake12
  rootMode := .retWord
  srcs := mldsaEntrySrc :: mldsaSrcs

/-- The entry establishes the root-table invariant itself. The signature contract
then identifies the public key and decoded signature in the supplied buffer. -/
def mldsaEntryC : RegionContract := fun mem b roots cs ret =>
  RootsOk mem roots ∧ sigC mem b roots cs ret

def mldsaBookContracts : BookContracts mldsaBook
  | 0 => mldsaEntryC
  | r => mldsaRegionContract r

set_option maxHeartbeats 1500000 in
theorem mldsaBook_anchors_ok : checkBookAnchors mldsaBook 0 = true := by
  decide +kernel

theorem mldsaEntry_region {sponge : SpongeRel} :
    RegionSatisfiesContract mldsaBook sponge mldsaBookContracts mldsaEntrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  unfold mldsaEntryProg
  mstep b hb
  mstep roots hroots
  mstep zero h0
  mstep one h1
  mstep first hfirst
  mstep uReq hreq
  mstep kz hkz
  mstep top htop
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; widx)).step ?_
  intro _ _ _ _ ⟨_, _, hcallZ, _⟩
  mstep ks hks
  refine (bwp_callW (by widx) (by widx) (by widx) (below_carried (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hcallS, _⟩
  refine .pure fun _ _ _ => ?_
  have eb : V b.id = a0 := hb.trans e0
  have eroots : V roots.id = a1 := hroots.trans e1
  have hroot0 : (mem a1).1 = 1#64 := by
    dsimp only [W.toConsPtr] at hfirst
    rw [← eroots, ← hfirst.1, hreq, h1]
  have hRoots : RootsOk mem a1 := by
    have hcz := hcallZ rfl rfl
    have hr2 : (cZeta).toNat = 2 := rfl
    rw [hkz, hr2, eroots, h0] at hcz
    simp only [mldsaBookContracts, mldsaRegionContract, List.map_cons, List.map_nil, htop] at hcz
    exact rootsOk_of_zetaC hroot0 hcz
  have hcsCar : vs V (carried 0 8) = cs := by
    change cs.length = 8 at hcs
    apply list_eq_of_getD (by simp [vs, carried, hcs])
    intro i hi
    have hi8 : i < 8 := by simpa [vs, carried] using hi
    rw [vs_carried hi8, hvc i hi8]
  unfold vs at hcsCar
  have hcsS := hcallS rfl rfl
  have hr16 : (cSig).toNat = 16 := rfl
  rw [hks, hr16, eb, eroots, hcsCar] at hcsS
  change sigC mem a0 a1 cs 0#64 at hcsS
  exact ⟨hRoots, hcsS⟩

/-- A successful entry execution certifies the table at `arg1` and the decoded
signature and public key read from the buffer at `arg0`, for the carried digests. -/
theorem mldsaBook_sound_at {mem : Heap} {sponge : SpongeRel} (hp : IsPerm sponge) {rec : SRec}
    (hsem : BookSem mldsaBook mem sponge rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64)
    {devDg d : Dg} (hcarry : rec.carry = devDg.words ++ d.words) :
    RootsOk mem rec.arg1 ∧
    ∃ (pk : Bytes) (σ : DecSig),
      pk = arrBytes mem rec.arg0 1952 ∧ σ = signatureAt mem rec.arg0 ∧
      dgB (deviceName pk) = devDg ∧
      mldsa65Decoded pk (signedBytes d) σ ∧
      opened (deviceName pk) (signedBytes d) (pk ++ σ.encode) = true := by
  have hAll : ∀ src ∈ mldsaBook.srcs,
      RegionSatisfiesContract mldsaBook sponge mldsaBookContracts src := by
    intro src hsrc
    simp only [mldsaBook, List.mem_cons] at hsrc
    rcases hsrc with rfl | hmem
    · exact mldsaEntry_region
    · exact mldsaRegions_satisfy hp mldsaBookContracts (fun r hr1 _ => by
        cases r with
        | zero => omega
        | succ _ => rfl) src hmem
  have h0 := prove_sembook_sound mldsaBook 0 mldsaBook_anchors_ok sponge mldsaBookContracts hAll
    mem rec hsem hentry hok
  rw [hcarry] at h0
  have hcs : (⟨(devDg.words ++ d.words).getD 0 0#64, (devDg.words ++ d.words).getD 1 0#64,
      (devDg.words ++ d.words).getD 2 0#64, (devDg.words ++ d.words).getD 3 0#64⟩ : Dg) = devDg ∧
      (⟨(devDg.words ++ d.words).getD 4 0#64, (devDg.words ++ d.words).getD 5 0#64,
      (devDg.words ++ d.words).getD 6 0#64, (devDg.words ++ d.words).getD 7 0#64⟩ : Dg) = d := by
    cases devDg; cases d; exact ⟨rfl, rfl⟩
  change RootsOk mem rec.arg1 ∧ sigC mem rec.arg0 rec.arg1 (devDg.words ++ d.words) rec.ret at h0
  refine ⟨h0.1, ?_⟩
  have hsig := h0.2 h0.1
  rw [hcs.1, hcs.2] at hsig
  exact hsig

/-- **Whole-book soundness of `mldsaBook`:** any non-trapping `BookSem` execution of `mldsaBook`
at entry region `0` with carried `devDg.words ++ d.words` yields a 1,952-byte ML-DSA-65 public
key `pk` whose device name is `devDg` and a decoded signature `σ` of `signedBytes d` whose FIPS
204 byte encoding is accepted by `PqQuorumWallet.opened`. -/
theorem mldsaBook_sound {mem : Heap} {sponge : SpongeRel} (hp : IsPerm sponge) {rec : SRec}
    (hsem : BookSem mldsaBook mem sponge rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64)
    {devDg d : Dg} (hcarry : rec.carry = devDg.words ++ d.words) :
    ∃ (pk : Bytes) (σ : DecSig),
      dgB (deviceName pk) = devDg ∧
      mldsa65Decoded pk (signedBytes d) σ ∧
      opened (deviceName pk) (signedBytes d) (pk ++ σ.encode) = true := by
  obtain ⟨_, pk, σ, _, _, hdg, hv, hop⟩ := mldsaBook_sound_at hp hsem hentry hok hcarry
  exact ⟨pk, σ, hdg, hv, hop⟩

/-- For a 32-byte device name `dev`, a verified `mldsaBook` execution yields a byte opening
accepted by `PqQuorumWallet.pq.sv dev (signedBytes d)`. -/
theorem mldsaBook_opens_device {mem : Heap} {sponge : SpongeRel} (hp : IsPerm sponge) {rec : SRec}
    (hsem : BookSem mldsaBook mem sponge rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64)
    {dev : Bytes} (hdevLen : dev.length = 32) {d : Dg}
    (hcarry : rec.carry = (dgB dev).words ++ d.words) :
    ∃ a : Bytes, pq.sv dev (signedBytes d) a = true := by
  obtain ⟨pk, σ, hdg, _, hop⟩ := mldsaBook_sound hp hsem hentry hok hcarry
  have hdevLenPk : (deviceName pk).length = 32 := by
    unfold deviceName Dsig.Emit.MlDsa.shake256 Dsig.Emit.MlDsa.shake
    rw [List.length_take, List.length_take, shakeSqueeze_length]
    decide
  have heq : deviceName pk = dev := PanZk.Bushel.PqQuorumWallet.dgB_inj hdevLenPk hdevLen hdg
  rw [heq] at hop
  exact ⟨pk ++ σ.encode, hop⟩

/-! ## Bridge from `BookSem mldsaBook` quorums to `PqQuorumWalletBook.Shows` & Frozen-Vault Exit -/

/-- A list of distinct device indices in `ks`, each backed by a verified `BookSem mldsaBook`
execution over `d`, yields a FIPS 204 byte `Approval` satisfying `quorum pq.sv ks (signedBytes d)`. -/
theorem mldsaBook_quorum_approval {sponge : SpongeRel} (hp : IsPerm sponge)
    {ks : Keyset} (hksFit : KeysetFits ks 32) {d : Dg} {need : Nat} {idxs : List Nat}
    (hneed : need ≤ idxs.length) (hdist : distinct idxs = true)
    (hverified : ∀ i ∈ idxs, ∃ (dev : Bytes) (mem : Heap) (rec : SRec),
      ks.devices[i]? = some dev ∧
      BookSem mldsaBook mem sponge rec ∧
      rec.region = 0#64 ∧ rec.status = 0#64 ∧
      rec.carry = (dgB dev).words ++ d.words) :
    ∃ ap : Approval, quorum pq.sv ks (signedBytes d) need ap = true := by
  have hbuild : ∀ l : List Nat,
      (∀ i ∈ l, ∃ (dev : Bytes) (a : Bytes), ks.devices[i]? = some dev ∧ pq.sv dev (signedBytes d) a = true) →
      ∃ ap : Approval, ap.map Prod.fst = l ∧
        ∀ p ∈ ap, ∃ dev, ks.devices[p.1]? = some dev ∧ pq.sv dev (signedBytes d) p.2 = true := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
    | cons i is ih =>
      intro hall
      obtain ⟨dev, a, hdev, ha⟩ := hall i List.mem_cons_self
      obtain ⟨ap, hfst, hap⟩ := ih (fun j hj => hall j (List.mem_cons_of_mem _ hj))
      refine ⟨(i, a) :: ap, by simp [hfst], fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨dev, hdev, ha⟩
      · exact hap p hp
  have hEach : ∀ i ∈ idxs, ∃ (dev : Bytes) (a : Bytes),
      ks.devices[i]? = some dev ∧ pq.sv dev (signedBytes d) a = true := by
    intro i hi
    obtain ⟨dev, mem, rec, hdev, hsem, hentry, hok, hcarry⟩ := hverified i hi
    have hlen32 : dev.length = 32 := hksFit.2.2.2 dev (List.mem_of_getElem? hdev)
    obtain ⟨a, ha⟩ := mldsaBook_opens_device hp hsem hentry hok hlen32 hcarry
    exact ⟨dev, a, hdev, ha⟩
  obtain ⟨ap, hfst, hap⟩ := hbuild idxs hEach
  refine ⟨ap, ?_⟩
  simp only [quorum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hfst]
  have hlenEq : ap.length = idxs.length := by simpa only [List.length_map] using congrArg List.length hfst
  refine ⟨⟨by omega, hdist⟩, fun p hp => ?_⟩
  obtain ⟨dev, hdev, ha⟩ := hap p hp
  simp only [PanZk.Bushel.PqSmartWallet.signedBy, hdev]
  exact ha

/-- **SemVM `MlDsaBook` soundness into `PqQuorumWalletBook.Shows`:**
if a wallet stands at `c` (not frozen) and `s.keyset.k` distinct devices each have a verified
`BookSem mldsaBook` execution over the leg digest `d`, then `PqQuorumWallet.Shows H Q pq d` holds. -/
theorem mldsaBook_quorum_shows {H : Comp} {Q : Asked} {sponge : SpongeRel} (hp : IsPerm sponge)
    {tx key com : Dg} {d0 a d1 : Word} {before vk inst : Dg} {nonce slot : Word}
    (hl : PanZk.Zkvm.SolanaSquared.Book.ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before vk inst nonce slot))
    {P : Policy} {s : State} (stands : Stands H Q P s before) (hsame : com = before) (live : s.frozen = false)
    {idxs : List Nat} (hneed : s.keyset.k ≤ idxs.length) (hdist : distinct idxs = true)
    (hverified : ∀ i ∈ idxs, ∃ (dev : Bytes) (mem : Heap) (rec : SRec),
      s.keyset.devices[i]? = some dev ∧
      BookSem mldsaBook mem sponge rec ∧
      rec.region = 0#64 ∧ rec.status = 0#64 ∧
      rec.carry = (dgB dev).words ++ (PanZk.Zkvm.SolanaSquared.Book.chain H (legOf tx key com d0 a d1 before vk inst nonce slot)).words) :
    Shows H Q pq (PanZk.Zkvm.SolanaSquared.Book.chain H (legOf tx key com d0 a d1 before vk inst nonce slot)) := by
  obtain ⟨ap, hq⟩ := mldsaBook_quorum_approval hp stands.state.1 hneed hdist hverified
  subst com
  exact ⟨tx, key, before, d0, a, d1, before, vk, inst, nonce, slot, hl, rfl,
    quorum_steps (C := pq) stands live hq⟩

/-- **End-to-end frozen-vault exit from `BookSem mldsaBook`:**
when `ws.keyset.k` distinct devices verify their signatures of the exit leg via `BookSem mldsaBook`,
`mldsa_wallet_escapes_frozen_vault_zero_l1_change` executes and L1 pays the account out of the
frozen vault with zero L1 change. -/
theorem mldsaBook_quorum_escapes_frozen_vault {M : Type} {H : Comp} {Q : Asked} {N : Native M}
    {X vault : Dg} {sponge : SpongeRel} (hp : IsPerm sponge)
    (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q) (made : BookMade H Q pq N X)
    {v : Vault} (h : PanZk.Zkvm.SolanaSquared.Book.Reached H Q N vault v) (f : v.frozen = true)
    {s : L2State} (u : PanZk.Zkvm.SolanaSquared.Book.Under H Q v s)
    {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts)
    (under : PanZk.Zkvm.SolanaSquared.Book.nar w.vk = X)
    (unshown : ∀ e ∈ v.shown, e.1 ≠ PanZk.Zkvm.SolanaSquared.Book.slot k)
    {P : Policy} {ws : State}
    (stands : Stands H Q P ws (PanZk.Zkvm.SolanaSquared.Book.stand v.went (PanZk.Zkvm.SolanaSquared.Book.slot k) (PanZk.Zkvm.SolanaSquared.Book.nar w.commitment)))
    (live : ws.frozen = false)
    {now t n : Nat} {to : Dg} {d0 slot' : Word}
    (when : v.settledAt ≤ t ∧ t ≤ now ∧ now ≤ t + PanZk.Zkvm.SolanaSquared.Book.proofAge)
    (at_ : slot'.toNat = s.slot + (t - v.settledAt)) (moves : d0.toInt = -(n : Int))
    (asked : OutIn H Q vault k X to (PanZk.Bushel.PqQuorumWallet.commit H P ws) (PanZk.Bushel.PqQuorumWallet.commit H P ws) d0 w (PanZk.Zkvm.SolanaSquared.Book.legs v.went (PanZk.Zkvm.SolanaSquared.Book.slot k)) slot')
    {idxs : List Nat} (hneed : ws.keyset.k ≤ idxs.length) (hdist : distinct idxs = true)
    (hverified : ∀ i ∈ idxs, ∃ (dev : Bytes) (mem : Heap) (rec : SRec),
      ws.keyset.devices[i]? = some dev ∧
      BookSem mldsaBook mem sponge rec ∧
      rec.region = 0#64 ∧ rec.status = 0#64 ∧
      rec.carry = (dgB dev).words ++ (outLeg H vault k X to (PanZk.Bushel.PqQuorumWallet.commit H P ws) (PanZk.Bushel.PqQuorumWallet.commit H P ws) d0 w (PanZk.Zkvm.SolanaSquared.Book.legs v.went (PanZk.Zkvm.SolanaSquared.Book.slot k)) slot').words)
    (fits : PanZk.Zkvm.SolanaSquared.Book.out v.escaped (PanZk.Zkvm.SolanaSquared.Book.slot k) + n ≤ PanZk.Zkvm.SolanaSquared.Book.lam (.vk w)) :
    N.proves X (outLeg H vault k X to (PanZk.Bushel.PqQuorumWallet.commit H P ws) (PanZk.Bushel.PqQuorumWallet.commit H P ws) d0 w (PanZk.Zkvm.SolanaSquared.Book.legs v.went (PanZk.Zkvm.SolanaSquared.Book.slot k)) slot') = true ∧
      ∃ v', PanZk.Zkvm.SolanaSquared.Book.Moves H Q N vault now v [(to, n)] v' ∧
        v'.frozen = true ∧ PanZk.Zkvm.SolanaSquared.Book.Under H Q v' s ∧
        PanZk.Zkvm.SolanaSquared.Book.out v'.escaped (PanZk.Zkvm.SolanaSquared.Book.slot k) =
          PanZk.Zkvm.SolanaSquared.Book.out v.escaped (PanZk.Zkvm.SolanaSquared.Book.slot k) + n ∧
        PanZk.Zkvm.SolanaSquared.Book.stand v'.went (PanZk.Zkvm.SolanaSquared.Book.slot k) (PanZk.Zkvm.SolanaSquared.Book.nar w.commitment) =
          PanZk.Bushel.PqQuorumWallet.commit H P ws ∧
        PanZk.Zkvm.SolanaSquared.Book.legs v'.went (PanZk.Zkvm.SolanaSquared.Book.slot k) =
          PanZk.Zkvm.SolanaSquared.Book.legs v.went (PanZk.Zkvm.SolanaSquared.Book.slot k) + 1 := by
  obtain ⟨ap, hq⟩ := mldsaBook_quorum_approval hp stands.state.1 hneed hdist hverified
  exact mldsa_wallet_escapes_frozen_vault_zero_l1_change nb made h f u here under unshown stands
    live when at_ moves asked hq fits

/-- Canonical 12-round Keccak (`turboShake12`) `SpongeRel` mapping 25 input words to their 25
`keccakP12` output words (`io = ins ++ outs`). -/
def turboShake12Rel : SpongeRel := fun io =>
  io.length = 50 ∧
  ∀ i, i < 25 → io.getD (25 + i) 0#64 =
    Dsig.Compiler.SlabKeccak.keccakP12 (fun j => io.getD j 0#64) i

/-- `turboShake12Rel` satisfies `IsPerm`, constructively discharging `IsPerm` on `mldsaBook`. -/
theorem turboShake12Rel_isPerm : IsPerm turboShake12Rel := by
  intro ins outs hins houts ⟨_, hrel⟩ i hi
  have hgetOut : (ins ++ outs).getD (25 + i) 0#64 = outs.getD i 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), show 25 + i - ins.length = i by omega]
  have hcongr : Dsig.Compiler.SlabKeccak.keccakP12 (fun j => (ins ++ outs).getD j 0#64) i =
      Dsig.Compiler.SlabKeccak.keccakP12 (fun j => ins.getD j 0#64) i := by
    unfold Dsig.Compiler.SlabKeccak.keccakP12
    refine Dsig.Compiler.SlabKeccak.keccakRounds_congr (fun j hj => ?_) 12 i hi
    exact getD_append_l (by omega)
  rw [← hgetOut, hrel i hi, hcongr]

#assert_std_axioms mldsaRegions_satisfy mldsaBook_anchors_ok mldsaEntry_region mldsaBook_sound_at mldsaBook_sound
  mldsaBook_opens_device mldsaBook_quorum_approval mldsaBook_quorum_shows
  mldsaBook_quorum_escapes_frozen_vault turboShake12Rel_isPerm

end PanZk.Zkvm.MlDsaBook
