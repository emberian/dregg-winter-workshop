-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CheckLinks
import SolanaLift.Vault.SettleExtract
import SolanaLift.Whole.Proof

/-!
# The statement and flows in a full vault check account

`CheckInfo` records the copied verifier statement, the verifier key,
the entry and exit digests, and the vault's queue link. The predicates
for provenance describe the external verifier, the starting state of
the vault, and the execution key list checked for settlement.
-/

namespace SolanaLift.Vault.Settle
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing Life SealedQueue
open SolanaLift.Vault.Stakers (Low in_load in_dg in_word later later_low to_later sum_ld dg_same val2 toNat_sub)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared.Book (Dg ChainIn chain chainFrom inBlocks outBlocks)
open SolanaLift.SolanaSquared.Whole (atPre atPost atIns atOuts atInstance)

set_option autoImplicit false

/-! ## Crossing conversion, readability, & TurboSHAKE256 `chain` step lemmas -/

/-- Convert a vault `Exit` (80-byte flow record) to a book `Crossing`. -/
def exitToCrossing (e : Exit) : PanZk.Zkvm.SolanaSquared.Book.Crossing :=
  ⟨e.to, e.n.toBitVec, e.kind.toBitVec, e.what⟩

theorem chainFrom_append (acc : Dg) (xs ys : List Dg) :
    chainFrom turbo acc (xs ++ ys) = chainFrom turbo (chainFrom turbo acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (turbo acc x)

theorem chain_inBlocks_snoc (ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing)
    (x : PanZk.Zkvm.SolanaSquared.Book.Crossing) :
    chain turbo (inBlocks (ds ++ [x])) =
      turbo (turbo (turbo (chain turbo (inBlocks ds)) x.to) x.data) ⟨1#64, x.n, x.kind, 0#64⟩ := by
  unfold chain inBlocks
  rw [List.flatMap_append, chainFrom_append]
  rfl

theorem chain_outBlocks_snoc (es : List PanZk.Zkvm.SolanaSquared.Book.Crossing)
    (x : PanZk.Zkvm.SolanaSquared.Book.Crossing) :
    chain turbo (outBlocks (es ++ [x])) =
      turbo (turbo (turbo (chain turbo (outBlocks es)) x.to) x.data) ⟨2#64, x.n, x.kind, 0#64⟩ := by
  unfold chain outBlocks
  rw [List.flatMap_append, chainFrom_append]
  rfl

/-! ## A flow transcript and its account representation -/

/-- Provenance and fields of an `SSQCHK04` check account at `a` in `g`, parameterized by provenance
predicates `TakenFrom` (external verifier account read by `take`), `Started` (vault state read
when `flows` flipped `bBegun` from 0 to 1), and `ExecOf` (vault execution identity read by
`checkSettle`). -/
structure CheckInfo (K : List UInt8 → Nat → UInt64)
    (TakenFrom : Dg → Dg → List Nat → Prop)
    (Started : Dg → Nat → Nat → Dg → Prop)
    (ExecOf : Dg → Dg → Prop)
    (g : GuestMem) (a : Nat)
    (stmt : List Nat) (ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing) (es : List Exit) : Prop where
  long : ∃ x, wd g (a + aLen) = some x ∧ 8 * checkWords ≤ x.toNat
  stmtLen : stmt.length = 32
  stmtAt : ∀ j, j < 32 → ∃ x, wd g (a + bw j) = some x ∧ x.toNat = stmt.getD j 0
  verKey : ∃ (owner circ : Dg) (sWords : List UInt64),
    TakenFrom owner circ stmt ∧
    sWords.length = 32 ∧ (∀ j, j < 32 → (sWords.getD j 0).toNat = stmt.getD j 0) ∧
    dgOf g (.ofNat (a + cw kKey)) =
      K4 K (tagB "SSQLAST1" ++ dgB owner ++ dgB circ ++
        leB 8 (sWords.getD 0 0) ++ leB 8 (sWords.getD 1 0) ++ leB 8 (sWords.getD 2 0) ++
        leB 8 (sWords.getD 3 0) ++ leB 8 (sWords.getD 10 0))
  toldIns : dgOf g (.ofNat (a + bw bTold)) = chain turbo (inBlocks ds)
  toldOuts : dgOf g (.ofNat (a + bw (bTold + 4))) = chain turbo (outBlocks (es.map exitToCrossing))
  exits : Told K g a es
  begun : (ds = [] ∧ es = [] ∧ wd g (a + bw bBegun) = some 0) ∨
    (wd g (a + bw bBegun) = some 1 ∧ ∃ (vaultKey : Dg) (seq initInbox : Nat) (initChain : Dg),
      Started vaultKey seq initInbox initChain ∧
      dgOf g (.ofNat (a + bw bVault)) = vaultKey ∧
      wd g (a + bw bSeq) = some (.ofNat seq) ∧
      wd g (a + bw bInbox) = some (.ofNat (initInbox + ds.length)) ∧
      dgOf g (.ofNat (a + bw bChain)) = linkChain K initChain initInbox ds)
  phase : wd g (a + cw kPhase) = some (.ofNat kDone) ∨
    (wd g (a + cw kPhase) = some (.ofNat kSettled) ∧
     wd g (a + bw bBegun) = some 1 ∧
     dgOf g (.ofNat (a + bw bTold)) = SolanaLift.SolanaSquared.Whole.dgIn stmt atIns ∧
     dgOf g (.ofNat (a + bw (bTold + 4))) = SolanaLift.SolanaSquared.Whole.dgIn stmt atOuts ∧
     ∃ (vaultKey vaultExec : Dg) (keys : List Dg),
       ExecOf vaultKey vaultExec ∧
       dgOf g (.ofNat (a + bw bVault)) = vaultKey ∧
       0 < keys.length ∧ keys.length ≤ 16 ∧ dgOf g (.ofNat (a + cw kKey)) ∈ keys ∧
       K4 K (tagB "SSQKEYS1" ++ dgB (SolanaLift.SolanaSquared.Whole.dgIn stmt atInstance) ++ keys.flatMap dgB) = vaultExec)

theorem CheckInfo.toTelling {K : List UInt8 → Nat → UInt64}
    {TF : Dg → Dg → List Nat → Prop} {St : Dg → Nat → Nat → Dg → Prop} {Ex : Dg → Dg → Prop}
    {g : GuestMem} {a : Nat} {stmt : List Nat}
    {ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing} {es : List Exit}
    (h : CheckInfo K TF St Ex g a stmt ds es) : Telling K g a es :=
  ⟨h.exits, h.long, h.begun.imp (fun b => b.2.1) (fun b => b.1)⟩

theorem CheckInfo.mono {K : List UInt8 → Nat → UInt64}
    {TF TF' : Dg → Dg → List Nat → Prop}
    {St St' : Dg → Nat → Nat → Dg → Prop}
    {Ex Ex' : Dg → Dg → Prop}
    (hTF : ∀ a b c, TF a b c → TF' a b c)
    (hSt : ∀ a b c d, St a b c d → St' a b c d)
    (hEx : ∀ a b, Ex a b → Ex' a b)
    {g : GuestMem} {a : Nat} {stmt : List Nat}
    {ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing} {es : List Exit}
    (h : CheckInfo K TF St Ex g a stmt ds es) : CheckInfo K TF' St' Ex' g a stmt ds es :=
  ⟨h.long, h.stmtLen, h.stmtAt,
   let ⟨o, c, sw, ht, r⟩ := h.verKey; ⟨o, c, sw, hTF _ _ _ ht, r⟩,
   h.toldIns, h.toldOuts, h.exits,
   h.begun.imp id (fun ⟨b1, vk, sq, ib, ic, hs, r⟩ => ⟨b1, vk, sq, ib, ic, hSt _ _ _ _ hs, r⟩),
   h.phase.imp id (fun ⟨ps, bb, hi, ho, vk, ve, ks, he, r⟩ => ⟨ps, bb, hi, ho, vk, ve, ks, hEx _ _ he, r⟩)⟩

/-- `CheckInfo` survives copying the account bytes (`Laid`). -/
theorem CheckInfo.laid {K : List UInt8 → Nat → UInt64}
    {TF : Dg → Dg → List Nat → Prop} {St : Dg → Nat → Nat → Dg → Prop} {Ex : Dg → Dg → Prop}
    {g g' : GuestMem} {a a' : Nat} {stmt : List Nat}
    {ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing} {es : List Exit}
    (L : Laid g a g' a') (h : CheckInfo K TF St Ex g a stmt ds es) :
    CheckInfo K TF St Ex g' a' stmt ds es := by
  obtain ⟨x, hx, ex⟩ := h.long
  have long : 1072 ≤ lenAt_ g a := by unfold lenAt_; rw [hx]; exact ex
  have dg : ∀ o, o + 32 ≤ 1072 → dgOf g' (.ofNat (a' + (aData + o))) = dgOf g (.ofNat (a + (aData + o))) := fun o ho => by
    have := L.bytes (o := o) (n := 32) (by omega); rw [bytes_dg, bytes_dg] at this; exact dgB_inj this
  have hTell := h.toTelling.laid L
  refine ⟨⟨x, L.len.trans hx, ex⟩, h.stmtLen, fun j hj => ?_, ?_, ?_, ?_, hTell.told, ?_, ?_⟩
  · obtain ⟨w, hw, ew⟩ := h.stmtAt j hj
    have hoff : bw j = aData + (320 + 8 * j) := by unfold bw cw headWords aData; omega
    exact ⟨w, by rw [hoff]; exact (L.word (320 + 8 * j) (by omega)).trans (by unfold dw; rwa [← hoff]), ew⟩
  · obtain ⟨owner, circ, sw, htf, hsl, hsw, hkey⟩ := h.verKey
    exact ⟨owner, circ, sw, htf, hsl, hsw, (dg 40 (by decide)).trans hkey⟩
  · exact (dg 656 (by decide)).trans h.toldIns
  · exact (dg 688 (by decide)).trans h.toldOuts
  · rcases h.begun with ⟨hds, hes, h0⟩ | ⟨h1, vk, sq, initIb, initCh, hst, hvk, hsq, hib, hch⟩
    · exact .inl ⟨hds, hes, (L.word 1024 (by omega)).trans h0⟩
    · exact .inr ⟨(L.word 1024 (by omega)).trans h1, vk, sq, initIb, initCh, hst,
        (dg 576 (by decide)).trans hvk, (L.word 608 (by omega)).trans hsq,
        (L.word 616 (by omega)).trans hib, (dg 624 (by decide)).trans hch⟩
  · rcases h.phase with hd | ⟨hs, bb, hi, ho, vk, vEx, ks, hex, hvk, hpos, hle, hmem, hkeys⟩
    · exact .inl ((L.word 72 (by omega)).trans hd)
    · exact .inr ⟨(L.word 72 (by omega)).trans hs, (L.word 1024 (by omega)).trans bb,
        (dg 656 (by decide)).trans hi, (dg 688 (by decide)).trans ho,
        vk, vEx, ks, hex, (dg 576 (by decide)).trans hvk, hpos, hle, by rw [show cw kKey = aData + 40 from rfl, dg 40 (by decide)]; exact hmem, hkeys⟩

/-- **Check statement words agree with `dgIn` at any 4-word aligned offset `i ≤ 28`.** -/
theorem dgOf_eq_dgIn {g : GuestMem} (F : Flat g) {a : Nat} {stmt : List Nat}
    (hstmt : ∀ j, j < 32 → ∃ x, wd g (a + bw j) = some x ∧ x.toNat = stmt.getD j 0)
    {i : Nat} (hi : i + 4 ≤ 32) :
    dgOf g (.ofNat (a + bw i)) = SolanaLift.SolanaSquared.Whole.dgIn stmt i := by
  have w : ∀ k, k < 4 → ∃ x, wd g (a + bw i + 8 * k) = some x ∧ x.toNat = stmt.getD (i + k) 0 := fun k hk => by
    obtain ⟨x, hx, ex⟩ := hstmt (i + k) (by omega)
    have hoff : a + bw i + 8 * k = a + bw (i + k) := by unfold bw cw; omega
    exact ⟨x, hoff ▸ hx, ex⟩
  obtain ⟨x0, hx0, ex0⟩ := w 0 (by decide)
  obtain ⟨x1, hx1, ex1⟩ := w 1 (by decide)
  obtain ⟨x2, hx2, ex2⟩ := w 2 (by decide)
  obtain ⟨x3, hx3, ex3⟩ := w 3 (by decide)
  have loadK : ∀ k, k < 4 → (g.load .b8 (.ofNat (a + bw i) + .ofNat (8 * k))) =
      some (if k = 0 then x0 else if k = 1 then x1 else if k = 2 then x2 else x3) := fun k hk => by
    rw [ofNat_add]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · simpa [wd] using hx0
    · simpa [wd] using hx1
    · simpa [wd] using hx2
    · simpa [wd] using hx3
  rw [dgOf_load F (x := fun k => if k = 0 then x0 else if k = 1 then x1 else if k = 2 then x2 else x3) loadK]
  unfold dg4 SolanaLift.SolanaSquared.Whole.dgIn
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
    show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
    show (3 : Nat) ≠ 2 by decide]
  have bv : ∀ (x : UInt64) (n : Nat), x.toNat = n → x.toBitVec = BitVec.ofNat 64 n := fun x n h => by
    apply BitVec.eq_of_toNat_eq
    simp only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt (h ▸ x.toNat_lt)]
  rw [bv x0 _ ex0, bv x1 _ ex1, bv x2 _ ex2, bv x3 _ ex3, Nat.add_zero]

/-- Fields of the public statement that can be read back from an
accepted check with a recorded flow transcript. The vault identifier
in the header and the execution instance in the key commitment are
distinct fields. The statement does not equate them. -/
structure CheckedFlows (K : List UInt8 → Nat → UInt64)
    (TF : Dg → Dg → List Nat → Prop) (St : Dg → Nat → Nat → Dg → Prop) (Ex : Dg → Dg → Prop)
    (g : GuestMem) (A : Nat → Nat) (D : Nat) (stmt : List Nat)
    (ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing) (es : List Exit) : Prop where
  pre : SolanaLift.SolanaSquared.Whole.dgIn stmt atPre = dgOf g (.ofNat (A 1 + (aData + vState)))
  post : SolanaLift.SolanaSquared.Whole.dgIn stmt atPost = dgOf g (.ofNat (D + hPost))
  ins : SolanaLift.SolanaSquared.Whole.dgIn stmt atIns = chain turbo (inBlocks ds)
  outs : SolanaLift.SolanaSquared.Whole.dgIn stmt atOuts = chain turbo (outBlocks (es.map exitToCrossing))
  origin : ∃ seq inbox ch, St (dgOf g (.ofNat (D + hInstance))) seq inbox ch ∧
    dw g (A 1) vSeq = some (.ofNat seq) ∧
    wd g (D + hInbox) = some (.ofNat (inbox + ds.length)) ∧
    linkChain K ch inbox ds = dgOf g (.ofNat (D + hChain))
  key : ∃ owner circ keys, TF owner circ stmt ∧
    Ex (dgOf g (.ofNat (D + hInstance))) (K4 K (keysBytes (SolanaLift.SolanaSquared.Whole.dgIn stmt atInstance) keys)) ∧
    0 < keys.length ∧ keys.length ≤ 16 ∧
    K4 K (lastKeyBytes owner circ (.ofNat (stmt.getD 0 0)) (.ofNat (stmt.getD 1 0))
      (.ofNat (stmt.getD 2 0)) (.ofNat (stmt.getD 3 0)) (.ofNat (stmt.getD 10 0))) ∈ keys

/-- Consume the history of the eighth account. The handler forces the
settled phase. The word reads below are still machine words, so this
does not infer equality of unbounded counters from wrapped values. -/
theorem CheckInfo.checked {K : List UInt8 → Nat → UInt64}
    {TF : Dg → Dg → List Nat → Prop} {St : Dg → Nat → Nat → Dg → Prop} {Ex : Dg → Dg → Prop}
    {g : GuestMem} {A : Nat → Nat} {D l : Nat} {stmt : List Nat}
    {ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing} {es : List Exit}
    (F : Flat g) (p : ProvedCheck g A D l) (h : CheckInfo K TF St Ex g (A 7) stmt ds es) :
    CheckedFlows K TF St Ex g A D stmt ds es := by
  rcases h.phase with done | ⟨_, begun, hi, ho, vk, ve, keys, hex, hvk, hp, hl, hm, he⟩
  · exact absurd (Option.some.inj (done.symm.trans p.phase)) (by decide)
  have vault := hvk.symm.trans p.vault
  refine ⟨(dgOf_eq_dgIn F h.stmtAt (i := atPre) (by decide)).symm.trans p.pre,
    (dgOf_eq_dgIn F h.stmtAt (i := atPost) (by decide)).symm.trans p.post,
    hi.symm.trans h.toldIns, ho.symm.trans h.toldOuts, ?_, ?_⟩
  · rcases h.begun with ⟨_, _, zero⟩ | ⟨_, v, sq, ib, ch, st, hv, hs, hb, hc⟩
    · exact absurd (Option.some.inj (zero.symm.trans begun)) (by decide)
    · rw [hv.symm.trans p.vault] at st
      exact ⟨sq, ib, ch, st, p.seq.symm.trans hs, p.inbox.symm.trans hb, hc.symm.trans p.chain⟩
  · obtain ⟨o, c, sw, tf, _, swEq, digest⟩ := h.verKey
    refine ⟨o,c,keys,tf,?_,hp,hl,?_⟩
    · rw [← vault]; rw [← he] at hex; exact hex
    · have word : ∀ j, j < 32 → sw.getD j 0 = UInt64.ofNat (stmt.getD j 0) := fun j hj => by
        rw [← swEq j hj, UInt64.ofNat_toNat]
      rw [digest, word 0 (by decide), word 1 (by decide), word 2 (by decide),
        word 3 (by decide), word 10 (by decide)] at hm
      exact hm

#assert_std_axioms chain_inBlocks_snoc chain_outBlocks_snoc CheckInfo.toTelling
  CheckInfo.mono CheckInfo.laid dgOf_eq_dgIn CheckInfo.checked

end SolanaLift.Vault.Settle
