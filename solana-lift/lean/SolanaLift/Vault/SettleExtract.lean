-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CommitteeVouch

/-!
# Proof account, queue link and certification branch of a full vault settlement

An accepted settlement binds the checked account to the header and
the prior vault. Its queue endpoint is either unchanged or read from
the last consumed entry. The entries-only branch needs no certificate.
The staker branch checks a history digest. For a committee of at most
64 seats, the committee branch checks the roster and signature records
over the header digest. Their interpretation is separate.
-/

namespace SolanaLift.Vault.Settle
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing Life SealedQueue
open SolanaLift.Vault.Stakers (Ed25519At entryWord b1_small b2_small key_held in_load in_dg in_word
  Low later later_low to_later sum_ld bytes_same dg_same live_ok val2 toNat_sub called_keeps)
open PanZk.Zkvm.SolanaSquared.Book (Asked Dg)

set_option autoImplicit false

/-! ## Extracting `proved`, `takenSum`, `certified`, and `settle` -/

/-- Bindings checked by `Settle.proved` on the proof account `A 7`. -/
structure ProvedCheck (g : GuestMem) (A : Nat → Nat) (D l : Nat) : Prop where
  own : (Acc.mk g (A 7)).own (progOf g D l)
  len : 8 * checkWords ≤ (Acc.mk g (A 7)).len
  tag : wd g (A 7 + cw 0) = some checkTag
  phase : wd g (A 7 + cw kPhase) = some (.ofNat kSettled)
  vault : dgOf g (.ofNat (A 7 + bw bVault)) = dgOf g (.ofNat (D + hInstance))
  seq : wd g (A 7 + bw bSeq) = dw g (A 1) vSeq
  pre : dgOf g (.ofNat (A 7 + bw bPre)) = dgOf g (.ofNat (A 1 + (aData + vState)))
  post : dgOf g (.ofNat (A 7 + bw bPost)) = dgOf g (.ofNat (D + hPost))
  inbox : wd g (A 7 + bw bInbox) = wd g (D + hInbox)
  chain : dgOf g (.ofNat (A 7 + bw bChain)) = dgOf g (.ofNat (D + hChain))

/-- What `Settle.takenSum` enforces on the queue link chain `hChain` at `hInbox`. -/
inductive TakenChain (S : Runtime) (Q : Asked) (g : GuestMem) (A : Nat → Nat) (D l : Nat) : Prop where
  | same (hinbox : wd g (D + hInbox) = dw g (A 1) vInbox)
      (hchain : dgOf g (.ofNat (D + hChain)) = dgOf g (.ofNat (A 1 + (aData + vInboxChain)))) :
      TakenChain S Q g A D l
  | advanced (ib : UInt64) (hib : wd g (D + hInbox) = some ib)
      (hlt : (wAt g (.ofNat (A 1 + (aData + vInbox)))).toNat < ib.toNat)
      (own : (Acc.mk g (A 3)).own (progOf g D l))
      (len : depositLen ≤ (Acc.mk g (A 3)).len)
      (at_ : At S Q (progOf g D l) (keyOf_ g A 1) .entry (ib.toNat - 1) (keyOf_ g A 3))
      (hchain : dgOf g (.ofNat (A 3 + (aData + dChain))) = dgOf g (.ofNat (D + hChain))) :
      TakenChain S Q g A D l

/-- Which certification branch `Settle.settle` took on the pre-state `g`. -/
inductive CertifiedBranch (K : List UInt8 → Nat → UInt64) (g : GuestMem) (A : Nat → Nat) (D l : Nat) : Prop where
  | entriesOnly (h : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) = some 1) :
      CertifiedBranch K g A D l
  | stakers (block : Dg) (seq fin : UInt64)
      (notEntries : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) ≠ some 1)
      (noCom : (noBody (lit (A 1)) (aData + vCommittee)).val g = some 0)
      (hseq : wd g (D + hSeq) = some seq) (hfin : dw g (A 1) vFinal = some fin)
      (hlt : seq.toNat < fin.toNat)
      (cert : K4 K (tagB "SSQCBTC1" ++ dgB block ++ dgB (headerDigest K g D)) = historyAt g (A 1) seq.toNat) :
      CertifiedBranch K g A D l
  | committee (n q : UInt64)
      (notEntries : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) ≠ some 1)
      (hasCom : (noBody (lit (A 1)) (aData + vCommittee)).val g ≠ some 0)
      (readN : g.load .b4 (.ofNat (A 1 + (aData + vCommittee + 104))) = some n)
      (readQ : g.load .b4 (.ofNat (A 1 + (aData + vCommittee + 112))) = some q)
      (fits : 2 + headerLen + 32 * n.toNat ≤ l)
      (vouched : n.toNat ≤ 64 →
        Vouched K g (A 1) (A 5) (D + (2 + headerLen)) D "SSQMEMB1" (1 + headerLen) n.toNat q.toNat
          (aData + vCommittee + 72) (tagB "SSQCERT1" ++ dgB (headerDigest K g D))) :
      CertifiedBranch K g A D l

section ExtractProofs

variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {Q : Asked}
  {g0 g m m' g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat}

private theorem proved_laterNV : inLaterNoVault proved = true := by decide +kernel
private theorem headerTests_laterNV : inLaterNoVault headerTests = true := by decide +kernel
private theorem ahead_laterNV : inLaterNoVault ahead = true := by decide +kernel
private theorem waitTests_laterNV : inLaterNoVault waitTests = true := by decide +kernel
private theorem takenSum_laterNV : inLaterNoVault takenSum = true := by decide +kernel
private theorem certified_laterNV : inLaterNoVault certified = true := by decide +kernel
private theorem spanF_foot_laterNV : inLaterNoVault spanF = true := by decide +kernel

private theorem tipTests_keepsNV (T : Tidy S) (F : Flat m)
    (h : tipTests.eval S statements (n + 1) d m = .ok m') : Keeps laterNoVault m m' := by
  unfold tipTests at h
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  obtain ⟨_, _, _, K1⟩ := put_word (by decide) F h1
  obtain ⟨m2, h2, h⟩ := Res.bind_ok h
  obtain ⟨_, _, _, K2⟩ := put_word (by decide) K1.flat h2
  obtain ⟨m3, h3, h⟩ := Res.bind_ok h
  obtain ⟨_, _, _, K3⟩ := put_word (by decide) K2.flat h3
  have L3 : Keeps laterNoVault m m3 :=
    ((to_laterNoVault K1 (by decide)).trans (to_laterNoVault K2 (by decide))).trans (to_laterNoVault K3 (by decide))
  obtain ⟨m4, h4, h5⟩ := Res.bind_ok h
  have L4 : Keeps laterNoVault m3 m4 := by
    rcases unless_ok h4 with ⟨_, rfl⟩ | ⟨_, h4⟩
    · exact .refl K3.flat
    · rw [(same_held (pieces 38) h4).1]; exact .refl K3.flat
  have L5 : Keeps laterNoVault m4 m' := by
    rcases unless_ok h5 with ⟨_, rfl⟩ | ⟨_, h5⟩
    · exact .refl L4.flat
    · obtain ⟨u1, e1, h5⟩ := Res.bind_ok h5; rw [(must_ok e1).2] at h5
      obtain ⟨u2, e2, h5⟩ := Res.bind_ok h5; rw [(must_ok e2).2] at h5
      obtain ⟨u3, e3, e4⟩ := Res.bind_ok h5
      have eu3 : u3 = m4 := by
        rcases unless_ok e3 with ⟨_, rfl⟩ | ⟨_, e3⟩
        · rfl
        · obtain ⟨_, a1, e3⟩ := Res.bind_ok e3; rw [(must_ok a1).2] at e3
          obtain ⟨_, a2, e3⟩ := Res.bind_ok e3; rw [(must_ok a2).2] at e3
          obtain ⟨_, a3, a4⟩ := Res.bind_ok e3; rw [(must_ok a3).2] at a4
          exact (must_ok a4).2
      rw [eu3] at e4
      change (if d < 63 then match statements[10]? with | some b => b.eval S statements n (d + 1) m4 | none => Res.no else .no) = _ at e4
      have hspan : statements[10]? = some spanF := rfl
      rw [hspan] at e4
      split at e4
      · cases n with
        | zero => cases e4
        | succ n => exact inLaterNoVault_keeps T spanF_foot_laterNV L4.flat e4
      · cases e4
  exact (L3.trans L4).trans L5

set_option maxHeartbeats 800000 in
/-- Extract `ProvedCheck` from an accepted run of `Settle.proved`. -/
theorem proved_ok (T : Tidy S) (B : Began g0 g 8 A L D l) (hl : headerLen < l)
    (Km : Keeps later g m) (hv : wd m xVault = some (.ofNat (A 1))) (hck : wd m yCheck = some (.ofNat (A 7)))
    (h : proved.eval S statements (n + 1) d m = .ok m') :
    Keeps laterNoVault m m' ∧ ProvedCheck g A D l := by
  have F := B.flat
  have Fm := Km.flat
  have W := B.walked
  have r1 : input ≤ A 1 ∧ A 1 < 2 ^ 40 := ⟨by have := W.walk.low 1 (by decide); omega, by have := W.walk.top 1 (by decide); have := W.high; simp only [span] at *; omega⟩
  have r7 : input ≤ A 7 ∧ A 7 < 2 ^ 40 := ⟨by have := W.walk.low 7 (by decide); omega, by have := W.walk.top 7 (by decide); have := W.high; simp only [span] at *; omega⟩
  have rD : input ≤ D ∧ D + l < 2 ^ 40 := ⟨by have := W.low; omega, W.high⟩
  have hp : wd m idAt = some (.ofNat (D + l)) := later_wk F Km (by decide) W.prog
  have hDm : wd m dataAt = some (.ofNat D) := later_wk F Km (by decide) W.data
  have hKeep := inLaterNoVault_keeps T proved_laterNV Fm h
  refine ⟨hKeep, ?_⟩
  -- Walk the 11 read-only checks at the head of `Settle.proved`.
  obtain ⟨u, h1, h⟩ := Res.bind_ok h
  obtain ⟨eu, hown⟩ := owned_acc F Km ⟨r7.1, by omega⟩ ⟨rD.1, by omega⟩ hp ((at_val m yCheck).trans hck) h1
  rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t405, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t471, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t472, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h
  obtain ⟨eu, hvault⟩ := same32_dg Fm ((at_val m yCheck).trans hck) ((at_val m dataAt).trans hDm)
    (by have : bw bVault = 664 := rfl; omega) (by have : hInstance = 1 := rfl; omega) (by decide) (by decide) h1
  rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t474, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h
  obtain ⟨eu, hpre⟩ := same32_dg Fm ((at_val m yCheck).trans hck) ((at_val m xVault).trans hv)
    (by have : bw bPre = 440 := rfl; omega) (by have : aData + vState < 1000 := (by decide); omega) (by decide) (by decide) h1
  rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; rw [allZero_same h1] at h; clear h1
  obtain ⟨u, h1, h⟩ := Res.bind_ok h
  obtain ⟨eu, hpost⟩ := same32_dg Fm ((at_val m yCheck).trans hck) ((at_val m dataAt).trans hDm)
    (by have : bw bPost = 496 := rfl; omega) (by have : hPost = 99 := rfl; omega) (by decide) (by decide) h1
  rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; rw [allZero_same h1] at h; clear h1
  obtain ⟨u, h1, h⟩ := Res.bind_ok h; obtain ⟨t477a, eu⟩ := must_ok h1; rw [eu] at h; clear h1 eu
  obtain ⟨u, h1, -⟩ := Res.bind_ok h
  obtain ⟨_, hchain⟩ := same32_dg Fm ((at_val m yCheck).trans hck) ((at_val m dataAt).trans hDm)
    (by have : bw bChain = 712 := rfl; omega) (by have : hChain = 301 := rfl; omega) (by decide) (by decide) h1
  have rdCk : ∀ {o : Nat} {x : UInt64}, o < 32768 → (w8 check o).val m = some x → wd g (A 7 + o) = some x := fun {o x} ho hx => by
    rw [show check = at_ yCheck from rfl, w8, ld_at hck, ofNat_off _ ho, later_input_load F Km (by omega)] at hx; exact hx
  have rdV : ∀ {o : Nat} {x : UInt64}, aData + o < 32768 → (field vault o).val m = some x → dw g (A 1) o = some x := fun {o x} ho hx => by
    rw [show field vault o = .ld .b8 (at_ xVault) (aData + o) from rfl, ld_at hv, ofNat_off _ ho,
      later_input_load F Km (by omega)] at hx; exact hx
  have rdD : ∀ {o : Nat} {x : UInt64}, o < 32768 → (w8 ixd o).val m = some x → wd g (D + o) = some x := fun {o x} ho hx => by
    rw [show ixd = at_ dataAt from rfl, w8, ld_at hDm, ofNat_off _ ho, later_input_load F Km (by omega)] at hx; exact hx
  have hlen : 8 * checkWords ≤ (Acc.mk g (A 7)).len := by
    obtain ⟨x, y, a1, a2, hge⟩ := Test.held t405
    cases a2
    have hx := rdCk (by decide) a1
    have hge' : (UInt64.ofNat (8 * checkWords)).toNat ≤ x.toNat := by
      simpa [evalJcc64, UInt64.le_iff_toNat_le] using hge
    unfold Acc.len Acc.hw; rw [hx]; rwa [lit_toNat (by decide : 8 * checkWords < 2 ^ 64)] at hge'
  have htag : wd g (A 7 + cw 0) = some checkTag := by
    obtain ⟨x, a1, a2⟩ := eq_held t471; cases a2; exact rdCk (by decide) a1
  have hphase : wd g (A 7 + cw kPhase) = some (.ofNat kSettled) := by
    obtain ⟨x, a1, a2⟩ := eq_held t472; cases a2; exact rdCk (by decide) a1
  have hseq : wd g (A 7 + bw bSeq) = dw g (A 1) vSeq := by
    obtain ⟨x, a1, a2⟩ := eq_held t474; rw [rdCk (by decide) a1, rdV (by decide) a2]
  have hinbox : wd g (A 7 + bw bInbox) = wd g (D + hInbox) := by
    obtain ⟨x, a1, a2⟩ := eq_held t477a; rw [rdCk (by decide) a1, rdD (by decide) a2]
  rw [later_input_dg Km (by have : bw bVault = 664 := rfl; omega), later_input_dg Km (by have : hInstance = 1 := rfl; omega)] at hvault
  rw [later_input_dg Km (by have : bw bPre = 440 := rfl; omega), later_input_dg Km (by have : aData + vState < 1000 := (by decide); omega)] at hpre
  rw [later_input_dg Km (by have : bw bPost = 496 := rfl; omega), later_input_dg Km (by have : hPost = 99 := rfl; omega)] at hpost
  rw [later_input_dg Km (by have : bw bChain = 712 := rfl; omega), later_input_dg Km (by have : hChain = 301 := rfl; omega)] at hchain
  exact ⟨hown, hlen, htag, hphase, hvault, hseq, hpre, hpost, hinbox, hchain⟩

set_option maxHeartbeats 800000 in
/-- Extract `TakenChain` from an accepted run of `Settle.takenSum`. -/
theorem takenSum_ok (T : Tidy S) (B : Began g0 g 8 A L D l) (hl : headerLen < l)
    (Km : Keeps later g m) (hv : wd m xVault = some (.ofNat (A 1)))
    (hle : (wAt g (.ofNat (A 1 + (aData + vInbox)))).toNat ≤ (wAt g (.ofNat (D + hInbox))).toNat)
    (h : takenSum.eval S statements (n + 1) d m = .ok m') :
    Keeps laterNoVault m m' ∧ TakenChain S Q g A D l := by
  have F := B.flat
  have Fm := Km.flat
  have W := B.walked
  have r1 : input ≤ A 1 ∧ A 1 < 2 ^ 40 := ⟨by have := W.walk.low 1 (by decide); omega, by have := W.walk.top 1 (by decide); have := W.high; simp only [span] at *; omega⟩
  have r3 : input ≤ A 3 ∧ A 3 < 2 ^ 40 := ⟨by have := W.walk.low 3 (by decide); omega, by have := W.walk.top 3 (by decide); have := W.high; simp only [span] at *; omega⟩
  have rD : input ≤ D ∧ D + l < 2 ^ 40 := ⟨by have := W.low; omega, W.high⟩
  have hDm : wd m dataAt = some (.ofNat D) := later_wk F Km (by decide) W.data
  have hpm : wd m idAt = some (.ofNat (D + l)) := later_wk F Km (by decide) W.prog
  have hA3m : wd m (table + 8 * 3) = some (.ofNat (A 3)) := later_wk F Km (by decide) (W.walk.table 3 (by decide))
  refine ⟨inLaterNoVault_keeps T takenSum_laterNV Fm h, ?_⟩
  obtain ⟨m1, h1, h2⟩ := Res.bind_ok h
  rcases unless_ok h1 with ⟨tne, rfl⟩ | ⟨teq, h1⟩
  · -- Branch 2: `hInbox ≠ vInbox` → `A 3` is PDA `("SSQDEPST", vault, hInbox - 1)` with `dChain = hChain`.
    obtain ⟨ib, vib, hib, hvib, hne⟩ := ne_held tne
    have hib_g : wd g (D + hInbox) = some ib := by
      rw [show ixd = at_ dataAt from rfl, w8, ld_at hDm, ofNat_off _ (by decide), later_input_load F Km (by have : hInbox < 500 := (by decide); omega)] at hib; exact hib
    have hvib_g : dw g (A 1) vInbox = some vib := by
      rw [show field vault vInbox = .ld .b8 (at_ xVault) (aData + vInbox) from rfl, ld_at hv,
        ofNat_off _ (by decide), later_input_load F Km (by have : aData + vInbox < 1000 := (by decide); omega)] at hvib; exact hvib
    have hlt : (wAt g (.ofNat (A 1 + (aData + vInbox)))).toNat < ib.toNat := by
      rw [wAt_load F hvib_g] at hle ⊢; rw [wAt_load F hib_g] at hle
      have : vib.toNat ≠ ib.toNat := fun e => hne (UInt64.toNat_inj.mp e.symm)
      omega
    rcases unless_ok h2 with ⟨teq', _⟩ | ⟨_, h2⟩
    · obtain ⟨a, ha, hb⟩ := eq_held teq'
      rw [hib] at ha; rw [hvib] at hb; cases ha; cases hb; exact absurd rfl hne
    obtain ⟨u1, e1, h2⟩ := Res.bind_ok h2
    obtain ⟨vu, evu, wu1, Ku1⟩ := put_word (by decide) Fm e1
    obtain rfl : vu = ib - 1 := by
      have := (val2 (op := .sub) (b := 1) hib rfl).symm.trans evu; exact (Option.some.inj this).symm
    obtain ⟨u2, e2, h2⟩ := Res.bind_ok h2
    obtain ⟨_, ev2, wu2, Ku2⟩ := put_word (by decide) Ku1.flat e2; cases ev2
    have Lu2 : Keeps later g u2 := (Km.trans (to_later Ku1 (by decide))).trans (to_later Ku2 (by decide))
    obtain ⟨u3, e3, h2⟩ := Res.bind_ok h2
    obtain ⟨u3a, e3a, e3b⟩ := Res.bind_ok e3
    have hv_u2 : wd u2 xVault = some (.ofNat (A 1)) :=
      (Ku2.wd Ku1.flat (by decide) (by decide)).trans ((Ku1.wd Fm (by decide) (by decide)).trans hv)
    obtain ⟨ks, ws, -⟩ := slices_ok _ 0 [(.ofNat (nameAt 0), 8), (.ofNat (A 1 + aKey), 32), (.ofNat zUntil, 8)] rfl (by simp)
      (fun j x y hx hy q kq => by
        match j, hx, hy with
        | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
        | 1, hx, hy => cases hx; cases hy; exact ⟨add_lit aKey ((at_val q xVault).trans ((kq.wd Ku2.flat (by decide) (by decide)).trans hv_u2)), rfl⟩
        | 2, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
        | j + 3, hx, hy => simp at hx) u2 u3a (.refl Ku2.flat) e3a
    have e3b' := Res.of_ok e3b
    have hpu3a : wd u3a idAt = some (.ofNat (D + l)) := later_wk F (Lu2.trans (to_later ks (by decide))) (by decide) W.prog
    have pd : pid.val u3a = some (.ofNat (D + l)) := (at_val u3a idAt).trans hpu3a
    have args : vals u3a [lit slices, lit 3, pid, lit pdaAt, lit bumpAt] =
        some [.ofNat slices, .ofNat 3, .ofNat (D + l), .ofNat pdaAt, .ofNat bumpAt] := by
      simp only [vals, pd, Option.bind_some, Option.map_some]; rfl
    change ((vals u3a [lit slices, lit 3, pid, lit pdaAt, lit bumpAt]).bind _) = _ at e3b'
    rw [args, Option.bind_some, Option.bind_eq_some_iff] at e3b'
    obtain ⟨⟨rc, u3'⟩, hfind, e3b'⟩ := e3b'
    dsimp only at e3b'
    split at e3b'
    · rename_i hrc0
      have em : u3' = u3 := by cases e3b'; rfl
      rw [em] at hfind
      subst rc
      have kFind : Keeps [(pdaAt, 32), (bumpAt, 1)] u3a u3 := by
        have := T _ _ _ u3a _ u3 ks.flat (show outArgs sysFindPda = some [(3, 32), (4, 1)] from rfl) hfind
        simpa [lit_toNat (show pdaAt < 2 ^ 64 by decide), lit_toNat (show bumpAt < 2 ^ 64 by decide)] using this
      have Lu3 : Keeps later g u3 := (Lu2.trans (to_later ks (by decide))).trans
        (to_later kFind (by decide))
      have w : ∀ {o : Nat} {x : UInt64}, u3a.load .b8 (.ofNat slices + .ofNat o) = some x →
          wd u3a (slices + o) = some x := fun h => by rw [ofNat_add] at h; exact h
      have hderiv := derived_at (S := S) ks.flat (name := "SSQDEPST") (k1 := A 1 + aKey)
        (k2 := zUntil) (pr := D + l) (n2 := 8)
        (w (ws 0 _ rfl).1) (w (ws 0 _ rfl).2)
        (w (ws 1 _ rfl).1) (w (ws 1 _ rfl).2)
        (w (ws 2 _ rfl).1) (w (ws 2 _ rfl).2)
        ((ks.wd Ku2.flat (by decide) (by decide)).trans wu2) hfind
      have hwu3a : wd u3a zUntil = some (ib - 1) :=
        (ks.wd Ku2.flat (by decide) (by decide)).trans ((Ku2.wd Ku1.flat (by decide) (by decide)).trans wu1)
      rw [later_input_dg (Lu2.trans (to_later ks (by decide))) (by omega),
        later_input_dg (Lu2.trans (to_later ks (by decide))) (by have : aKey = 8 := rfl; omega),
        show (8 : UInt64).toNat = 8 from rfl, bytes_word, wAt_load ks.flat hwu3a] at hderiv
      obtain ⟨u, e4, h2⟩ := Res.bind_ok h2
      have hA3u3 : wd u3 (table + 8 * 3) = some (.ofNat (A 3)) := later_wk F Lu3 (by decide) (W.walk.table 3 (by decide))
      obtain ⟨eu, hpda⟩ := same32_dg kFind.flat ((at_val u3 (table + 8 * 3)).trans hA3u3) rfl
        (by have : aKey = 8 := rfl; omega) (by decide) (by decide) (by decide) e4
      rw [eu] at h2; clear e4 eu
      rw [Nat.add_zero, later_input_dg Lu3 (by have : aKey = 8 := rfl; omega)] at hpda
      obtain ⟨u, e5, h2⟩ := Res.bind_ok h2; obtain ⟨t627, eu⟩ := must_ok e5; rw [eu] at h2; clear e5 eu
      obtain ⟨u, e6, h2⟩ := Res.bind_ok h2
      obtain ⟨eu, hown3⟩ := owned_acc F Lu3 ⟨r3.1, by omega⟩ ⟨rD.1, by omega⟩
        (later_wk F Lu3 (by decide) W.prog) ((at_val u3 (table + 8 * 3)).trans hA3u3) e6
      rw [eu] at h2; clear e6 eu
      obtain ⟨u, e7, _⟩ := Res.bind_ok h2
      obtain ⟨_, hchain3⟩ := same32_dg kFind.flat ((at_val u3 (table + 8 * 3)).trans hA3u3)
        ((at_val u3 dataAt).trans (later_wk F Lu3 (by decide) W.data))
        (by have : aData + dChain = 162 := rfl; omega) (by have : hChain = 301 := rfl; omega)
        (by decide) (by decide) e7
      rw [later_input_dg Lu3 (by have : aData + dChain = 162 := rfl; omega),
        later_input_dg Lu3 (by have : hChain = 301 := rfl; omega)] at hchain3
      have hlen3 : depositLen ≤ (Acc.mk g (A 3)).len := by
        obtain ⟨x, y, a1, a2, hge⟩ := Test.held t627
        cases a2
        rw [show acct 3 = at_ (table + 8 * 3) from rfl, w8, ld_at hA3u3, ofNat_off _ (by decide),
          later_input_load F Lu3 (by have : aLen = 80 := rfl; omega)] at a1
        have hge' : (UInt64.ofNat depositLen).toNat ≤ x.toNat := by simpa [evalJcc64, UInt64.le_iff_toNat_le] using hge
        change depositLen ≤ ((g.load .b8 (.ofNat (A 3 + aLen))).getD 0).toNat
        rw [a1]; rwa [lit_toNat (by decide : depositLen < 2 ^ 64)] at hge'
      have hsub1 : (ib - 1 : UInt64) = .ofNat (ib.toNat - 1) := by
        apply UInt64.toNat_inj.mp
        rw [toNat_sub (by show 1 ≤ ib.toNat; omega), lit_toNat (by have := ib.toNat_lt; omega)]; rfl
      have hAt3 : At S Q (progOf g D l) (keyOf_ g A 1) .entry (ib.toNat - 1) (keyOf_ g A 3) := by
        refine ⟨by show ib.toNat - 1 < 2 ^ 64; have := ib.toNat_lt; omega, ?_⟩
        unfold keyOf_
        rw [hpda]
        simpa [Kind.tag, Kind.seed, progOf, keyOf_, hsub1] using hderiv
      exact .advanced ib hib_g hlt hown3 hlen3 hAt3 hchain3
    · cases e3b'
  · -- Branch 1: `hInbox = vInbox` → `hChain = vInboxChain`.
    obtain ⟨x, hx1, hx2⟩ := ne_false teq
    have hx1_g : wd g (D + hInbox) = some x := by
      rw [show ixd = at_ dataAt from rfl, w8, ld_at hDm, ofNat_off _ (by decide), later_input_load F Km (by have : hInbox < 500 := (by decide); omega)] at hx1; exact hx1
    have hx2_g : dw g (A 1) vInbox = some x := by
      rw [show field vault vInbox = .ld .b8 (at_ xVault) (aData + vInbox) from rfl, ld_at hv,
        ofNat_off _ (by decide), later_input_load F Km (by have : aData + vInbox < 1000 := (by decide); omega)] at hx2; exact hx2
    obtain ⟨u, h1a, -⟩ := Res.bind_ok h1
    obtain ⟨_, hchain⟩ := same32_dg Fm ((at_val m dataAt).trans hDm) ((at_val m xVault).trans hv)
      (by have : hChain = 301 := rfl; omega) (by have : aData + vInboxChain < 1000 := (by decide); omega)
      (by decide) (by decide) h1a
    rw [later_input_dg Km (by have : hChain = 301 := rfl; omega),
      later_input_dg Km (by have : aData + vInboxChain < 1000 := (by decide); omega)] at hchain
    exact .same (hx1_g.trans hx2_g.symm) hchain

set_option maxHeartbeats 1200000 in
/-- Extract `CertifiedBranch` (staker or committee branch) from an accepted run of `Settle.certified`. -/
theorem certified_ok (T : Tidy S) (H : Hashes S K) (B : Began g0 g 8 A L D l) (W0 : Whole g D l) (hl : headerLen < l)
    (notEntries : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) ≠ some 1)
    (Km : Keeps later g m) (hv : wd m xVault = some (.ofNat (A 1)))
    (hdig : dgOf m (.ofNat zDigest) = headerDigest K g D)
    {seq : UInt64} (hseq : wd g (D + hSeq) = some seq)
    (hbat : wd m zBatch = some (.ofNat (spot (A 1) seq.toNat)))
    {zL : Nat} (hzL : wd m zLong = some (.ofNat zL)) (hzLb : zL ≤ l)
    (h : certified.eval S statements (n + 1) d m = .ok m') :
    Keeps laterNoVault m m' ∧ CertifiedBranch K g A D l := by
  have F := B.flat
  have Fm := Km.flat
  have W := B.walked
  have r1 : input ≤ A 1 ∧ A 1 < 2 ^ 40 := ⟨by have := W.walk.low 1 (by decide); omega, by have := W.walk.top 1 (by decide); have := W.high; simp only [span] at *; omega⟩
  have r5 : input ≤ A 5 ∧ A 5 < 2 ^ 40 := ⟨by have := W.walk.low 5 (by decide); omega, by have := W.walk.top 5 (by decide); have := W.high; simp only [span] at *; omega⟩
  have rD : input ≤ D ∧ D + l < 2 ^ 40 := ⟨by have := W.low; omega, W.high⟩
  refine ⟨inLaterNoVault_keeps T certified_laterNV Fm h, ?_⟩
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  obtain ⟨nbv, enbv, wnb, K1⟩ := put_word (by decide) Fm h1
  have hnb_g : (noBody (lit (A 1)) (aData + vCommittee)).val g = some nbv := by
    rwa [noBody_later F Km ⟨r1.1, by omega⟩ (by decide) hv] at enbv
  have L1 : Keeps later g m1 := Km.trans (to_later K1 (by decide))
  obtain ⟨m2, h2, h3⟩ := Res.bind_ok h
  by_cases hnb0 : nbv = 0
  · -- Staker branch (`noBody = 0`).
    subst hnb0
    rcases unless_ok h2 with ⟨tne, _⟩ | ⟨_, h2⟩
    · obtain ⟨a, b, ha, hb, hne⟩ := ne_held tne; rw [at_val, wnb] at ha; cases ha; cases hb; exact absurd rfl hne
    obtain ⟨u, e1, h2⟩ := Res.bind_ok h2; obtain ⟨_, eu⟩ := must_ok e1; rw [eu] at h2; clear e1 eu
    obtain ⟨u, e2, h2⟩ := Res.bind_ok h2; obtain ⟨t481, eu⟩ := must_ok e2; rw [eu] at h2; clear e2 eu
    have hDm1 : wd m1 dataAt = some (.ofNat D) := later_wk F L1 (by decide) W.data
    have hv1 : wd m1 xVault = some (.ofNat (A 1)) := (K1.wd Fm (by decide) (by decide)).trans hv
    obtain ⟨xseq, xfin, hxseq, hxfin, hlt481⟩ := lt_held t481
    rw [show ixd = at_ dataAt from rfl, w8, ld_at hDm1, ofNat_off _ (by decide), later_input_load F L1 (by have : hSeq < 500 := (by decide); omega)] at hxseq
    rw [show field vault vFinal = .ld .b8 (at_ xVault) (aData + vFinal) from rfl, ld_at hv1,
      ofNat_off _ (by decide), later_input_load F L1 (by have : aData + vFinal < 10000 := (by decide); omega)] at hxfin
    cases hseq.symm.trans hxseq
    obtain ⟨u3, e3, h2⟩ := Res.bind_ok h2
    obtain ⟨_, ev3, wn3, Ku3⟩ := put_word (by decide) K1.flat e3; cases ev3
    obtain ⟨u4, e4, e5⟩ := Res.bind_ok h2
    obtain ⟨u4a, e4a, e4b⟩ := Res.bind_ok e4
    have Lu3 : Keeps later g u3 := L1.trans (to_later Ku3 (by decide))
    obtain ⟨ks, ws, -⟩ := slices_ok _ 0
      [(.ofNat (nameAt 0), 8), (.ofNat (D + (1 + headerLen)), 32), (.ofNat zDigest, 32)] rfl (by simp)
      (fun j x y hx hy q kq => by
        match j, hx, hy with
        | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
        | 1, hx, hy => cases hx; cases hy; exact ⟨add_lit (1 + headerLen) ((at_val q dataAt).trans
            (later_wk F (Lu3.trans (to_later kq (by decide))) (by decide) W.data)), rfl⟩
        | 2, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
        | j + 3, hx, hy => simp at hx) u3 u4a (.refl Ku3.flat) e4a
    obtain ⟨eh4, kh4⟩ := keccak_ok T H ks.flat (out := yNode) (by decide) (fun i x hx => by simpa using ws i x hx) (k := 3) rfl e4b
    have hK4 : Keeps [(yFound, 8), (nameAt 0, 8), (slices, 192), (yNode, 32)] m u4 :=
      ((K1.mono (by simp)).trans (Ku3.mono (by simp))).trans ((ks.mono (by simp)).trans (kh4.mono (by simp)))
    have hK4a : Keeps [(yFound, 8), (nameAt 0, 8), (slices, 192)] m u4a :=
      ((K1.mono (by simp)).trans (Ku3.mono (by simp))).trans (ks.mono (by simp))
    have hbat4 : wd u4 zBatch = some (.ofNat (spot (A 1) seq.toNat)) :=
      (hK4.wd Fm (by decide) (by decide)).trans hbat
    obtain ⟨_, hsame⟩ := same32_dg kh4.flat (pa := yNode) (pb := spot (A 1) seq.toNat) rfl
      ((at_val u4 zBatch).trans hbat4) (by decide) (by rw [spot_is]; have : ringAt = 757 := rfl; omega) (by decide) (by decide) e5
    have hK34 : Keeps [(slices, 192), (yNode, 32)] u3 u4 := (ks.mono (by simp)).trans (kh4.mono (by simp))
    rw [Nat.add_zero, spot_is, later_input_dg (q := A 1 + (ringAt + 32 * (seq.toNat % 256))) (Lu3.trans (to_later hK34 (by decide)))
      (by have : ringAt = 757 := rfl; omega)] at hsame
    have hcert : K4 K (tagB "SSQCBTC1" ++ dgB (dgOf g (.ofNat (D + (1 + headerLen)))) ++ dgB (headerDigest K g D)) =
        historyAt g (A 1) seq.toNat := by
      unfold historyAt
      rw [← hsame, eh4]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl,
        bytes_word, wAt_load ks.flat ((ks.wd Ku3.flat (by decide) (by decide)).trans wn3),
        bytes_dg, bytes_dg,
        later_input_dg (Lu3.trans (to_later ks (by decide))) (by have : headerLen < 500 := (by decide); omega),
        hK4a.dg (by decide) (by decide), hdig]
      simp only [List.append_assoc]; rfl
    exact .stakers (dgOf g (.ofNat (D + (1 + headerLen)))) seq xfin notEntries hnb_g hseq hxfin hlt481 hcert
  · -- Committee branch (`noBody ≠ 0`).
    have h1eq : m2 = m1 := by
      rcases unless_ok h2 with ⟨_, rfl⟩ | ⟨tne, _⟩
      · rfl
      · obtain ⟨a, ha, hb⟩ := ne_false tne; rw [at_val, wnb] at ha; cases ha; cases hb; exact absurd rfl hnb0
    subst m2
    rcases unless_ok h3 with ⟨teq, _⟩ | ⟨_, h3⟩
    · obtain ⟨a, ha, hb⟩ := eq_held teq; rw [at_val, wnb] at ha; cases ha; cases hb; exact absurd rfl hnb0
    -- Walk the committee branch statements up to `vouchedBy`.
    obtain ⟨u, e1, h3⟩ := Res.bind_ok h3; obtain ⟨t480, eu⟩ := must_ok e1; rw [eu] at h3; clear e1 eu
    have hzL1 : wd m1 zLong = some (.ofNat zL) := (K1.wd Fm (by decide) (by decide)).trans hzL
    have hzL_gt : 1 + headerLen < zL := by
      obtain ⟨a, b, ha, hb, hlt⟩ := lt_held t480
      cases ha; rw [at_val, hzL1] at hb; cases hb
      have : (UInt64.ofNat (1 + headerLen)).toNat < (UInt64.ofNat zL).toNat := hlt
      rwa [lit_toNat (by decide), lit_toNat (by omega)] at this
    obtain ⟨u2, e2, h3⟩ := Res.bind_ok h3
    obtain ⟨vv, evv, wv2, Ku2⟩ := put_word (by decide) K1.flat e2
    have hv1 : wd m1 xVault = some (.ofNat (A 1)) := (K1.wd Fm (by decide) (by decide)).trans hv
    rw [show vault = at_ xVault from rfl, at_val, hv1] at evv; cases evv
    obtain ⟨u3, e3, h3⟩ := Res.bind_ok h3
    obtain ⟨vs, evs, ws3, Ku3⟩ := put_word (by decide) Ku2.flat e3
    have L2 : Keeps later g u2 := L1.trans (to_later Ku2 (by decide))
    rw [show acct 5 = at_ (table + 8 * 5) from rfl, at_val, later_wk F L2 (by decide) (W.walk.table 5 (by decide))] at evs; cases evs
    obtain ⟨u4, e4, h3⟩ := Res.bind_ok h3
    obtain ⟨_, ev4, ww4, Ku4⟩ := put_word (by decide) Ku3.flat e4; cases ev4
    obtain ⟨u5, e5, h3⟩ := Res.bind_ok h3
    obtain ⟨cdig, Ku5⟩ := copy32_heap Ku4.flat (out := wWord + 8) (src := zDigest) (by decide) (by decide) (by decide) e5
    have hK5 : Keeps [(yFound, 8), (wVault, 8), (wSys, 8), (wWord, 8), (wWord + 8, 32)] m u5 :=
      (((K1.mono (by simp)).trans (Ku2.mono (by simp))).trans (Ku3.mono (by simp))).trans
        ((Ku4.mono (by simp)).trans (Ku5.mono (by simp)))
    have hK4 : Keeps [(yFound, 8), (wVault, 8), (wSys, 8), (wWord, 8)] m u4 :=
      (((K1.mono (by simp)).trans (Ku2.mono (by simp))).trans (Ku3.mono (by simp))).trans (Ku4.mono (by simp))
    have hword5 : bytesAt u5 (.ofNat wWord) 40 = tagB "SSQCERT1" ++ dgB (headerDigest K g D) := by
      have e40 : (40 : Nat) = 8 + 32 := rfl
      rw [e40, bytes_add, bytes_word, bytes_dg, ofNat_add,
        wAt_load Ku5.flat ((Ku5.wd Ku4.flat (by decide) (by decide)).trans ww4),
        cdig, hK4.dg (by decide) (by decide), hdig]; rfl
    obtain ⟨u6, e6, h3⟩ := Res.bind_ok h3
    have L5 : Keeps later g u5 := Km.trans (to_later hK5 (by decide))
    obtain ⟨vhol, evhol, whol6, Ku6⟩ := put_word (by decide) Ku5.flat e6
    obtain rfl : vhol = .ofNat (D + (2 + headerLen)) := by
      have := (add_lit (2 + headerLen) ((at_val u5 dataAt).trans (later_wk F L5 (by decide) W.data))).symm.trans evhol
      exact (Option.some.inj this).symm
    obtain ⟨u7, e7, h3⟩ := Res.bind_ok h3
    have hzL6 : wd u6 zLong = some (.ofNat zL) :=
      (Ku6.wd Ku5.flat (by decide) (by decide)).trans ((hK5.wd Fm (by decide) (by decide)).trans hzL)
    obtain ⟨vN, evN, wN7, Ku7⟩ := put_word (by decide) Ku6.flat e7
    obtain ⟨u, e8, h3⟩ := Res.bind_ok h3; obtain ⟨t483, eu⟩ := must_ok e8; rw [eu] at h3; clear e8 eu
    have hK7 : Keeps [(yFound, 8), (wVault, 8), (wSys, 8), (wWord, 8), (wWord + 8, 32), (wHolders, 8), (wN, 8)] m u7 :=
      ((hK5.mono (by simp)).trans (Ku6.mono (by simp))).trans (Ku7.mono (by simp))
    have L7 : Keeps later g u7 := Km.trans (to_later hK7 (by decide))
    have hOffset : aData + vCommittee + 112 = 370 := rfl
    have hBytes : aData = 88 := rfl
    have hHeader : headerLen = 442 := rfl
    -- Read `n` from `must 120` at the head of `vouchedBy`, and `q` directly from `W0.there`.
    have hreadN_q : ∃ vn vq : UInt64,
        g.load .b4 (.ofNat (A 1 + (aData + vCommittee + 104))) = some vn ∧
        g.load .b4 (.ofNat (A 1 + (aData + vCommittee + 112))) = some vq ∧
        vN = vn := by
      obtain ⟨_, h120, _⟩ := Res.bind_ok h3
      obtain ⟨t120, _⟩ := must_ok h120
      obtain ⟨a, ha, hb⟩ := eq_held t120
      rw [at_val, wN7] at ha; cases ha
      have hv7 : wd u7 xVault = some (.ofNat (A 1)) := (hK7.wd Fm (by decide) (by decide)).trans hv
      rw [show w4 vault (aData + vCommittee + 104) = .ld .b4 (at_ xVault) (aData + vCommittee + 104) from rfl,
        ld_at hv7, ofNat_off _ (by decide), later_input_load F L7 (by have : aData + vCommittee + 104 = 362 := rfl; omega)] at hb
      obtain ⟨qw, hqw⟩ := W0.there B (i := 1) (by decide) (o := aData + vCommittee + 112) (by decide)
      obtain ⟨vq, hvq⟩ := load_below F (q := A 1 + (aData + vCommittee + 112)) hqw (by omega)
        (w := .b4) (p := A 1 + (aData + vCommittee + 112)) (by simp [size]) (.inl (by omega))
      exact ⟨vN, vq, hb, hvq, rfl⟩
    obtain ⟨vn, vq, hreadN, hreadQ, hvn_eq⟩ := hreadN_q
    have extent : 2 + headerLen + 32 * vn.toNat = zL := by
      have hzL7 : wd u7 zLong = some (.ofNat zL) := (Ku7.wd Ku6.flat (by decide) (by decide)).trans hzL6
      obtain ⟨x, a1, a2⟩ := eq_held t483
      have hsub : (at_ zLong - lit (2 + headerLen) : E).val u7 = some (.ofNat (zL - (2 + headerLen))) := by
        have v := val2 (op := .sub) (b := lit (2 + headerLen)) ((at_val u7 zLong).trans hzL7) rfl
        exact v.trans (congrArg some (sub_nat (by omega) (by omega)))
      have hsh : (E.bin .lsh (at_ wN) 5).val u7 = some (vn <<< ((5 : UInt64) &&& 63)) := by
        rw [← hvn_eq]
        exact val2 (op := .lsh) (b := 5) ((at_val u7 wN).trans wN7) rfl
      have hmul := congrArg UInt64.toNat (Option.some.inj ((hsh.symm.trans a1).trans (a2.symm.trans hsub)))
      have hvn := b4_small F hreadN
      rw [UInt64.toNat_shiftLeft, show ((5 : UInt64) &&& 63).toNat % 64 = 5 from by decide,
        Nat.shiftLeft_eq, lit_toNat (by omega), Nat.mod_eq_of_lt (by omega)] at hmul
      omega
    refine .committee vn vq notEntries (fun h0 => hnb0 (Option.some.inj (hnb_g.symm.trans h0))) hreadN hreadQ (Nat.le_trans (Nat.le_of_eq extent) hzLb) fun hle64 => ?_
    have hv7 : wd u7 xVault = some (.ofNat (A 1)) := (hK7.wd Fm (by decide) (by decide)).trans hv
    have hwv7 : wd u7 wVault = some (.ofNat (A 1)) :=
      (Ku7.wd Ku6.flat (by decide) (by decide)).trans ((Ku6.wd Ku5.flat (by decide) (by decide)).trans
        ((Ku5.wd Ku4.flat (by decide) (by decide)).trans ((Ku4.wd Ku3.flat (by decide) (by decide)).trans
          ((Ku3.wd Ku2.flat (by decide) (by decide)).trans wv2))))
    have hws7 : wd u7 wSys = some (.ofNat (A 5)) :=
      (Ku7.wd Ku6.flat (by decide) (by decide)).trans ((Ku6.wd Ku5.flat (by decide) (by decide)).trans
        ((Ku5.wd Ku4.flat (by decide) (by decide)).trans ((Ku4.wd Ku3.flat (by decide) (by decide)).trans ws3)))
    have hwh7 : wd u7 wHolders = some (.ofNat (D + (2 + headerLen))) :=
      (Ku7.wd Ku6.flat (by decide) (by decide)).trans whol6
    have hwN7 : wd u7 wN = some (.ofNat vn.toNat) := by rw [UInt64.ofNat_toNat, ← hvn_eq]; exact wN7
    have hmsg7 : bytesAt u7 (.ofNat wWord) 40 = tagB "SSQCERT1" ++ dgB (headerDigest K g D) := by
      rw [← hword5]
      exact ((Ku6.mono (W' := [(wHolders, 8), (wN, 8)]) (by simp)).trans (Ku7.mono (by simp))).bytes
        (by rw [lit_toNat (by decide)]; decide) (by rw [lit_toNat (by decide)]; decide)
    have hen7 : (w4 vault (aData + vCommittee + 104)).val u7 = some (.ofNat vn.toNat) := by
      rw [show w4 vault (aData + vCommittee + 104) = .ld .b4 (at_ xVault) (aData + vCommittee + 104) from rfl,
        ld_at hv7, ofNat_off _ (by decide), later_input_load F L7 (by have : aData + vCommittee + 104 = 362 := rfl; omega),
        hreadN, UInt64.ofNat_toNat]
    have het7 : ∀ u, Keeps laterNoVault u7 u → (w4 vault (aData + vCommittee + 112)).val u = some (.ofNat vq.toNat) := fun u ku => by
      have hv_u : wd u xVault = some (.ofNat (A 1)) := (laterNoVault_xVault Ku7.flat ku).trans hv7
      rw [show w4 vault (aData + vCommittee + 112) = .ld .b4 (at_ xVault) (aData + vCommittee + 112) from rfl,
        ld_at hv_u, ofNat_off _ (by decide),
        later_input_load F (L7.trans (laterNoVault_to_later ku)) (by have : aData + vCommittee + 112 = 370 := rfl; omega),
        hreadQ, UInt64.ofNat_toNat]
    have ⟨_, hVouch⟩ := vouchedBy_ok T H Ku7.flat (by decide) (by decide) (by decide)
      hwv7 r1 hws7 r5 hwh7 (by omega) hwN7 hle64 (later_wk F L7 (by decide) W.data) (by omega)
      hen7 het7 (b4_small F hreadQ) hmsg7 (by simp [tagB, dgB_length, leB_length]) h3
    -- Transport `Vouched` from `u7` back to `g` via `L7 : Keeps later g u7`!
    obtain ⟨hrh, sigIx, w, wLen, N, hsig7, hEd7, signed, hnd, hqle, hall⟩ := hVouch
    rw [later_input_bytes L7 (by omega), later_input_dg L7 (by have : aData + vCommittee + 72 = 330 := rfl; omega)] at hrh
    rw [later_input_load F L7 (by omega)] at hsig7
    have ix_lt : sigIx < 256 := by
      obtain ⟨bound, read, less⟩ := hEd7.within
      have := bound.toNat_lt
      have small := b1_small F hsig7
      rwa [lit_toNat (by omega)] at small
    refine ⟨hrh, sigIx, w, wLen, N, hsig7, Stakers.in_ed L7 F later_low r5 ix_lt hEd7,
      signed, hnd, hqle, fun k hk => ?_⟩
    obtain ⟨hkn, e, he, hcs⟩ := hall k hk
    refine ⟨hkn, e, he, ?_⟩
    have hw_lo : input ≤ w ∧ w < 2 ^ 41 := by
      obtain ⟨_, _, ⟨x, y, hx, hy, _, lenb, rfl, _⟩, _⟩ := hEd7
      have xb := b2_small Ku7.flat hx; have yb := b2_small Ku7.flat hy; omega
    have hlenb : wLen < 65536 := by obtain ⟨_, _, ⟨_, _, _, _, _, lenb, _⟩, _⟩ := hEd7; exact lenb
    have hNb : N < 256 := by obtain ⟨_, _, _, _, Nb, _⟩ := hEd7; exact Nb
    have hew : ∀ j, j < 7 → entryWord u7 (w + 2 + 14 * e) j = entryWord g (w + 2 + 14 * e) j := fun j hj => by
      unfold entryWord; rw [later_input_load F L7 (by omega)]
    have h2lt : entryWord g (w + 2 + 14 * e) 2 + 32 ≤ wLen := by rw [← hew 2 (by decide)]; exact hcs.bounds.1
    have h4lt : entryWord g (w + 2 + 14 * e) 4 + entryWord g (w + 2 + 14 * e) 5 ≤ wLen := by
      rw [← hew 4 (by decide), ← hew 5 (by decide)]; exact hcs.bounds.2
    have h5eq : entryWord g (w + 2 + 14 * e) 5 = (tagB "SSQCERT1" ++ dgB (headerDigest K g D)).length := by
      rw [← hew 5 (by decide)]; exact hcs.long
    refine ⟨⟨by rw [← hew 1 (by decide)]; exact hcs.here.1,
             by rw [← hew 3 (by decide)]; exact hcs.here.2.1,
             by rw [← hew 6 (by decide)]; exact hcs.here.2.2⟩,
            ⟨h2lt, h4lt⟩, ?_, h5eq, ?_⟩
    · have := hcs.key
      rw [hew 2 (by decide), later_input_dg L7 (by omega), later_input_dg L7 (by omega)] at this
      exact this
    · have := hcs.said
      rw [hew 4 (by decide), later_input_bytes L7 (by simp [tagB, dgB_length, leB_length] at h5eq ⊢; omega)] at this
      exact this

private theorem live_vault_ok {S : Runtime} {fs : List Stm} {n d : Nat} {m m' : GuestMem}
    (h : (isLive vault).eval S fs (n + 1) d m = .ok m') : m' = m := by
  obtain ⟨u, h1, h2⟩ := Res.bind_ok h
  obtain ⟨u1, q1, h1⟩ := Res.bind_ok h1; rw [(same_words q1).1] at h1
  obtain ⟨u2, q2, q3⟩ := Res.bind_ok h1; rw [(must_ok q2).2] at q3
  rw [(must_ok q3).2] at h2
  exact (must_ok h2).2

set_option maxHeartbeats 1600000 in
/-- **Full extraction from an accepted `Settle.settle` run**:
every accepted settlement has 8 accounts (`c = 8`), `headerLen < l`, a checked proof account
`A 7` satisfying all 10 `ProvedCheck` bindings, `TakenChain` (`takenSum` binding `hInbox`/`hChain`),
and `CertifiedBranch` (entries-alone, staker certificate in `historyAt`, or committee quorum
`Vouched` over `"SSQCERT1" ‖ headerDigest`). -/
theorem settle_extract (T : Tidy' S) (Y : SystemDoes S) (H : Hashes S K)
    (B : Began g0 g c A L D l) (W0 : Whole g D l)
    (r : settle.eval S statements (n + 1) 1 g = .ok g') :
    c = 8 ∧ headerLen < l ∧ dgOf g (.ofNat (D + hInstance)) = keyOf_ g A 1 ∧
      ProvedCheck g A D l ∧ TakenChain S Q g A D l ∧ CertifiedBranch K g A D l := by
  obtain rfl := settle_requires_eight T Y B r
  have hsBound : hSeq < headerLen := by decide
  have hiBound : hInbox < headerLen := by decide
  have hlBound : headerLen = 442 := rfl
  have F := B.flat
  have W := B.walked
  have r1 : input ≤ A 1 ∧ A 1 < 2 ^ 40 := ⟨by have := W.walk.low 1 (by decide); omega, by have := W.walk.top 1 (by decide); have := W.high; simp only [span] at *; omega⟩
  have rD : input ≤ D ∧ D + l < 2 ^ 40 := ⟨by have := W.low; omega, W.high⟩
  -- Peel `Settle.settle` step-by-step up through `takenSum` (all writes stay inside `later`).
  obtain ⟨u, e1, r⟩ := Res.bind_ok r; rw [(must_ok e1).2] at r
  obtain ⟨u, e2, r⟩ := Res.bind_ok r; obtain ⟨t631, eu⟩ := must_ok e2; rw [eu] at r
  have hl : headerLen < l := by
    obtain ⟨a, b, ha, hb, hlt⟩ := lt_held t631
    cases ha; rw [show ixl = at_ lenAt from rfl, at_val, W.long] at hb; cases hb
    have : (UInt64.ofNat headerLen).toNat < (UInt64.ofNat l).toNat := hlt
    rwa [lit_toNat (by decide), lit_toNat (by omega)] at this
  obtain ⟨m1, e3, r⟩ := Res.bind_ok r; obtain ⟨_, _, _, K1⟩ := put_word (by decide) F e3
  obtain ⟨m2, e4, r⟩ := Res.bind_ok r; obtain ⟨vv, evv, wv2, K2⟩ := put_word (by decide) K1.flat e4
  have L1 : Keeps later g m1 := to_later K1 (by decide)
  rw [show acct 1 = at_ (table + 8 * 1) from rfl, at_val, later_wk F L1 (by decide) (W.walk.table 1 (by decide))] at evv; cases evv
  obtain ⟨m3, e5, r⟩ := Res.bind_ok r; obtain ⟨_, _, _, K3⟩ := put_word (by decide) K2.flat e5
  have L3 : Keeps later g m3 := (L1.trans (to_later K2 (by decide))).trans (to_later K3 (by decide))
  have hv3 : wd m3 xVault = some (.ofNat (A 1)) := (K3.wd K2.flat (by decide) (by decide)).trans wv2
  obtain ⟨u, e6, r⟩ := Res.bind_ok r; rw [(must_ok e6).2] at r
  obtain ⟨u, e7, r⟩ := Res.bind_ok r; rw [allZero_same e7] at r
  obtain ⟨u, e8, r⟩ := Res.bind_ok r; rw [live_vault_ok e8] at r
  -- `headerTests`: writes nothing; extracts `hInstance = A 1.key`, `vSeq ≤ hSeq`, `vInbox ≤ hInbox`.
  obtain ⟨m4, e9, r⟩ := Res.bind_ok r
  have K4nv : Keeps laterNoVault m3 m4 := inLaterNoVault_keeps T.tidy headerTests_laterNV K3.flat e9
  have L4 : Keeps later g m4 := L3.trans (laterNoVault_to_later K4nv)
  have hv4 : wd m4 xVault = some (.ofNat (A 1)) := (laterNoVault_xVault K3.flat K4nv).trans hv3
  have hHead : dgOf g (.ofNat (D + hInstance)) = keyOf_ g A 1 ∧
      (wAt g (.ofNat (A 1 + (aData + vSeq)))).toNat ≤ (wAt g (.ofNat (D + hSeq))).toNat ∧
      (wAt g (.ofNat (D + hSeq))).toNat - (wAt g (.ofNat (A 1 + (aData + vSeq)))).toNat < mostAtOnce ∧
      (wAt g (.ofNat (A 1 + (aData + vInbox)))).toNat ≤ (wAt g (.ofNat (D + hInbox))).toNat ∧
      ∃ seq : UInt64, wd g (D + hSeq) = some seq := by
    have hDm3 : wd m3 dataAt = some (.ofNat D) := later_wk F L3 (by decide) W.data
    obtain ⟨u1, q1, e9⟩ := Res.bind_ok e9
    obtain ⟨eu1, hinst⟩ := same32_dg K3.flat ((at_val m3 dataAt).trans hDm3) ((at_val m3 xVault).trans hv3)
      (by have : hInstance = 1 := rfl; omega) (by have : aKey = 8 := rfl; omega) (by decide) (by decide) q1
    rw [eu1] at e9
    rw [later_input_dg L3 (by have : hInstance = 1 := rfl; omega), later_input_dg L3 (by have : aKey = 8 := rfl; omega)] at hinst
    obtain ⟨u2, q2, e9⟩ := Res.bind_ok e9; rw [(must_ok q2).2] at e9
    obtain ⟨u3, q3, e9⟩ := Res.bind_ok e9; obtain ⟨t492a, eu3⟩ := must_ok q3; rw [eu3] at e9
    obtain ⟨u4, q4, e9⟩ := Res.bind_ok e9; obtain ⟨t492b, eu4⟩ := must_ok q4; rw [eu4] at e9
    obtain ⟨u5, q5, _⟩ := Res.bind_ok e9; obtain ⟨t494, _⟩ := must_ok q5
    obtain ⟨xvs, xhs, hvs, hhs, hle_seq⟩ := le_held t492a
    rw [show field vault vSeq = .ld .b8 (at_ xVault) (aData + vSeq) from rfl, ld_at hv3, ofNat_off _ (by decide),
      later_input_load F L3 (by have : aData + vSeq < 1000 := (by decide); omega)] at hvs
    rw [show ixd = at_ dataAt from rfl, w8, ld_at hDm3, ofNat_off _ (by decide), later_input_load F L3 (by omega)] at hhs
    obtain ⟨xdiff, xmost, hdiff, hmost, hlt_many⟩ := lt_held t492b
    cases hmost
    obtain ⟨xhs2, xvs2, hhs2, hvs2, rfl⟩ := E.bin_some hdiff
    rw [show ixd = at_ dataAt from rfl, w8, ld_at hDm3, ofNat_off _ (by decide), later_input_load F L3 (by omega)] at hhs2
    rw [show field vault vSeq = .ld .b8 (at_ xVault) (aData + vSeq) from rfl, ld_at hv3, ofNat_off _ (by decide),
      later_input_load F L3 (by have : aData + vSeq < 1000 := (by decide); omega)] at hvs2
    cases hhs.symm.trans hhs2; cases hvs.symm.trans hvs2
    have hlt_m : xhs.toNat - xvs.toNat < mostAtOnce := by
      have : (xhs - xvs).toNat < (UInt64.ofNat mostAtOnce).toNat := hlt_many
      rwa [toNat_sub hle_seq, lit_toNat (by decide)] at this
    obtain ⟨xvi, xhi, hvi, hhi, hle_ib⟩ := le_held t494
    rw [show field vault vInbox = .ld .b8 (at_ xVault) (aData + vInbox) from rfl, ld_at hv3, ofNat_off _ (by decide),
      later_input_load F L3 (by have : aData + vInbox < 1000 := (by decide); omega)] at hvi
    rw [show ixd = at_ dataAt from rfl, w8, ld_at hDm3, ofNat_off _ (by decide), later_input_load F L3 (by omega)] at hhi
    exact ⟨hinst, by rw [wAt_load F hvs, wAt_load F hhs]; exact hle_seq,
      by rw [wAt_load F hvs, wAt_load F hhs]; exact hlt_m,
      by rw [wAt_load F hvi, wAt_load F hhi]; exact hle_ib, xhs, hhs⟩
  obtain ⟨hInst, hSeqLe, hManyLt, hIbLe, seq, hseq⟩ := hHead
  -- `ahead`: extracts `zLong = l - 32 * many ≤ l`.
  obtain ⟨m5, e10, r⟩ := Res.bind_ok r
  have K5nv : Keeps laterNoVault m4 m5 := inLaterNoVault_keeps T.tidy ahead_laterNV K4nv.flat e10
  have L5 : Keeps later g m5 := L4.trans (laterNoVault_to_later K5nv)
  have hv5 : wd m5 xVault = some (.ofNat (A 1)) := (laterNoVault_xVault K4nv.flat K5nv).trans hv4
  have hzL5 : ∃ zL : Nat, wd m5 zLong = some (.ofNat zL) ∧ zL ≤ l := by
    obtain ⟨a1, p1, e10⟩ := Res.bind_ok e10
    obtain ⟨vm, evm, wm1, Ka1⟩ := put_word (by decide) K4nv.flat p1
    have hvm : vm.toNat < mostAtOnce := by
      obtain ⟨xhs, xvs, hhs, hvs, rfl⟩ := E.bin_some evm
      rw [show ixd = at_ dataAt from rfl, w8, ld_at (later_wk F L4 (by decide) W.data), ofNat_off _ (by decide),
        later_input_load F L4 (by omega)] at hhs
      rw [show field vault vSeq = .ld .b8 (at_ xVault) (aData + vSeq) from rfl, ld_at hv4, ofNat_off _ (by decide),
        later_input_load F L4 (by have : aData + vSeq < 1000 := (by decide); omega)] at hvs
      rw [wAt_load F hvs, wAt_load F hhs] at hSeqLe hManyLt
      change (xhs - xvs).toNat < mostAtOnce
      rwa [toNat_sub hSeqLe]
    obtain ⟨u, p2, e10⟩ := Res.bind_ok e10; obtain ⟨t496, eu⟩ := must_ok p2; rw [eu] at e10
    have hfit : headerLen + 32 * vm.toNat < l := by
      obtain ⟨x, y, hx, hy, hlt⟩ := lt_held t496
      rw [show ixl = at_ lenAt from rfl, at_val, later_wk F (L4.trans (to_later Ka1 (by decide))) (by decide) W.long] at hy; cases hy
      obtain ⟨x1, x2, hx1, hx2, rfl⟩ := E.bin_some hx; cases hx1
      obtain ⟨xm, x5, hxm, hx5, rfl⟩ := E.bin_some hx2; rw [at_val, wm1] at hxm; cases hxm; cases hx5
      have hsh : (vm <<< ((5 : UInt64) &&& 63)).toNat = 32 * vm.toNat := by
        rw [UInt64.toNat_shiftLeft, show ((5 : UInt64) &&& 63).toNat % 64 = 5 from by decide,
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by have : mostAtOnce = 64 := rfl; omega)]; omega
      have hlt' : (UInt64.ofNat headerLen + (vm <<< ((5 : UInt64) &&& 63))).toNat < (UInt64.ofNat l).toNat := hlt
      rw [UInt64.toNat_add, lit_toNat (by decide), hsh,
        Nat.mod_eq_of_lt (by have : mostAtOnce = 64 := rfl; omega), lit_toNat (by omega)] at hlt'
      exact hlt'
    obtain ⟨a3, p3, e10⟩ := Res.bind_ok e10
    obtain ⟨vl, evl, wl3, Ka3⟩ := put_word (by decide) Ka1.flat p3
    have hvl : vl = .ofNat (l - 32 * vm.toNat) := by
      obtain ⟨xl, xsh, hxl, hxsh, rfl⟩ := E.bin_some evl
      rw [show ixl = at_ lenAt from rfl, at_val, later_wk F (L4.trans (to_later Ka1 (by decide))) (by decide) W.long] at hxl; cases hxl
      obtain ⟨xm, x5, hxm, hx5, rfl⟩ := E.bin_some hxsh; rw [at_val, wm1] at hxm; cases hxm; cases hx5
      apply UInt64.toNat_inj.mp
      have hsh : (vm <<< ((5 : UInt64) &&& 63)).toNat = 32 * vm.toNat := by
        rw [UInt64.toNat_shiftLeft, show ((5 : UInt64) &&& 63).toNat % 64 = 5 from by decide,
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by have : mostAtOnce = 64 := rfl; omega)]; omega
      change (UInt64.ofNat l - (vm <<< ((5 : UInt64) &&& 63))).toNat = _
      have hle : (vm <<< ((5 : UInt64) &&& 63)).toNat ≤ (UInt64.ofNat l).toNat := by
        rw [hsh, lit_toNat (by omega)]; omega
      rw [toNat_sub hle, lit_toNat (by omega), hsh, lit_toNat (by omega)]
    subst hvl
    obtain ⟨a4, p4, e10⟩ := Res.bind_ok e10
    have ea4 : a4 = a3 := by
      rcases unless_ok p4 with ⟨_, rfl⟩ | ⟨_, p4⟩
      · rfl
      · exact (same_held (pieces 50) p4).1
    rw [ea4] at e10
    obtain ⟨a5, p5, p6⟩ := Res.bind_ok e10
    have hKroll : Keeps rolledW a3 a5 :=
      (foot_keeps T.tidy (n + 1) 1 rolled _ rfl a3 a5 Ka3.flat p5).widen (by decide +kernel)
    rw [(same_words p6).1]
    exact ⟨l - 32 * vm.toNat, (hKroll.wd Ka3.flat (by decide) (by decide)).trans wl3, Nat.sub_le _ _⟩
  obtain ⟨zL, hzL, hzLb⟩ := hzL5
  -- `putName 0 "SSQHEAD3"`, `hash (lit zDigest) [...]`.
  obtain ⟨m6, e11, r⟩ := Res.bind_ok r
  obtain ⟨_, ev11, wn6, K6⟩ := put_word (by decide) K5nv.flat e11; cases ev11
  obtain ⟨m7, e12, r⟩ := Res.bind_ok r
  obtain ⟨u7a, e12a, e12b⟩ := Res.bind_ok e12
  have L6 : Keeps later g m6 := L5.trans (to_later K6 (by decide))
  obtain ⟨ks7, ws7, -⟩ := slices_ok _ 0 [(.ofNat (nameAt 0), 8), (.ofNat (D + 1), .ofNat headerLen)] rfl (by simp)
    (fun j x y hx hy q kq => by
      match j, hx, hy with
      | 0, hx, hy => cases hx; cases hy; exact ⟨rfl, rfl⟩
      | 1, hx, hy => cases hx; cases hy; exact ⟨add_lit 1 ((at_val q dataAt).trans
          (later_wk F (L6.trans (to_later kq (by decide))) (by decide) W.data)), rfl⟩
      | j + 2, hx, hy => simp at hx) m6 u7a (.refl K6.flat) e12a
  obtain ⟨eh7, kh7⟩ := keccak_ok T.tidy H ks7.flat (out := zDigest) (by decide) (fun i x hx => by simpa using ws7 i x hx) (k := 2) rfl e12b
  have K7 : Keeps [(nameAt 0, 8), (slices, 192), (zDigest, 32)] m5 m7 :=
    (K6.mono (by simp)).trans ((ks7.mono (by simp)).trans (kh7.mono (by simp)))
  have L7 : Keeps later g m7 := L5.trans (to_later K7 (by decide))
  have hdig7 : dgOf m7 (.ofNat zDigest) = headerDigest K g D := by
    rw [eh7]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show (8 : UInt64).toNat = 8 from rfl, show (UInt64.ofNat headerLen).toNat = headerLen from rfl,
      bytes_word, wAt_load ks7.flat ((ks7.wd K6.flat (by decide) (by decide)).trans wn6),
      later_input_bytes (L6.trans (to_later ks7 (by decide))) (by omega)]
    rfl
  -- `putName 0 "SSQTRAIL"`, `hash (lit zTrail) [...]`, `put zBatch (placeOf (w8 ixd hSeq))`.
  obtain ⟨m8, e13, r⟩ := Res.bind_ok r
  obtain ⟨_, _, _, K8⟩ := put_word (by decide) kh7.flat e13
  obtain ⟨m9, e14, r⟩ := Res.bind_ok r
  have K9 : Keeps [(slices, 192), (zTrail, 32)] m8 m9 :=
    (foot_keeps T.tidy (n + 1) 1 (hash (lit zTrail) [(lit (nameAt 0), 8), (lit zTrail, 32), (lit zDigest, 32)]) _ rfl m8 m9 K8.flat e14).widen (by decide +kernel)
  have K79 : Keeps [(nameAt 0, 8), (slices, 192), (zTrail, 32)] m7 m9 := (K8.mono (by simp)).trans (K9.mono (by simp))
  have L9 : Keeps later g m9 := L7.trans (to_later K79 (by decide))
  have hv9 : wd m9 xVault = some (.ofNat (A 1)) := (K79.wd kh7.flat (by decide) (by decide)).trans ((K7.wd K5nv.flat (by decide) (by decide)).trans hv5)
  obtain ⟨m10, e15, r⟩ := Res.bind_ok r
  obtain ⟨vb, evb, wb10, K10⟩ := put_word (by decide) K9.flat e15
  have hvb : vb = .ofNat (spot (A 1) seq.toNat) := by
    have hseq9 : (w8 ixd hSeq).val m9 = some seq := by
      rw [show ixd = at_ dataAt from rfl, w8, ld_at (later_wk F L9 (by decide) W.data), ofNat_off _ (by decide),
        later_input_load F L9 (by omega)]; exact hseq
    have hev : (placeOf (w8 ixd hSeq)).val m9 =
        some (UInt64.ofNat (A 1) + .ofNat (vEntries + 1) + ((seq &&& 255) <<< ((5 : UInt64) &&& 63))) := by
      show ((((at_ xVault).val m9).bind fun y => some (y + .ofNat (vEntries + 1))).bind fun y =>
        ((((w8 ixd hSeq).val m9).bind fun u => some (u &&& 255)).bind fun u =>
          some (u <<< ((5 : UInt64) &&& 63))).map (y + ·)) = _
      rw [at_val, hv9, hseq9]; rfl
    rw [hev] at evb
    exact (Option.some.inj evb).symm.trans (place_word rfl)
  subst hvb
  have K510 : Keeps [(nameAt 0, 8), (slices, 192), (zDigest, 32), (zTrail, 32), (zBatch, 8)] m5 m10 :=
    ((K7.mono (by simp)).trans (K79.mono (by simp))).trans (K10.mono (by simp))
  have L10 : Keeps later g m10 := L5.trans (to_later K510 (by decide))
  have hv10 : wd m10 xVault = some (.ofNat (A 1)) := (K510.wd K5nv.flat (by decide) (by decide)).trans hv5
  have hzL10 : wd m10 zLong = some (.ofNat zL) := (K510.wd K5nv.flat (by decide) (by decide)).trans hzL
  have hdig10 : dgOf m10 (.ofNat zDigest) = headerDigest K g D := by
    rw [K10.dg (by decide) (by decide), K79.dg (by decide) (by decide)]; exact hdig7
  -- Now the two `vEntries` branches: `e16` (entries-alone) and `e17` (certified + proved).
  obtain ⟨m11, e16, r⟩ := Res.bind_ok r
  obtain ⟨m12, e17, r⟩ := Res.bind_ok r
  have hBranch : Keeps laterNoVault m10 m12 ∧ ProvedCheck g A D l ∧ CertifiedBranch K g A D l := by
    have hent_ld : (w1 vault (aData + vEntries)).val m10 = g.load .b1 (.ofNat (A 1 + (aData + vEntries))) := by
      rw [show w1 vault (aData + vEntries) = .ld .b1 (at_ xVault) (aData + vEntries) from rfl,
        ld_at hv10, ofNat_off _ (by decide), later_input_load F L10 (by have : aData + vEntries = 756 := rfl; omega)]
    rcases unless_ok e16 with ⟨tne1, rfl⟩ | ⟨teq1, e16⟩
    · have hne1 : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) ≠ some 1 := by
        obtain ⟨a, b, ha, hb, hne⟩ := ne_held tne1
        rw [hent_ld] at ha; cases hb
        intro h1; rw [h1] at ha; exact hne (Option.some.inj ha).symm
      rcases unless_ok e17 with ⟨teq1', _⟩ | ⟨_, e17⟩
      · obtain ⟨a, ha, hb⟩ := eq_held teq1'
        rw [hent_ld] at ha; cases hb; exact absurd ha hne1
      obtain ⟨c1, ec1, e17⟩ := Res.bind_ok e17
      obtain ⟨Kc1, hCert⟩ := certified_ok T.tidy H B W0 hl hne1 L10 hv10 hdig10 hseq wb10 hzL10 hzLb ec1
      have Lc1 : Keeps later g c1 := L10.trans (laterNoVault_to_later Kc1)
      have hvc1 : wd c1 xVault = some (.ofNat (A 1)) := (laterNoVault_xVault K10.flat Kc1).trans hv10
      obtain ⟨c2, ec2, e17⟩ := Res.bind_ok e17
      obtain ⟨_, _, _, Kc2⟩ := put_word (by decide) Kc1.flat ec2
      obtain ⟨u, ec3, e17⟩ := Res.bind_ok e17; rw [(must_ok ec3).2] at e17
      obtain ⟨u, ec4, e17⟩ := Res.bind_ok e17; rw [(must_ok ec4).2] at e17
      obtain ⟨c5, ec5, ec6⟩ := Res.bind_ok e17
      obtain ⟨vck, evck, wck5, Kc5⟩ := put_word (by decide) Kc2.flat ec5
      have Lc2 : Keeps later g c2 := Lc1.trans (to_later Kc2 (by decide))
      rw [show acct 7 = at_ (table + 8 * 7) from rfl, at_val, later_wk F Lc2 (by decide) (W.walk.table 7 (by decide))] at evck; cases evck
      have Lc5 : Keeps later g c5 := Lc2.trans (to_later Kc5 (by decide))
      have hvc5 : wd c5 xVault = some (.ofNat (A 1)) :=
        (Kc5.wd Kc2.flat (by decide) (by decide)).trans ((Kc2.wd Kc1.flat (by decide) (by decide)).trans hvc1)
      obtain ⟨Kc6, hPrv⟩ := proved_ok T.tidy B hl Lc5 hvc5 wck5 ec6
      exact ⟨((Kc1.trans (to_laterNoVault Kc2 (by decide))).trans (to_laterNoVault Kc5 (by decide))).trans Kc6, hPrv, hCert⟩
    · have he1 : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) = some 1 := by
        obtain ⟨a, ha, hb⟩ := ne_false teq1
        rw [hent_ld] at ha; cases hb; exact ha
      obtain ⟨u, q1, e16⟩ := Res.bind_ok e16; rw [(must_ok q1).2] at e16
      obtain ⟨u, q2, e16⟩ := Res.bind_ok e16; rw [(must_ok q2).2] at e16
      obtain ⟨u, q3, e16⟩ := Res.bind_ok e16; rw [allZero_same q3] at e16
      obtain ⟨c4, q4, e16⟩ := Res.bind_ok e16
      obtain ⟨vck, evck, wck4, Kc4⟩ := put_word (by decide) K10.flat q4
      rw [show acct 7 = at_ (table + 8 * 7) from rfl, at_val, later_wk F L10 (by decide) (W.walk.table 7 (by decide))] at evck; cases evck
      have Lc4 : Keeps later g c4 := L10.trans (to_later Kc4 (by decide))
      have hvc4 : wd c4 xVault = some (.ofNat (A 1)) := (Kc4.wd K10.flat (by decide) (by decide)).trans hv10
      obtain ⟨c5, q5, q6⟩ := Res.bind_ok e16
      obtain ⟨Kc5, hPrv⟩ := proved_ok T.tidy B hl Lc4 hvc4 wck4 q5
      rw [(must_ok q6).2] at e17
      have K1011 : Keeps laterNoVault m10 c5 := (to_laterNoVault Kc4 (by decide)).trans Kc5
      have hv11 : wd c5 xVault = some (.ofNat (A 1)) := (laterNoVault_xVault K10.flat K1011).trans hv10
      have e17_skip : m12 = c5 := by
        rcases unless_ok e17 with ⟨_, rfl⟩ | ⟨teq1', _⟩
        · rfl
        · obtain ⟨a, b, ha, hb, hne⟩ := eq_false teq1'
          rw [show w1 vault (aData + vEntries) = .ld .b1 (at_ xVault) (aData + vEntries) from rfl,
            ld_at hv11, ofNat_off _ (by decide),
            later_input_load F (L10.trans (laterNoVault_to_later K1011)) (by have : aData + vEntries = 756 := rfl; omega),
            he1] at ha
          cases ha; cases hb; exact absurd rfl hne
      subst e17_skip
      exact ⟨K1011, hPrv, .entriesOnly he1⟩
  obtain ⟨K1012, hProved, hCert⟩ := hBranch
  -- Walk `clock`, `put zNow slotNow`, `tipTests`, `waitTests`, `takenSum`!
  obtain ⟨m13, e18, r⟩ := Res.bind_ok r
  have K13nv : Keeps laterNoVault m12 m13 := inLaterNoVault_keeps T.tidy (by decide +kernel) K1012.flat e18
  obtain ⟨m14, e19, r⟩ := Res.bind_ok r
  obtain ⟨_, _, _, K14⟩ := put_word (by decide) K13nv.flat e19
  obtain ⟨m15, e20, r⟩ := Res.bind_ok r
  have K15nv : Keeps laterNoVault m14 m15 := tipTests_keepsNV T.tidy K14.flat e20
  obtain ⟨m16, e21, r⟩ := Res.bind_ok r
  have K16nv : Keeps laterNoVault m15 m16 := inLaterNoVault_keeps T.tidy waitTests_laterNV K15nv.flat e21
  obtain ⟨m17, e22, _⟩ := Res.bind_ok r
  have K1016 : Keeps laterNoVault m10 m16 :=
    (((K1012.trans K13nv).trans (to_laterNoVault K14 (by decide))).trans K15nv).trans K16nv
  have L16 : Keeps later g m16 := L10.trans (laterNoVault_to_later K1016)
  have hv16 : wd m16 xVault = some (.ofNat (A 1)) := (laterNoVault_xVault K10.flat K1016).trans hv10
  obtain ⟨_, hTaken⟩ := takenSum_ok (Q := Q) T.tidy B hl L16 hv16 hIbLe e22
  exact ⟨rfl, hl, hInst, hProved, hTaken, hCert⟩

/-- A check account whose phase is not `kSettled` can never be accepted by `Settle.settle`. -/
#tooth tooth_settle_wrong_phase_rejected :
    ∀ {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {K : List UInt8 → Nat → UInt64} (H : Hashes S K)
      {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}
      (B : Began g0 g c A L D l) (W0 : Whole g D l),
      wd g (A 7 + cw kPhase) ≠ some (.ofNat kSettled) →
      settle.eval S statements (n + 1) 1 g ≠ .ok g' := by
  intro S T Y K H g0 g g' c D l n A L B W0 hne r
  obtain ⟨_, _, _, hPrv, _, _⟩ := settle_extract (Q := fun _ _ => False) T Y H B W0 r
  exact hne hPrv.phase

/-- The last four bytes tested by `noBody` are the threshold itself. -/
theorem SoundCommittee.present {a : Nat} {vn vf vq : UInt64} (sc : SoundCommittee g a vn vf vq) :
    (noBody (lit a) (aData + vCommittee)).val g ≠ some 0 := by
  let rest : E := ((pieces 112).map fun (w, i) =>
    E.ld w (lit a) (aData + vCommittee + i)).foldl (.bin .or) 0
  intro absent
  change (E.bin .or rest (.ld .b4 (lit a) (aData + vCommittee + 112))).val g = some 0 at absent
  obtain ⟨x, y, _, read, bits⟩ := E.bin_some absent
  change g.load .b4 (UInt64.ofNat a + off (.ofNat (aData + vCommittee + 112))) = some y at read
  rw [ofNat_off _ (by decide), sc.readQ] at read
  have yr := Option.some.inj read
  subst y
  have zero : x ||| vq = 0 := bits.symm
  have z := congrArg UInt64.toNat zero
  rw [UInt64.toNat_or, UInt64.toNat_zero, Nat.or_eq_zero_iff] at z
  exact (Nat.ne_of_gt sc.q_pos) z.2

/-- A non-entries vault whose committee has sound counts can take neither
the entries-only branch nor the staker-history branch. Its roster fits
in the instruction and the signed word names this header digest. -/
theorem settle_committee (T : Tidy' S) (Y : SystemDoes S) (H : Hashes S K)
    (B : Began g0 g c A L D l) (W0 : Whole g D l)
    (r : settle.eval S statements (n + 1) 1 g = .ok g')
    (active : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) ≠ some 1)
    {vn vf vq : UInt64} (sc : SoundCommittee g (A 1) vn vf vq) :
    ProvedCheck g A D l ∧ TakenChain S Q g A D l ∧
    2 + headerLen + 32 * vn.toNat ≤ l ∧
    Vouched K g (A 1) (A 5) (D + (2 + headerLen)) D "SSQMEMB1" (1 + headerLen)
      vn.toNat vq.toNat (aData + vCommittee + 72) (tagB "SSQCERT1" ++ dgB (headerDigest K g D)) := by
  obtain ⟨_, _, _, check_, taken, branch⟩ := settle_extract (Q := Q) T Y H B W0 r
  refine ⟨check_, taken, ?_⟩
  cases branch with
  | entriesOnly h => exact absurd h active
  | stakers _ _ _ _ absent => exact absurd absent sc.present
  | committee _ _ _ _ nr qr fits v =>
    cases sc.readN.symm.trans nr
    cases sc.readQ.symm.trans qr
    exact ⟨fits, v sc.le64⟩

end ExtractProofs

#assert_std_axioms proved_ok takenSum_ok certified_ok settle_extract tooth_settle_wrong_phase_rejected
  SoundCommittee.present settle_committee

end SolanaLift.Vault.Settle
