-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.Foot
import PanZk.Zkvm.SolanaSquaredBook.L1Claims

/-!
# What an account of claims says

L1 settles a batch whose proof leaves claims beside an account of claims whose digest is theirs. `L1Claims.Call.finds` is what a call finds from the evidence that it is given, and `established` chains the
digests of what the calls found. Here the emitted instructions are read against that.

`linked`: a link of the chain in the heap is one of `chain` under the ledger's own compression. `leg_blocks`: the eight blocks that a handler chains are those of `legOf`. `proved_finds`: **a run of
`CLAIMS_PROVED` chains the claim that `Call.finds` finds for a leg shown by a proof**, where L1 has what `proves` says: an account of this program with a check that came to its end, of the statement whose
digest is the leg's, under the key that the account's own key is the digest of.

What a finished check says of a proof is `Crank.Meaning.Good`, and that a check which came to its end has it is not proved.
-/

namespace SolanaLift.Shown
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

section
variable {S : Runtime} {g g' m : GuestMem} {n d : Nat}

/-- The two checks executed by reason 7 agree with the native claim rule.
Their inputs are the bytes left after the reason and the instance's Solana flag. -/
theorem noAccountsCheck_iff {fs : List Stm} {solana remaining : UInt64}
    (bytes : left_.val g = some remaining) (flag : (hd hSolana).val g = some solana) :
    noAccountsCheck.eval S fs (n + 1) d g = .ok g' ↔ ClaimRun.noAccounts solana remaining = true ∧ g = g' := by
  have len : (Kit.eq left_ 0).val g = some (remaining == 0) := by
    change (left_.val g).bind (fun a => (some (0 : UInt64)).map (evalJcc64 .eq a)) = _
    rw [bytes]
    rfl
  have mode : (Kit.ne (hd hSolana) 1).val g = some (solana != 1) := by
    change ((hd hSolana).val g).bind (fun a => (some (1 : UInt64)).map (evalJcc64 .ne a)) = _
    rw [flag]
    rfl
  change (Stm.seq (must 877 (Kit.eq left_ 0)) (must 879 (Kit.ne (hd hSolana) 1))).eval S fs (n + 1) d g = .ok g' ↔ _
  cases lo : (remaining == 0) <;> cases off : (solana != 1) <;>
    simp only [Stm.eval, Stm.evalWith, must, len, mode, lo, off, Res.bind, ClaimRun.noAccounts] <;> simp

/-- Read the guard directly at the handler's cursor and claims account.
A successful check consumes no evidence beyond the reason byte and writes nothing. -/
theorem noAccountsCheck_at {fs : List Stm} {C : Nat} {solana first last : UInt64}
    (where_ : wd g gClaims = some (.ofNat C)) (flag : wd g (C + hw hSolana) = some solana)
    (start : wd g gFrom = some first) (stop : wd g gEnd = some last) :
    noAccountsCheck.eval S fs (n + 1) d g = .ok g' ↔ (last - first = 0 ∧ solana ≠ 1) ∧ g = g' := by
  have bytes : left_.val g = some (last - first) := by
    change (E.bin .sub (at_ gEnd) (at_ gFrom)).val g = _
    simp only [E.val_bin, at_val, start, stop, Option.bind_some]
    rfl
  have mode : (hd hSolana).val g = some solana := by
    change (E.ld .b8 (at_ gClaims) (hw hSolana)).val g = _
    rw [ld_at where_, ofNat_off _ (by decide)]
    exact flag
  rw [noAccountsCheck_iff bytes mode, ClaimRun.noAccounts_iff]

/-- A running instance cannot use the witness-free account branch, even with
an empty payload. -/
#tooth tooth_no_accounts_on_active_instance : ∀ {fs : List Stm} {g g' : GuestMem} {remaining : UInt64},
    left_.val g = some remaining → (hd hSolana).val g = some 1 →
    noAccountsCheck.eval S fs (n + 1) d g ≠ .ok g' := by
  intro fs g g' remaining bytes flag h
  exact (ClaimRun.noAccounts_iff.mp ((noAccountsCheck_iff bytes flag).mp h).1).2 rfl

/-- The digest at an address. -/
abbrev at4 (g : GuestMem) (p : Nat) : Dg := dgAt4 g (.ofNat p)

theorem at4_wd (g : GuestMem) (p : Nat) : at4 g p = ⟨((wd g p).getD 0).toBitVec, ((wd g (p + 8)).getD 0).toBitVec, ((wd g (p + 16)).getD 0).toBitVec, ((wd g (p + 24)).getD 0).toBitVec⟩ := dgAt4_wd g p

/-- What making a chain writes: the hash's own words, the chain and a block. -/
def chainW : List (Nat × Nat) := [(lanes, 520), (gChain, 64)]

theorem numbers : lanes = 12884903088 ∧ gChain = 12884904256 ∧ gBlock = 12884904288 ∧ gVk = 12884904352 ∧ gClaims = 12884904192 ∧ gZero = 12884904384 ∧ input = 17179869184 ∧ dataAt = 12884901896 ∧
    table = 12884901920 ∧ heap = 12884901888 ∧ gDig = 12884904320 := by decide

theorem load4 (K : Keeps chainW g m) (F : Flat g) {p : Nat} (hp : p + 32 ≤ 2 ^ 64) (o : Off chainW p 32) : at4 m p = at4 g p := K.dg4At F hp o

/-! ## A link -/

/-- **The chain takes the block at `P + o`.** -/
theorem linked {b : E} {o P : Nat} (F : Flat g) (hb : ∀ q, Keeps chainW g q → b.val q = some (.ofNat P)) (ho : o + 32 < 32768) (small : P + o + 32 < 2 ^ 60) (away : Off [(lanes, 448)] (P + o) 32)
    (h : (link_ b o).eval S statements (n + 1) d g = .ok g') : at4 g' gChain = turbo (at4 g gChain) (at4 g (P + o)) ∧ Keeps chainW g g' := by
  obtain ⟨n1, n2, n3, -⟩ := numbers
  have e : ∀ {p k : Nat}, k < 32768 → UInt64.ofNat p + off (.ofNat k) = .ofNat (p + k) := fun hk => ofNat_off _ hk
  have lt : (UInt64.ofNat gChain + off (.ofNat 0)).toNat = gChain := by rw [e (by decide), lit_toNat (by omega)]; rfl
  have lb : (UInt64.ofNat P + off (.ofNat o)).toNat = P + o := by rw [e (by omega), lit_toNat (by omega)]
  have wide : ∀ {W : List (Nat × Nat)} {u v : GuestMem}, (∀ w ∈ W, w = (lanes, 448) ∨ w = (gChain, 32)) → Keeps W u v → Keeps chainW u v := fun hW K => K.widen fun w hw => by
    rcases hW w hw with rfl | rfl
    · exact ⟨(lanes, 520), by simp [chainW], by dsimp only; omega⟩
    · exact ⟨(gChain, 64), by simp [chainW], by dsimp only; omega⟩
  obtain ⟨r, k⟩ := compress_ok (fs := statements) (fRound := fRound) (fPermute := fPermute) (out := lit gChain) (a := lit gChain) (b := b) (oo := 0) (oa := 0) (ob := o) (O := .ofNat gChain) (A := .ofNat gChain) (B := .ofNat P)
    rfl rfl F (fun _ _ => rfl) (fun _ _ => rfl) (fun q k => hb q (wide (by simp) k)) (by decide) (by decide) ho (by rw [lt]; omega) (by rw [lt]; omega) (by rw [lb]; omega)
    (by rw [lt]; intro w hw; cases List.mem_singleton.1 hw; dsimp only; omega) (by rw [lt]; intro w hw; cases List.mem_singleton.1 hw; dsimp only; omega) (by rw [lb]; exact away) h
  rw [lt] at k
  rw [e (by decide), e (by omega)] at r
  exact ⟨r, wide (by simp) k⟩

/-- A block of four words, and its link. -/
theorem linkedW {a b c e : E} {va vb vc ve : UInt64} (F : Flat g) (ha : ∀ q, Keeps chainW g q → a.val q = some va) (hb : ∀ q, Keeps chainW g q → b.val q = some vb)
    (hc : ∀ q, Keeps chainW g q → c.val q = some vc) (he : ∀ q, Keeps chainW g q → e.val q = some ve) (h : (linkW a b c e).eval S statements (n + 1) d g = .ok g') :
    at4 g' gChain = turbo (at4 g gChain) ⟨va.toBitVec, vb.toBitVec, vc.toBitVec, ve.toBitVec⟩ ∧ Keeps chainW g g' := by
  obtain ⟨n1, n2, n3, -⟩ := numbers
  obtain ⟨m4, h1234, h5⟩ := Res.bind_ok h
  obtain ⟨m1, h1, h⟩ := all_ok h1234
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  have wide : ∀ {u v : GuestMem} {p : Nat}, gChain ≤ p → p + 8 ≤ gChain + 64 → Keeps [(p, 8)] u v → Keeps chainW u v := fun h1 h2 K => K.widen fun w hw => ⟨(gChain, 64), by simp [chainW], by
    cases List.mem_singleton.1 hw; dsimp only; omega⟩
  obtain ⟨x, e1, w1_, K1⟩ := put_word (by omega) F h1
  rw [ha _ (.refl F)] at e1; cases e1
  have K1 := wide (by omega) (by omega) K1
  obtain ⟨x, e2, w2, k2⟩ := put_word (by omega) K1.flat h2
  rw [hb _ K1] at e2; cases e2
  have K2 := K1.trans (wide (by omega) (by omega) k2)
  obtain ⟨x, e3, w3, k3⟩ := put_word (by omega) K2.flat h3
  rw [hc _ K2] at e3; cases e3
  have K3 := K2.trans (wide (by omega) (by omega) k3)
  obtain ⟨x, e4, w4, k4⟩ := put_word (by omega) K3.flat h4
  rw [he _ K3] at e4; cases e4
  have K4 := K3.trans (wide (by omega) (by omega) k4)
  have still : ∀ {u v : GuestMem} {p q : Nat}, Flat u → Keeps [(p, 8)] u v → q + 8 ≤ p ∨ p + 8 ≤ q → q < 2 ^ 40 → wd v q = wd u q := fun Fu K o hq => K.wd Fu (by omega) fun w hw => by
    cases List.mem_singleton.1 hw; dsimp only; omega
  have block : at4 m4 (gBlock + 0) = ⟨va.toBitVec, vb.toBitVec, vc.toBitVec, ve.toBitVec⟩ := by
    have q0 : wd m4 gBlock = some va := (still K3.flat k4 (by omega) (by omega)).trans ((still K2.flat k3 (by omega) (by omega)).trans ((still K1.flat k2 (by omega) (by omega)).trans w1_))
    have q1 : wd m4 (gBlock + 8) = some vb := (still K3.flat k4 (by omega) (by omega)).trans ((still K2.flat k3 (by omega) (by omega)).trans w2)
    have q2 : wd m4 (gBlock + 16) = some vc := (still K3.flat k4 (by omega) (by omega)).trans w3
    rw [Nat.add_zero, at4_wd, q0, q1, q2, w4]
    rfl
  have chain_ : at4 m4 gChain = at4 g gChain := by
    have far : ∀ {j}, j < 4 → wd m4 (gChain + 8 * j) = wd g (gChain + 8 * j) := fun {j} hj => by
      rw [still K3.flat k4 (by omega) (by omega), still K2.flat k3 (by omega) (by omega), still K1.flat k2 (by omega) (by omega)]
      obtain ⟨_, _, _, k1⟩ := put_word (by omega) F h1
      exact still F k1 (by omega) (by omega)
    have f0 : wd m4 gChain = wd g gChain := far (j := 0) (by decide)
    have f1 : wd m4 (gChain + 8) = wd g (gChain + 8) := far (j := 1) (by decide)
    have f2 : wd m4 (gChain + 16) = wd g (gChain + 16) := far (j := 2) (by decide)
    have f3 : wd m4 (gChain + 24) = wd g (gChain + 24) := far (j := 3) (by decide)
    rw [at4_wd, at4_wd, f0, f1, f2, f3]
  obtain ⟨r, K5⟩ := linked (b := lit gBlock) (o := 0) (P := gBlock) K4.flat (fun _ _ => rfl) (by decide) (by omega) (fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega) h5
  rw [chain_, block] at r
  exact ⟨r, K4.trans K5⟩

theorem chain_more (l : List Dg) (x : Dg) : chain turbo (l ++ [x]) = turbo (chain turbo l) x := by
  unfold chain; rw [chainFrom_append]; rfl

/-! ## A leg -/

/-- Expressions that a chain in the making leaves, and what they are. -/
def Fixed (g : GuestMem) (e : E) (v : UInt64) : Prop := ∀ q, Keeps chainW g q → e.val q = some v

theorem Fixed.later {e : E} {v : UInt64} (h : Fixed g e v) (K : Keeps chainW g m) : Fixed m e v := fun q k => h q (K.trans k)

/-- A place that a chain in the making leaves. -/
structure Still (P : Nat) : Prop where
  small : P + 32 < 2 ^ 60
  off : Off chainW P 32

/-- **The blocks that a handler chains for a leg are those of `legOf`.** The transaction, the account and its commitment after are at `P`, `P + 32` and `Pc`, and what is moved are the words from `P + 96` on. -/
theorem leg_blocks {a com before vk nonce slot : E} {P Pc Pb Pv Pi : Nat} {d0 am d1 vn vs : UInt64} (F : Flat g) (sP : P + 200 < 2 ^ 60) (oP : Off chainW P 120)
    (ha : Fixed g a (.ofNat P)) (hc : Fixed g com (.ofNat Pc)) (hb : Fixed g before (.ofNat Pb)) (hv : Fixed g vk (.ofNat Pv)) (hi : Fixed g (hp hInst) (.ofNat Pi))
    (sc : Still Pc) (sb : Still Pb) (sv : Still Pv) (si : Still Pi)
    (h0 : Fixed g (w8 a 96) d0) (h1 : Fixed g (w8 a 104) am) (h2 : Fixed g (w8 a 112) d1) (hn : Fixed g nonce vn) (hs : Fixed g slot vs)
    (h : (legBlocks a com before vk nonce slot).eval S statements (n + 1) d g = .ok g') :
    at4 g' gChain = chain turbo (legOf (at4 g P) (at4 g (P + 32)) (at4 g Pc) d0.toBitVec am.toBitVec d1.toBitVec (at4 g Pb) (at4 g Pv) (at4 g Pi) vn.toBitVec vs.toBitVec) ∧ Keeps chainW g g' := by
  obtain ⟨n1, n2, n3, -⟩ := numbers
  have near : ∀ {p : Nat}, Off chainW p 32 → Off [(lanes, 448)] p 32 := fun o w hw => by
    cases List.mem_singleton.1 hw; have := o (lanes, 520) (by simp [chainW]); dsimp only at this ⊢; omega
  obtain ⟨m0, e0, h⟩ := all_ok h
  obtain ⟨m1, e1, h⟩ := all_ok h
  obtain ⟨m2, e2, h⟩ := all_ok h
  obtain ⟨m3, e3, h⟩ := all_ok h
  obtain ⟨m4, e4, h⟩ := all_ok h
  obtain ⟨m5, e5, h⟩ := all_ok h
  obtain ⟨m6, e6, h⟩ := all_ok h
  obtain ⟨m7, e7, e8⟩ := all_ok h
  -- It begins with zero.
  obtain ⟨z, K0⟩ : at4 m0 gChain = chain turbo [] ∧ Keeps chainW g m0 := by
    have e0 : (Stm.all [.st .b8 (lit gChain) (0 + 0) 0, .st .b8 (lit gChain) (0 + 8) 0, .st .b8 (lit gChain) (0 + 16) 0, .st .b8 (lit gChain) (0 + 24) 0]).eval S statements (n + 1) d g = .ok m0 := e0
    obtain ⟨u1, f1, f⟩ := all_ok e0
    obtain ⟨u2, f2, f⟩ := all_ok f
    obtain ⟨u3, f3, f4⟩ := all_ok f
    have one : ∀ {u v : GuestMem} {o : Nat}, o + 8 ≤ 32 → Flat u → (Stm.st .b8 (lit gChain) o 0).eval S statements (n + 1) d u = .ok v → wd v (gChain + o) = some 0 ∧ Keeps [(gChain + o, 8)] u v := fun ho Fu e => by
      obtain ⟨x, hx, l, k⟩ := put_ok Fu e
      cases hx
      rw [ofNat_off _ (by omega)] at l k
      rw [lit_toNat (by omega)] at k
      exact ⟨l, k⟩
    obtain ⟨w1_, k1⟩ := one (by decide) F f1
    obtain ⟨w2, k2⟩ := one (by decide) k1.flat f2
    obtain ⟨w3, k3⟩ := one (by decide) k2.flat f3
    obtain ⟨w4, k4⟩ := one (by decide) k3.flat f4
    have still : ∀ {u v : GuestMem} {p q : Nat}, Flat u → Keeps [(p, 8)] u v → q + 8 ≤ p ∨ p + 8 ≤ q → q < 2 ^ 40 → wd v q = wd u q := fun Fu K o hq => K.wd Fu (by omega) fun w hw => by
      cases List.mem_singleton.1 hw; dsimp only; omega
    have wide : ∀ {u v : GuestMem} {o : Nat}, o + 8 ≤ 32 → Keeps [(gChain + o, 8)] u v → Keeps chainW u v := fun ho K => K.widen fun w hw => ⟨(gChain, 64), by simp [chainW], by
      cases List.mem_singleton.1 hw; dsimp only; omega⟩
    refine ⟨?_, (((wide (by decide) k1).trans (wide (by decide) k2)).trans (wide (by decide) k3)).trans (wide (by decide) k4)⟩
    have q0 : wd m0 gChain = some 0 := (still k3.flat k4 (by omega) (by omega)).trans ((still k2.flat k3 (by omega) (by omega)).trans ((still k1.flat k2 (by omega) (by omega)).trans w1_))
    have q1 : wd m0 (gChain + 8) = some 0 := (still k3.flat k4 (by omega) (by omega)).trans ((still k2.flat k3 (by omega) (by omega)).trans w2)
    have q2 : wd m0 (gChain + 16) = some 0 := (still k3.flat k4 (by omega) (by omega)).trans w3
    have q3 : wd m0 (gChain + 24) = some 0 := w4
    rw [at4_wd, q0, q1, q2, q3]
    rfl
  have oP32 : ∀ {o}, o + 32 ≤ 120 → Off chainW (P + o) 32 := fun ho w hw => by have := oP w hw; omega
  obtain ⟨r1, k1⟩ := linked K0.flat (ha.later K0) (by decide) (by omega) (near (oP32 (by decide))) e1
  have K1 := K0.trans k1
  obtain ⟨r2, k2⟩ := linked K1.flat (ha.later K1) (by decide) (by omega) (near (oP32 (by decide))) e2
  have K2 := K1.trans k2
  obtain ⟨r3, k3⟩ := linked K2.flat (hc.later K2) (by decide) (by have := sc.small; omega) (near (by simpa using sc.off)) e3
  have K3 := K2.trans k3
  obtain ⟨r4, k4⟩ := linkedW (ve := 0) K3.flat (h0.later K3) (h1.later K3) (h2.later K3) (fun _ _ => rfl) e4
  have K4 := K3.trans k4
  obtain ⟨r5, k5⟩ := linked K4.flat (hb.later K4) (by decide) (by have := sb.small; omega) (near (by simpa using sb.off)) e5
  have K5 := K4.trans k5
  obtain ⟨r6, k6⟩ := linked K5.flat (hv.later K5) (by decide) (by have := sv.small; omega) (near (by simpa using sv.off)) e6
  have K6 := K5.trans k6
  obtain ⟨r7, k7⟩ := linked K6.flat (hi.later K6) (by decide) (by have := si.small; omega) (near (by simpa using si.off)) e7
  have K7 := K6.trans k7
  obtain ⟨r8, k8⟩ := linkedW (va := 1) (ve := 0) K7.flat (fun _ _ => rfl) (hn.later K7) (hs.later K7) (fun _ _ => rfl) e8
  refine ⟨?_, K7.trans k8⟩
  rw [load4 K0 F (by omega) (oP32 (by decide)), z, Nat.add_zero] at r1
  rw [load4 K1 F (by omega) (oP32 (by decide)), r1] at r2
  rw [Nat.add_zero, load4 K2 F (by have := sc.small; omega) sc.off, r2] at r3
  rw [r3] at r4
  rw [Nat.add_zero, load4 K4 F (by have := sb.small; omega) sb.off, r4] at r5
  rw [Nat.add_zero, load4 K5 F (by have := sv.small; omega) sv.off, r5] at r6
  rw [Nat.add_zero, load4 K6 F (by have := si.small; omega) si.off, r6] at r7
  rw [r7] at r8
  exact r8

/-! ## Whose digest a key is -/

/-- The first 32 bytes of the digest of a message. -/
def short32 (msg : List UInt8) : Dg :=
  let s := PanZk.Keccak.TurboShake50Slab.state (PanZk.Keccak.TurboShake50Slab.pad msg) (PanZk.Keccak.TurboShake50Slab.blocks msg.length)
  ⟨s 0, s 1, s 2, s 3⟩

/-- They are the first words of the digest that the circuits have. -/
theorem short32_words (msg : List UInt8) : (PanZk.Keccak.TurboShake50Slab.turbo50 msg).take 4 = (short32 msg).words := rfl

/-- What an account's key is when its legs are shown by proofs under the sealed key with this digest (`claim_run::book_vk`). -/
def bookKey (key : List UInt8) : Dg := short32 (Absorb.lenBytes "solana-squared.vk.book/v1".toUTF8.data.toList ++ Absorb.lenBytes key)

theorem heap_open {D l : Nat} (W : Whole g D l) (F : Flat g) : Absorb.Open_ g := fun k hk => by
  obtain ⟨n1, -, -, -, -, -, n7, -, -, n10, -⟩ := numbers
  obtain ⟨y, hy⟩ := W.heap
  obtain ⟨x, hx⟩ := load_below F (q := heap + 32760) (p := lanes + k) hy (by omega) (w := .b1) (by simp only [size]; omega) (.inr ⟨by omega, by omega⟩)
  have := (load_some F hx).1 0 (by decide)
  rwa [show UInt64.ofNat (lanes + k) + UInt64.ofNat 0 = .ofNat lanes + .ofNat k by rw [ofNat_add, ofNat_add]; rfl] at this

/-- **A digest of a name and one part goes to `gVk`.** -/
theorem named_one {label : String} {a : E} {P len : Nat} (fits : Absorb.textFits label = true) (F : Flat g) (o : Absorb.Open_ g) (ha : ∀ q, Keeps Absorb.frameWords g q → a.val q = some (.ofNat P)) (small : P + len < 2 ^ 60)
    (away : Off Absorb.frameWords P len) (h : (framedTo (lit gVk) label [(a, lit len)]).eval S statements (n + 1) d g = .ok g') :
    at4 g' gVk = short32 (Absorb.lenBytes label.toUTF8.data.toList ++ Absorb.lenBytes (bytesAt g (.ofNat P) len)) ∧ Keeps [(lanes, 520), (gVk, 32)] g g' := by
  obtain ⟨n1, n2, n3, n4, -⟩ := numbers
  obtain ⟨m3, h123, h4⟩ := Res.bind_ok h
  obtain ⟨m1, h1, h⟩ := all_ok h123
  obtain ⟨m2, h2, h3⟩ := all_ok h
  obtain ⟨T1, K1⟩ := Absorb.begin_ok (fs := statements) (fR := fRound) (fP := fPermute) (fA := fAbsorb) rfl rfl rfl F o fits h1
  have lp : (UInt64.ofNat P).toNat = P := lit_toNat (by omega)
  obtain ⟨T2, K2⟩ := Absorb.part_ok (fs := statements) (fR := fRound) (fP := fPermute) (fA := fAbsorb) (A := .ofNat P) (l := len) rfl rfl rfl K1.flat T1 (fun q k => ha q (K1.trans k)) (fun _ _ => rfl)
    (by rw [lp]; omega) (by rw [lp]; exact away) h2
  rw [K1.bytes (by rw [lp]; exact away) (by rw [lp]; omega)] at T2
  obtain ⟨L3, K3⟩ := Absorb.finish_ok (fs := statements) (fR := fRound) (fP := fPermute) rfl rfl K2.flat T2 h3
  have K := (K1.trans K2).trans (Absorb.hash_in_frame K3)
  have e : UInt64.ofNat gVk + off (.ofNat 0) = .ofNat gVk := ofNat_off _ (by decide)
  have eg : (UInt64.ofNat gVk).toNat = gVk := lit_toNat (by omega)
  obtain ⟨r, K4⟩ := give_ok (fs := statements) (g0 := g) (W := Absorb.frameWords) (out := lit gVk) (oo := 0) (O := .ofNat gVk) (by decide) (by rw [e, eg]; omega) (fun _ _ => rfl)
    (by rw [e, eg]; intro w hw; cases List.mem_singleton.1 hw; dsimp only; omega) K h4
  rw [e] at r; rw [e, eg] at K4
  refine ⟨?_, K4.mono fun w hw => by simpa [Absorb.frameWords, or_comm] using hw⟩
  show dgAt4 g' _ = _
  rw [r, L3 0 (by decide), L3 1 (by decide), L3 2 (by decide), L3 3 (by decide)]
  rfl

/-! ## The claim is chained -/

/-- **`holds` puts the claim under the account's digest, and counts it.** -/
theorem held_ok {C : Nat} {k0 : UInt64} (F : Flat g) (hC : input ≤ C ∧ C < 2 ^ 41) (gc : wd g gClaims = some (.ofNat C)) (cnt : wd g (C + hw hCount) = some k0) (h : holds.eval S statements (n + 1) d g = .ok g') :
    at4 g' (C + hw hClaims) = turbo (at4 g (C + hw hClaims)) (at4 g gChain) ∧ wd g' (C + hw hCount) = some (k0 + 1) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, -⟩ := numbers
  have c1 : hw hClaims = 192 := rfl
  have c2 : hw hCount = 224 := rfl
  obtain ⟨m1, h1, h2⟩ := all_ok h
  have e : ∀ {p k : Nat}, k < 32768 → UInt64.ofNat p + off (.ofNat k) = .ofNat (p + k) := fun hk => ofNat_off _ hk
  have lt : (UInt64.ofNat C + off (.ofNat (hw hClaims))).toNat = C + hw hClaims := by rw [e (by decide), lit_toNat (by omega)]
  have lg : (UInt64.ofNat gChain + off (.ofNat 0)).toNat = gChain := by rw [e (by decide), lit_toNat (by omega)]; rfl
  have cv : ∀ q, Keeps [(C + hw hClaims, 32), (lanes, 448)] g q → claims.val q = some (.ofNat C) := fun q k => by
    rw [show claims = at_ gClaims from rfl, at_val, k.wd F (by omega) (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega)]; exact gc
  obtain ⟨r, k⟩ := compress_ok (fs := statements) (fRound := fRound) (fPermute := fPermute) (out := claims) (a := claims) (b := lit gChain) (oo := hw hClaims) (oa := hw hClaims) (ob := 0) (O := .ofNat C) (A := .ofNat C)
    (B := .ofNat gChain) rfl rfl F (fun q k => cv q (by rw [lt] at k; exact k)) (fun q k => cv q (k.mono (by simp))) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by rw [lt]; omega) (by rw [lt]; omega) (by rw [lg]; omega)
    (by rw [lt]; intro w hw; cases List.mem_singleton.1 hw; dsimp only; omega) (by rw [lt]; intro w hw; cases List.mem_singleton.1 hw; dsimp only; omega)
    (by rw [lg]; intro w hw; cases List.mem_singleton.1 hw; dsimp only; omega) h1
  rw [lt] at k
  rw [e (by decide), e (by decide), Nat.add_zero] at r
  have h2 := Res.of_ok h2
  simp only [Option.bind_eq_some_iff] at h2
  obtain ⟨a, ha, v, hv, st⟩ := h2
  have ha : claims.val m1 = some a := ha
  rw [cv m1 (k.mono fun w hw => by simpa [or_comm] using hw)] at ha; cases ha
  rw [e (by decide)] at st
  have still : wd m1 (C + hw hCount) = some k0 := (k.wd F (by omega) fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega).trans cnt
  obtain ⟨x, y, e1, e2, rfl⟩ := E.bin_some hv
  cases e2
  have e1 : (claims.val m1).bind (fun a => m1.load .b8 (a + off (.ofNat (hw hCount)))) = some x := e1
  rw [cv m1 (k.mono fun w hw => by simpa [or_comm] using hw), Option.bind_some, e (by decide)] at e1
  cases (show some x = some k0 from e1.symm.trans still)
  have k2 := store_keeps k.flat st
  rw [lit_toNat (by omega)] at k2
  refine ⟨?_, store_load k.flat st⟩
  rw [← r]
  exact k2.dg4At k.flat (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only [size]; omega

/-! ## A leg shown by a proof -/

section
variable {g0 : GuestMem} {c D l : Nat} {A L : Nat → Nat}

theorem add_lit {q : GuestMem} {e : E} {P b : Nat} (h : e.val q = some (.ofNat P)) : (e + lit b).val q = some (.ofNat (P + b)) := by
  show (e.val q).bind (fun x => some (x + UInt64.ofNat b)) = _
  rw [h, Option.bind_some, ofNat_add]

/-- **What L1 has when it takes a proof's word for a leg**: the account at `a` is this program's, of a check that came to its end, under a sealed key whose digest the key `vk` is of; and the digest of the
statement that was proved is `d`. -/
structure ProofOf (g : GuestMem) (I : Dg) (a : Nat) (vk d : Dg) : Prop where
  own : (Acc.mk g a).own I
  tag : (Acc.mk g a).w 0 = some Settle.checkTag
  done : wd g (a + Settle.cw Settle.kPhase) = some (.ofNat Settle.kDone)
  key : vk = bookKey (bytesAt g (.ofNat (a + Settle.cw Settle.kKey)) 32)
  statement : at4 g (a + Settle.bw Settle.bPre) = d

/-- What the state has of a handler's own words after `opened`, for account 2 and the data. -/
def entered (o : Trail) : Bool :=
  Sym.look .b8 0 (dataAt - heap) o.at_.sym.cells = some (.ptr rData 0) && Sym.look .b8 0 (idAt - heap) o.at_.sym.cells = some (.ptr rProg 0) &&
  [countAt, lenAt, table + 16].all fun p => Sym.look .b8 0 (p - heap) o.at_.sym.cells = some (.old .b8 0 (p - heap))
theorem opened_enters : sweepsOf [0, 1] (fun _ => []) opened 400 (fun who o => sets (who 1 + 1) o && named (who 1 + 1) Settle.claimsTag o && entered o) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
/-- **`CLAIMS_PROVED` chains the leg that its data names, and only beside a proof of it.** The words of the data are the transaction, the account, its commitment after, what moves, the commitment before, the
key, the nonce and the slot; the ledger is the one that the account of claims was opened for. -/
theorem proved_says (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) (r : proved.eval S statements (n + 1) 1 g = .ok g') :
    c = 3 ∧ l = 201 ∧ (Acc.mk g (A 1)).own (progOf g D l) ∧ (Acc.mk g (A 1)).w 0 = some Settle.claimsTag ∧
    ∃ (d0 am d1 vn vs k0 : UInt64), wd g (D + 97) = some d0 ∧ wd g (D + 105) = some am ∧ wd g (D + 113) = some d1 ∧ wd g (D + 185) = some vn ∧ wd g (D + 193) = some vs ∧
    let blocks := legOf (at4 g (D + 1)) (at4 g (D + 33)) (at4 g (D + 65)) d0.toBitVec am.toBitVec d1.toBitVec (at4 g (D + 121)) (at4 g (D + 153)) (at4 g (A 1 + hw hInst)) vn.toBitVec vs.toBitVec
    ProofOf g (progOf g D l) (A 2) (at4 g (D + 153)) (chain turbo blocks) ∧
    at4 g' (A 1 + hw hClaims) = turbo (at4 g (A 1 + hw hClaims)) (chain turbo blocks) ∧ wd g (A 1 + hw hCount) = some k0 ∧ wd g' (A 1 + hw hCount) = some (k0 + 1) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := numbers
  obtain ⟨m1, r1, r2⟩ := Res.bind_ok r
  have two : 2 ≤ c := at_least (N := 2) B (by decide) rfl r1
  have lt : ∀ i ∈ [0, 1], i < c := by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
  obtain ⟨who, o, ε, q, says, eb, ex, e0, H, -, -⟩ := sweepsOf_ok T Y B (by decide) lt opened_enters r1
  simp only [Bool.and_eq_true] at says
  obtain ⟨⟨s1, s2⟩, s3⟩ := says
  obtain ⟨f1, f2, f3⟩ := q.first 1 (by decide)
  have p := placeIn (who := who) B e0 eb (lt _ f1) f1 f2
  obtain ⟨own, tg⟩ := named_ok W B H e0 eb p.lt s2
  have h0 : 0 ∈ regionsOf [0, 1] who := mem_regionsOf.2 (.inl rfl)
  obtain ⟨K, P, ts, k⟩ := found_ B W H h0 e0 p s1
  rw [← f3] at own tg K P
  have wk := B.walked
  have few := wk.few
  -- The handler's words.
  simp only [entered, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, and_true] at s3
  obtain ⟨⟨t1, t2⟩, t3, t4, t5⟩ := s3
  have atD : wd m1 dataAt = some (.ofNat D) := by
    have := heap_word W B.flat H h0 e0 (p := dataAt) (by decide) t1
    rw [this]; show some (UInt64.ofNat (ε.base rData + 0)) = _; rw [eb]; rfl
  have atI : wd m1 idAt = some (.ofNat (D + l)) := by
    have := heap_word W B.flat H h0 e0 (p := idAt) (by decide) t2
    rw [this]; show some (UInt64.ofNat (ε.base rProg + 0)) = _; rw [eb]; rfl
  have old_ : ∀ {p' : Nat}, heap ≤ p' ∧ p' + 8 ≤ heap + 32768 → Sym.look .b8 0 (p' - heap) o.at_.sym.cells = some (.old .b8 0 (p' - heap)) → ∀ {x}, wd g p' = some x → wd m1 p' = some x := fun {p'} hp hl {x} hx => by
    rw [heap_word W B.flat H h0 e0 hp hl]
    show some ((ε.g0.load .b8 (ε.at_ 0 (p' - heap))).getD 0) = _
    have e : ε.at_ 0 (p' - heap) = .ofNat p' := by
      show UInt64.ofNat (ε.base 0 + (p' - heap)) = _
      rw [H.lay.heap, show heap + (p' - heap) = p' by omega]
    rw [e, e0, show g.load .b8 (.ofNat p') = some x from hx]; rfl
  have ct := old_ (p' := countAt) (by decide) t3 wk.count
  have ln := old_ (p' := lenAt) (by decide) t4 wk.long
  -- Three accounts, and so much data.
  obtain ⟨m2, e1, q1⟩ := all_ok r2
  obtain ⟨h1, rfl⟩ := must_ok (n := n) (d := 1) e1
  obtain ⟨m3, e2, q2⟩ := all_ok q1
  obtain ⟨h2, rfl⟩ := must_ok (n := n) (d := 1) e2
  have c3 : c = 3 := by
    obtain ⟨x, a1, a2⟩ := eq_held h1
    rw [at_val, ct] at a1; cases a1
    have := congrArg UInt64.toNat (Option.some.inj a2)
    rw [lit_toNat (n := c) (by omega)] at this; exact this.symm
  have l3 : l = 201 := by
    obtain ⟨x, a1, a2⟩ := eq_held h2
    rw [show ixl = at_ lenAt from rfl, at_val, ln] at a1; cases a1
    have := congrArg UInt64.toNat (Option.some.inj a2)
    have mo := wk.most; simp only [maxLen] at mo
    rw [lit_toNat (n := l) (by omega)] at this; exact this.symm
  subst c3; subst l3
  have at2 : wd m3 (table + 16) = some (.ofNat (A 2)) := old_ (p' := table + 16) (by decide) t5 (wk.walk.table 2 (by decide))
  have z1 := B.small (i := 1) (by decide); have z2 := B.small (i := 2) (by decide)
  have da : aData = 88 := rfl
  have gr : growth = 10240 := rfl
  have loD := wk.low; have hiD := wk.high
  -- What is not in the heap is as it was.
  have inp : ∀ {a' : Nat}, input ≤ a' → a' < 2 ^ 41 → wd m3 a' = wd g a' := fun h1 h2 => k.wd B.flat (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
  have inp4 : ∀ {a' : Nat}, input ≤ a' → a' < 2 ^ 41 → at4 m3 a' = at4 g a' := fun h1 h2 => k.dg4At B.flat (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
  obtain ⟨m4, e3, q3⟩ := all_ok q2
  obtain ⟨-, rfl⟩ := must_ok (n := n) (d := 1) e3
  -- The check.
  obtain ⟨m5, e4, q4⟩ := all_ok q3
  have ckv : ∀ {q'}, wd q' (table + 16) = some (.ofNat (A 2)) → check.val q' = some (.ofNat (A 2)) := fun h => by rw [show check = at_ (table + 16) from rfl, at_val]; exact h
  have ldc : ∀ {q' : GuestMem} {o' : Nat}, wd q' (table + 16) = some (.ofNat (A 2)) → o' < 32768 → (w8 check o').val q' = wd q' (A 2 + o') := fun {q' o'} h ho => by
    show (check.val q').bind (fun a => q'.load .b8 (a + off (.ofNat o'))) = _
    rw [ckv h, Option.bind_some, ofNat_off _ ho]; rfl
  obtain ⟨u1, f1', fa⟩ := all_ok e4
  obtain ⟨eu1, ow⟩ := same_words (n := n) (d := 1) f1'
  subst eu1
  obtain ⟨u2, f2', fb⟩ := all_ok fa
  obtain ⟨-, rfl⟩ := must_ok (n := n) (d := 1) f2'
  obtain ⟨u3, f3', f4'⟩ := all_ok fb
  obtain ⟨ht, rfl⟩ := must_ok (n := n) (d := 1) f3'
  obtain ⟨hd', rfl⟩ := must_ok (n := n) (d := 1) f4'
  have ownC : (Acc.mk g (A 2)).own (progOf g D 201) := (own_iff W B (by decide)).2 fun j hj x hx y hy => by
    obtain ⟨z, a1, a2⟩ := ow j hj
    rw [ldc at2 (by simp only [aOwner]; omega), inp (by omega) (by simp only [aOwner]; omega)] at a1
    have a2 : ((at_ idAt).val m5).bind (fun a => m5.load .b8 (a + off (.ofNat (0 + 8 * j)))) = some z := a2
    rw [at_val, atI, Option.bind_some, ofNat_off _ (by omega), Nat.zero_add] at a2
    have a2 : wd m5 (D + 201 + 8 * j) = some z := a2
    rw [inp (by omega) (by omega)] at a2
    exact (Option.some.inj (hx.symm.trans a1)).trans (Option.some.inj (a2.symm.trans hy))
  have tagC : (Acc.mk g (A 2)).w 0 = some Settle.checkTag := by
    obtain ⟨x, a1, a2⟩ := eq_held ht
    cases a2
    rw [show ck 0 = w8 check (Settle.cw 0) from rfl, ldc at2 (by decide), inp (by omega) (by have : Settle.cw 0 = 88 := rfl; omega)] at a1; exact a1
  have doneC : wd g (A 2 + Settle.cw Settle.kPhase) = some (.ofNat Settle.kDone) := by
    obtain ⟨x, a1, a2⟩ := eq_held hd'
    cases a2
    rw [show ck Settle.kPhase = w8 check (Settle.cw Settle.kPhase) from rfl, ldc at2 (by decide), inp (by omega) (by have : Settle.cw Settle.kPhase = 160 := rfl; omega)] at a1; exact a1
  -- The leg's blocks.
  obtain ⟨m6, e5, q5⟩ := all_ok q4
  have F3 := K.flat
  have fixW : ∀ {p' : Nat} {v : UInt64}, wd m5 p' = some v → p' + 8 ≤ lanes → ∀ q', Keeps chainW m5 q' → wd q' p' = some v := fun hv hp q' k' => (k'.wd F3 (by omega) fun w hw => by
    simp only [chainW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega).trans hv
  have fixD : Fixed m5 ixd (.ofNat D) := fun q' k' => by rw [show ixd = at_ dataAt from rfl, at_val]; exact fixW atD (by omega) q' k'
  have fixDat : ∀ {o' : Nat}, o' < 2 ^ 30 → Fixed m5 (dat o') (.ofNat (D + o')) := fun _ q' k' => add_lit (fixD q' k')
  have offI : ∀ {a' n' : Nat}, input ≤ a' → Off chainW a' n' := fun h w hw => by
    simp only [chainW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega
  have fixLd : ∀ {o' p' : Nat} {x : UInt64}, o' < 2 ^ 30 → p' < 32768 → wd g (D + o' + p') = some x → Fixed m5 (w8 (dat o') p') x := fun {o' p' x} ho hp hx q' k' => by
    show ((dat o').val q').bind (fun a => q'.load .b8 (a + off (.ofNat p'))) = _
    rw [fixDat ho q' k', Option.bind_some, ofNat_off _ hp]
    exact (k'.wd F3 (by omega) (offI (by omega))).trans ((inp (by omega) (by omega)).trans hx)
  have there : ∀ {o' : Nat}, o' ≤ 193 → ∃ x, wd g (D + o') = some x := fun {o'} ho => by
    obtain ⟨y, hy⟩ := W.input
    exact load_below B.flat (q := D + 201 + 24) hy (by omega) (w := .b8) (by simp only [size]; omega) (.inl (by omega))
  obtain ⟨d0, x0⟩ := there (o' := 97) (by decide)
  obtain ⟨am, x1⟩ := there (o' := 105) (by decide)
  obtain ⟨d1, x2⟩ := there (o' := 113) (by decide)
  obtain ⟨vn, x3⟩ := there (o' := 185) (by decide)
  obtain ⟨vs, x4⟩ := there (o' := 193) (by decide)
  have fixG : Fixed m5 claims (.ofNat (A 1)) := fun q' k' => by
    rw [show claims = at_ gClaims from rfl, at_val]
    obtain ⟨v, hv, x, a1, a2, a3⟩ := K.slots (gClaims, .acc 0 0) (by decide +kernel)
    have : v = .ofNat (A 1) := UInt64.toNat_inj.mp (by rw [a3, lit_toNat (by omega)]; omega)
    subst this
    exact (k'.wd F3 (by omega) fun w hw => by simp only [chainW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega).trans hv
  have fixI : Fixed m5 (hp hInst) (.ofNat (A 1 + hw hInst)) := fun q' k' => add_lit (fixG q' k')
  have hI : hw hInst = 160 := rfl
  have fixAdd : ∀ {b' : Nat}, b' < 2 ^ 20 → Fixed m5 (dat 1 + lit b') (.ofNat (D + 1 + b')) := fun _ q' k' => add_lit (fixDat (by decide) q' k')
  obtain ⟨leg_, K6⟩ := leg_blocks (P := D + 1) (Pc := D + 1 + 64) (Pb := D + 1 + 120) (Pv := D + 1 + 152) (Pi := A 1 + hw hInst) F3 (by omega) (offI (by omega)) (fixDat (by decide)) (fixAdd (b' := 64) (by decide))
    (fixAdd (b' := 120) (by decide)) (fixAdd (b' := 152) (by decide)) fixI ⟨by omega, offI (by omega)⟩ ⟨by omega, offI (by omega)⟩ ⟨by omega, offI (by omega)⟩ ⟨by omega, offI (by omega)⟩
    (fixLd (by decide) (by decide) x0) (fixLd (by decide) (by decide) x1) (fixLd (by decide) (by decide) x2) (fixLd (by decide) (by decide) x3) (fixLd (by decide) (by decide) x4) e5
  rw [inp4 (by omega) (by omega), inp4 (by omega) (by omega), inp4 (by omega) (by omega), inp4 (by omega) (by omega), inp4 (by omega) (by omega), inp4 (by omega) (by omega)] at leg_
  -- It is the statement of the check.
  obtain ⟨m7, e6, q6⟩ := all_ok q5
  obtain ⟨e6', pre⟩ := same_words (n := n) (d := 1) e6
  subst e6'
  have at2' : wd m7 (table + 16) = some (.ofNat (A 2)) := fixW at2 (by omega) m7 K6
  have pr : Settle.bw Settle.bPre = 440 := rfl
  have stmt : at4 g (A 2 + Settle.bw Settle.bPre) = at4 m7 gChain := by
    have word_ : ∀ j, j < 4 → wd g (A 2 + Settle.bw Settle.bPre + 8 * j) = wd m7 (gChain + 8 * j) := fun j hj => by
      obtain ⟨x, a1, a2⟩ := pre j hj
      rw [ldc at2' (by omega)] at a1
      have a2 : m7.load .b8 (.ofNat gChain + off (.ofNat (0 + 8 * j))) = some x := a2
      rw [ofNat_off _ (by omega), Nat.zero_add] at a2
      have a1' : wd m7 (A 2 + Settle.bw Settle.bPre + 8 * j) = some x := by rw [Nat.add_assoc]; exact a1
      rw [K6.wd F3 (by omega) (offI (by omega)), inp (by omega) (by omega)] at a1'
      exact a1'.trans a2.symm
    have w0 := word_ 0 (by decide); have w1 := word_ 1 (by decide); have w2 := word_ 2 (by decide); have w3 := word_ 3 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl] at w0 w1 w2 w3
    rw [at4_wd, at4_wd, w0, w1, w2, w3]
  -- And the key is the one that the check was under.
  obtain ⟨m8, e7, q7⟩ := all_ok q6
  have fits : Absorb.textFits "solana-squared.vk.book/v1" = true := by decide +kernel
  have Op3 : Absorb.Open_ m7 := ((heap_open W B.flat).keeps k).keeps K6
  have kk : Settle.cw Settle.kKey = 128 := rfl
  obtain ⟨name_, K8⟩ := named_one (P := A 2 + Settle.cw Settle.kKey) (len := 32) fits K6.flat Op3 (fun q' k' =>
      add_lit (ckv ((k'.wd K6.flat (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega).trans at2')))
    (by omega) (fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega) e7
  have srcK : bytesAt m7 (.ofNat (A 2 + Settle.cw Settle.kKey)) 32 = bytesAt g (.ofNat (A 2 + Settle.cw Settle.kKey)) 32 := by
    have la : (UInt64.ofNat (A 2 + Settle.cw Settle.kKey)).toNat = A 2 + Settle.cw Settle.kKey := lit_toNat (by omega)
    rw [K6.bytes (by rw [la]; exact offI (by omega)) (by rw [la]; omega), k.bytes (by rw [la]; intro w hw; cases List.mem_singleton.1 hw; dsimp only; omega) (by rw [la]; omega)]
  rw [srcK] at name_
  obtain ⟨m9, e8, q8⟩ := all_ok q7
  obtain ⟨e8', ks⟩ := same_words (n := n) (d := 1) e8
  subst e8'
  have inp8 : ∀ {a' : Nat}, input ≤ a' → a' < 2 ^ 41 → wd m9 a' = wd g a' := fun h1 h2 =>
    (K8.wd K6.flat (by omega) fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega).trans ((K6.wd F3 (by omega) (offI h1)).trans (inp h1 h2))
  have keep8 : ∀ {p' : Nat} {v : UInt64}, wd m5 p' = some v → p' + 8 ≤ lanes → wd m9 p' = some v := fun hv hp =>
    (K8.wd K6.flat (by omega) fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega).trans (fixW hv hp m7 K6)
  have keyC : at4 g (D + 153) = bookKey (bytesAt g (.ofNat (A 2 + Settle.cw Settle.kKey)) 32) := by
    refine Eq.trans ?_ name_
    have word_ : ∀ j, j < 4 → wd g (D + 153 + 8 * j) = wd m9 (gVk + 8 * j) := fun j hj => by
      obtain ⟨x, a1, a2⟩ := ks j hj
      have a1 : m9.load .b8 (.ofNat gVk + off (.ofNat (0 + 8 * j))) = some x := a1
      rw [ofNat_off _ (by omega), Nat.zero_add] at a1
      have a2 : ((dat 1).val m9).bind (fun a => m9.load .b8 (a + off (.ofNat (152 + 8 * j)))) = some x := a2
      have dv : (dat 1).val m9 = some (.ofNat (D + 1)) := add_lit (by rw [show ixd = at_ dataAt from rfl, at_val]; exact keep8 atD (by omega))
      rw [dv, Option.bind_some, ofNat_off _ (by omega)] at a2
      have a2 : wd m9 (D + 1 + (152 + 8 * j)) = some x := a2
      rw [inp8 (by omega) (by omega)] at a2
      rw [show D + 153 + 8 * j = D + 1 + (152 + 8 * j) by omega]; exact a2.trans a1.symm
    have w0 := word_ 0 (by decide); have w1 := word_ 1 (by decide); have w2 := word_ 2 (by decide); have w3 := word_ 3 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl] at w0 w1 w2 w3
    rw [at4_wd, at4_wd, w0, w1, w2, w3]
  -- One more that somebody chose, and the claim.
  obtain ⟨m10, e9, e10⟩ := all_ok q8
  have gc9 : wd m9 gClaims = some (.ofNat (A 1)) := by
    have := fixG m7 K6
    rw [show claims = at_ gClaims from rfl, at_val] at this
    exact (K8.wd K6.flat (by omega) fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega).trans this
  have K9 : Keeps [(A 1 + hw hForeign, 8)] m9 m10 := by
    have e9 := Res.of_ok e9
    simp only [Option.bind_eq_some_iff] at e9
    obtain ⟨a', ha, v, -, st⟩ := e9
    have ha : claims.val m9 = some a' := ha
    rw [show claims = at_ gClaims from rfl, at_val, gc9] at ha; cases ha
    rw [ofNat_off _ (by decide)] at st
    have k9 := store_keeps K8.flat st
    rwa [lit_toNat (by have : hw hForeign = 240 := rfl; omega)] at k9
  have hF : hw hForeign = 240 := rfl
  have hC : hw hClaims = 192 := rfl
  have hN : hw hCount = 224 := rfl
  obtain ⟨k0, y0⟩ := W.there B (i := 1) (by decide) (o := hw hCount) (by decide)
  have far9 : ∀ {a' n' : Nat}, a' + n' ≤ A 1 + 240 → Off [(A 1 + hw hForeign, 8)] a' n' := fun h w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
  obtain ⟨out1, out2⟩ := held_ok (C := A 1) (k0 := k0) K9.flat ⟨by omega, by omega⟩ ((K9.wd K8.flat (by omega) (far9 (by omega))).trans gc9)
    ((K9.wd K8.flat (by omega) (far9 (by omega))).trans ((inp8 (by omega) (by omega)).trans y0)) e10
  have ch10 : at4 m10 gChain = at4 m7 gChain := by
    refine (K9.dg4At K8.flat (by omega) (far9 (by omega))).trans (K8.dg4At K6.flat (by omega) fun w hw => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> dsimp only <;> omega
  have cl10 : at4 m10 (A 1 + hw hClaims) = at4 g (A 1 + hw hClaims) := by
    refine (K9.dg4At K8.flat (by omega) (far9 (by omega))).trans ?_
    have w_ : ∀ {j'}, j' ≤ 24 → wd m9 (A 1 + hw hClaims + j') = wd g (A 1 + hw hClaims + j') := fun h => inp8 (by omega) (by omega)
    have w0 := w_ (j' := 0) (by decide)
    rw [Nat.add_zero] at w0
    show at4 m9 _ = at4 g _
    rw [at4_wd m9, at4_wd g, w0, w_ (j' := 8) (by decide), w_ (j' := 16) (by decide), w_ (j' := 24) (by decide)]
  rw [cl10, ch10, leg_] at out1
  refine ⟨rfl, rfl, own, tg, d0, am, d1, vn, vs, k0, x0, x1, x2, x3, x4, ⟨ownC, tagC, doneC, keyC, stmt.trans leg_⟩, out1, y0, out2⟩

/-- **A run of `CLAIMS_PROVED` establishes what `L1Claims.Call.finds` finds.** For whatever `N` L1 computes, if `N.proves` holds of a key and a digest wherever there is such a proof, the call finds the
claim of a leg, and the account's digest is the chain with that claim: the next step of `established`. -/
theorem proved_finds (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l) {M : Type} {N : Native M} (has : ∀ a vk d', ProofOf g (progOf g D l) a vk d' → N.proves vk d' = true)
    (r : proved.eval S statements (n + 1) 1 g = .ok g') :
    c = 3 ∧ l = 201 ∧ (Acc.mk g (A 1)).own (progOf g D l) ∧ (Acc.mk g (A 1)).w 0 = some Settle.claimsTag ∧
    ∃ d0 am d1 vn vs k0 : UInt64,
      wd g (D + 97) = some d0 ∧ wd g (D + 105) = some am ∧ wd g (D + 113) = some d1 ∧
      wd g (D + 185) = some vn ∧ wd g (D + 193) = some vs ∧
      wd g (A 1 + hw hCount) = some k0 ∧ wd g' (A 1 + hw hCount) = some (k0 + 1) ∧
      let tx := at4 g (D + 1)
      let key := at4 g (D + 33)
      let com := at4 g (D + 65)
      let before := at4 g (D + 121)
      let vk := at4 g (D + 153)
      let inst := at4 g (A 1 + hw hInst)
      let call : Call M := .provenLeg tx key com d0.toBitVec am.toBitVec d1.toBitVec before vk vn.toBitVec vs.toBitVec
      ProofOf g (progOf g D l) (A 2) vk (chain turbo (legOf tx key com d0.toBitVec am.toBitVec d1.toBitVec before vk inst vn.toBitVec vs.toBitVec)) ∧
      call.finds turbo N inst = some (.leg tx key com d0.toBitVec am.toBitVec d1.toBitVec before vk vn.toBitVec vs.toBitVec .proof) ∧
      established turbo N inst (at4 g (A 1 + hw hClaims)) [call] = some (at4 g' (A 1 + hw hClaims)) := by
  obtain ⟨hc, hl, own, tagC, d0, am, d1, vn, vs, k0, h0, ha, h1, hn, hs, P, out, cnt, cnt'⟩ := proved_says T Y B W r
  have ok := has _ _ _ P
  have f : (Call.provenLeg (M := M) (at4 g (D + 1)) (at4 g (D + 33)) (at4 g (D + 65)) d0.toBitVec am.toBitVec d1.toBitVec (at4 g (D + 121)) (at4 g (D + 153)) vn.toBitVec vs.toBitVec).finds turbo N (at4 g (A 1 + hw hInst)) =
      some (.leg _ _ _ _ _ _ _ _ _ _ .proof) := ite_eq_left ok
  refine ⟨hc, hl, own, tagC, d0, am, d1, vn, vs, k0, h0, ha, h1, hn, hs, cnt, cnt', P, f, ?_⟩
  simp only [established, f, Option.bind_eq_bind, Option.bind_some]
  rw [out]; rfl

/-- The nonce decoded by a proof call cannot be replaced in the discharge. -/
#tooth tooth_proven_leg_nonce :
    ∀ {M : Type} {N : Native M} {tx key com before vk inst : Dg} {d0 am d1 nonce slot forged : Word},
    forged ≠ nonce →
    (Call.provenLeg tx key com d0 am d1 before vk nonce slot).finds turbo N inst ≠
      some (.leg tx key com d0 am d1 before vk forged slot .proof) := by
  intro M N tx key com before vk inst d0 am d1 nonce slot forged ne
  change (if N.proves vk (chain turbo (legOf tx key com d0 am d1 before vk inst nonce slot)) = true then
      some (Discharge.leg tx key com d0 am d1 before vk nonce slot (Seen.proof (M := M))) else none) ≠ _
  split
  · intro h
    cases h
    exact ne rfl
  · intro h
    cases h

end

end
#assert_std_axioms noAccountsCheck_iff noAccountsCheck_at tooth_no_accounts_on_active_instance leg_blocks named_one held_ok proved_says proved_finds tooth_proven_leg_nonce
end SolanaLift.Shown
