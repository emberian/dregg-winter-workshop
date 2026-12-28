-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CheckKeys
import SolanaLift.Vault.CheckTake

namespace SolanaLift.Vault.Settle
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing Life SealedQueue
open SolanaLift.Vault.Stakers (Low in_load in_dg in_word later later_low to_later sum_ld dg_same val2 toNat_sub)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared.Book (Dg ChainIn chain chainFrom inBlocks outBlocks)
open SolanaLift.SolanaSquared.Whole (atIns atOuts atInstance)

set_option autoImplicit false

set_option maxRecDepth 6000

theorem _root_.SolanaLift.Vault.Keeps.wd_some {W : List (Nat × Nat)} {m m' : GuestMem} (K : Keeps W m m') (F : Flat m)
    {p : Nat} {x : UInt64} (hx : wd m p = some x) : ∃ y, wd m' p = some y :=
  ⟨_, load_word K.flat fun i hi => by rw [K.rd]; exact (load_some F hx).1 i hi⟩

theorem dgAt4_eq_dgOf {g : GuestMem} (F : Flat g) {p : Nat} (_hp : p + 32 < 2 ^ 42)
    (hr : ∀ i, i < 4 → ∃ x, wd g (p + 8 * i) = some x) :
    dgAt4 g (.ofNat p) = dgOf g (.ofNat p) := by
  have ch : ∀ i, ∃ x, i < 4 → wd g (p + 8 * i) = some x := fun i => by
    by_cases q : i < 4
    · obtain ⟨x, hx⟩ := hr i q; exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun z => absurd z q⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice ch
  rw [dgAt4_wd, dgOf_load F fun i hi => by rw [← UInt64.ofNat_add]; exact hf i hi]
  have h0 := hf 0 (by decide); have h1 := hf 1 (by decide)
  have h2 := hf 2 (by decide); have h3 := hf 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]; rfl

/-- `zero 18 (lit p) 32` writes 18 zero bytes at `p + 32 .. p + 50`. -/
theorem zero18_at {S : Runtime} {fs : List Stm} {n d p : Nat} {m m' : GuestMem}
    (F : Flat m) (hp : p + 50 < 2 ^ 41)
    (h : (zero 18 (lit p) 32).eval S fs (n + 1) d m = .ok m') :
    Keeps [(p + 32, 18)] m m' ∧ bytesAt m' (.ofNat (p + 32)) 18 = List.replicate 18 0 := by
  have heq : zero 18 (lit p) 32 =
      .all [.st .b8 (lit p) 32 0, .st .b8 (lit p) 40 0, .st .b2 (lit p) 48 0] := rfl
  rw [heq] at h
  obtain ⟨m1, h1, h⟩ := Res.bind_ok h
  obtain ⟨m2, h2, h3⟩ := Res.bind_ok h
  obtain ⟨_, v1, w1, K1⟩ := put_ok F h1; cases v1
  rw [off_nat (by decide), ofNat_add] at w1 K1
  rw [lit_toNat (by omega)] at K1
  obtain ⟨_, v2, w2, K2⟩ := put_ok K1.flat h2; cases v2
  rw [off_nat (by decide), ofNat_add] at w2 K2
  rw [lit_toNat (by omega)] at K2
  have h3' := Res.of_ok h3
  change m2.store .b2 (UInt64.ofNat p + off (.ofNat 48)) 0 = some m' at h3'
  rw [ofNat_off _ (by decide)] at h3'
  have K3 := store_keeps K2.flat h3'
  change Keeps [(_, 2)] m2 m' at K3
  have w3 : m'.load .b2 (.ofNat (p + 48)) = some 0 := store_load_low K2.flat h3'
  rw [lit_toNat (by omega)] at K3
  have widen18 : ∀ {o k : Nat} {x y : GuestMem}, 32 ≤ o ∧ o + k ≤ 50 → Keeps [(p + o, k)] x y → Keeps [(p + 32, 18)] x y :=
    fun ho K => K.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨(p + 32, 18), List.mem_singleton_self _, by omega, by omega⟩
  have K13 : Keeps [(p + 32, 18)] m m' :=
    ((widen18 (by decide) K1).trans (widen18 (by decide) K2)).trans (widen18 (by decide) K3)
  refine ⟨K13, ?_⟩
  have b1 : wd m' (p + 32) = some 0 :=
    (K3.wd K2.flat (by omega) (fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega)).trans
      ((K2.wd K1.flat (by omega) (fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega)).trans w1)
  have b2 : wd m' (p + 40) = some 0 :=
    (K3.wd K2.flat (by omega) (fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega)).trans w2
  have hb3 : bytesAt m' (.ofNat (p + 48)) 2 = [0, 0] := by
    have hld := (load_some K3.flat w3).2
    have go (x y : UInt8) (h : (x.toUInt16 ||| y.toUInt16 <<< 8).toUInt64 = 0) : x = 0 ∧ y = 0 := by
      have h0 : (x.toUInt16 ||| y.toUInt16 <<< 8) = 0 := UInt16.toNat_inj.mp (by
        simpa using congrArg UInt64.toNat h)
      obtain ⟨h1,h2⟩ := UInt16.or_eq_zero_iff.mp h0
      exact ⟨(by decide +kernel : ∀ b : UInt8, b.toUInt16 = 0 → b = 0) x h1,
        (by decide +kernel : ∀ b : UInt8, b.toUInt16 <<< 8 = 0 → b = 0) y h2⟩
    let a := UInt64.ofNat (p + 48)
    obtain ⟨x,y⟩ := go ((memOf m').byte a) ((memOf m').byte (a+1)) hld.symm
    change [(memOf m').byte (a+0), (memOf m').byte (a+1)] = _
    rw [UInt64.add_zero, x,y]
  rw [show (18 : Nat) = 16 + 2 from rfl, bytes_add, ofNat_add, show p + 32 + 16 = p + 48 from rfl, hb3,
    show (16 : Nat) = 8 + 8 from rfl, bytes_add, ofNat_add, bytes_word, bytes_word, wAt_load K3.flat b1,
    show p + 32 + 8 = p + 40 from rfl, wAt_load K3.flat b2]
  rfl

section FlowsCheckProof

variable {S : Runtime} {K : List UInt8 → Nat → UInt64} {g0 g m m' g' : GuestMem}
  {c D l n d : Nat} {A L : Nat → Nat}

/-- Pieces preserved across the entire `flows` loop (excludes `yAt`/`yLeft`, which advance each step). -/
def flowsNoAtZ : List Piece :=
  [((false, yCheck), 8), ((false, yKind), 8),
   ((true, 80), 8), ((true, cw kKey), 32), ((true, cw kPhase), 8), ((true, bw 0), 256),
   ((true, bw bVault), 40), ((true, bw bBegun), 8)]

def flowsKeepZ : List Piece :=
  ((false, yAt), 8) :: ((false, yLeft), 8) :: flowsNoAtZ

def flowsExitZ : List Piece :=
  flowsKeepZ ++ [((true, bw bInbox), 40), ((true, bw bTold), 64)]

def flowsEntryZ : List Piece :=
  flowsKeepZ ++ [((true, bw (bTold + 4)), 32)]

/-- The exit writes a frontier slot selected at run time. The bound
checked just before the copy keeps all nine choices off the statement. -/
theorem exit_preserved (T : Tidy S) {a : Nat} (F : Flat m)
    (ha : input ≤ a ∧ a < 2^41) (hy : wd m yCheck = some (.ofNat a))
    (h : exitPart.eval S statements (n+1) d m = .ok m') : Past flowsExitZ a m m' := by
  have cf : bw bFrontier = 824 := rfl
  have r := Runs.list (Runs.one h)
  obtain ⟨u7, pre, r⟩ := Runs.cut (a := exitPart.list.take 8) (b := exitPart.list.drop 8) r
  obtain ⟨P7, _⟩ := runs_past (ks := ks0) (Z := flowsExitZ) T ha (by decide +kernel) F (ks0_holds hy) pre
  have y7 := (P7.low F (o := yCheck) (n := 8) (p := yCheck) (by decide) (by decide)).trans hy
  obtain ⟨_, _, _, e8, r⟩ := Runs.cons (b := must 423 (Kit.le (at_ yI) 8)) (k := exitPart.list.drop 9) r
  rw [(must_ok e8).2] at r
  obtain ⟨x,y,hx,hy,le⟩ := le_held (must_ok e8).1
  cases hy
  let t := x.toNat
  have t8 : t ≤ 8 := le
  have level : wd u7 yI = some (.ofNat t) := by
    rw [at_val] at hx
    simpa [t] using hx
  obtain ⟨_, _, u9, e9, r⟩ := Runs.cons (b := copy 32 (frontE (at_ yI)) (lit yNode)) (k := exitPart.list.drop 10) r
  have far : ∀ {b k p' : Nat}, input ≤ b → p' + 8 ≤ input → Off [(b, k)] p' 8 := fun hb hp w hw => by
    cases List.mem_singleton.1 hw; exact .inl (Nat.le_trans hp hb)
  obtain ⟨_, k9⟩ := copy_dg (b := a + (bw bFrontier + 32 * t)) P7.flat
    (Nat.le_trans (by decide : yNode + 32 ≤ input) (by omega)) (by omega)
    (fun q k => front_val t8 ((k.wd P7.flat (by decide) (far (by omega) (by decide))).trans y7)
      ((k.wd P7.flat (by decide) (far (by omega) (by decide))).trans level)) e9
  have y9 : wd u9 yCheck = some (.ofNat a) := (k9.wd P7.flat (by decide) (far (by omega) (by decide))).trans y7
  have P9 : Past flowsExitZ a u7 u9 := past_of ha (W := [((true, bw bFrontier + 32 * t), 32)]) k9 (by
    have guards9 : ∀ j : Nat, j ≤ 8 → guards flowsExitZ [((true, bw bFrontier + 32 * j), 32)] = true := by
      intro j le; rcases nine le with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exact guards9 t t8)
  obtain ⟨tail_, _⟩ := runs_past (ks := ks0) (Z := flowsExitZ) T ha (by decide +kernel) k9.flat (ks0_holds y9) r
  exact (P7.trans P9).trans tail_

theorem flow_link_ok (T : Tidy S) (H : Hashes S K) {a p idx : Nat}
    {prev : Dg} (F : Flat m) (ha : input ≤ a ∧ a < 2 ^ 41) (hp : a + checkEnd ≤ p ∧ p + 80 < 2 ^ 41)
    (hy : wd m yCheck = some (.ofNat a)) (hf : wd m yAt = some (.ofNat p))
    (hch : dgOf m (.ofNat (a + bw bChain)) = prev)
    (hib : wd m (a + bw bInbox) = some (.ofNat idx))
    (hTo : bytesAt m (.ofNat yTo) 50 = dgB (dgOf m (.ofNat p)) ++ List.replicate 18 0)
    (h : (link (check + lit (bw bChain)) (check + lit (bw bChain)) (check + lit (bw bInbox))
      (at_ yAt + 32) (lit yTo) (at_ yAt + 40) (at_ yAt + 48)).eval S statements (n + 1) d m = .ok m') :
    dgOf m' (.ofNat (a + bw bChain)) = linkDg K prev idx (exitToCrossing (exitAt m p)) ∧
      Keeps [(nameAt 0, 8), (slices, 192), (a + bw bChain, 32)] m m' := by
  have i0 : input = 17179869184 := rfl
  have ce : checkEnd = 1160 := rfl
  have cb : bw bChain = 712 := rfl
  have ci : bw bInbox = 704 := rfl
  obtain ⟨m1, h1, h2⟩ := Res.bind_ok h
  obtain ⟨_, hv1, wn1, K1⟩ := put_word (by decide) F h1; cases hv1
  obtain ⟨u, h2a, h2b⟩ := Res.bind_ok h2
  have hck : ∀ q, Keeps [(slices, 192)] m1 q → check.val q = some (.ofNat a) := fun q kq => by
    rw [show check = at_ yCheck from rfl, at_val, kq.wd K1.flat (by decide) (by decide),
      K1.wd F (by decide) (by decide)]; exact hy
  have hfk : ∀ q, Keeps [(slices, 192)] m1 q → (at_ yAt).val q = some (.ofNat p) := fun q kq => by
    rw [at_val, kq.wd K1.flat (by decide) (by decide), K1.wd F (by decide) (by decide)]; exact hf
  obtain ⟨ks, ws, -⟩ := slices_ok [(lit (nameAt 0), 8), (check + lit (bw bChain), 32), (check + lit (bw bInbox), 8), (at_ yAt + 32, 8), (lit yTo, 50), (at_ yAt + 40, 8), (at_ yAt + 48, 32)] 0
    [(.ofNat (nameAt 0), 8), (.ofNat (a + bw bChain), 32), (.ofNat (a + bw bInbox), 8),
     (.ofNat (p + 32), 8), (.ofNat yTo, 50), (.ofNat (p + 40), 8), (.ofNat (p + 48), 32)] rfl (by simp)
    (fun j x y hx hy' q kq => by
      match j, hx, hy' with
      | 0, hx, hy' => cases hx; cases hy'; exact ⟨rfl, rfl⟩
      | 1, hx, hy' => cases hx; cases hy'; exact ⟨add_lit _ (hck q kq), rfl⟩
      | 2, hx, hy' => cases hx; cases hy'; exact ⟨add_lit _ (hck q kq), rfl⟩
      | 3, hx, hy' => cases hx; cases hy'; exact ⟨add_lit _ (hfk q kq), rfl⟩
      | 4, hx, hy' => cases hx; cases hy'; exact ⟨rfl, rfl⟩
      | 5, hx, hy' => cases hx; cases hy'; exact ⟨add_lit _ (hfk q kq), rfl⟩
      | 6, hx, hy' => cases hx; cases hy'; exact ⟨add_lit _ (hfk q kq), rfl⟩
      | j + 7, hx, hy' => simp at hx) m1 u (.refl K1.flat) h2a
  have h2b' := Res.of_ok h2b
  have hout : (check + lit (bw bChain) : E).val u = some (.ofNat (a + bw bChain)) := add_lit _ (hck u ks)
  have args : vals u [lit slices, lit 7, check + lit (bw bChain)] =
      some [.ofNat slices, .ofNat 7, .ofNat (a + bw bChain)] := by
    simp only [vals, hout, Option.map_some, Option.bind_some]
    rfl
  change ((vals u [lit slices, lit 7, check + lit (bw bChain)]).bind fun vs =>
    (S sysKeccak vs u).bind fun (r,g') => if r = 0 then some g' else none) = some m' at h2b'
  rw [args, Option.bind_some, Option.bind_eq_some_iff] at h2b'
  obtain ⟨⟨rc, g2⟩, hsys, h2b'⟩ := h2b'
  dsimp only at h2b'
  split at h2b'
  · injection h2b' with eq; subst g2
    have ksys := T sysKeccak [.ofNat slices, .ofNat 7, .ofNat (a + bw bChain)] [(2, 32)] u rc m' ks.flat rfl hsys
    have ksys' : Keeps [(a + bw bChain, 32)] u m' := by
      change Keeps [((UInt64.ofNat (a + bw bChain)).toNat, 32)] u m' at ksys
      rw [lit_toNat (by omega : a + bw bChain < 2 ^ 64)] at ksys
      exact ksys
    have hdig := H u m' (.ofNat slices) (.ofNat (a + bw bChain)) rc
      [(.ofNat (nameAt 0), 8), (.ofNat (a + bw bChain), 32), (.ofNat (a + bw bInbox), 8),
       (.ofNat (p + 32), 8), (.ofNat yTo, 50), (.ofNat (p + 40), 8), (.ofNat (p + 48), 32)]
      ks.flat (fun j x hx => by simpa using ws j x hx) hsys
    have hK1s : Keeps [(nameAt 0, 8), (slices, 192)] m u := (K1.mono (by simp)).trans (ks.mono (by simp))
    have far : ∀ {q k : Nat}, input ≤ q → Off [(nameAt 0, 8), (slices, 192)] q k := fun hq w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact .inr (Nat.le_trans (by decide : _ ≤ input) hq)
    have hres : dgOf m' (.ofNat (a + bw bChain)) = linkDg K prev idx (exitToCrossing (exitAt m p)) := by
      rw [dgOf_load ksys'.flat hdig]
      unfold linkDg K4 linkBytes
      congr 1; funext j; congr 1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show (8 : UInt64).toNat = 8 from rfl, show (32 : UInt64).toNat = 32 from rfl,
        show (50 : UInt64).toNat = 50 from rfl,
        bytes_word, wAt_load ks.flat ((ks.wd K1.flat (by decide) (by decide)).trans wn1),
        bytes_dg, hK1s.dg (by rw [lit_toNat (by omega)]; exact far (by omega)) (by rw [lit_toNat (by omega)]; omega), hch,
        bytes_word, Keeps.word_at hK1s (by omega) (far (by omega)), wAt_load F hib,
        bytes_word, Keeps.word_at hK1s (by omega) (far (by omega)),
        hK1s.bytes (by rw [lit_toNat (by decide)]; decide) (by rw [lit_toNat (by decide)]; decide), hTo,
        bytes_word, Keeps.word_at hK1s (by omega) (far (by omega)),
        bytes_dg, hK1s.dg (by rw [lit_toNat (by omega)]; exact far (by omega)) (by rw [lit_toNat (by omega)]; omega)]
      simp only [exitToCrossing, exitAt, UInt64.ofBitVec_toBitVec, List.append_assoc]; rfl
    exact ⟨hres, (hK1s.mono (by simp)).trans (ksys'.mono (by simp))⟩
  · cases h2b'

theorem flow_compress_ok {a p kind : Nat} (F : Flat m)
    (ha : input ≤ a ∧ a < 2 ^ 41) (hp : a + checkEnd ≤ p ∧ p + 80 < 2 ^ 41)
    (hkind : kind = 1 ∨ kind = 2)
    (hy : wd m yCheck = some (.ofNat a)) (hf : wd m yAt = some (.ofNat p))
    (hk : wd m yKind = some (.ofNat kind))
    (hrT : ∀ i, i < 4 → ∃ x, wd m (a + (bw bTold + 32 * (kind - 1)) + 8 * i) = some x)
    (hrP0 : ∀ i, i < 4 → ∃ x, wd m (p + 8 * i) = some x)
    (hrP48 : ∀ i, i < 4 → ∃ x, wd m (p + 48 + 8 * i) = some x)
    (h : Runs S statements [
      compress fPermute (lit yNode) (check + lit (bw bTold) + .bin .lsh (at_ yKind - 1) 5) (at_ yAt),
      compress fPermute (lit yNode) (lit yNode) (at_ yAt) 0 0 48,
      put yBlock (at_ yKind), put (yBlock + 8) (w8 (at_ yAt) 32), put (yBlock + 16) (w8 (at_ yAt) 40), put (yBlock + 24) 0,
      compress fPermute (check + lit (bw bTold) + .bin .lsh (at_ yKind - 1) 5) (lit yNode) (lit yBlock)] m m') :
    let off := bw bTold + 32 * (kind - 1)
    dgOf m' (.ofNat (a + off)) =
      turbo (turbo (turbo (dgOf m (.ofNat (a + off))) (exitAt m p).to) (exitAt m p).what)
        ⟨BitVec.ofNat 64 kind, (exitAt m p).n.toBitVec, (exitAt m p).kind.toBitVec, 0#64⟩ ∧
      Keeps [(lanes, 448), (yNode, 32), (yBlock, 32), (a + off, 32)] m m' := by
  have i0 : input = 17179869184 := rfl
  have ce : checkEnd = 1160 := rfl
  have ct : bw bTold = 744 := rfl
  let off := bw bTold + 32 * (kind - 1)
  have bound : off ≤ 776 := by unfold off; omega
  have htold_val' : ∀ {u : GuestMem}, wd u yCheck = some (.ofNat a) → wd u yKind = some (.ofNat kind) →
      (check + lit (bw bTold) + .bin .lsh (at_ yKind - 1) 5 : E).val u = some (.ofNat (a + off)) := fun {u} hu1 hu2 => by
    have hsh : (UInt64.ofNat kind - 1) <<< ((5 : UInt64) &&& 63) = .ofNat (32 * (kind - 1)) := by
      rcases hkind with rfl | rfl <;> decide
    show ((((at_ yCheck).val u).bind fun x => some (x + .ofNat (bw bTold))).bind fun x =>
      ((((at_ yKind).val u).bind fun y => some (y - 1)).bind fun y => some (y <<< ((5 : UInt64) &&& 63))).map (x + ·)) = _
    rw [at_val, at_val, hu1, hu2]
    simp only [Option.bind_some, Option.map_some, hsh, ofNat_add, Nat.add_assoc, off]
  obtain ⟨_, _, m1, h1, h⟩ := Runs.cons h
  obtain ⟨_, _, m2, h2, h⟩ := Runs.cons h
  obtain ⟨_, _, m3, h3, h⟩ := Runs.cons h
  obtain ⟨_, _, m4, h4, h⟩ := Runs.cons h
  obtain ⟨_, _, m5, h5, h⟩ := Runs.cons h
  obtain ⟨_, _, m6, h6, h⟩ := Runs.cons h
  obtain ⟨_, _, h7⟩ := Runs.single h
  have hfr : statements[fRound]? = some roundF := rfl
  have hfp : statements[fPermute]? = some (permuteF fRound) := rfl
  have offL : ∀ {q k : Nat}, input ≤ q → Off [(lanes, 448)] q k := fun hq w hw => by
    cases List.mem_singleton.1 hw; exact .inr (Nat.le_trans (by decide : _ ≤ input) hq)
  obtain ⟨c1, K1⟩ := compress_ok hfr hfp F (O := .ofNat yNode) (A := .ofNat (a + off)) (B := .ofNat p)
    (oo := 0) (oa := 0) (ob := 0) (fun _ _ => rfl)
    (fun q kq => htold_val' ((kq.wd F (by decide) (by decide)).trans hy) ((kq.wd F (by decide) (by decide)).trans hk))
    (fun q kq => (at_val q yAt).trans ((kq.wd F (by decide) (by decide)).trans hf))
    (by decide) (by decide) (by decide) (by decide)
    (by rw [off_nat (by decide), ofNat_add, lit_toNat (by omega)]; omega)
    (by rw [off_nat (by decide), ofNat_add, lit_toNat (by omega)]; omega)
    (by decide) (by rw [off_nat (by decide), ofNat_add, lit_toNat (by omega)]; exact offL (by omega))
    (by rw [off_nat (by decide), ofNat_add, lit_toNat (by omega)]; exact offL (by omega)) h1
  rw [show SolanaLift.Asm.off (.ofNat 0) = 0 from by decide, UInt64.add_zero] at c1 K1
  have hf1 : wd m1 yAt = some (.ofNat p) := (K1.wd F (by decide) (by decide)).trans hf
  obtain ⟨c2, K2⟩ := compress_ok hfr hfp K1.flat (O := .ofNat yNode) (A := .ofNat yNode) (B := .ofNat p)
    (oo := 0) (oa := 0) (ob := 48) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun q kq => (at_val q yAt).trans ((kq.wd K1.flat (by decide) (by decide)).trans hf1))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [off_nat (by decide), ofNat_add, lit_toNat (by omega)]; omega)
    (by decide) (by decide) (by rw [off_nat (by decide), ofNat_add, lit_toNat (by omega)]; exact offL (by omega)) h2
  rw [show SolanaLift.Asm.off (.ofNat 0) = 0 from by decide, UInt64.add_zero] at c2 K2
  rw [off_nat (by decide), ofNat_add] at c2
  have K12 : Keeps [(lanes, 448), (yNode, 32)] m m2 := by
    have k1' : Keeps [(lanes, 448), (yNode, 32)] m m1 := by simpa [lit_toNat (by decide : yNode < 2 ^ 64)] using K1
    have k2' : Keeps [(lanes, 448), (yNode, 32)] m1 m2 := by simpa [lit_toNat (by decide : yNode < 2 ^ 64)] using K2
    exact k1'.trans k2'
  have hk2 : wd m2 yKind = some (.ofNat kind) := (K12.wd F (by decide) (by decide)).trans hk
  have hf2 : wd m2 yAt = some (.ofNat p) := (K12.wd F (by decide) (by decide)).trans hf
  obtain ⟨v3, ev3, w3, K3⟩ := put_word (by decide) K12.flat h3
  rw [at_val, hk2] at ev3; cases ev3
  have hf3 : wd m3 yAt = some (.ofNat p) := (K3.wd K12.flat (by decide) (by decide)).trans hf2
  obtain ⟨v4, ev4, w4, K4⟩ := put_word (by decide) K3.flat h4
  have hv4_eq : v4 = (exitAt m p).n := by
    rw [w8, ld_at hf3, ofNat_off _ (by decide)] at ev4
    have K123 : Keeps [(lanes, 448), (yNode, 32), (yBlock, 8)] m m3 := (K12.mono (by simp)).trans (K3.mono (by simp))
    have hld := (K123.wd F (by omega)
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                      rcases hw with rfl | rfl | rfl <;> exact .inr (Nat.le_trans (by decide : _ ≤ input) (by omega)))).symm.trans ev4
    exact (wAt_load F hld).symm
  have hf4 : wd m4 yAt = some (.ofNat p) := (K4.wd K3.flat (by decide) (by decide)).trans hf3
  obtain ⟨v5, ev5, w5, K5⟩ := put_word (by decide) K4.flat h5
  have hv5_eq : v5 = (exitAt m p).kind := by
    rw [w8, ld_at hf4, ofNat_off _ (by decide)] at ev5
    have hK4 : Keeps [(lanes, 448), (yNode, 32), (yBlock, 8), (yBlock + 8, 8)] m m4 :=
      ((K12.mono (by simp)).trans (K3.mono (by simp))).trans (K4.mono (by simp))
    have hld := (hK4.wd F (by omega)
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                      rcases hw with rfl | rfl | rfl | rfl <;> exact .inr (Nat.le_trans (by decide : _ ≤ input) (by omega)))).symm.trans ev5
    exact (wAt_load F hld).symm
  obtain ⟨v6, ev6, w6, K6⟩ := put_word (by decide) K5.flat h6; cases ev6
  have K26 : Keeps [(yBlock, 32)] m2 m6 := by
    have wB : ∀ {q : Nat} {x y : GuestMem}, yBlock ≤ q ∧ q + 8 ≤ yBlock + 32 → Keeps [(q, 8)] x y → Keeps [(yBlock, 32)] x y :=
      fun h K => K.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨(yBlock, 32), List.mem_singleton_self _, h.1, h.2⟩
    exact ((wB (by decide) K3).trans (wB (by decide) K4)).trans ((wB (by decide) K5).trans (wB (by decide) K6))
  have K16 : Keeps [(lanes, 448), (yNode, 32), (yBlock, 32)] m m6 :=
    (K12.mono (by simp)).trans (K26.mono (by simp))
  have hBlk6 : dgAt4 m6 (.ofNat yBlock) = ⟨BitVec.ofNat 64 kind, (exitAt m p).n.toBitVec, (exitAt m p).kind.toBitVec, 0#64⟩ := by
    rw [dgAt4_wd]
    have bw0 : wd m6 yBlock = some (.ofNat kind) :=
      (K6.wd K5.flat (by decide) (by decide)).trans ((K5.wd K4.flat (by decide) (by decide)).trans ((K4.wd K3.flat (by decide) (by decide)).trans w3))
    have bw1 : wd m6 (yBlock + 8) = some v4 :=
      (K6.wd K5.flat (by decide) (by decide)).trans ((K5.wd K4.flat (by decide) (by decide)).trans w4)
    have bw2 : wd m6 (yBlock + 16) = some v5 := (K6.wd K5.flat (by decide) (by decide)).trans w5
    rw [bw0, bw1, bw2, w6, hv4_eq, hv5_eq]
    have hbv : (UInt64.ofNat kind).toBitVec = BitVec.ofNat 64 kind := by
      rcases hkind with rfl | rfl <;> rfl
    simp only [Option.getD_some,hbv]; rfl
  have hy6 : wd m6 yCheck = some (.ofNat a) := (K16.wd F (by decide) (by decide)).trans hy
  have hk6 : wd m6 yKind = some (.ofNat kind) := (K16.wd F (by decide) (by decide)).trans hk
  obtain ⟨c3, K7⟩ := compress_ok hfr hfp K16.flat (O := .ofNat (a + off)) (A := .ofNat yNode) (B := .ofNat yBlock)
    (oo := 0) (oa := 0) (ob := 0)
    (fun q kq => htold_val'
      ((kq.wd K16.flat (by decide) (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · rw [show SolanaLift.Asm.off (.ofNat 0) = 0 from by decide, UInt64.add_zero, lit_toNat (by omega)]
          exact .inl (Nat.le_trans (by decide : yCheck + 8 ≤ input) (by omega))
        · exact .inr (by decide))).trans hy6)
      ((kq.wd K16.flat (by decide) (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · rw [show SolanaLift.Asm.off (.ofNat 0) = 0 from by decide, UInt64.add_zero, lit_toNat (by omega)]
          exact .inl (Nat.le_trans (by decide : yKind + 8 ≤ input) (by omega))
        · exact .inr (by decide))).trans hk6))
    (fun _ _ => rfl) (fun _ _ => rfl) (by decide) (by decide) (by decide)
    (by rw [show SolanaLift.Asm.off (.ofNat 0) = 0 from by decide, UInt64.add_zero, lit_toNat (by omega)]; omega)
    (by decide) (by decide)
    (by rw [show SolanaLift.Asm.off (.ofNat 0) = 0 from by decide, UInt64.add_zero, lit_toNat (by omega)]; exact offL (by omega))
    (by decide) (by decide) h7
  rw [show SolanaLift.Asm.off (.ofNat 0) = 0 from by decide, UInt64.add_zero] at c3 K7
  have K7' : Keeps [(lanes, 448), (a + off, 32)] m6 m' := by simpa only [lit_toNat (by omega : a + off < 2 ^ 64)] using K7
  have hKtot : Keeps [(lanes, 448), (yNode, 32), (yBlock, 32), (a + off, 32)] m m' :=
    (K16.mono (by simp)).trans (K7'.mono (by simp))
  have hyn26 : dgAt4 m6 (.ofNat yNode) = dgAt4 m2 (.ofNat yNode) := by
    rw [dgAt4_wd, dgAt4_wd]
    have w : ∀ i, i < 4 → wd m6 (yNode + 8 * i) = wd m2 (yNode + 8 * i) := fun i hi =>
      K26.wd K12.flat (by have : yNode + 32 < 2^40 := (by decide); omega)
        (fun w hw => by cases List.mem_singleton.1 hw; have : yNode = own + 1472 := rfl; have : yBlock = own + 1504 := rfl; omega)
    have w0 := w 0 (by decide); have w1 := w 1 (by decide); have w2 := w 2 (by decide); have w3 := w 3 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at w0 w1 w2 w3
    rw [w0, w1, w2, w3]
  have hp48_1 : dgAt4 m1 (.ofNat (p + 48)) = dgAt4 m (.ofNat (p + 48)) := by
    rw [dgAt4_wd, dgAt4_wd]
    have w : ∀ i, i < 4 → wd m1 (p + 48 + 8 * i) = wd m (p + 48 + 8 * i) := fun i hi =>
      K1.wd F (by omega) fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact .inr (Nat.le_trans (by decide : _ ≤ input) (by omega))
        · rw [lit_toNat (by decide : yNode < 2 ^ 64)]; exact .inr (Nat.le_trans (by decide : _ ≤ input) (by omega))
    have w0 := w 0 (by decide); have w1 := w 1 (by decide); have w2 := w 2 (by decide); have w3 := w 3 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at w0 w1 w2 w3
    rw [w0, w1, w2, w3]
  simp only [UInt64.add_zero] at c1 c2 c3
  refine ⟨?_, hKtot⟩
  rw [← dgAt4_eq_dgOf hKtot.flat (by omega) (fun i hi => let ⟨x, hx⟩ := hrT i hi; hKtot.wd_some F hx),
    c3, hyn26, c2, c1, hp48_1, hBlk6,
    dgAt4_eq_dgOf F (by omega) hrT, dgAt4_eq_dgOf F (by omega) hrP0, dgAt4_eq_dgOf F (by omega) hrP48]
  rfl

end FlowsCheckProof

#assert_std_axioms zero18_at dgAt4_eq_dgOf exit_preserved flow_link_ok flow_compress_ok
end SolanaLift.Vault.Settle
