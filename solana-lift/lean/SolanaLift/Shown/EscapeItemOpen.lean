-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeItem
import SolanaLift.Vault.AbsorbSound
import SolanaLift.Vault.Dispatch
import SolanaLift.Vault.InputOf
import SolanaLift.Vault.OneRuntime

/-!
# A frozen vault payment is at most what the account holds

`open_ok`: whenever `EscapeItem.open_` succeeds on a walked input under any runtime, the
instruction has three or four accounts, account 2 is the System program, the kind is a note or
an escrow leg, the opened account record (tag 5 or 6) at `recAddr` holds `held` lamports in its
port (`0` if `rec[160] = 0`, else `rec[168]`), and the requested payout `outVal` at `D + dAmount`
satisfies **`0 < outVal.toNat ∧ outVal.toNat < limit_.toNat ∧ outVal.toNat ≤ held.toNat`**.

* `open_positive_held`: corollary that the opened account's port flag is nonzero and its port
  balance is at least the requested payout.
* `open_refuses_over_held`: whenever `held.toNat < outVal.toNat`, `EscapeItem.open_` cannot succeed.
* `escape_item_opens`: lifted through `EscapeItem.accepted_means` to the deployed sBPF binary
  (`EscapeItem.image = .ok out`).
-/

namespace SolanaLift.Shown.EscapeItem
open Trjitt Trjitt.Sbpf SolanaLift.Vault Kit
open SolanaLift.Asm hiding bytesAt
open SolanaLift.Shown (dat framed framedTo limit_)
open SolanaLift.Shown.Notes (fVk kShape kTier kClear kPool kAsset kVerifier keyLen startDepth maxDepth qO qScope qBind qU pBuf pOut pD pW pRoot limit)
open SolanaLift.Shown.Notes.Leaving (nk nw bZero bKey bPort bRun nrun nd)
open SolanaLift.Vault.Crossing (xAt xLeft xFrom xBytes xLen xNeed xDigest xNode zState zInbox zOpening zPlace zLevel zOne zHome zSibs zTree brought accountF fAccount rec_ rise tree level)
open PanZk.Zkvm.SolanaSquared.Book (Dg digit)
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

/-! ## Pure-statement footprints and helper lemmas -/

/-- Footprint of a syscall-free statement when called functions have known constant footprints. -/
def footPure (calls : Nat → Option (List (Nat × Nat))) : Stm → Option (List (Nat × Nat))
  | .skip | .refuse _ => some []
  | .st w a o _ => a.const?.map fun a => [((a + off (.ofNat o)).toNat, size w)]
  | .seq a b | .ite _ a b => (footPure calls a).bind fun x => (footPure calls b).map (x ++ ·)
  | .unless _ s | .loop s _ => footPure calls s
  | .call f => calls f
  | .sys .. | .raw _ | .ask .. => none

section
variable {S : Runtime} {fs : List Stm}

theorem footPure_keeps (calls : Nat → Option (List (Nat × Nat)))
    (hcalls : ∀ f W n d g g', calls f = some W → Flat g → (Stm.call f).eval S fs n d g = .ok g' → Keeps W g g') :
    ∀ (n d : Nat) (s : Stm) (W : List (Nat × Nat)), footPure calls s = some W → ∀ g g', Flat g → s.eval S fs n d g = .ok g' → Keeps W g g'
  | 0, _, _, _, _, _, _, _, h => by cases h
  | n + 1, d, s, W, hW, g, g', F, h => by
    have again := footPure_keeps calls hcalls n d
    change s.evalWith S fs (Stm.eval S fs n) d g = .ok g' at h
    induction s generalizing W g g' with
    | skip => cases h; exact .refl F
    | refuse => cases h
    | sys | raw | ask => cases hW
    | call f => exact hcalls f W (n + 1) d g g' hW F h
    | st w a o v =>
      simp only [footPure, Option.map_eq_some_iff] at hW
      obtain ⟨x, hx, rfl⟩ := hW
      have h := Res.of_ok h
      simp only [E.const_val hx, Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨y, _, h⟩ := h
      exact store_keeps F h
    | seq a b iha ihb =>
      simp only [footPure, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hW
      obtain ⟨x, hx, y, hy, rfl⟩ := hW
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      have k := iha x hx g m F h1
      exact (k.mono fun w hw => List.mem_append_left _ hw).trans ((ihb y hy m g' k.flat h2).mono fun w hw => List.mem_append_right _ hw)
    | «unless» t s ih =>
      simp only [Stm.evalWith] at h
      split at h
      · cases h
      · cases h; exact .refl F
      · exact ih W hW g g' F h
    | ite t a b iha ihb =>
      simp only [footPure, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hW
      obtain ⟨x, hx, y, hy, rfl⟩ := hW
      simp only [Stm.evalWith] at h
      split at h
      · cases h
      · exact (iha x hx g g' F h).mono fun w hw => List.mem_append_left _ hw
      · exact (ihb y hy g g' F h).mono fun w hw => List.mem_append_right _ hw
    | loop s t ih =>
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      have k := ih W hW g m F h1
      split at h2
      · cases h2
      · exact k.trans (again (.loop s t) W hW m g' k.flat h2)
      · cases h2; exact k

private theorem le_held {a b : E} {m : GuestMem} (h : (Kit.le a b).val m = some true) :
    ∃ x y, a.val m = some x ∧ b.val m = some y ∧ x.toNat ≤ y.toNat := by
  obtain ⟨x, y, hx, hy, e⟩ := Test.held h
  exact ⟨x, y, hx, hy, UInt64.le_iff_toNat_le.1 (of_decide_eq_true e)⟩

private theorem lt_held {a b : E} {m : GuestMem} (h : (Kit.lt a b).val m = some true) :
    ∃ x y, a.val m = some x ∧ b.val m = some y ∧ x.toNat < y.toNat := by
  obtain ⟨x, y, hx, hy, e⟩ := Test.held h
  exact ⟨x, y, hx, hy, UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true e)⟩

private theorem ge_held {a b : E} {m : GuestMem} (h : (Test.mk .ge a b).val m = some true) :
    ∃ x y, a.val m = some x ∧ b.val m = some y ∧ y.toNat ≤ x.toNat := by
  obtain ⟨x, y, hx, hy, e⟩ := Test.held h
  exact ⟨x, y, hx, hy, UInt64.le_iff_toNat_le.1 (of_decide_eq_true e)⟩

private theorem val2 {op : Bop} {a b : E} {m : GuestMem} {x y : UInt64}
    (ha : a.val m = some x) (hb : b.val m = some y) (no : op ≠ .div ∧ op ≠ .mod := by decide) :
    (E.bin op a b).val m = some (op.val x y) := by
  rw [E.bin_val no, ha, hb]; rfl

private theorem allZero32_eq {r n d oa : Nat} {a : E} {m m' : GuestMem}
    (h : (allZero r 32 a oa).eval S fs (n + 1) d m = .ok m') :
    m' = m ∧ ∀ j, j < 4 → (w8 a (oa + 8 * j)).val m = some 0 := by
  change (must r (Kit.eq (w8 a (oa + 0)) 0) ++ (must r (Kit.eq (w8 a (oa + 8)) 0) ++
    (must r (Kit.eq (w8 a (oa + 16)) 0) ++ must r (Kit.eq (w8 a (oa + 24)) 0)))).eval S fs (n + 1) d m = .ok m' at h
  obtain ⟨m1, h1, h234⟩ := Res.bind_ok h
  obtain ⟨t1, e1⟩ := must_ok h1; subst e1
  obtain ⟨m2, h2, h34⟩ := Res.bind_ok h234
  obtain ⟨t2, e2⟩ := must_ok h2; subst e2
  obtain ⟨m3, h3, h4⟩ := Res.bind_ok h34
  obtain ⟨t3, e3⟩ := must_ok h3; subst e3
  obtain ⟨t4, e4⟩ := must_ok h4; subst e4
  refine ⟨rfl, fun j hj => ?_⟩
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · obtain ⟨x, hx, e⟩ := eq_held t1; cases e; exact hx
  · obtain ⟨x, hx, e⟩ := eq_held t2; cases e; exact hx
  · obtain ⟨x, hx, e⟩ := eq_held t3; cases e; exact hx
  · obtain ⟨x, hx, e⟩ := eq_held t4; cases e; exact hx

private theorem need_eq {r n d : Nat} {ts : List Test} {m m' : GuestMem}
    (h : (need r ts).eval S fs (n + 1) d m = .ok m') : m' = m :=
  need_same h

private def laterW : List (Nat × Nat) := [(slices, input - slices)]

private theorem to_laterW {W : List (Nat × Nat)} {g m : GuestMem} (K : Keeps W g m)
    (h : ∀ w ∈ W, slices ≤ w.1 ∧ w.1 + w.2 ≤ input) : Keeps laterW g m :=
  K.widen fun w hw => ⟨_, List.mem_singleton_self _, by
    have h1 := (h w hw).1; have h2 := (h w hw).2; have : slices ≤ input := by decide
    dsimp only; omega⟩

private theorem in_later {g m : GuestMem} (K : Keeps laterW g m) (F : Flat g) {q : Nat}
    (hq : input ≤ q ∧ q < 2 ^ 42) (w : MemWidth) : m.load w (.ofNat q) = g.load w (.ofNat q) :=
  K.load F fun x hx => by
    cases List.mem_singleton.1 hx
    rw [lit_toNat (by omega)]
    have : slices ≤ input := by decide
    right; omega

private theorem wk_later {g m : GuestMem} (K : Keeps laterW g m) (F : Flat g) {q : Nat} {x : UInt64}
    (hq : q + 8 ≤ slices) (e : wd g q = some x) : wd m q = some x :=
  (K.wd F (by have : slices = 12884902192 := rfl; omega)
    (fun w hw => by cases List.mem_singleton.1 hw; exact .inl hq)).trans e

/-! ## `EscapeItem.functions` lookup lemmas -/

private theorem shared_len : shared.length = fHandlers := rfl

private theorem fn_at {i : Nat} (h1 : 1 ≤ i) (h2 : i < fHandlers) (hk : kept.contains i = true) :
    functions[i]? = shared[i]? := by
  have hlen : ((shared.zipIdx.drop 1).map fun (s, k) => if kept.contains k then s else .skip).length = fHandlers - 1 := by
    simp [shared_len]
  unfold functions
  rw [List.getElem?_append_left (by simp only [List.length_cons, hlen]; have hf : 1 ≤ fHandlers := (by decide); omega)]
  cases i with
  | zero => omega
  | succ k =>
    simp only [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_drop, List.getElem?_zipIdx]
    rw [show 1 + k = k + 1 by omega]
    cases hs : shared[k + 1]? with
    | none => exact absurd (List.getElem?_eq_none_iff.1 hs) (by rw [shared_len]; omega)
    | some s => simp only [Option.map_some, Nat.zero_add, hk, ite_true]

theorem fn_round : functions[fRound]? = some roundF := by
  rw [fn_at (by decide) (by decide) (by decide +kernel)]; rfl

theorem fn_permute : functions[fPermute]? = some (permuteF fRound) := by
  rw [fn_at (by decide) (by decide) (by decide +kernel)]; rfl

theorem fn_absorb : functions[fAbsorb]? = some (absorbF fPermute) := by
  rw [fn_at (by decide) (by decide) (by decide +kernel)]; rfl

theorem fn_create : functions[fCreate]? = some createF := by
  rw [fn_at (by decide) (by decide) (by decide +kernel)]; rfl

theorem fn_account : functions[fAccount]? = some accountF := by
  rw [fn_at (by decide) (by decide) (by decide +kernel)]; rfl

theorem fn_vk : functions[fVk]? = some Notes.vkF := by
  rw [fn_at (by decide) (by decide) (by decide +kernel)]; rfl

theorem fn_handler {j : Nat} {x : Nat × Stm} (hx : handlers[j]? = some x) :
    functions[fHandlers + j]? = some x.2 := by
  have hlen : (dispatch :: ((shared.zipIdx.drop 1).map fun (s, k) => if kept.contains k then s else .skip)).length = fHandlers := by
    simp [shared_len]; decide
  unfold functions
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left, List.getElem?_map, hx]
  rfl

/-! ## Footprints of `Crossing.accountF` and `framed` (`Notes.vkF`) -/

/-- `Crossing.accountF` after its initial `next 340 zOpening (96 + 192)`. -/
def accountTail : Stm :=
  let o := at_ zOpening
  let n := lit xNode
  .all [
    zero 32 n, compress fPermute n n rec_, copy 32 (lit zHome) n,
    .all <| (List.range' 1 5).map fun i => compress fPermute n n rec_ 0 0 (32 * i),
    rise,
    zero 32 (lit xDigest), compress fPermute n (lit xDigest) n, compress fPermute n n o,
    put xDigest (w8 o 72), put (xDigest + 8) (at_ zInbox), compress fPermute n n (lit xDigest),
    zero 32 (lit xDigest), compress fPermute n (lit xDigest) n, compress fPermute n n o 0 0 32,
    put xDigest (w8 o 64), put (xDigest + 8) (w8 o 80), put (xDigest + 16) (w8 o 88), compress fPermute n n (lit xDigest),
    same 341 32 n (lit zState)]

theorem accountF_eq : accountF = (Crossing.next 340 zOpening (96 + 192) ++ accountTail) := rfl

def permCalls (f : Nat) : Option (List (Nat × Nat)) := if f = fPermute then some [(lanes, 448)] else none
def accountTailW : List (Nat × Nat) := (footPure permCalls accountTail).getD []

theorem accountTail_foot : footPure permCalls accountTail = some accountTailW := by decide +kernel
theorem accountTailW_later : ∀ w ∈ accountTailW, slices ≤ w.1 ∧ w.1 + w.2 ≤ input := by decide +kernel
theorem accountTailW_spares_open : ∀ w ∈ accountTailW, w.1 + w.2 ≤ zOpening ∨ zOpening + 8 ≤ w.1 := by decide +kernel

/-- `Crossing.next r out N` for any function table `fs`. -/
private theorem next_fs {r out N a n d : Nat} {m m' : GuestMem} (F : Flat m)
    (ho : out < 2 ^ 63 ∧ Off [(out, 8)] xAt 8 ∧ Off [(out, 8)] xLeft 8) (oo : Off [(xAt, 8), (xLeft, 8)] out 8)
    (hN : N < 2 ^ 63) (ha : wd m xAt = some (.ofNat a))
    (h : (Crossing.next r out N).eval S fs (n + 1) d m = .ok m') :
    wd m' out = some (.ofNat a) ∧ wd m' xAt = some (.ofNat (a + N)) ∧
    (∃ e, wd m xLeft = some e ∧ N ≤ e.toNat ∧ wd m' xLeft = some (e - .ofNat N)) ∧
    Keeps [(out, 8), (xAt, 8), (xLeft, 8)] m m' := by
  obtain ⟨u1, q1, q⟩ := all_ok h
  obtain ⟨le, rfl⟩ := must_ok q1
  obtain ⟨u2, q2, q⟩ := all_ok q
  obtain ⟨u3, q3, q4⟩ := all_ok q
  obtain ⟨v, hv, w1, k1⟩ := put_word (by omega) F q2
  rw [at_val, ha] at hv; cases hv
  obtain ⟨v2, hv2, w2, k2⟩ := put_word (by decide) k1.flat q3
  obtain ⟨v3, hv3, w3, k3⟩ := put_word (by decide) k2.flat q4
  obtain ⟨x, y, hx, hy, rfl⟩ := E.bin_some hv2
  rw [at_val, k1.wd F (by decide) ho.2.1, ha] at hx; cases hx; cases hy
  obtain ⟨x, y, hx, hy, rfl⟩ := E.bin_some hv3
  rw [at_val, k2.wd k1.flat (by decide) (by decide), k1.wd F (by decide) ho.2.2] at hx; cases hy
  obtain ⟨p, q, hp, hq, ge⟩ := ge_held le
  rw [at_val, hx] at hp; cases hp; cases hq
  rw [lit_toNat (by omega)] at ge
  have a1 : Off [(xAt, 8)] out 8 := fun w hw => oo w (by cases List.mem_singleton.1 hw; simp)
  have a2 : Off [(xLeft, 8)] out 8 := fun w hw => oo w (by cases List.mem_singleton.1 hw; simp)
  exact ⟨by rw [k3.wd k2.flat (by omega) a2, k2.wd k1.flat (by omega) a1]; exact w1,
    by rw [k3.wd k2.flat (by decide) (by decide), w2]; exact congrArg some (ofNat_add a N),
    ⟨x, hx, ge, w3⟩, ((k1.mono (by simp)).trans (k2.mono (by simp))).trans (k3.mono (by simp))⟩

/-- `Crossing.accountF` sets `zOpening` to the initial `xAt` and writes only in `laterW`. -/
theorem accountF_opens (hr : fs[fRound]? = some roundF) (hp : fs[fPermute]? = some (permuteF fRound))
    {n d a : Nat} {m m' : GuestMem} (F : Flat m) (ha : wd m xAt = some (.ofNat a))
    (h : accountF.eval S fs (n + 1) d m = .ok m') :
    wd m' zOpening = some (.ofNat a) ∧ Keeps laterW m m' := by
  rw [accountF_eq] at h
  obtain ⟨m1, h1, h2⟩ := Res.bind_ok h
  obtain ⟨wopen, -, -, K1⟩ := next_fs F (by decide) (by decide) (by decide) ha h1
  have K2 : Keeps accountTailW m1 m' := footPure_keeps permCalls (fun f W k d' u u' hf Fu hc => by
    unfold permCalls at hf
    split at hf
    · rename_i ef; subst ef; cases hf
      cases k with
      | zero => cases hc
      | succ k => exact (permute_ok hr Fu (called_ok hp hc)).2
    · cases hf) (n + 1) d accountTail accountTailW accountTail_foot m1 m' K1.flat h2
  refine ⟨(K2.wd K1.flat (by decide) fun w hw => (accountTailW_spares_open w hw).symm).trans wopen,
    (to_laterW K1 (by decide)).trans (to_laterW K2 accountTailW_later)⟩

/-- Any `framed label ps` writes only `Absorb.frameWords = [(lanes, 520)]`. -/
theorem framed_foot (hr : fs[fRound]? = some roundF) (hp : fs[fPermute]? = some (permuteF fRound))
    (ha : fs[fAbsorb]? = some (absorbF fPermute)) {n d : Nat} {label : String} {ps : List (E × E)}
    {m m' : GuestMem} (F : Flat m) (hok : Absorb.textFits label = true)
    (h : (framed label ps).eval S fs (n + 1) d m = .ok m') :
    Keeps Absorb.frameWords m m' := by
  obtain ⟨b_len, hlen, -, -⟩ := of_decide_eq_true hok
  have cl : lanes = 12884903088 := rfl
  have cp : sPos = 12884903536 := rfl
  have cf : sFrom = 12884903544 := rfl
  have cL : sLeft = 12884903552 := rfl
  have cw : sWord = 12884903568 := rfl
  have ct : sText = 12884903576 := rfl
  have wide : ∀ {u v : GuestMem} {o c : Nat}, Keeps [(o, c)] u v → lanes ≤ o → o + c ≤ lanes + 520 → Keeps Absorb.frameWords u v :=
    fun K h1 h2 => K.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩
  have absStep : ∀ {u v : GuestMem} {a k : E} {p : UInt64}, Flat u → wd u sPos = some p → p.toNat < 136 →
      (absorb fAbsorb a k).eval S fs (n + 1) d u = .ok v →
      Keeps Absorb.frameWords u v ∧ ∃ q, wd v sPos = some q ∧ q.toNat < 136 := fun {u v a k p} Fu pos lt e => by
    obtain ⟨u2, h12, h3⟩ := Res.bind_ok e
    obtain ⟨u1, h1, h2⟩ := Res.bind_ok h12
    obtain ⟨_, _, _, K1⟩ := put_word (by omega) Fu h1
    obtain ⟨_, _, _, K2⟩ := put_word (by omega) K1.flat h2
    have pos2 : wd u2 sPos = some p :=
      (K2.wd K1.flat (by omega) (by decide)).trans ((K1.wd Fu (by omega) (by decide)).trans pos)
    obtain ⟨K3, q, pq, lq⟩ := Absorb.absorb_foot hr hp K2.flat pos2 lt (called_ok ha h3)
    exact ⟨((wide K1 (by omega) (by omega)).trans (wide K2 (by omega) (by omega))).trans (Absorb.hash_in_frame K3), q, pq, lq⟩
  have wordStep : ∀ {u v : GuestMem} {e : E} {p : UInt64}, Flat u → wd u sPos = some p → p.toNat < 136 →
      (absorbWord fAbsorb e).eval S fs (n + 1) d u = .ok v →
      Keeps Absorb.frameWords u v ∧ ∃ q, wd v sPos = some q ∧ q.toNat < 136 := fun {u v e p} Fu pos lt h => by
    obtain ⟨u1, h1, h2⟩ := Res.bind_ok h
    obtain ⟨_, _, _, K1⟩ := put_word (by omega) Fu h1
    have pos1 : wd u1 sPos = some p := (K1.wd Fu (by omega) (by decide)).trans pos
    obtain ⟨K2, q, pq, lq⟩ := absStep K1.flat pos1 lt h2
    exact ⟨(wide K1 (by omega) (by omega)).trans K2, q, pq, lq⟩
  have partStep : ∀ {u v : GuestMem} {a k : E} {p : UInt64}, Flat u → wd u sPos = some p → p.toNat < 136 →
      (part fAbsorb a k).eval S fs (n + 1) d u = .ok v →
      Keeps Absorb.frameWords u v ∧ ∃ q, wd v sPos = some q ∧ q.toNat < 136 := fun {u v a k p} Fu pos lt h => by
    obtain ⟨u1, h1, h2⟩ := Res.bind_ok h
    obtain ⟨K1, q1, pq1, lq1⟩ := wordStep Fu pos lt h1
    obtain ⟨K2, q2, pq2, lq2⟩ := absStep K1.flat pq1 lq1 h2
    exact ⟨K1.trans K2, q2, pq2, lq2⟩
  -- Split `framed = begin :: (parts ++ [finish])`
  have hfr : (framed label ps) = Stm.all (begin fAbsorb label :: (ps.map (fun p => part fAbsorb p.1 p.2) ++ [finish fPermute])) := rfl
  rw [hfr] at h
  obtain ⟨m1, hb, hrest⟩ := all_cut (by simp) h
  -- 1. `begin fAbsorb label`
  obtain ⟨Kbeg, q1, pq1, lq1⟩ : Keeps Absorb.frameWords m m1 ∧ ∃ q, wd m1 sPos = some q ∧ q.toNat < 136 := by
    obtain ⟨b1, hb1, hb⟩ := all_ok hb
    obtain ⟨b2, hb2, hb⟩ := all_ok hb
    obtain ⟨b3, hb3, hb⟩ := all_ok hb
    obtain ⟨b4, hb4, hb5⟩ := all_ok hb
    obtain ⟨-, K1⟩ := clear_ok ((List.range 25).map (0 + ·)) (by decide) (by decide) F hb1
    obtain ⟨v2, hv2, w2, K2⟩ := put_word (by omega) K1.flat hb2
    cases hv2
    obtain ⟨K3, q3, pq3, lq3⟩ := wordStep K2.flat w2 (by decide) hb3
    -- `putText sText label`: writes at `sText + 8 * i` for `i < (b.length + 7) / 8 ≤ 4`
    have K4 : Keeps [(sText, 32)] b3 b4 := by
      have pt : ∀ (l : List (UInt64 × Nat)) {u v : GuestMem},
          (∀ x ∈ l, x.2 < 4) → Flat u →
          (Stm.all (l.map fun x => Stm.st .b8 (lit sText) (8 * x.2) (.lit x.1))).eval S fs (n + 1) d u = .ok v →
          Keeps [(sText, 32)] u v := fun l => by
        induction l with
        | nil => intro _ _ _ Fu e; cases e; exact .refl Fu
        | cons x xs ih =>
          intro _ _ hlt Fu e
          have hx := hlt x List.mem_cons_self
          have one : ∀ {u1 u2 : GuestMem}, Flat u1 → (Stm.st .b8 (lit sText) (8 * x.2) (.lit x.1)).eval S fs (n + 1) d u1 = .ok u2 →
              Keeps [(sText, 32)] u1 u2 := fun Fu1 e1 => by
            obtain ⟨_, _, _, k⟩ := put_ok Fu1 e1
            rw [ofNat_off _ (by omega), lit_toNat (by omega)] at k
            exact k.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; dsimp only; omega⟩
          cases xs with
          | nil => exact one Fu e
          | cons y ys =>
            obtain ⟨u', e1, e2⟩ := all_ok e
            have k1 := one Fu e1
            exact k1.trans (ih (fun z hz => hlt z (List.mem_cons_of_mem _ hz)) k1.flat e2)
      rw [Absorb.putText_is] at hb4
      refine pt _ (fun x hx => ?_) K3.flat hb4
      obtain ⟨j, hj⟩ := List.mem_zipIdx hx
      have hlen_tw : (Absorb.textWords label).length = (label.utf8ByteSize + 7) / 8 := by
        simp [Absorb.textWords]
      omega
    have pos4 : wd b4 sPos = some q3 := (K4.wd K3.flat (by omega) (by decide)).trans pq3
    obtain ⟨K5, q5, pq5, lq5⟩ := absStep K4.flat pos4 lq3 hb5
    exact ⟨((((wide K1 (by omega) (by omega)).trans (wide K2 (by omega) (by omega))).trans K3).trans
      (wide K4 (by omega) (by omega))).trans K5, q5, pq5, lq5⟩
  -- 2. `parts ++ [finish fPermute]`
  have tail : ∀ (qs : List (E × E)) {u v : GuestMem} {p : UInt64}, Flat u → wd u sPos = some p → p.toNat < 136 →
      (Stm.all (qs.map (fun q => part fAbsorb q.1 q.2) ++ [finish fPermute])).eval S fs (n + 1) d u = .ok v →
      Keeps Absorb.frameWords u v := fun qs => by
    induction qs with
    | nil =>
      intro u v p Fu pos lt e
      change (finish fPermute).eval S fs (n + 1) d u = .ok v at e
      obtain ⟨f1, hf1, hf⟩ := all_ok e
      obtain ⟨f2, hf2, hf3⟩ := all_ok hf
      have Kf1 : Keeps [(lanes + p.toNat, 1)] u f1 := by
        have hf1 := Res.of_ok hf1
        have hv : (lit lanes + at_ sPos).val u = some (.ofNat (lanes + p.toNat)) := by
          show ((lit lanes).val u).bind _ = _
          rw [show (lit lanes).val u = some (.ofNat lanes) from rfl, Option.bind_some, at_val, pos, Option.map_some,
            ← ofNat_add, UInt64.ofNat_toNat]; rfl
        simp only [hv, Option.bind_some, Option.bind_eq_some_iff] at hf1
        obtain ⟨_, _, hf1⟩ := hf1
        rw [off_zero, UInt64.add_zero] at hf1
        have k := store_keeps Fu hf1
        change Keeps [((UInt64.ofNat (lanes + p.toNat)).toNat, 1)] u f1 at k
        rwa [lit_toNat (by omega)] at k
      have Kf2 : Keeps [(lanes + 135, 1)] f1 f2 := by
        have hf2 := Res.of_ok hf2
        simp only [E.val, lit, Option.bind_some, Option.bind_eq_some_iff] at hf2
        obtain ⟨_, _, hf2⟩ := hf2
        rw [ofNat_off _ (by decide)] at hf2
        have k := store_keeps Kf1.flat hf2
        change Keeps [((UInt64.ofNat (lanes + 135)).toNat, 1)] f1 f2 at k
        rwa [lit_toNat (by omega)] at k
      have Kf3 := (permute_ok hr Kf2.flat (called_ok hp hf3)).2
      exact ((wide Kf1 (by omega) (by omega)).trans (wide Kf2 (by omega) (by omega))).trans (wide Kf3 (by omega) (by omega))
    | cons q qs ih =>
      intro u v p Fu pos lt e
      obtain ⟨u1, e1, e2⟩ := all_cut (a := part fAbsorb q.1 q.2) (l := qs.map (fun q => part fAbsorb q.1 q.2) ++ [finish fPermute]) (by simp) e
      obtain ⟨K1, p1, pos1, lt1⟩ := partStep Fu pos lt e1
      exact K1.trans (ih K1.flat pos1 lt1 e2)
  exact Kbeg.trans (tail ps Kbeg.flat pq1 lq1 hrest)

/-! ## What an `EscapeItem.open_` that went through had -/

/-- Where the opened account's 192-byte record sits in the input memory:
- 3-account inline form: `D + dMore + moreLen + keyLen + 96`
- 4-account inline form (`tag = 0`): `D + dMore + moreLen + 1 + keyLen + 96`
- 4-account buffered form (`tag = 1` with u32 offset `off` in account 3): `A 3 + aData + off.toNat + keyLen + 96`. -/
def OpenedRecordAt (g : GuestMem) (c : Nat) (A : Nat → Nat) (D recAddr : Nat) : Prop :=
  (c = 3 ∧ recAddr = D + dMore + moreLen + keyLen + 96) ∨
  (c = 4 ∧ g.load .b1 (.ofNat (D + dMore + moreLen)) = some 0 ∧
    recAddr = D + dMore + moreLen + 1 + keyLen + 96) ∨
  (c = 4 ∧ g.load .b1 (.ofNat (D + dMore + moreLen)) = some 1 ∧
    ∃ off : UInt64, g.load .b4 (.ofNat (D + dMore + moreLen + 1)) = some off ∧
      recAddr = A 3 + aData + off.toNat + keyLen + 96)

theorem OpenedRecordAt.unique {g : GuestMem} {c : Nat} {A : Nat → Nat} {D r1 r2 : Nat}
    (h1 : OpenedRecordAt g c A D r1) (h2 : OpenedRecordAt g c A D r2) : r1 = r2 := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, t1, rfl⟩ | ⟨rfl, t1, off1, ho1, rfl⟩ <;>
  rcases h2 with ⟨hc, rfl⟩ | ⟨hc, t2, rfl⟩ | ⟨hc, t2, off2, ho2, rfl⟩
  · rfl
  · omega
  · omega
  · omega
  · rfl
  · cases t1.symm.trans t2
  · omega
  · cases t1.symm.trans t2
  · cases ho1.symm.trans ho2; rfl

/-- **What an `EscapeItem.open_` that went through had**: three or four accounts, the System
program at account 2, a note or escrow-leg kind, an opened shielded account record (tag 5 or 6)
at `recAddr` holding `held` lamports (`0` when `rec[160] = 0`, else `rec[168]`), and a requested
payout `outVal` at `D + dAmount` satisfying **`0 < outVal.toNat ∧ outVal.toNat < limit_.toNat ∧
outVal.toNat ≤ held.toNat`**. -/
structure Opened (g : GuestMem) (c : Nat) (A : Nat → Nat) (D l : Nat) : Prop where
  accounts : c = 3 ∨ c = 4
  system : ∀ j, j < 4 → wd g (A 2 + (aKey + 8 * j)) = some 0
  kind : ∃ k : UInt64, g.load .b1 (.ofNat (D + dKind)) = some k ∧ (k = .ofNat kNote ∨ k = .ofNat kLeg)
  record : ∃ (recAddr : Nat) (tag : UInt64),
    OpenedRecordAt g c A D recAddr ∧
    wd g (recAddr + 64) = some tag ∧ (tag = 5 ∨ tag = 6) ∧
    ∃ (portTag held outVal : UInt64),
      wd g (recAddr + 160) = some portTag ∧
      ((portTag = 0 ∧ held = 0) ∨ (portTag ≠ 0 ∧ wd g (recAddr + 168) = some held)) ∧
      wd g (D + dAmount) = some outVal ∧
      0 < outVal.toNat ∧ outVal.toNat < limit_.toNat ∧ outVal.toNat ≤ held.toNat

/-- **A payment out of a frozen vault is at most what the account holds** (`EscapeItem.open_`). -/
theorem open_ok {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat}
    (B : Began g0 g c A L D l)
    (h : open_.eval S functions (n + 1) d g = .ok g') :
    Opened g c A D l := by
  have i0 : input = 17179869184 := rfl
  have sl : slices = 12884902192 := rfl
  have hdm : dMore = 322 := rfl
  have hml : moreLen = 33 := rfl
  have hkl : keyLen = 287 := rfl
  have haL : aLen = 80 := rfl
  have haD : aData = 88 := rfl
  have F := B.flat
  have W := B.walked
  have few := W.few
  have hi := W.high; have lw := W.low
  have rA : ∀ i, i < c → input ≤ A i ∧ A i < 2 ^ 40 := fun i hi' => by
    have h1 := W.walk.low i hi'; have h2 := W.walk.top i hi'
    simp only [span] at h2; omega
  have dAddr : ∀ {u : GuestMem} {o : Nat}, Keeps laterW g u → o < 2 ^ 20 →
      (dat o).val u = some (.ofNat (D + o)) := fun {u o} Ku ho => by
    show ((ixd.val u).bind fun a => some (a + .ofNat o)) = _
    rw [show ixd = at_ dataAt from rfl, at_val, wk_later Ku F (by decide) W.data, Option.bind_some, ofNat_add]
  have dLd : ∀ {u : GuestMem} {o : Nat} (w : MemWidth), Keeps laterW g u → o < 2 ^ 20 →
      (E.ld w (dat o) 0).val u = g.load w (.ofNat (D + o)) := fun {u o} w Ku ho => by
    show ((dat o).val u).bind (fun a => u.load w (a + off (.ofNat 0))) = _
    rw [dAddr Ku ho, Option.bind_some, off_zero, UInt64.add_zero]
    exact in_later Ku F ⟨by omega, by omega⟩ w
  -- 1. `need 1210 [eq (at_ countAt) 3, eq (at_ countAt) 4]`
  obtain ⟨u, h1, h⟩ := Res.bind_ok h
  have hc : c = 3 ∨ c = 4 := by
    have hcm : maxAccounts = 32 := rfl
    obtain ⟨t, ht, e⟩ := need_held h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · obtain ⟨x, a1, a2⟩ := eq_held e; rw [at_val, W.count] at a1; cases a1
      have := congrArg UInt64.toNat (Option.some.inj a2)
      rw [lit_toNat (n := c) (by omega)] at this; exact .inl this.symm
    · obtain ⟨x, a1, a2⟩ := eq_held e; rw [at_val, W.count] at a1; cases a1
      have := congrArg UInt64.toNat (Option.some.inj a2)
      rw [lit_toNat (n := c) (by omega)] at this; exact .inr this.symm
  rw [need_eq h1] at h; clear h1
  have r2 := rA 2 (by omega)
  -- 2. `isSystem 1211 (acct 2)`
  obtain ⟨u, h2, h⟩ := Res.bind_ok h
  obtain ⟨eu, hsys2⟩ := allZero32_eq h2; rw [eu] at h; clear h2 eu
  have hsys : ∀ j, j < 4 → wd g (A 2 + (aKey + 8 * j)) = some 0 := fun j hj => by
    have hj' := hsys2 j hj
    rw [show w8 (acct 2) (aKey + 8 * j) = .ld .b8 (at_ (table + 8 * 2)) (aKey + 8 * j) from rfl,
      ld_at (W.walk.table 2 (by omega)), ofNat_off _ (by have : aKey = 8 := rfl; omega)] at hj'
    exact hj'
  -- 3. `put bRun (acct 1)`
  obtain ⟨m3, h3, h⟩ := Res.bind_ok h
  obtain ⟨_, _, _, K3⟩ := put_word (by decide) F h3
  have G3 : Keeps laterW g m3 := to_laterW K3 (by decide)
  -- 4. `put bKind (w1 (dat dKind))`
  obtain ⟨m4, h4, h⟩ := Res.bind_ok h
  obtain ⟨kv, v4, w4, K4⟩ := put_word (by decide) K3.flat h4
  have hkv : g.load .b1 (.ofNat (D + dKind)) = some kv := by
    rw [← dLd .b1 G3 (by decide)]; exact v4
  have G4 : Keeps laterW g m4 := G3.trans (to_laterW K4 (by decide))
  -- 5. `need 1212 [eq (at_ bKind) (lit kNote), eq (at_ bKind) (lit kLeg)]`
  obtain ⟨u, h5, h⟩ := Res.bind_ok h
  have hkind : kv = .ofNat kNote ∨ kv = .ofNat kLeg := by
    obtain ⟨t, ht, e⟩ := need_held h5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · obtain ⟨x, a1, a2⟩ := eq_held e; rw [at_val, w4] at a1; cases a1; exact .inl (Option.some.inj a2).symm
    · obtain ⟨x, a1, a2⟩ := eq_held e; rw [at_val, w4] at a1; cases a1; exact .inr (Option.some.inj a2).symm
  rw [need_eq h5] at h; clear h5
  -- 6. `.ite (eq (at_ countAt) 3) ... ...` — pins `openAddr` and `wd m6 xAt = some (.ofNat openAddr)`!
  obtain ⟨m6, h6, h⟩ := Res.bind_ok h
  have hcnt4 : (Kit.eq (at_ countAt) 3).val m4 = some (decide (c = 3)) := by
    show ((at_ countAt).val m4).bind (fun a => some (evalJcc64 .eq a 3)) = _
    rw [at_val, wk_later G4 F (by decide) W.count]
    rcases hc with rfl | rfl <;> rfl
  obtain ⟨openAddr, hrecAt, hopenRange, wx6, G6⟩ :
      ∃ openAddr, OpenedRecordAt g c A D (openAddr + 96) ∧ (input ≤ openAddr ∧ openAddr + 288 < 2 ^ 42) ∧
        wd m6 xAt = some (.ofNat openAddr) ∧ Keeps laterW g m6 := by
    change (match (Kit.eq (at_ countAt) 3).val m4 with
      | none => Res.no | some true => _ | some false => _) = .ok m6 at h6
    rw [hcnt4] at h6
    rcases hc with rfl | rfl
    · -- `c = 3`: inline at `D + dMore + moreLen + keyLen`
      simp only [decide_true] at h6
      obtain ⟨u1, q1, qa1⟩ := Res.bind_ok h6; obtain ⟨-, eu1⟩ := must_ok q1; rw [eu1] at qa1
      obtain ⟨u2, q2, qa2⟩ := Res.bind_ok qa1; obtain ⟨_, _, _, k2⟩ := put_word (by decide) K4.flat q2
      have G2 := G4.trans (to_laterW k2 (by decide))
      obtain ⟨u3, q3, q4⟩ := Res.bind_ok qa2; obtain ⟨v3, hv3, w3, k3⟩ := put_word (by decide) k2.flat q3
      rw [dAddr G2 (by decide)] at hv3
      rw [← Option.some.inj hv3] at w3
      obtain ⟨_, _, _, k4⟩ := put_word (p := xLeft) (by decide) k3.flat q4
      refine ⟨D + (dMore + moreLen + keyLen), .inl ⟨rfl, by omega⟩, ⟨by omega, by omega⟩,
        (k4.wd k3.flat (by decide) (by decide)).trans w3,
        G2.trans ((to_laterW k3 (by decide)).trans (to_laterW k4 (by decide)))⟩
    · -- `c = 4`: `brought` + `Crossing.next 1210 bKey keyLen`
      simp only [show decide (4 = 3) = false from rfl] at h6
      have r3 := rA 3 (by omega)
      obtain ⟨u1, q1, qa1⟩ := Res.bind_ok h6; obtain ⟨t1, eu1⟩ := must_ok q1; rw [eu1] at qa1
      obtain ⟨u2, q2, qa2⟩ := Res.bind_ok qa1; obtain ⟨v2, hv2, w2, k2⟩ := put_word (by decide) K4.flat q2
      rw [show acct 3 = at_ (table + 8 * 3) from rfl, at_val, wk_later G4 F (by decide) (W.walk.table 3 (by omega))] at hv2; cases hv2
      have G2 := G4.trans (to_laterW k2 (by decide))
      obtain ⟨u3, q3, qa3⟩ := Res.bind_ok qa2; obtain ⟨v3, hv3, w3, k3⟩ := put_word (by decide) k2.flat q3
      rw [dAddr G2 (by decide)] at hv3
      rw [← Option.some.inj hv3] at w3
      have G3' := G2.trans (to_laterW k3 (by decide))
      obtain ⟨u4, q4, qa4⟩ := Res.bind_ok qa3; obtain ⟨v4', hv4', w4', k4⟩ := put_word (by decide) k3.flat q4
      have G4' := G3'.trans (to_laterW k4 (by decide))
      have hfrom4 : wd u4 xFrom = some (.ofNat (A 3)) :=
        (k4.wd k3.flat (by decide) (by decide)).trans ((k3.wd k2.flat (by decide) (by decide)).trans w2)
      have hat4 : wd u4 xAt = some (.ofNat (D + (dMore + moreLen))) :=
        (k4.wd k3.flat (by decide) (by decide)).trans w3
      -- `brought`:
      obtain ⟨u5, q5, qa5⟩ := Res.bind_ok qa4
      obtain ⟨b1, qb1, br1⟩ := Res.bind_ok q5; obtain ⟨-, eb1⟩ := must_ok qb1; rw [eb1] at br1
      obtain ⟨b2, qb2, br2⟩ := Res.bind_ok br1; obtain ⟨tag, htag, wtag, kb2⟩ := put_word (by decide) k4.flat qb2
      have htagG : g.load .b1 (.ofNat (D + (dMore + moreLen))) = some tag := by
        rw [show w1 (at_ xAt) = .ld .b1 (at_ xAt) 0 from rfl, ld_at hat4, off_zero, UInt64.add_zero,
          in_later G4' F ⟨by omega, by omega⟩ .b1] at htag
        exact htag
      have Gb2 := G4'.trans (to_laterW kb2 (by decide))
      obtain ⟨b3, qb3, br3⟩ := Res.bind_ok br2; obtain ⟨v3', hv3', wb3, kb3⟩ := put_word (by decide) kb2.flat qb3
      obtain ⟨x3, y3, hx3, hy3, rfl⟩ := E.bin_some hv3'
      rw [at_val, (kb2.wd k4.flat (by decide) (by decide)).trans hat4] at hx3; cases hx3; cases hy3
      have wb3' : wd b3 xAt = some (.ofNat (D + (dMore + moreLen) + 1)) := wb3.trans (congrArg some (ofNat_add _ 1))
      have Gb3 := Gb2.trans (to_laterW kb3 (by decide))
      obtain ⟨b4, qb4, br4⟩ := Res.bind_ok br3; obtain ⟨_, _, _, kb4⟩ := put_word (by decide) kb3.flat qb4
      have Gb4 := Gb3.trans (to_laterW kb4 (by decide))
      obtain ⟨b5, qb5, br5⟩ := Res.bind_ok br4; obtain ⟨tle, eb5⟩ := must_ok qb5; rw [eb5] at br5
      have wtag4 : wd b4 xNeed = some tag :=
        (kb4.wd kb3.flat (by decide) (by decide)).trans ((kb3.wd kb2.flat (by decide) (by decide)).trans wtag)
      have hat4' : wd b4 xAt = some (.ofNat (D + (dMore + moreLen) + 1)) :=
        (kb4.wd kb3.flat (by decide) (by decide)).trans wb3'
      have hfrom4' : wd b4 xFrom = some (.ofNat (A 3)) :=
        (kb4.wd kb3.flat (by decide) (by decide)).trans ((kb3.wd kb2.flat (by decide) (by decide)).trans
          ((kb2.wd k4.flat (by decide) (by decide)).trans hfrom4))
      have htag01 : tag = 0 ∨ tag = 1 := by
        obtain ⟨x, y, hx, hy, hle⟩ := le_held tle
        rw [at_val, wtag4] at hx; cases hx; cases hy
        have : tag.toNat ≤ 1 := hle
        rcases (by omega : tag.toNat = 0 ∨ tag.toNat = 1) with h0 | h1
        · left; exact UInt64.toNat_inj.mp h0
        · right; exact UInt64.toNat_inj.mp h1
      obtain ⟨b6, qb6, br6⟩ := Res.bind_ok br5
      obtain ⟨b7, qb7, qb8⟩ := Res.bind_ok br6
      obtain ⟨-, eb8⟩ := must_ok qb8; rw [eb8] at qa5
      -- Evaluate the two `.unless` branches of `brought` according to `tag = 0` or `tag = 1`.
      obtain ⟨baseAddr, hbaseTag, hbaseRange, wbytes7, Gb7⟩ :
          ∃ baseAddr,
            ((g.load .b1 (.ofNat (D + dMore + moreLen)) = some 0 ∧ baseAddr = D + dMore + moreLen + 1) ∨
             (g.load .b1 (.ofNat (D + dMore + moreLen)) = some 1 ∧
               ∃ off : UInt64, g.load .b4 (.ofNat (D + dMore + moreLen + 1)) = some off ∧ baseAddr = A 3 + aData + off.toNat)) ∧
            (input ≤ baseAddr ∧ baseAddr + keyLen + 288 < 2 ^ 42) ∧
            wd b7 xBytes = some (.ofNat baseAddr) ∧ Keeps laterW g b7 := by
        rcases htag01 with rfl | rfl
        · -- `tag = 0` (inline)
          rcases unless_ok qb6 with ⟨t6, -⟩ | ⟨-, qb6⟩
          · obtain ⟨x, y, hx, hy, ne⟩ := ne_held t6; rw [at_val, wtag4] at hx; cases hx; cases hy; exact absurd rfl ne
          obtain ⟨c1, hc1, hc2⟩ := Res.bind_ok qb6
          obtain ⟨v1, hv1, wc1, kc1⟩ := put_word (by decide) kb4.flat hc1
          rw [at_val, hat4'] at hv1; cases hv1
          obtain ⟨_, _, _, kc2⟩ := put_word (by decide) kc1.flat hc2
          have wtag6 : wd b6 xNeed = some 0 := (kc2.wd kc1.flat (by decide) (by decide)).trans ((kc1.wd kb4.flat (by decide) (by decide)).trans wtag4)
          rcases unless_ok qb7 with ⟨-, rfl⟩ | ⟨t7, -⟩
          · exact ⟨D + (dMore + moreLen) + 1, .inl ⟨by simpa [Nat.add_assoc] using htagG, by omega⟩, ⟨by omega, by omega⟩,
              (kc2.wd kc1.flat (by decide) (by decide)).trans wc1,
              Gb4.trans ((to_laterW kc1 (by decide)).trans (to_laterW kc2 (by decide)))⟩
          · obtain ⟨x, hx, hy⟩ := ne_false t7; rw [at_val, wtag6] at hx; cases hx; cases hy
        · -- `tag = 1` (buffered in account 3)
          rcases unless_ok qb6 with ⟨-, rfl⟩ | ⟨t6, -⟩
          · rcases unless_ok qb7 with ⟨t7, -⟩ | ⟨-, qb7⟩
            · obtain ⟨x, y, hx, hy, ne⟩ := ne_held t7; rw [at_val, wtag4] at hx; cases hx; cases hy; exact absurd rfl ne
            obtain ⟨c1, hc1, hr1⟩ := Res.bind_ok qb7; obtain ⟨-, ec1⟩ := must_ok hc1; rw [ec1] at hr1
            obtain ⟨c2, hc2, hr2⟩ := Res.bind_ok hr1; obtain ⟨t263, ec2⟩ := must_ok hc2; rw [ec2] at hr2
            obtain ⟨c3, hc3, hc4⟩ := Res.bind_ok hr2
            obtain ⟨v3, hv3, wc3, kc3⟩ := put_word (by decide) kb4.flat hc3
            obtain ⟨_, _, _, kc4⟩ := put_word (by decide) kc3.flat hc4
            -- Parse `v3 = A 3 + aData + off` and bound `off.toNat ≤ L 3 ≤ maxLen` from `t263`!
            obtain ⟨p1, off, hp1, hoff, rfl⟩ := E.bin_some hv3
            obtain ⟨p0, pA, hp0, hpA, rfl⟩ := E.bin_some hp1
            rw [at_val, hfrom4'] at hp0; cases hp0; cases hpA
            have hoffG : g.load .b4 (.ofNat (D + (dMore + moreLen) + 1)) = some off := by
              rw [show Kit.w4 (at_ xAt) = .ld .b4 (at_ xAt) 0 from rfl, ld_at hat4', off_zero, UInt64.add_zero,
                in_later Gb4 F ⟨by omega, by omega⟩ .b4] at hoff
              exact hoff
            have hoffBound : off.toNat ≤ L 3 := by
              obtain ⟨sum_, len_, hsum, hlen, hle⟩ := le_held t263
              obtain ⟨o', ln', ho', hln', rfl⟩ := E.bin_some hsum
              rw [hoff] at ho'; cases ho'
              have hlen3 : len_ = .ofNat (L 3) := by
                rw [show w8 (at_ xFrom) aLen = .ld .b8 (at_ xFrom) aLen from rfl, ld_at hfrom4',
                  ofNat_off _ (by decide), in_later Gb4 F ⟨by omega, by omega⟩ .b8] at hlen
                change wd g (A 3 + aLen) = some len_ at hlen
                rw [W.walk.len 3 (by omega)] at hlen
                exact Option.some.inj hlen.symm
              subst hlen3
              have ho4 : off.toNat < 2 ^ 32 := by
                have := (load_some F hoffG).2; rw [this]
                show (UInt32.toUInt64 _).toNat < 2 ^ 32; rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _
              have hln4 : ln'.toNat < 2 ^ 32 := by
                have hlnG : g.load .b4 (.ofNat (D + (dMore + moreLen) + 1 + 4)) = some ln' := by
                  rw [show Kit.w4 (at_ xAt) 4 = .ld .b4 (at_ xAt) 4 from rfl, ld_at hat4', ofNat_off _ (by decide),
                    in_later Gb4 F ⟨by omega, by omega⟩ .b4] at hln'
                  exact hln'
                have := (load_some F hlnG).2; rw [this]
                show (UInt32.toUInt64 _).toNat < 2 ^ 32; rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _
              have hL3 : L 3 ≤ maxLen := W.walk.most 3 (by omega)
              have hcm : maxLen = 16777216 := rfl
              change (off + ln').toNat ≤ (UInt64.ofNat (L 3)).toNat at hle
              rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), lit_toNat (by omega)] at hle
              omega
            have hL3 : L 3 ≤ maxLen := W.walk.most 3 (by omega)
            have hcm : maxLen = 16777216 := rfl
            have eaddr : UInt64.ofNat (A 3) + UInt64.ofNat aData + off = .ofNat (A 3 + aData + off.toNat) :=
              calc UInt64.ofNat (A 3) + UInt64.ofNat aData + off
                _ = UInt64.ofNat (A 3 + aData) + UInt64.ofNat off.toNat := by rw [ofNat_add, UInt64.ofNat_toNat]
                _ = UInt64.ofNat (A 3 + aData + off.toNat) := ofNat_add _ _
            exact ⟨A 3 + aData + off.toNat,
              .inr ⟨by simpa [Nat.add_assoc] using htagG, off, by simpa [Nat.add_assoc] using hoffG, rfl⟩,
              ⟨by omega, by omega⟩,
              (kc4.wd kc3.flat (by decide) (by decide)).trans (eaddr ▸ wc3),
              Gb4.trans ((to_laterW kc3 (by decide)).trans (to_laterW kc4 (by decide)))⟩
          · obtain ⟨x, hx, hy⟩ := ne_false t6; rw [at_val, wtag4] at hx; cases hx; cases hy
      -- Finish `c = 4`: `put xAt (at_ xBytes)`, `put xLeft (at_ xLen)`, `Crossing.next 1210 bKey keyLen`
      obtain ⟨u6, q6, qa6⟩ := Res.bind_ok qa5
      obtain ⟨v6, hv6, w6, k6⟩ := put_word (by decide) Gb7.flat q6
      rw [at_val, wbytes7] at hv6; cases hv6
      obtain ⟨u7, q7, q8⟩ := Res.bind_ok qa6
      obtain ⟨_, _, _, k7⟩ := put_word (by decide) k6.flat q7
      have hat7 : wd u7 xAt = some (.ofNat baseAddr) := (k7.wd k6.flat (by decide) (by decide)).trans w6
      obtain ⟨-, hat8, -, k8⟩ := next_fs k7.flat (by decide) (by decide) (by decide) hat7 q8
      refine ⟨baseAddr + keyLen, ?_, ⟨by omega, by omega⟩, hat8,
        Gb7.trans (((to_laterW k6 (by decide)).trans (to_laterW k7 (by decide))).trans (to_laterW k8 (by decide)))⟩
      rcases hbaseTag with ⟨ht0, rfl⟩ | ⟨ht1, off, hoff, rfl⟩
      · exact .inr (.inl ⟨rfl, ht0, rfl⟩)
      · exact .inr (.inr ⟨rfl, ht1, off, hoff, rfl⟩)
  -- 7-10. `put qO (at_ bKey)`, `zero 32 (lit bZero)`, `copy 32 (lit zState) (dat dRoot) 0`, `put zInbox (w8 (dat dInbox))`
  obtain ⟨m7, h7, h⟩ := Res.bind_ok h; obtain ⟨_, _, _, K7⟩ := put_word (by decide) G6.flat h7
  obtain ⟨m8, h8, h⟩ := Res.bind_ok h
  have K8 : Keeps [(bZero, 32)] m7 m8 :=
    (footPure_keeps (fun _ => none) (fun _ _ _ _ _ _ hf => by cases hf)
      (n + 1) d (zero 32 (lit bZero)) [(bZero, 8), (bZero + 8, 8), (bZero + 16, 8), (bZero + 24, 8)]
      (by decide +kernel) m7 m8 K7.flat h8).widen (by decide)
  obtain ⟨m9, h9, h⟩ := Res.bind_ok h
  have K9 : Keeps [(zState, 32)] m8 m9 :=
    (footPure_keeps (fun _ => none) (fun _ _ _ _ _ _ hf => by cases hf)
      (n + 1) d (copy 32 (lit zState) (dat dRoot) 0) [(zState, 8), (zState + 8, 8), (zState + 16, 8), (zState + 24, 8)]
      (by decide +kernel) m8 m9 K8.flat h9).widen (by decide)
  obtain ⟨m10, h10, h⟩ := Res.bind_ok h; obtain ⟨_, _, _, K10⟩ := put_word (by decide) K9.flat h10
  have K610 : Keeps [(qO, 8), (bZero, 32), (zState, 32), (zInbox, 8)] m6 m10 :=
    (((K7.mono (by simp)).trans (K8.mono (by simp))).trans (K9.mono (by simp))).trans (K10.mono (by simp))
  have G10 : Keeps laterW g m10 := G6.trans (to_laterW K610 (by decide))
  have wx10 : wd m10 xAt = some (.ofNat openAddr) := (K610.wd G6.flat (by decide) (by decide)).trans wx6
  -- 11. `.call Crossing.fAccount`
  obtain ⟨m11, h11, h⟩ := Res.bind_ok h
  obtain ⟨wopen11, K11⟩ : wd m11 zOpening = some (.ofNat openAddr) ∧ Keeps laterW m10 m11 := by
    have h11 := called_ok fn_account h11
    cases n with
    | zero => cases h11
    | succ n => exact accountF_opens fn_round fn_permute K610.flat wx10 h11
  have G11 : Keeps laterW g m11 := G10.trans K11
  -- Helper: `r = Crossing.rec_ = at_ zOpening + 96` evaluates to `openAddr + 96`.
  have rLd : ∀ {u : GuestMem} {o : Nat}, Keeps laterW g u → wd u zOpening = some (.ofNat openAddr) → o < 192 →
      (w8 rec_ o).val u = wd g (openAddr + 96 + o) := fun {u o} Ku wo ho => by
    have rv : rec_.val u = some (.ofNat (openAddr + 96)) := by
      show ((at_ zOpening).val u).bind (fun a => some (a + 96)) = _
      rw [at_val, wo, Option.bind_some, show (96 : UInt64) = .ofNat 96 from rfl, ofNat_add]
    show (rec_.val u).bind (fun a => u.load .b8 (a + off (.ofNat o))) = _
    rw [rv, Option.bind_some, ofNat_off _ (by omega)]
    exact in_later Ku F ⟨by omega, by omega⟩ .b8
  -- 12. `must 1213 (eq (at_ xLeft) 0)`
  obtain ⟨u, h12, h⟩ := Res.bind_ok h; obtain ⟨-, eu⟩ := must_ok h12; rw [eu] at h; clear h12 eu
  -- 13. `need 1214 [eq (w8 r 64) 5, eq (w8 r 64) 6]`
  obtain ⟨u, h13, h⟩ := Res.bind_ok h
  obtain ⟨tag, htagW, htag56⟩ : ∃ tag, wd g (openAddr + 96 + 64) = some tag ∧ (tag = 5 ∨ tag = 6) := by
    obtain ⟨t, ht, e⟩ := need_held h13
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · obtain ⟨x, a1, a2⟩ := eq_held e; rw [rLd G11 wopen11 (by decide)] at a1; cases a2; exact ⟨5, a1, .inl rfl⟩
    · obtain ⟨x, a1, a2⟩ := eq_held e; rw [rLd G11 wopen11 (by decide)] at a1; cases a2; exact ⟨6, a1, .inr rfl⟩
  rw [need_eq h13] at h; clear h13
  -- 14. `.call fVk`
  obtain ⟨m14, h14, h⟩ := Res.bind_ok h
  have K14 : Keeps Absorb.frameWords m11 m14 := by
    have h14 := called_ok fn_vk h14
    cases n with
    | zero => cases h14
    | succ n => exact framed_foot fn_round fn_permute fn_absorb G11.flat (by decide) h14
  have G14 : Keeps laterW g m14 := G11.trans (to_laterW K14 (by decide))
  have wopen14 : wd m14 zOpening = some (.ofNat openAddr) := (K14.wd G11.flat (by decide) (by decide)).trans wopen11
  -- 15-18. `same 1215`, `must 1215` (x2), `need 1215`
  obtain ⟨u, h15, h⟩ := Res.bind_ok h; rw [(same_words h15).1] at h; clear h15
  obtain ⟨u, h16, h⟩ := Res.bind_ok h; rw [(must_ok h16).2] at h; clear h16
  obtain ⟨u, h17, h⟩ := Res.bind_ok h; rw [(must_ok h17).2] at h; clear h17
  obtain ⟨u, h18, h⟩ := Res.bind_ok h; rw [need_eq h18] at h; clear h18
  -- 19. `put bPort 0`
  obtain ⟨m19, h19, h⟩ := Res.bind_ok h
  obtain ⟨v19, hv19, wport19, K19⟩ := put_word (by decide) G14.flat h19
  cases hv19
  have G19 : Keeps laterW g m19 := G14.trans (to_laterW K19 (by decide))
  have wopen19 : wd m19 zOpening = some (.ofNat openAddr) := (K19.wd G14.flat (by decide) (by decide)).trans wopen14
  -- 20. `.unless (eq (w8 r 160) 0) <| put bPort (w8 r 168)`
  obtain ⟨m20, h20, h⟩ := Res.bind_ok h
  obtain ⟨portTag, held, hpt, hheld, wport20, G20⟩ :
      ∃ (portTag held : UInt64),
        wd g (openAddr + 96 + 160) = some portTag ∧
        ((portTag = 0 ∧ held = 0) ∨ (portTag ≠ 0 ∧ wd g (openAddr + 96 + 168) = some held)) ∧
        wd m20 bPort = some held ∧ Keeps laterW g m20 := by
    rcases unless_ok h20 with ⟨t, rfl⟩ | ⟨t, h20⟩
    · obtain ⟨x, a1, a2⟩ := eq_held t
      rw [rLd G19 wopen19 (by decide)] at a1; cases a2
      exact ⟨0, 0, a1, .inl ⟨rfl, rfl⟩, wport19, G19⟩
    · obtain ⟨x, y, a1, a2, hne⟩ := eq_false t
      rw [rLd G19 wopen19 (by decide)] at a1; cases a2
      obtain ⟨v20, hv20, w20, K20⟩ := put_word (by decide) G19.flat h20
      rw [rLd G19 wopen19 (by decide)] at hv20
      exact ⟨x, v20, a1, .inr ⟨hne, hv20⟩, w20, G19.trans (to_laterW K20 (by decide))⟩
  -- 21. `must 1216 (ne out 0)`
  obtain ⟨u, h21, h⟩ := Res.bind_ok h; obtain ⟨t21, eu⟩ := must_ok h21; rw [eu] at h; clear h21 eu
  obtain ⟨outVal, y21, a21, b21, hne0⟩ := ne_held t21
  cases b21
  change (E.ld .b8 (dat dAmount) 0).val m20 = some outVal at a21
  rw [dLd .b8 G20 (by decide)] at a21
  have hpos : 0 < outVal.toNat := Nat.pos_of_ne_zero fun e => hne0 (UInt64.toNat_inj.mp e)
  -- 22. `must 1216 (lt out limit)`
  obtain ⟨u, h22, h⟩ := Res.bind_ok h; obtain ⟨t22, eu⟩ := must_ok h22; rw [eu] at h; clear h22 eu
  obtain ⟨x22, y22, a22, b22, hltLim⟩ := lt_held t22
  change (E.ld .b8 (dat dAmount) 0).val m20 = some x22 at a22
  rw [dLd .b8 G20 (by decide), a21] at a22; cases a22; cases b22
  -- 23. `must 1216 (le out (at_ bPort))`  <-- M86 TARGET!
  obtain ⟨u, h23, -⟩ := Res.bind_ok h; obtain ⟨t23, -⟩ := must_ok h23
  obtain ⟨x23, y23, a23, b23, hleHeld⟩ := le_held t23
  change (E.ld .b8 (dat dAmount) 0).val m20 = some x23 at a23
  rw [dLd .b8 G20 (by decide), a21] at a23; cases a23
  rw [at_val, wport20] at b23; cases b23
  exact ⟨hc, hsys, ⟨kv, hkv, hkind⟩,
    ⟨openAddr + 96, tag, hrecAt, htagW, htag56, portTag, held, outVal, hpt, hheld, a21, hpos, hltLim, hleHeld⟩⟩

/-- Corollary: a successful `EscapeItem.open_` always opens an account with a nonzero port flag
and port balance at least the requested payout. -/
theorem open_positive_held {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat}
    (B : Began g0 g c A L D l)
    (h : open_.eval S functions (n + 1) d g = .ok g') :
    ∃ (recAddr : Nat) (portTag held outVal : UInt64),
      OpenedRecordAt g c A D recAddr ∧
      wd g (recAddr + 160) = some portTag ∧ portTag ≠ 0 ∧
      wd g (recAddr + 168) = some held ∧
      wd g (D + dAmount) = some outVal ∧
      0 < outVal.toNat ∧ outVal.toNat < limit_.toNat ∧ outVal.toNat ≤ held.toNat := by
  obtain ⟨recAddr, _, hrecAt, -, -, portTag, held, outVal, hpt, hheld, hout, hpos, hlim, hle⟩ := (open_ok B h).record
  rcases hheld with ⟨rfl, rfl⟩ | ⟨hne, hwd⟩
  · exfalso; have : (0 : UInt64).toNat = 0 := rfl; omega
  · exact ⟨recAddr, portTag, held, outVal, hrecAt, hpt, hne, hwd, hout, hpos, hlim, hle⟩

/-- Whenever the requested payout exceeds what the opened account holds (for the 3-account inline form),
`EscapeItem.open_` cannot succeed. -/
theorem open_refuses_over_held {g0 g : GuestMem} {D l : Nat} {A L : Nat → Nat}
    (B : Began g0 g 3 A L D l)
    {portTag held outVal : UInt64}
    (hpt : wd g (D + dMore + moreLen + keyLen + 96 + 160) = some portTag)
    (hheld : (portTag = 0 ∧ held = 0) ∨ (portTag ≠ 0 ∧ wd g (D + dMore + moreLen + keyLen + 96 + 168) = some held))
    (hout : wd g (D + dAmount) = some outVal)
    (hover : held.toNat < outVal.toNat) :
    ∀ n d g', open_.eval S functions (n + 1) d g ≠ .ok g' := by
  intro n d g' h
  obtain ⟨recAddr, _, hrecAt, -, -, pt', held', out', hpt', hheld', hout', -, -, hle⟩ := (open_ok B h).record
  have erec : recAddr = D + dMore + moreLen + keyLen + 96 :=
    hrecAt.unique (.inl ⟨rfl, rfl⟩)
  subst erec
  have ept : pt' = portTag := Option.some.inj (hpt'.symm.trans hpt)
  subst ept
  have eout : out' = outVal := Option.some.inj (hout'.symm.trans hout)
  subst eout
  have eheld : held' = held := by
    rcases hheld with ⟨rfl, rfl⟩ | ⟨hne, hw⟩ <;> rcases hheld' with ⟨e0, rfl⟩ | ⟨hne', hw'⟩
    · rfl
    · exact absurd rfl hne'
    · exact absurd e0 hne
    · exact Option.some.inj (hw'.symm.trans hw)
  subst eheld
  omega

/-- **A success of the deployed `EscapeItem` binary on `opOpen` requests at most what the opened
account holds.** -/
theorem escape_item_opens {out : Assembled} (b : image = .ok out)
    {h : SyscallHandler} (hS : Answers h S) {vm v : VmState}
    (E : Entry vm) (F : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v) :
    ∃ m c A L D l, Began vm.mem m c A L D l ∧
      (vm.mem.load .b1 (.ofNat D) = some (.ofNat opOpen) → Opened m c A D l) := by
  have run := accepted_means b hS E e
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := by
    cases k with
    | zero => cases run
    | succ n => exact ⟨n, rfl⟩
  have hdisp : dispatch = mainOf handlers fHandlers := rfl
  rw [hdisp] at run
  have hnd : (handlers.map (·.1)).Nodup := by decide
  have hsm : ∀ x ∈ handlers, x.1 < 256 := fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp (show handlers.all (fun x => decide (x.1 < 256)) = true by decide) x hx)
  obtain ⟨m0, m1, tag, F1, h0, read, K1, -, x, hx, rfl, m', r, -⟩ :=
    table_runs (fs := functions) (hs := handlers) (first := fHandlers) (fun j x hx => by rw [Nat.zero_add]; exact fn_handler hx) hnd hsm F run
  obtain ⟨c, A, L, D, l, K0, w⟩ := walked F h0
  have t0 : tagAt = heap + 1176 := rfl
  have byte : (w1 ixd).val m0 = vm.mem.load .b1 (.ofNat D) := by
    rw [w1, ixd, ld_at w.data, off_zero, UInt64.add_zero]
    have := w.high; have := w.low
    exact K0.load F (by rw [lit_toNat (by omega)]; intro y hy; cases List.mem_singleton.1 hy; right; simp only [heap, input] at *; omega)
  have first := byte.symm.trans read
  have B : Began vm.mem m1 c A L D l := ⟨F1, w.keeps K0.flat K1 (by intro y hy; cases List.mem_singleton.1 hy; simp only [t0, heap, input]; omega),
    K0.trans (K1.widen fun y hy => by cases List.mem_singleton.1 hy; exact ⟨_, List.mem_singleton_self _, by simp only [t0]; omega⟩)⟩
  refine ⟨m1, c, A, L, D, l, B, fun isOpen => ?_⟩
  have eqx : x = (opOpen, open_) := handler_unique hnd hsm hx (by simp [handlers]) (Option.some.inj (first.symm.trans isOpen))
  subst eqx
  cases n with
  | zero => cases r
  | succ n => exact open_ok B r

end

#assert_std_axioms footPure_keeps fn_round fn_permute fn_absorb fn_create fn_account fn_vk fn_handler accountF_opens framed_foot OpenedRecordAt.unique open_ok open_positive_held open_refuses_over_held escape_item_opens

end SolanaLift.Shown.EscapeItem

