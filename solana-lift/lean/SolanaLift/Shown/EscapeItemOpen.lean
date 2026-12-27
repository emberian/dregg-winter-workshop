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
* `OpenExample.open_example`: concrete runtime, serialized 3-account transaction, and full
  end-to-end `EscapeItem.open_.eval` execution (paying `400 ≤ 1000` out of a shielded account)
  satisfying every hypothesis of `open_ok` and writing `1000` to `nrun (nw 0)` and `400` to
  `nrun (nw 1)`.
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
  have hdm : dMore = 290 := rfl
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

/-! ## Concrete real example meeting every hypothesis of `open_ok` -/

namespace OpenExample

def exProgK : Dg := ⟨21, 0, 0, 0⟩
def exPayerK : Dg := ⟨22, 0, 0, 0⟩
def exRunK : Dg := ⟨23, 0, 0, 0⟩

/-- Concrete 287-byte shielded account key in its 5 framed chunks (`kShape = 16`, `kShape + 8 = 40`, `kTier = 1`). -/
def exKey0 : List UInt8 := List.replicate 50 0
def exKey1 : List UInt8 := List.replicate 50 0
def exKey2 : List UInt8 := List.replicate 50 0
def exKey3 : List UInt8 := List.replicate 40 0 ++ leB 8 (.ofNat startDepth) ++ leB 8 (.ofNat maxDepth) ++ List.replicate 16 0
def exKey4 : List UInt8 := List.replicate 64 0 ++ [1]
def exKey : List UInt8 := exKey0 ++ (exKey1 ++ (exKey2 ++ (exKey3 ++ exKey4)))

theorem exKey_len : exKey.length = keyLen := by
  simp only [exKey, exKey0, exKey1, exKey2, exKey3, exKey4, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, leB_length]; rfl

/-- Framed message hashed by `Notes.vkF` on `exKey`. -/
def exVkMsg : List UInt8 :=
  Absorb.lenBytes "solana-squared.vk.shielded/v5".toUTF8.data.toList ++
  Absorb.lenBytes exKey0 ++ Absorb.lenBytes exKey1 ++ Absorb.lenBytes exKey2 ++
  Absorb.lenBytes exKey3 ++ Absorb.lenBytes exKey4

/-- Symbolic TurboSHAKE256 digest of `exVkMsg` (computed purely symbolically, zero kernel hashing). -/
def exVkDg : Dg :=
  let s := PanZk.Keccak.TurboShake50Slab.state (PanZk.Keccak.TurboShake50Slab.pad exVkMsg)
    (PanZk.Keccak.TurboShake50Slab.blocks exVkMsg.length)
  ⟨s 0, s 1, s 2, s 3⟩

/-- Concrete 192-byte shielded account record: `rec0 = 0`, `rec1 = exVkDg`, `tag = 5`, `portTag = 1`, `held = 1000`. -/
def exRec0 : Dg := Dg.zero
def exRec1 : Dg := exVkDg
def exRec2 : Dg := ⟨5, 0, 0, 0⟩
def exRec3 : Dg := Dg.zero
def exRec4 : Dg := Dg.zero
def exRec5 : Dg := ⟨1, 1000, 0, 0⟩
def exRec : List UInt8 := dgB exRec0 ++ (dgB exRec1 ++ (dgB exRec2 ++ (dgB exRec3 ++ (dgB exRec4 ++ dgB exRec5))))

theorem exRec_len : exRec.length = 192 := by simp [exRec, dgB_length]

/-- Symbolic state root of the 1-tree opening of `exRec` under 32 zero siblings. -/
def exHome : Dg := turbo Dg.zero exRec0
def exLeaf : Dg := turbo (turbo (turbo (turbo (turbo exHome exRec1) exRec2) exRec3) exRec4) exRec5
def exRoot1 : Dg := climb turbo (List.replicate 32 Dg.zero) (digit 0 exHome.nat) exLeaf
def exStateRoot : Dg :=
  turbo (turbo (turbo Dg.zero (turbo (turbo (turbo Dg.zero exRoot1) Dg.zero) Dg.zero)) Dg.zero) Dg.zero

/-- Concrete 1930-byte `opOpen` instruction data:
`kNote = 1`, `dRoot = exStateRoot`, `dPins[128] = 1`, **`dAmount = 400`** (`0 < 400 < limit_`, `400 ≤ 1000`),
`dItem = 1`, `exKey`, 96-byte zero opening header, `exRec`, `M = 1` tree, 32 zero siblings. -/
def exData : List UInt8 :=
  [.ofNat opOpen] ++ (List.replicate 8 0 ++ ([.ofNat kNote] ++ (List.replicate 32 0 ++
    (dgB exStateRoot ++ (leB 8 0 ++ (List.replicate 128 0 ++ (leB 8 1 ++ (List.replicate 32 0 ++
      (leB 8 400 ++ (leB 8 1 ++ (List.replicate 24 0 ++ (List.replicate 33 0 ++
        (exKey ++ (List.replicate 96 0 ++ (exRec ++ (leB 8 1 ++ List.replicate 1024 0))))))))))))))))

theorem exData_len : exData.length = 1930 := by
  simp only [exData, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    dgB_length, leB_length, exKey_len, exRec_len, keyLen]

/-- Concrete account helper. -/
def exAcc (o : Dg) (lam : UInt64) (d : List UInt8) : Acc :=
  ⟨memWith (List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d)))), input⟩

theorem exAcc_full {o : Dg} {lam : UInt64} {d : List UInt8} (hd : d.length < 2 ^ 20) :
    Full (exAcc o lam d) ∧ (exAcc o lam d).hw aLen = some (.ofNat d.length) ∧
    (exAcc o lam d).hw aLamports = some lam ∧
    (∀ j, j < 4 → (exAcc o lam d).hw (aOwner + 8 * j) = some (wAt (memWith (dgB o)) (.ofNat (input + 8 * j)))) := by
  have short : (List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d)))).length < 2 ^ 31 := by
    simp only [List.length_append, List.length_replicate, dgB_length, leB_length]; omega
  have F := mem_flat short
  have i0 : input = 17179869184 := rfl
  have a1 : aOwner = 40 := rfl; have a3 : aLamports = 72 := rfl; have a4 : aLen = 80 := rfl
  have p1 := mem_part (a := List.replicate 40 0) (b := dgB o) (c := leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d)) short
  have c2 : List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))) =
      (List.replicate 40 0 ++ dgB o) ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d)) := by simp only [List.append_assoc]
  have p2 := mem_part (by rw [← c2]; exact short)
  have c3 : List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))) =
      (List.replicate 40 0 ++ dgB o ++ leB 8 lam) ++ (leB 8 (.ofNat d.length) ++ d) := by simp only [List.append_assoc]
  have p3 := mem_part (by rw [← c3]; exact short)
  have p4 := mem_part (a := List.replicate 40 0) (b := dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))) (c := [])
    (by rw [List.append_nil]; exact short)
  rw [← c2] at p2; rw [← c3] at p3; rw [List.append_nil] at p4
  simp only [List.length_append, List.length_replicate, dgB_length, leB_length] at p1 p2 p3 p4
  have len : (exAcc o lam d).hw aLen = some (.ofNat d.length) := Vault.word_of F p3.1 p3.2
  have hlam : (exAcc o lam d).hw aLamports = some lam := Vault.word_of F p2.1 p2.2
  have ln : (exAcc o lam d).len = d.length := by unfold Acc.len; rw [len]; exact lit_toNat (by omega)
  refine ⟨⟨F, ⟨Nat.le_refl _, by show input < _; decide⟩, by rw [ln]; exact Nat.le_trans (Nat.le_of_lt hd) (by decide),
    by rw [ln]; intro i hi; exact p4.2 i (by omega)⟩, len, hlam, fun j hj => ?_⟩
  have q1 : bytesAt (exAcc o lam d).g (.ofNat (input + (aOwner + 8 * j))) 8 = bytesAt (memWith (dgB o)) (.ofNat (input + 8 * j)) 8 := by
    have c1 := p1.1
    have c0 := (mem_part (a := []) (b := dgB o) (c := []) (by simp [dgB_length])).1
    simp only [List.length_nil, Nat.add_zero, List.nil_append, List.append_nil] at c0
    refine List.ext_getElem (by simp [bytesAt]) fun k hk1 hk2 => ?_
    have hlt : 8 * j + k < 32 := by simp [bytesAt] at hk1; omega
    have g1 := congrArg (fun l : List UInt8 => l[8 * j + k]?) c1
    have g2 := congrArg (fun l : List UInt8 => l[8 * j + k]?) c0
    have eq12 := g1.trans g2.symm
    simp only [bytesAt, dgB_length, List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq] at eq12
    simp only [bytesAt, List.getElem_map, List.getElem_range]
    rw [ofNat_add, ofNat_add] at eq12
    rw [ofNat_add, ofNat_add]
    have h1 : input + (aOwner + 8 * j) + k = input + 40 + (8 * j + k) := by omega
    have h2 : input + 8 * j + k = input + (8 * j + k) := by omega
    rwa [h1, h2]
  have r1 : Readable (memWith (List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))))) (.ofNat (input + (aOwner + 8 * j))) 8 := fun k hk => by
    have := p1.2 (8 * j + k) (by omega)
    rw [ofNat_add] at this
    rw [ofNat_add]
    rwa [show input + (aOwner + 8 * j) + k = input + 40 + (8 * j + k) by omega]
  show (memWith (List.replicate 40 0 ++ (dgB o ++ (leB 8 lam ++ (leB 8 (.ofNat d.length) ++ d))))).load .b8 (.ofNat (input + (aOwner + 8 * j))) = _
  rw [load_word F r1]
  refine congrArg some (leB_inj ?_)
  change leB 8 (wAt (exAcc o lam d).g (.ofNat (input + (aOwner + 8 * j)))) = leB 8 (wAt (memWith (dgB o)) (.ofNat (input + 8 * j)))
  rw [← bytes_word, ← bytes_word]
  exact q1

def exWorld : World := fun _ => exAcc Dg.zero 1000 []

def exSlots : List Passed :=
  [.new exPayerK true true, .new exRunK false true, .new Dg.zero false false]

theorem ex_allowed : Allowed exWorld exSlots := by
  refine ⟨by decide, fun i j k s w s' w' hi hj => ?_, fun i j h => ?_, fun _ _ _ _ _ => (exAcc_full (by decide)).1⟩
  · have eqi : (i = 0 ∧ k = exPayerK) ∨ (i = 1 ∧ k = exRunK) ∨ (i = 2 ∧ k = Dg.zero) := by
      match i, hi with
      | 0, hi => cases hi; exact .inl ⟨rfl, rfl⟩
      | 1, hi => cases hi; exact .inr (.inl ⟨rfl, rfl⟩)
      | 2, hi => cases hi; exact .inr (.inr ⟨rfl, rfl⟩)
      | i + 3, hi => simp [exSlots] at hi
    have eqj : (j = 0 ∧ k = exPayerK) ∨ (j = 1 ∧ k = exRunK) ∨ (j = 2 ∧ k = Dg.zero) := by
      match j, hj with
      | 0, hj => cases hj; exact .inl ⟨rfl, rfl⟩
      | 1, hj => cases hj; exact .inr (.inl ⟨rfl, rfl⟩)
      | 2, hj => cases hj; exact .inr (.inr ⟨rfl, rfl⟩)
      | j + 3, hj => simp [exSlots] at hj
    rcases eqi with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;> rcases eqj with ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ <;>
      first | rfl | exact absurd (e1.symm.trans e2) (by decide)
  · match i, h with
    | 0, h | 1, h | 2, h => cases h
    | i + 3, h => simp [exSlots] at h

open Classical in
/-- Concrete runtime for `open_example`: derives `exRunK`, reports rent (1 lamport/byte, 1.0x),
hashes to 32 zero bytes, and succeeds on System CPIs. -/
noncomputable def exOpenRuntime : Runtime := fun name vs g =>
  if Flat g then
    if name = sysFindPda then match vs with
      | [_, _, _, out, bump] => ((Vault.write (dgB exRunK) out g).bind (Vault.write [255] bump)).map (0, ·)
      | _ => none
    else if name = sysRent then match vs with
      | [a] => (Vault.write (leB 8 1 ++ leB 8 0x3FF0000000000000 ++ List.replicate 8 0) a g).map (0, ·)
      | _ => none
    else if name = sysKeccak then match vs with
      | [_, _, out] => (Vault.write (List.replicate 32 0) out g).map (0, ·)
      | _ => none
    else if name = sysInvoke then some (0, g)
    else none
  else none

/-! ### Forward evaluation helpers for `open_.eval` -/

private def Goes (d : Nat) (s : Stm) (g g' : GuestMem) : Prop :=
  ∃ n, s.eval exOpenRuntime functions (n + 1) d g = .ok g'

private theorem Goes.seq {d : Nat} {a b : Stm} {g m g' : GuestMem}
    (h1 : Goes d a g m) (h2 : Goes d b m g') : Goes d (a ++ b) g g' := by
  obtain ⟨n1, h1⟩ := h1; obtain ⟨n2, h2⟩ := h2
  refine ⟨max n1 n2, ?_⟩
  have h1' := Stm.eval_le (Nat.add_le_add_right (Nat.le_max_left n1 n2) 1) h1
  have h2' := Stm.eval_le (Nat.add_le_add_right (Nat.le_max_right n1 n2) 1) h2
  change (a.eval exOpenRuntime functions (max n1 n2 + 1) d g).bind (b.eval exOpenRuntime functions (max n1 n2 + 1) d) = .ok g'
  rw [h1']; exact h2'

private theorem Goes.must_ {d r : Nat} {t : Test} {g : GuestMem} (ht : t.val g = some true) : Goes d (must r t) g g :=
  ⟨0, by change (match t.val g with | none => Res.no | some true => .ok g | some false => .no) = .ok g; rw [ht]⟩

private theorem Goes.unless_skip {d : Nat} {t : Test} {s : Stm} {g : GuestMem} (ht : t.val g = some true) :
    Goes d (.unless t s) g g :=
  ⟨0, by change (match t.val g with | none => Res.no | some true => .ok g | some false => _) = .ok g; rw [ht]⟩

private theorem Goes.unless_run {d : Nat} {t : Test} {s : Stm} {g g' : GuestMem}
    (ht : t.val g = some false) (hs : Goes d s g g') : Goes d (.unless t s) g g' := by
  obtain ⟨n, hs⟩ := hs
  exact ⟨n, by change (match t.val g with | none => Res.no | some true => .ok g | some false => _) = .ok g'; rw [ht]; exact hs⟩

private theorem Goes.ite_true {d : Nat} {t : Test} {a b : Stm} {g g' : GuestMem}
    (ht : t.val g = some true) (ha : Goes d a g g') : Goes d (.ite t a b) g g' := by
  obtain ⟨n, ha⟩ := ha
  exact ⟨n, by change (match t.val g with | none => Res.no | some true => _ | some false => _) = .ok g'; rw [ht]; exact ha⟩

private theorem Goes.call_ {d f : Nat} {b : Stm} {g g' : GuestMem}
    (hd : d < 63) (hf : functions[f]? = some b) (hb : Goes (d + 1) b g g') : Goes d (.call f) g g' := by
  obtain ⟨n, hb⟩ := hb
  refine ⟨n + 1, ?_⟩
  change (if d < 63 then match functions[f]? with | some b => b.eval exOpenRuntime functions (n + 1) (d + 1) g | none => Res.no else .no) = .ok g'
  rw [ite_eq_left hd, hf]; exact hb

private theorem Goes.loop_last {d : Nat} {s : Stm} {t : Test} {g g' : GuestMem}
    (hs : Goes d s g g') (ht : t.val g' = some false) : Goes d (.loop s t) g g' := by
  obtain ⟨n, hs⟩ := hs
  refine ⟨n, ?_⟩
  change (s.eval exOpenRuntime functions (n + 1) d g).bind (fun u => match t.val u with | none => Res.no | some true => _ | some false => .ok u) = .ok g'
  rw [hs]; show (match t.val g' with | none => Res.no | some true => _ | some false => .ok g') = .ok g'; rw [ht]

private theorem Goes.loop_step {d : Nat} {s : Stm} {t : Test} {g m g' : GuestMem}
    (hs : Goes d s g m) (ht : t.val m = some true) (hrest : Goes d (.loop s t) m g') : Goes d (.loop s t) g g' := by
  obtain ⟨n1, hs⟩ := hs; obtain ⟨n2, hrest⟩ := hrest
  refine ⟨max n1 n2 + 1, ?_⟩
  have hs' := Stm.eval_le (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_left n1 n2) (Nat.le_succ _)) 1) hs
  have hr' := Stm.eval_le (Nat.add_le_add_right (Nat.le_max_right n1 n2) 1) hrest
  change (s.eval exOpenRuntime functions (max n1 n2 + 2) d g).bind (fun u => match t.val u with | none => Res.no | some true => (Stm.loop s t).eval exOpenRuntime functions (max n1 n2 + 1) d u | some false => .ok u) = .ok g'
  rw [hs']; show (match t.val m with | none => Res.no | some true => _ | some false => .ok m) = .ok g'; rw [ht]; exact hr'

private theorem st_go {d : Nat} {w : MemWidth} {a e : E} {o : Nat} {addr v : UInt64} {g : GuestMem}
    (F : Flat g) (ha : a.val g = some addr) (he : e.val g = some v)
    (rd : Readable g (addr + off (.ofNat o)) (size w)) (hi : 2 ^ 32 ≤ (addr + off (.ofNat o)).toNat) :
    ∃ g', Goes d (.st w a o e) g g' ∧ g.store w (addr + off (.ofNat o)) v = some g' := by
  obtain ⟨g', hg'⟩ := store_some F v rd hi
  refine ⟨g', ⟨0, ?_⟩, hg'⟩
  show Res.of ((a.val g).bind fun x => (e.val g).bind fun y => g.store w (x + off (.ofNat o)) y) = .ok g'
  rw [ha, Option.bind_some, he, Option.bind_some, hg']; rfl

private theorem heap_st_go {d : Nat} {w : MemWidth} {p o : Nat} {e : E} {v : UInt64} {g : GuestMem}
    (F : Flat g) (R : Roomy 32768 g) (ho : o < 32768) (hp : heap ≤ p + o ∧ p + o + size w ≤ heap + 32768)
    (he : e.val g = some v) :
    ∃ g', Goes d (.st w (lit p) o e) g g' ∧ Keeps [(p + o, size w)] g g' ∧ g.store w (.ofNat (p + o)) v = some g' := by
  have h0 : heap = 12884901888 := rfl
  have eq_a : UInt64.ofNat p + off (.ofNat o) = .ofNat (p + o) := ofNat_off p ho
  have np : (UInt64.ofNat (p + o)).toNat = p + o := lit_toNat (by omega)
  obtain ⟨g', hg, hs⟩ := st_go (d := d) (w := w) (a := lit p) (o := o) F rfl he (by rw [eq_a]; exact heap_there R (by rw [np]; exact hp)) (by rw [eq_a, np]; omega)
  rw [eq_a] at hs
  have K := store_keeps F hs
  rw [np] at K
  exact ⟨g', hg, K, hs⟩

private theorem heap_put_go {d p : Nat} {e : E} {v : UInt64} {g : GuestMem}
    (F : Flat g) (R : Roomy 32768 g) (hp : heap ≤ p ∧ p + 8 ≤ heap + 32768)
    (he : e.val g = some v) :
    ∃ g', Goes d (put p e) g g' ∧ Keeps [(p, 8)] g g' ∧ g.store .b8 (.ofNat p) v = some g' := by
  obtain ⟨g', hg, K, hs⟩ := heap_st_go (d := d) (w := .b8) (p := p) (o := 0) F R (by decide) (by simpa [size] using hp) he
  simpa [size] using ⟨g', hg, K, hs⟩

private theorem same32_goes {d r oa ob : Nat} {a b : E} {g : GuestMem}
    (h : ∀ j, j < 4 → ∃ x, (w8 a (oa + 8 * j)).val g = some x ∧ (w8 b (ob + 8 * j)).val g = some x) :
    Goes d (same r 32 a b oa ob) g g := by
  have one : ∀ j, j < 4 → Goes d (must r (Kit.eq (w8 a (oa + 8 * j)) (w8 b (ob + 8 * j)))) g g := fun j hj => by
    obtain ⟨x, h1, h2⟩ := h j hj
    exact .must_ (by rw [test_val h1 h2]; simp [Kit.eq, evalJcc64])
  exact (one 0 (by decide)).seq ((one 1 (by decide)).seq ((one 2 (by decide)).seq (one 3 (by decide))))

/-- `permuteF fRound` always succeeds in `functions` whenever the heap is whole. -/
private theorem permute_goes_fn {d : Nat} {g : GuestMem} (hd : d < 62) (F : Flat g) (R : Roomy 32768 g) :
    ∃ g', Goes d (.call fPermute) g g' ∧ Keeps [(lanes, 448)] g g' := by
  have h0 : heap = 12884901888 := rfl
  have cr : roundAt = 12884903528 := rfl
  have one : ∀ (c : UInt64) {u : GuestMem}, Flat u → Roomy 32768 u →
      ∃ v, Goes (d + 1) (put roundAt (.lit c) ++ .call fRound) u v ∧ Flat v ∧ Roomy 32768 v := fun c {u} Fu Ru => by
    obtain ⟨m, hm, Km, -⟩ := heap_put_go (d := d + 1) (p := roundAt) (e := .lit c) Fu Ru (by decide) rfl
    have Rm := Ru.keeps (Km.widen (W' := [(heap, 32768)]) fun x hx => by cases List.mem_singleton.1 hx; exact ⟨_, List.mem_singleton_self _, by decide⟩)
    obtain ⟨_, v, ev, Kv⟩ := raw_goes_ roundText (R := fun _ => 0) round_fine (fun _ _ h => by cases h) Km.flat Rm
    have er : Goes (d + 1) (.call fRound) m v := Goes.call_ (by omega) fn_round ⟨0, by
      show Res.of ((rawRun roundText (fun _ => 0, m)).map (·.2)) = .ok v; rw [ev]; rfl⟩
    exact ⟨v, hm.seq er, Kv.flat, Rm.keeps Kv⟩
  have all : ∀ (l : List UInt64) {u : GuestMem}, Flat u → Roomy 32768 u →
      ∃ v, Goes (d + 1) (.all (l.map fun c => put roundAt (.lit c) ++ .call fRound)) u v := fun l => by
    induction l with
    | nil => intro u _ _; exact ⟨u, ⟨0, rfl⟩⟩
    | cons c l ih =>
      intro u Fu Ru
      obtain ⟨m, rm, Fm, Rm⟩ := one c Fu Ru
      cases l with
      | nil => exact ⟨m, rm⟩
      | cons c' l => obtain ⟨v, rv⟩ := ih Fm Rm; exact ⟨v, rm.seq rv⟩
  obtain ⟨g', r⟩ := all rounds12 F R
  have hc : Goes d (.call fPermute) g g' := Goes.call_ (by omega) fn_permute r
  obtain ⟨n, hn⟩ := hc
  exact ⟨g', ⟨n, hn⟩, (permute_ok fn_round F (called_ok fn_permute hn)).2⟩

/-- `copy k` into a heap address `[dst + oa, dst + oa + k)` succeeds whenever source bytes are readable. -/
private theorem copy_heap_goes {d k dst oa ob : Nat} {b : E} {B : UInt64} {g : GuestMem}
    (F : Flat g) (R : Roomy 32768 g) (hb : ∀ m, Keeps [(dst + oa, k)] g m → b.val m = some B)
    (hdst : heap ≤ dst + oa ∧ dst + oa + k ≤ heap + 32768 ∧ oa + k < 32768)
    (hsrc : ob + k < 32768 ∧ Readable g (B + off (.ofNat ob)) k) :
    ∃ g', Goes d (copy k (lit dst) b oa ob) g g' ∧ Keeps [(dst + oa, k)] g g' := by
  have go : ∀ (ps : List (MemWidth × Nat)) {u : GuestMem},
      (∀ x ∈ ps, x.2 + size x.1 ≤ k) → Keeps [(dst + oa, k)] g u →
      ∃ v, Goes d (.all (ps.map fun (w, o) => .st w (lit dst) (oa + o) (.ld w b (ob + o)))) u v ∧ Keeps [(dst + oa, k)] g v := fun ps => by
    induction ps with
    | nil => intro u _ Ku; exact ⟨u, ⟨0, rfl⟩, Ku⟩
    | cons x xs ih =>
      intro u hps Ku
      have hx := hps x List.mem_cons_self
      have rd1 : Readable u (B + off (.ofNat (ob + x.2))) (size x.1) := fun j hj => by
        rw [Ku.rd]
        have := hsrc.2 (x.2 + j) (by omega)
        rwa [add_off B (by omega), UInt64.add_assoc, ofNat_add]
      have lv : (E.ld x.1 b (ob + x.2)).val u = some (wordOf (memOf u).byte (B + off (.ofNat (ob + x.2))) x.1) := by
        show (b.val u).bind (fun p => u.load x.1 (p + off (.ofNat (ob + x.2)))) = _
        rw [hb u Ku, Option.bind_some]; exact load_word Ku.flat rd1
      have Ru := R.keeps (Ku.widen (W' := [(heap, 32768)]) fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, hdst.1, hdst.2.1⟩)
      obtain ⟨m, hm, Km, -⟩ := heap_st_go (d := d) (w := x.1) (p := dst) (o := oa + x.2) Ku.flat Ru (by omega) (by omega) lv
      have Km' : Keeps [(dst + oa, k)] u m := Km.widen fun w hw => by
        cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by omega⟩
      have Ku' := Ku.trans Km'
      cases xs with
      | nil => exact ⟨m, hm, Ku'⟩
      | cons y ys =>
        obtain ⟨v, hv, Kv⟩ := ih (fun z hz => hps z (List.mem_cons_of_mem _ hz)) Ku'
        exact ⟨v, hm.seq hv, Kv⟩
  have hpi : ∀ x ∈ pieces k, x.2 + size x.1 ≤ k := by
    intro x hx
    simp only [pieces, List.mem_append, List.mem_map, List.mem_range, List.mem_ite_nil_right, List.mem_singleton] at hx
    rcases hx with ((⟨i, hi, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp [size] <;> omega
  exact go (pieces k) hpi (.refl F)

/-- `zero 32 (lit dst)` writes 4 zero words at `dst` and leaves `dgAt4 = Dg.zero`. -/
private theorem zero32_heap_goes {d dst : Nat} {g : GuestMem}
    (F : Flat g) (R : Roomy 32768 g) (hdst : heap ≤ dst ∧ dst + 32 ≤ heap + 32768) :
    ∃ g', Goes d (zero 32 (lit dst)) g g' ∧ Keeps [(dst, 32)] g g' ∧ dgAt4 g' (.ofNat dst) = Dg.zero := by
  have h0 : heap = 12884901888 := rfl
  have step : ∀ {u : GuestMem} (i : Nat), i < 4 → Keeps [(dst, 32)] g u →
      ∃ v, Goes d (.st .b8 (lit dst) (0 + 8 * i) 0) u v ∧ wd v (dst + 8 * i) = some 0 ∧ Keeps [(dst + 8 * i, 8)] u v := fun {u} i hi Ku => by
    have Ru := R.keeps (Ku.widen (W' := [(heap, 32768)]) fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, hdst.1, hdst.2⟩)
    obtain ⟨v, hv, Kv, hs⟩ := heap_st_go (d := d) (w := .b8) (p := dst) (o := 0 + 8 * i) (e := 0) Ku.flat Ru (by omega) (by simp [size]; omega) rfl
    rw [Nat.zero_add] at Kv hs
    exact ⟨v, hv, store_load Ku.flat hs, by simpa [size] using Kv⟩
  have wide : ∀ {u v : GuestMem} {i : Nat}, i < 4 → Keeps [(dst + 8 * i, 8)] u v → Keeps [(dst, 32)] u v := fun hi K =>
    K.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by omega⟩
  obtain ⟨m1, e1, w1, k1⟩ := step 0 (by decide) (.refl F); have K1 := wide (by decide) k1
  obtain ⟨m2, e2, w2, k2⟩ := step 1 (by decide) K1; have K2 := K1.trans (wide (by decide) k2)
  obtain ⟨m3, e3, w3, k3⟩ := step 2 (by decide) K2; have K3 := K2.trans (wide (by decide) k3)
  obtain ⟨m4, e4, w4, k4⟩ := step 3 (by decide) K3; have K4 := K3.trans (wide (by decide) k4)
  have still : ∀ {u v : GuestMem} {i j : Nat}, i < 4 → j < 4 → i ≠ j → Flat u → Keeps [(dst + 8 * j, 8)] u v → wd v (dst + 8 * i) = wd u (dst + 8 * i) :=
    fun hi hj ne Fu k => k.wd Fu (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
  have z0 : wd m4 (dst + 8 * 0) = some 0 := by rw [still (by decide) (by decide) (by decide) k3.flat k4, still (by decide) (by decide) (by decide) k2.flat k3, still (by decide) (by decide) (by decide) k1.flat k2, w1]
  have z1 : wd m4 (dst + 8 * 1) = some 0 := by rw [still (by decide) (by decide) (by decide) k3.flat k4, still (by decide) (by decide) (by decide) k2.flat k3, w2]
  have z2 : wd m4 (dst + 8 * 2) = some 0 := by rw [still (by decide) (by decide) (by decide) k3.flat k4, w3]
  refine ⟨m4, e1.seq (e2.seq (e3.seq e4)), K4, ?_⟩
  rw [dgAt4_of (by simpa using z0) z1 z2 w4]; rfl

/-- `clearFrom i` succeeds for any `i < 25` when the heap is whole, writing `[(lanes, 200)]`. -/
private theorem clearFrom_goes {d i : Nat} {g : GuestMem} (hi : i < 25) (F : Flat g) (R : Roomy 32768 g) :
    ∃ g', Goes d (clearFrom i) g g' ∧ Keeps [(lanes, 200)] g g' := by
  have cl : lanes = 12884903088 := rfl
  have h0 : heap = 12884901888 := rfl
  have go : ∀ (l : List Nat) {u : GuestMem}, l ≠ [] → (∀ j ∈ l, i + j < 25) → Keeps [(lanes, 200)] g u →
      ∃ v, Goes d (.all (l.map fun j => Stm.st .b8 (lit lanes) (8 * (i + j)) 0)) u v ∧ Keeps [(lanes, 200)] g v := fun l => by
    induction l with
    | nil => intro _ h; exact absurd rfl h
    | cons j js ih =>
      intro u _ hlt Ku
      have hj := hlt j List.mem_cons_self
      have Ru := R.keeps (Ku.widen (W' := [(heap, 32768)]) fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)
      obtain ⟨m, hm, Km, -⟩ := heap_st_go (d := d) (w := .b8) (p := lanes) (o := 8 * (i + j)) (e := 0) Ku.flat Ru (by omega) (by simp [size]; omega) rfl
      have Ku' := Ku.trans (Km.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by simp [size]; omega⟩)
      cases js with
      | nil => exact ⟨m, hm, Ku'⟩
      | cons j' js' =>
        obtain ⟨v, hv, Kv⟩ := ih (by simp) (fun z hz => hlt z (List.mem_cons_of_mem _ hz)) Ku'
        exact ⟨v, hm.seq hv, Kv⟩
  exact go (List.range (25 - i)) (by intro h; have := congrArg List.length h; simp at this; omega)
    (fun j hj => by have := List.mem_range.1 hj; omega) (.refl F)

/-- `compress fPermute (lit dst) a b 0 oa ob` goes through and computes `turbo` symbolically! -/
private theorem compress_goes {d dst oa ob : Nat} {a b : E} {A B : UInt64} {g : GuestMem}
    (hd : d < 62) (F : Flat g) (R : Roomy 32768 g)
    (ha : ∀ m, Keeps [(lanes, 448)] g m → a.val m = some A)
    (hb : ∀ m, Keeps [(lanes, 448)] g m → b.val m = some B)
    (hdst : heap ≤ dst ∧ dst + 32 ≤ heap + 32768 ∧ Off [(lanes, 448)] dst 32)
    (hA : oa + 32 < 32768 ∧ Readable g (A + off (.ofNat oa)) 32 ∧ (A + off (.ofNat oa)).toNat + 32 ≤ 2 ^ 64 ∧ Off [(lanes, 448)] (A + off (.ofNat oa)).toNat 32)
    (hB : ob + 32 < 32768 ∧ Readable g (B + off (.ofNat ob)) 32 ∧ (B + off (.ofNat ob)).toNat + 32 ≤ 2 ^ 64 ∧ Off [(lanes, 448)] (B + off (.ofNat ob)).toNat 32) :
    ∃ g', Goes d (compress fPermute (lit dst) a b 0 oa ob) g g' ∧
      dgAt4 g' (.ofNat dst) = turbo (dgAt4 g (A + off (.ofNat oa))) (dgAt4 g (B + off (.ofNat ob))) ∧
      Keeps [(lanes, 448), (dst, 32)] g g' := by
  have cl : lanes = 12884903088 := rfl
  have h0 : heap = 12884901888 := rfl
  have toL : ∀ {u v : GuestMem} {o c : Nat}, Keeps [(o, c)] u v → lanes ≤ o → o + c ≤ lanes + 448 → Keeps [(lanes, 448)] u v :=
    fun K h1 h2 => K.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by omega⟩
  have toH : ∀ {u v : GuestMem}, Keeps [(lanes, 448)] u v → Keeps [(heap, 32768)] u v :=
    fun K => K.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩
  obtain ⟨m1, e1, k1⟩ := clearFrom_goes (d := d) (i := 8) (by decide) F R
  have K1 := toL k1 (by decide) (by decide)
  obtain ⟨m2, e2, k2⟩ := copy_heap_goes (d := d) (k := 32) (dst := lanes) (oa := 0) (ob := oa) (b := a) (B := A)
    K1.flat (R.keeps (toH K1)) (fun m Km => ha m (K1.trans (toL Km (by decide) (by decide))))
    (by decide) ⟨hA.1, fun i hi => by rw [K1.rd]; exact hA.2.1 i hi⟩
  have K2 := K1.trans (toL k2 (by decide) (by decide))
  obtain ⟨m3, e3, k3⟩ := copy_heap_goes (d := d) (k := 32) (dst := lanes) (oa := 32) (ob := ob) (b := b) (B := B)
    K2.flat (R.keeps (toH K2)) (fun m Km => hb m (K2.trans (toL Km (by decide) (by decide))))
    (by decide) ⟨hB.1, fun i hi => by rw [K2.rd]; exact hB.2.1 i hi⟩
  have K3 := K2.trans (toL k3 (by decide) (by decide))
  obtain ⟨m4, e4, k4, -⟩ := heap_st_go (d := d) (w := .b8) (p := lanes) (o := 64) (e := 0x1F) K3.flat (R.keeps (toH K3)) (by decide) (by decide) rfl
  have K4 := K3.trans (toL k4 (by decide) (by decide))
  obtain ⟨m5, e5, k5, -⟩ := heap_st_go (d := d) (w := .b8) (p := lanes) (o := 128) (e := .lit 0x8000000000000000) K4.flat (R.keeps (toH K4)) (by decide) (by decide) rfl
  have K5 := K4.trans (toL k5 (by decide) (by decide))
  obtain ⟨m6, e6, k6⟩ := permute_goes_fn (d := d) hd K5.flat (R.keeps (toH K5))
  have K6 := K5.trans k6
  have R6 := R.keeps (toH K6)
  obtain ⟨m7, e7, k7⟩ := copy_heap_goes (d := d) (k := 32) (dst := dst) (oa := 0) (ob := 0) (b := lit lanes) (B := .ofNat lanes)
    K6.flat R6 (fun _ _ => rfl) ⟨hdst.1, hdst.2.1, by decide⟩
    ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there R6 (by decide)⟩
  have hcomp : Goes d (compress fPermute (lit dst) a b 0 oa ob) g m7 :=
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7)))))
  obtain ⟨n, hn⟩ := hcomp
  have d0 : UInt64.ofNat dst + off (.ofNat 0) = .ofNat dst := by rw [off_zero, UInt64.add_zero]
  have dN : (UInt64.ofNat dst).toNat = dst := lit_toNat (by omega)
  obtain ⟨hdg, hK⟩ := compress_ok fn_round fn_permute F (O := .ofNat dst) (oo := 0) (fun _ _ => rfl) ha hb
    (by decide) hA.1 hB.1 (by rw [d0, dN]; omega) hA.2.2.1 hB.2.2.1 (by rw [d0, dN]; exact hdst.2.2) hA.2.2.2 hB.2.2.2 hn
  rw [d0] at hdg hK; rw [dN] at hK
  exact ⟨m7, ⟨n, hn⟩, hdg, hK⟩

/-- `absorbF fPermute` goes through for any readable input slice outside `hashWords`. -/
private theorem absorbF_goes {d : Nat} (hd : d < 62) :
    ∀ (l : Nat) {p : Nat} {a : UInt64} {g : GuestMem},
      Flat g → Roomy 32768 g → p < 136 → wd g sPos = some (.ofNat p) →
      wd g sFrom = some a → wd g sLeft = some (.ofNat l) →
      a.toNat + l < 2 ^ 63 → Readable g a l → Off Absorb.hashWords a.toNat l →
      ∃ g', Goes d (absorbF fPermute) g g' ∧ Keeps Absorb.hashWords g g' ∧ ∃ q, wd g' sPos = some (.ofNat q) ∧ q < 136 := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro p a g F R hp pos hfrom hleft hsm hrd haway
    have cl : lanes = 12884903088 := rfl
    have cp : sPos = 12884903536 := rfl
    have cf : sFrom = 12884903544 := rfl
    have cL : sLeft = 12884903552 := rfl
    have cs : absorbF.sStep = 12884903560 := rfl
    have h0 : heap = 12884901888 := rfl
    have wide : ∀ {u v : GuestMem} {o c : Nat}, Keeps [(o, c)] u v → lanes ≤ o → o + c ≤ lanes + 480 → Keeps Absorb.hashWords u v :=
      fun K h1 h2 => K.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩
    have toH : ∀ {u v : GuestMem}, Keeps Absorb.hashWords u v → Keeps [(heap, 32768)] u v :=
      fun K => K.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩
    rw [Absorb.absorbF_is]
    by_cases hl0 : l = 0
    · subst hl0
      exact ⟨g, Goes.unless_skip (by rw [test_val ((at_val g sLeft).trans hleft) rfl]; decide), .refl F, p, pos, hp⟩
    · -- Run one round of `absorbRound fPermute`!
      have hlpos : 0 < l := Nat.pos_of_ne_zero hl0
      have oneRound : ∀ {l' p' : Nat} {a' : UInt64} {u : GuestMem},
          0 < l' → p' < 136 → Flat u → Roomy 32768 u →
          wd u sPos = some (.ofNat p') → wd u sFrom = some a' → wd u sLeft = some (.ofNat l') →
          a'.toNat + l' < 2 ^ 63 → Readable u a' l' → Off Absorb.hashWords a'.toNat l' →
          ∃ (k q : Nat) (v : GuestMem), 0 < k ∧ k ≤ l' ∧ q < 136 ∧
            Goes d (.all (Absorb.absorbRound fPermute)) u v ∧ Keeps Absorb.hashWords u v ∧
            wd v sPos = some (.ofNat q) ∧ wd v sFrom = some (a' + .ofNat k) ∧ wd v sLeft = some (.ofNat (l' - k)) := by
        intro l' p' a' u hl' hp' Fu Ru pos' from' left' sm' rd' away'
        have still : ∀ {u1 u2 : GuestMem} {q o c : Nat}, Flat u1 → Keeps [(o, c)] u1 u2 → q < 2 ^ 40 → q + 8 ≤ o ∨ o + c ≤ q → wd u2 q = wd u1 q :=
          fun F1 K hq ho => K.wd F1 (by omega) fun x hx => by cases List.mem_singleton.1 hx; dsimp only; omega
        -- 1. `put sStep 1`
        obtain ⟨m1, e1, k1, hs1⟩ := heap_put_go (d := d) (p := absorbF.sStep) (e := 1) Fu Ru (by decide) rfl
        have w1_ : wd m1 absorbF.sStep = some 1 := store_load Fu hs1
        have pos1 := (still Fu k1 (by omega) (by omega)).trans pos'
        have from1 := (still Fu k1 (by omega) (by omega)).trans from'
        have left1 := (still Fu k1 (by omega) (by omega)).trans left'
        have K1 := wide k1 (by omega) (by omega)
        -- 2. `.unless (ne (and (at_ sPos) 7) 0) (.unless (lt (at_ sLeft) 8) (put sStep 8))`
        have and7 : (E.bin .and (at_ sPos) 7).val m1 = some (UInt64.ofNat p' &&& 7) := val2 ((at_val m1 sPos).trans pos1) rfl
        have hl64 : l' < 2 ^ 64 := by omega
        obtain ⟨k, hk_pos, hk_le, hk_fit, m2, e2, k2, ws2⟩ :
            ∃ (k : Nat), 0 < k ∧ k ≤ l' ∧ p' + k ≤ 136 ∧ ∃ m2,
              Goes d (.unless (Kit.ne (.bin .and (at_ sPos) 7) 0) <| .unless (Kit.lt (at_ sLeft) 8) <| put absorbF.sStep 8) m1 m2 ∧
              Keeps [(absorbF.sStep, 8)] m1 m2 ∧ wd m2 absorbF.sStep = some (.ofNat k) ∧ (k = 1 ∨ k = 8) := by
          by_cases c1 : (UInt64.ofNat p' &&& 7) = 0
          · by_cases c2 : l' < 8
            · refine ⟨1, by decide, by omega, by omega, m1, ?_, .refl k1.flat, w1_, .inl rfl⟩
              exact Goes.unless_run (by rw [test_val and7 rfl]; simp [Kit.ne, evalJcc64, c1])
                (Goes.unless_skip (by rw [test_val ((at_val m1 sLeft).trans left1) rfl]; simp [Kit.lt, evalJcc64, UInt64.lt_iff_toNat_lt, lit_toNat hl64]; exact c2))
            · have hp8 : p' % 8 = 0 := Absorb.small_and7 (by omega) c1
              obtain ⟨m2, e2', k2', hs2'⟩ := heap_put_go (d := d) (p := absorbF.sStep) (e := 8) k1.flat (Ru.keeps (toH K1)) (by decide) rfl
              refine ⟨8, by decide, by omega, by omega, m2, ?_, k2', store_load k1.flat hs2', .inr rfl⟩
              exact Goes.unless_run (by rw [test_val and7 rfl]; simp [Kit.ne, evalJcc64, c1])
                (Goes.unless_run (by rw [test_val ((at_val m1 sLeft).trans left1) rfl]; simp [Kit.lt, evalJcc64, UInt64.lt_iff_toNat_lt, lit_toNat hl64]; omega) e2')
          · refine ⟨1, by decide, by omega, by omega, m1, ?_, .refl k1.flat, w1_, .inl rfl⟩
            exact Goes.unless_skip (by rw [test_val and7 rfl]; simp [Kit.ne, evalJcc64, c1])
        obtain ⟨ws2, hk18⟩ := ws2
        have K2 := K1.trans (wide k2 (by omega) (by omega))
        have pos2 := (still k1.flat k2 (by omega) (by omega)).trans pos1
        have from2 := (still k1.flat k2 (by omega) (by omega)).trans from1
        have left2 := (still k1.flat k2 (by omega) (by omega)).trans left1
        -- 3-4. xor store (8 bytes if `k = 8`, 1 byte if `k = 1`)
        have here2 : (lit lanes + at_ sPos).val m2 = some (.ofNat (lanes + p')) := by
          rw [← ofNat_add]; exact val2 (op := .add) rfl ((at_val m2 sPos).trans pos2)
        have R2 := Ru.keeps (toH K2)
        obtain ⟨m4, e34, k34⟩ : ∃ m4,
            Goes d ((Stm.unless (Kit.ne (at_ absorbF.sStep) 8) <| .st .b8 (lit lanes + at_ sPos) 0 (.bin .xor (w8 (lit lanes + at_ sPos)) (w8 (at_ sFrom)))) ++
                    (Stm.unless (Kit.eq (at_ absorbF.sStep) 8) <| .st .b1 (lit lanes + at_ sPos) 0 (.bin .xor (w1 (lit lanes + at_ sPos)) (w1 (at_ sFrom))))) m2 m4 ∧
            Keeps [(lanes + p', k)] m2 m4 := by
          rcases hk18 with rfl | rfl
          · have rdst : Readable m2 (.ofNat (lanes + p')) 1 := heap_there R2 (by rw [lit_toNat (by omega)]; omega)
            have rsrc : Readable m2 a' 1 := fun i hi => by rw [K2.rd]; exact rd' i (by omega)
            have hl1 : (w1 (lit lanes + at_ sPos)).val m2 = some (wordOf (memOf m2).byte (.ofNat (lanes + p')) .b1) := by
              show ((lit lanes + at_ sPos).val m2).bind (fun p => m2.load .b1 (p + off (.ofNat 0))) = _
              rw [here2, Option.bind_some, off_zero, UInt64.add_zero]; exact load_word K2.flat rdst
            have hl2 : (w1 (at_ sFrom)).val m2 = some (wordOf (memOf m2).byte a' .b1) := by
              show ((at_ sFrom).val m2).bind (fun p => m2.load .b1 (p + off (.ofNat 0))) = _
              rw [at_val, from2, Option.bind_some, off_zero, UInt64.add_zero]; exact load_word K2.flat rsrc
            obtain ⟨m4, em4, hsm4⟩ := st_go (d := d) (w := .b1) (a := lit lanes + at_ sPos) (o := 0) K2.flat here2 (val2 (op := .xor) hl1 hl2)
              (by rw [off_zero, UInt64.add_zero]; exact rdst) (by rw [off_zero, UInt64.add_zero, lit_toNat (by omega)]; omega)
            rw [off_zero, UInt64.add_zero] at hsm4
            have km4 := store_keeps K2.flat hsm4
            change Keeps [((UInt64.ofNat (lanes + p')).toNat, 1)] m2 m4 at km4
            rw [lit_toNat (by omega)] at km4
            refine ⟨m4, (Goes.unless_skip (by rw [test_val ((at_val m2 _).trans ws2) rfl]; decide)).seq
              (Goes.unless_run (by rw [test_val ((at_val m2 _).trans ws2) rfl]; decide) em4), km4⟩
          · have rdst : Readable m2 (.ofNat (lanes + p')) 8 := heap_there R2 (by rw [lit_toNat (by omega)]; omega)
            have rsrc : Readable m2 a' 8 := fun i hi => by rw [K2.rd]; exact rd' i (by omega)
            have hl1 : (w8 (lit lanes + at_ sPos)).val m2 = some (wordOf (memOf m2).byte (.ofNat (lanes + p')) .b8) := by
              show ((lit lanes + at_ sPos).val m2).bind (fun p => m2.load .b8 (p + off (.ofNat 0))) = _
              rw [here2, Option.bind_some, off_zero, UInt64.add_zero]; exact load_word K2.flat rdst
            have hl2 : (w8 (at_ sFrom)).val m2 = some (wordOf (memOf m2).byte a' .b8) := by
              show ((at_ sFrom).val m2).bind (fun p => m2.load .b8 (p + off (.ofNat 0))) = _
              rw [at_val, from2, Option.bind_some, off_zero, UInt64.add_zero]; exact load_word K2.flat rsrc
            obtain ⟨m3, em3, hsm3⟩ := st_go (d := d) (w := .b8) (a := lit lanes + at_ sPos) (o := 0) K2.flat here2 (val2 (op := .xor) hl1 hl2)
              (by rw [off_zero, UInt64.add_zero]; exact rdst) (by rw [off_zero, UInt64.add_zero, lit_toNat (by omega)]; omega)
            rw [off_zero, UInt64.add_zero] at hsm3
            have km3 := store_keeps K2.flat hsm3
            change Keeps [((UInt64.ofNat (lanes + p')).toNat, 8)] m2 m3 at km3
            rw [lit_toNat (by omega)] at km3
            have ws3 := (still K2.flat km3 (by omega) (by omega)).trans ws2
            refine ⟨m3, (Goes.unless_run (by rw [test_val ((at_val m2 _).trans ws2) rfl]; decide) em3).seq
              (Goes.unless_skip (by rw [test_val ((at_val m3 _).trans ws3) rfl]; decide)), km3⟩
        have K4 := K2.trans (wide k34 (by omega) (by omega))
        have ws4 := (still K2.flat k34 (by omega) (by omega)).trans ws2
        have pos4 := (still K2.flat k34 (by omega) (by omega)).trans pos2
        have from4 := (still K2.flat k34 (by omega) (by omega)).trans from2
        have left4 := (still K2.flat k34 (by omega) (by omega)).trans left2
        -- 5-7. `put sFrom`, `put sLeft`, `put sPos`
        obtain ⟨m5, e5, k5, hs5⟩ := heap_put_go (d := d) (p := sFrom) K4.flat (Ru.keeps (toH K4)) (by decide)
          (val2 (op := .add) ((at_val m4 sFrom).trans from4) ((at_val m4 absorbF.sStep).trans ws4))
        have from5 : wd m5 sFrom = some (a' + .ofNat k) := store_load K4.flat hs5
        have K5 := K4.trans (wide k5 (by omega) (by omega))
        have ws5 := (still K4.flat k5 (by omega) (by omega)).trans ws4
        have pos5 := (still K4.flat k5 (by omega) (by omega)).trans pos4
        have left5 := (still K4.flat k5 (by omega) (by omega)).trans left4
        obtain ⟨m6, e6, k6, hs6⟩ := heap_put_go (d := d) (p := sLeft) K5.flat (Ru.keeps (toH K5)) (by decide)
          (val2 (op := .sub) ((at_val m5 sLeft).trans left5) ((at_val m5 absorbF.sStep).trans ws5))
        have left6 : wd m6 sLeft = some (.ofNat (l' - k)) := (store_load K5.flat hs6).trans (congrArg some (by
          apply UInt64.toNat_inj.mp
          show (UInt64.ofNat l' - UInt64.ofNat k).toNat = (UInt64.ofNat (l' - k)).toNat
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, lit_toNat (by omega), lit_toNat (by omega)]; omega),
            lit_toNat (by omega), lit_toNat (by omega), lit_toNat (by omega)]))
        have K6 := K5.trans (wide k6 (by omega) (by omega))
        have ws6 := (still K5.flat k6 (by omega) (by omega)).trans ws5
        have pos6 := (still K5.flat k6 (by omega) (by omega)).trans pos5
        have from6 := (still K5.flat k6 (by omega) (by omega)).trans from5
        obtain ⟨m7, e7, k7, hs7⟩ := heap_put_go (d := d) (p := sPos) K6.flat (Ru.keeps (toH K6)) (by decide)
          (val2 (op := .add) ((at_val m6 sPos).trans pos6) ((at_val m6 absorbF.sStep).trans ws6))
        have pos7 : wd m7 sPos = some (.ofNat (p' + k)) := (store_load K6.flat hs7).trans (congrArg some (ofNat_add p' k))
        have K7 := K6.trans (wide k7 (by omega) (by omega))
        have from7 := (still K6.flat k7 (by omega) (by omega)).trans from6
        have left7 := (still K6.flat k7 (by omega) (by omega)).trans left6
        -- 8. `.unless (ne (at_ sPos) 136) (.call fPermute ++ put sPos 0)`
        have hstep17 : Goes d (put absorbF.sStep 1 ++ (.unless (Kit.ne (.bin .and (at_ sPos) 7) 0) (.unless (Kit.lt (at_ sLeft) 8) (put absorbF.sStep 8)) ++
            ((.unless (Kit.ne (at_ absorbF.sStep) 8) (.st .b8 (lit lanes + at_ sPos) 0 (.bin .xor (w8 (lit lanes + at_ sPos)) (w8 (at_ sFrom))))) ++
            ((.unless (Kit.eq (at_ absorbF.sStep) 8) (.st .b1 (lit lanes + at_ sPos) 0 (.bin .xor (w1 (lit lanes + at_ sPos)) (w1 (at_ sFrom))))) ++
            (put sFrom (at_ sFrom + at_ absorbF.sStep) ++ (put sLeft (at_ sLeft - at_ absorbF.sStep) ++ put sPos (at_ sPos + at_ absorbF.sStep))))))) u m7 := by
          -- Note: `e34` combined steps 3 and 4; re-associate with `Res.bind_ok` via `Goes.seq`!
          have ⟨m3, e3, e4⟩ : ∃ m3, Goes d (Stm.unless (Kit.ne (at_ absorbF.sStep) 8) (.st .b8 (lit lanes + at_ sPos) 0 (.bin .xor (w8 (lit lanes + at_ sPos)) (w8 (at_ sFrom))))) m2 m3 ∧
              Goes d (Stm.unless (Kit.eq (at_ absorbF.sStep) 8) (.st .b1 (lit lanes + at_ sPos) 0 (.bin .xor (w1 (lit lanes + at_ sPos)) (w1 (at_ sFrom))))) m3 m4 := by
            obtain ⟨n, hn⟩ := e34
            obtain ⟨m3, h3, h4⟩ := Res.bind_ok hn
            exact ⟨m3, ⟨n, h3⟩, ⟨n, h4⟩⟩
          exact e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7)))))
        by_cases hfull : p' + k = 136
        · obtain ⟨m8, e8, k8⟩ := permute_goes_fn (d := d) hd K7.flat (Ru.keeps (toH K7))
          have K8 := K7.trans (wide k8 (by omega) (by omega))
          obtain ⟨m9, e9, k9, hs9⟩ := heap_put_go (d := d) (p := sPos) (e := 0) K8.flat (Ru.keeps (toH K8)) (by decide) rfl
          have K9 := K8.trans (wide k9 (by omega) (by omega))
          have e89 : Goes d (.unless (Kit.ne (at_ sPos) (lit rate)) (.call fPermute ++ put sPos 0)) m7 m9 :=
            Goes.unless_run (by rw [test_val ((at_val m7 sPos).trans pos7) rfl]; simp [Kit.ne, evalJcc64, rate, hfull]) (e8.seq e9)
          -- Assemble all 8 steps of `absorbRound fPermute`
          have ernd : Goes d (.all (Absorb.absorbRound fPermute)) u m9 := by
            obtain ⟨n1, h1'⟩ := hstep17; obtain ⟨n2, h2'⟩ := e89
            have h1'' : ∀ (a b c1 c2 c3 c4 c5 c6 : Stm) (g1 g2 g3 : GuestMem),
                Goes d (a ++ (b ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ c5)))))) g1 g2 → Goes d c6 g2 g3 →
                Goes d (a ++ (b ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6))))))) g1 g3 := by
              intro a b c1 c2 c3 c4 c5 c6 g1 g2 g3 x y
              obtain ⟨k, hk⟩ := x
              obtain ⟨x1, s1, hk⟩ := Res.bind_ok hk; obtain ⟨x2, s2, hk⟩ := Res.bind_ok hk
              obtain ⟨x3, s3, hk⟩ := Res.bind_ok hk; obtain ⟨x4, s4, hk⟩ := Res.bind_ok hk
              obtain ⟨x5, s5, hk⟩ := Res.bind_ok hk; obtain ⟨x6, s6, s7⟩ := Res.bind_ok hk
              exact Goes.seq ⟨k, s1⟩ (Goes.seq ⟨k, s2⟩ (Goes.seq ⟨k, s3⟩ (Goes.seq ⟨k, s4⟩ (Goes.seq ⟨k, s5⟩ (Goes.seq ⟨k, s6⟩ (Goes.seq ⟨k, s7⟩ y))))))
            exact h1'' _ _ _ _ _ _ _ _ _ _ _ ⟨n1, h1'⟩ ⟨n2, h2'⟩
          exact ⟨k, 0, m9, hk_pos, hk_le, by decide, ernd, K9, store_load K8.flat hs9,
            (still K8.flat k9 (by omega) (by omega)).trans ((still K7.flat k8 (by omega) (by omega)).trans from7),
            (still K8.flat k9 (by omega) (by omega)).trans ((still K7.flat k8 (by omega) (by omega)).trans left7)⟩
        · have e8 : Goes d (.unless (Kit.ne (at_ sPos) (lit rate)) (.call fPermute ++ put sPos 0)) m7 m7 :=
            Goes.unless_skip (by
              rw [test_val ((at_val m7 sPos).trans pos7) rfl]
              simp only [Kit.ne, evalJcc64, Option.some.injEq, bne_iff_ne, ne_eq, rate]
              intro e; have := congrArg UInt64.toNat e
              rw [lit_toNat (by omega), lit_toNat (by decide)] at this; exact hfull this)
          have ernd : Goes d (.all (Absorb.absorbRound fPermute)) u m7 := by
            obtain ⟨n1, h1'⟩ := hstep17
            obtain ⟨x1, s1, hk⟩ := Res.bind_ok h1'; obtain ⟨x2, s2, hk⟩ := Res.bind_ok hk
            obtain ⟨x3, s3, hk⟩ := Res.bind_ok hk; obtain ⟨x4, s4, hk⟩ := Res.bind_ok hk
            obtain ⟨x5, s5, hk⟩ := Res.bind_ok hk; obtain ⟨x6, s6, s7⟩ := Res.bind_ok hk
            exact Goes.seq ⟨n1, s1⟩ (Goes.seq ⟨n1, s2⟩ (Goes.seq ⟨n1, s3⟩ (Goes.seq ⟨n1, s4⟩ (Goes.seq ⟨n1, s5⟩ (Goes.seq ⟨n1, s6⟩ (Goes.seq ⟨n1, s7⟩ e8))))))
          exact ⟨k, p' + k, m7, hk_pos, hk_le, by omega, ernd, K7, pos7, from7, left7⟩
      obtain ⟨k, q, m, hk_pos, hk_le, hq, ernd, Km, posm, fromm, leftm⟩ := oneRound hlpos hp F R pos hfrom hleft hsm hrd haway
      have e_en : (Kit.eq (at_ sLeft) 0).val g = some false := by
        rw [test_val ((at_val g sLeft).trans hleft) rfl]
        simp only [Kit.eq, evalJcc64, Option.some.injEq, beq_eq_false_iff_ne, ne_eq]
        intro e; have := congrArg UInt64.toNat e; rw [lit_toNat (by omega)] at this; exact hl0 this
      by_cases hdone : l - k = 0
      · have etf : (Kit.ne (at_ sLeft) 0).val m = some false := by
          rw [test_val ((at_val m sLeft).trans leftm) rfl, hdone]; decide
        exact ⟨m, Goes.unless_run e_en (Goes.loop_last ernd etf), Km, q, posm, hq⟩
      · have ett : (Kit.ne (at_ sLeft) 0).val m = some true := by
          rw [test_val ((at_val m sLeft).trans leftm) rfl]
          simp only [Kit.ne, evalJcc64, Option.some.injEq, bne_iff_ne, ne_eq]
          intro e; have := congrArg UInt64.toNat e; rw [lit_toNat (by omega)] at this; exact hdone this
        have ak : (a + UInt64.ofNat k).toNat = a.toNat + k := by
          rw [UInt64.toNat_add, lit_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
        have rdm : Readable m (a + .ofNat k) (l - k) := fun i hi => by
          rw [Km.rd]; have := hrd (k + i) (by omega); rwa [UInt64.add_assoc, ofNat_add]
        have awaym : Off Absorb.hashWords (a + .ofNat k).toNat (l - k) := fun w hw => by
          have := haway w hw; rw [ak]; omega
        obtain ⟨g', eg', Kg', q', pos', hq'⟩ := ih (l - k) (by omega) Km.flat (R.keeps (toH Km)) hq posm fromm leftm (by rw [ak]; omega) rdm awaym
        -- Unwrap `eg'` (from `absorbF = unless (eq sLeft 0) (loop ...)`) to the loop itself!
        have eloop : Goes d (.loop (.all (Absorb.absorbRound fPermute)) (Kit.ne (at_ sLeft) 0)) m g' := by
          obtain ⟨n, hn⟩ := eg'
          rw [Absorb.absorbF_is] at hn
          rcases unless_ok hn with ⟨t, -⟩ | ⟨-, hn⟩
          · obtain ⟨x, hx, hy⟩ := eq_held t; rw [at_val, leftm] at hx; cases hx
            have := congrArg UInt64.toNat (Option.some.inj hy); rw [lit_toNat (n := l - k) (by omega)] at this; exact absurd this.symm hdone
          · exact ⟨n, hn⟩
        exact ⟨g', Goes.unless_run e_en (Goes.loop_step ernd ett eloop), Km.trans Kg', q', pos', hq'⟩

/-- `framed label ps` goes through whenever `Absorb.textFits label = true` and every part is readable off `frameWords`. -/
private theorem framed_goes {d : Nat} (hd : d < 60) {label : String} {ps : List (E × E)}
    {g : GuestMem} (F : Flat g) (R : Roomy 32768 g) (hok : Absorb.textFits label = true)
    (hps : ∀ p ∈ ps, ∃ (A : UInt64) (l : Nat),
      (∀ m, Keeps Absorb.frameWords g m → p.1.val m = some A ∧ p.2.val m = some (.ofNat l)) ∧
      A.toNat + l < 2 ^ 63 ∧ Readable g A l ∧ Off Absorb.frameWords A.toNat l) :
    ∃ g', Goes d (framed label ps) g g' ∧ Keeps Absorb.frameWords g g' := by
  obtain ⟨b_len, hlen, -, -⟩ := of_decide_eq_true hok
  have cl : lanes = 12884903088 := rfl
  have cp : sPos = 12884903536 := rfl
  have cf : sFrom = 12884903544 := rfl
  have cL : sLeft = 12884903552 := rfl
  have cw : sWord = 12884903568 := rfl
  have ct : sText = 12884903576 := rfl
  have h0 : heap = 12884901888 := rfl
  have wide : ∀ {u v : GuestMem} {o c : Nat}, Keeps [(o, c)] u v → lanes ≤ o → o + c ≤ lanes + 520 → Keeps Absorb.frameWords u v :=
    fun K h1 h2 => K.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩
  have toH : ∀ {u v : GuestMem}, Keeps Absorb.frameWords u v → Keeps [(heap, 32768)] u v :=
    fun K => K.widen fun x hx => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hx; dsimp only; omega⟩
  have absGo : ∀ {u : GuestMem} {p l : Nat} {a k : E} {A : UInt64},
      Flat u → Roomy 32768 u → p < 136 → wd u sPos = some (.ofNat p) →
      a.val u = some A → (∀ m, Keeps [(sFrom, 8)] u m → k.val m = some (.ofNat l)) →
      A.toNat + l < 2 ^ 63 → Readable u A l → Off Absorb.hashWords A.toNat l →
      ∃ v, Goes d (absorb fAbsorb a k) u v ∧ Keeps Absorb.frameWords u v ∧ ∃ q, wd v sPos = some (.ofNat q) ∧ q < 136 := by
    intro u p l a k A Fu Ru hp pos ha hk hsm hrd haway
    obtain ⟨u1, e1, k1, hs1⟩ := heap_put_go (d := d) (p := sFrom) Fu Ru (by decide) ha
    have R1 := Ru.keeps (toH (wide k1 (by omega) (by omega)))
    obtain ⟨u2, e2, k2, hs2⟩ := heap_put_go (d := d) (p := sLeft) k1.flat R1 (by decide) (hk u1 k1)
    have K12 := (wide k1 (by omega) (by omega)).trans (wide k2 (by omega) (by omega))
    have pos2 : wd u2 sPos = some (.ofNat p) := (k2.wd k1.flat (by omega) (by decide)).trans ((k1.wd Fu (by omega) (by decide)).trans pos)
    have from2 : wd u2 sFrom = some A := (k2.wd k1.flat (by omega) (by decide)).trans (store_load Fu hs1)
    have left2 : wd u2 sLeft = some (.ofNat l) := store_load k1.flat hs2
    have rd2 : Readable u2 A l := fun i hi => by rw [K12.rd]; exact hrd i hi
    obtain ⟨v, ev, Kv, q, posv, hq⟩ := absorbF_goes (d := d + 1) (by omega) l K12.flat (Ru.keeps (toH K12)) hp pos2 from2 left2 hsm rd2 haway
    exact ⟨v, (e1.seq e2).seq (Goes.call_ (by omega) fn_absorb ev), K12.trans (Absorb.hash_in_frame Kv), q, posv, hq⟩
  have wordGo : ∀ {u : GuestMem} {p : Nat} {e : E} {x : UInt64},
      Flat u → Roomy 32768 u → p < 136 → wd u sPos = some (.ofNat p) → e.val u = some x →
      ∃ v, Goes d (absorbWord fAbsorb e) u v ∧ Keeps Absorb.frameWords u v ∧ ∃ q, wd v sPos = some (.ofNat q) ∧ q < 136 := by
    intro u p e x Fu Ru hp pos he
    obtain ⟨u1, e1, k1, -⟩ := heap_put_go (d := d) (p := sWord) Fu Ru (by decide) he
    have K1 := wide k1 (by omega) (by omega)
    have R1 := Ru.keeps (toH K1)
    have pos1 : wd u1 sPos = some (.ofNat p) := (k1.wd Fu (by omega) (by decide)).trans pos
    obtain ⟨v, ev, Kv, q, posv, hq⟩ := absGo (l := 8) (a := lit sWord) (k := 8) (A := .ofNat sWord) k1.flat R1 hp pos1 rfl (fun _ _ => rfl)
      (by rw [lit_toNat (by omega)]; omega) (heap_there R1 (by rw [lit_toNat (by omega)]; omega))
      (fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; dsimp only; omega)
    exact ⟨v, e1.seq ev, K1.trans Kv, q, posv, hq⟩
  -- 1. `begin fAbsorb label`
  obtain ⟨b1, eb1, kb1⟩ := clearFrom_goes (d := d) (i := 0) (by decide) F R
  have Kb1 := wide kb1 (by omega) (by omega)
  obtain ⟨b2, eb2, kb2, hsb2⟩ := heap_put_go (d := d) (p := sPos) (e := 0) Kb1.flat (R.keeps (toH Kb1)) (by decide) rfl
  have Kb2 := Kb1.trans (wide kb2 (by omega) (by omega))
  obtain ⟨b3, eb3, kb3, q3, pos3, hq3⟩ := wordGo Kb2.flat (R.keeps (toH Kb2)) (by decide) (store_load Kb1.flat hsb2) (e := lit label.utf8ByteSize) rfl
  have Kb3 := Kb2.trans kb3
  -- `putText sText label`
  obtain ⟨b4, eb4, kb4⟩ : ∃ b4, Goes d (putText sText label) b3 b4 ∧ Keeps [(sText, 32)] b3 b4 := by
    have pt : ∀ (l : List (UInt64 × Nat)) {u : GuestMem}, (∀ x ∈ l, x.2 < 4) → Keeps [(sText, 32)] b3 u →
        ∃ v, Goes d (.all (l.map fun x => Stm.st .b8 (lit sText) (8 * x.2) (.lit x.1))) u v ∧ Keeps [(sText, 32)] b3 v := fun l => by
      induction l with
      | nil => intro u _ Ku; exact ⟨u, ⟨0, rfl⟩, Ku⟩
      | cons x xs ih =>
        intro u hlt Ku
        have hx := hlt x List.mem_cons_self
        have Ru := R.keeps (toH (Kb3.trans (wide Ku (by omega) (by omega))))
        obtain ⟨m, em, km, -⟩ := heap_st_go (d := d) (w := .b8) (p := sText) (o := 8 * x.2) (e := .lit x.1) Ku.flat Ru (by omega) (by simp [size]; omega) rfl
        have Ku' := Ku.trans (km.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by simp [size]; omega⟩)
        cases xs with
        | nil => exact ⟨m, em, Ku'⟩
        | cons y ys =>
          obtain ⟨v, ev, Kv⟩ := ih (fun z hz => hlt z (List.mem_cons_of_mem _ hz)) Ku'
          exact ⟨v, em.seq ev, Kv⟩
    rw [Absorb.putText_is]
    refine pt _ (fun x hx => ?_) (.refl Kb3.flat)
    obtain ⟨j, hj⟩ := List.mem_zipIdx hx
    have : (Absorb.textWords label).length = (label.utf8ByteSize + 7) / 8 := by simp [Absorb.textWords]
    omega
  have Kb4 := Kb3.trans (wide kb4 (by omega) (by omega))
  have pos4 : wd b4 sPos = some (.ofNat q3) := (kb4.wd Kb3.flat (by omega) (by decide)).trans pos3
  have R4 := R.keeps (toH Kb4)
  obtain ⟨b5, eb5, kb5, q5, pos5, hq5⟩ := absGo (l := label.utf8ByteSize) (a := lit sText) (k := lit label.utf8ByteSize) (A := .ofNat sText)
    Kb4.flat R4 hq3 pos4 rfl (fun _ _ => rfl) (by rw [lit_toNat (by omega)]; omega)
    (heap_there R4 (by rw [lit_toNat (by omega)]; omega))
    (fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; dsimp only; omega)
  have ebeg : Goes d (begin fAbsorb label) g b5 := eb1.seq (eb2.seq (eb3.seq (eb4.seq eb5)))
  have Kbeg := Kb4.trans kb5
  -- 2. `parts ++ [finish fPermute]`
  have goTail : ∀ (qs : List (E × E)) {u : GuestMem} {p : Nat},
      (∀ q ∈ qs, ∃ (A : UInt64) (l : Nat),
        (∀ m, Keeps Absorb.frameWords g m → q.1.val m = some A ∧ q.2.val m = some (.ofNat l)) ∧
        A.toNat + l < 2 ^ 63 ∧ Readable g A l ∧ Off Absorb.frameWords A.toNat l) →
      Keeps Absorb.frameWords g u → p < 136 → wd u sPos = some (.ofNat p) →
      ∃ v, Goes d (.all (qs.map (fun q => part fAbsorb q.1 q.2) ++ [finish fPermute])) u v ∧ Keeps Absorb.frameWords g v := fun qs => by
    induction qs with
    | nil =>
      intro u p _ Ku hp pos
      have Ru := R.keeps (toH Ku)
      have here_u : (lit lanes + at_ sPos).val u = some (.ofNat (lanes + p)) := by
        rw [← ofNat_add]; exact val2 (op := .add) rfl ((at_val u sPos).trans pos)
      have rd1 : Readable u (.ofNat (lanes + p)) 1 := heap_there Ru (by rw [lit_toNat (by omega)]; omega)
      have ld1 : (w1 (lit lanes + at_ sPos)).val u = some (wordOf (memOf u).byte (.ofNat (lanes + p)) .b1) := by
        show ((lit lanes + at_ sPos).val u).bind (fun a => u.load .b1 (a + off (.ofNat 0))) = _
        rw [here_u, Option.bind_some, off_zero, UInt64.add_zero]; exact load_word Ku.flat rd1
      obtain ⟨f1, ef1, hsf1⟩ := st_go (d := d) (w := .b1) (a := lit lanes + at_ sPos) (o := 0) Ku.flat here_u (val2 (op := .xor) ld1 (b := 0x1F) rfl)
        (by rw [off_zero, UInt64.add_zero]; exact rd1) (by rw [off_zero, UInt64.add_zero, lit_toNat (by omega)]; omega)
      rw [off_zero, UInt64.add_zero] at hsf1
      have kf1 := store_keeps Ku.flat hsf1
      change Keeps [((UInt64.ofNat (lanes + p)).toNat, 1)] u f1 at kf1
      rw [lit_toNat (by omega)] at kf1
      have Kf1 := Ku.trans (wide kf1 (by omega) (by omega))
      have Rf1 := R.keeps (toH Kf1)
      have rd2 : Readable f1 (.ofNat (lanes + 135)) 1 := heap_there Rf1 (by rw [lit_toNat (by omega)]; omega)
      have ld2 : (w1 (lit lanes) (rate - 1)).val f1 = some (wordOf (memOf f1).byte (.ofNat (lanes + 135)) .b1) := by
        show f1.load .b1 (.ofNat lanes + off (.ofNat 135)) = _
        rw [ofNat_off _ (by decide)]; exact load_word Kf1.flat rd2
      obtain ⟨f2, ef2, kf2, -⟩ := heap_st_go (d := d) (w := .b1) (p := lanes) (o := rate - 1) Kf1.flat Rf1 (by decide) (by decide) (val2 (op := .xor) ld2 (b := 0x80) rfl)
      have Kf2 := Kf1.trans (wide (by simpa [size, rate] using kf2) (by omega) (by omega))
      obtain ⟨f3, ef3, kf3⟩ := permute_goes_fn (d := d) (by omega) Kf2.flat (R.keeps (toH Kf2))
      exact ⟨f3, ef1.seq (ef2.seq ef3), Kf2.trans (wide kf3 (by omega) (by omega))⟩
    | cons q qs ih =>
      intro u p hqs Ku hp pos
      obtain ⟨A, l, hval, hsm, hrd, haway⟩ := hqs q List.mem_cons_self
      obtain ⟨u1, ew1, kw1, p1, pos1, hp1⟩ := wordGo Ku.flat (R.keeps (toH Ku)) hp pos (hval u Ku).2
      have Ku1 := Ku.trans kw1
      have haway' : Off Absorb.hashWords A.toNat l := fun w hw => by
        cases List.mem_singleton.1 hw; have := haway _ (List.mem_singleton_self _); dsimp only at this ⊢; omega
      obtain ⟨u2, ea2, ka2, p2, pos2, hp2⟩ := absGo Ku1.flat (R.keeps (toH Ku1)) hp1 pos1 (hval u1 Ku1).1
        (fun m km => (hval m (Ku1.trans (wide km (by omega) (by omega)))).2) hsm (fun i hi => by rw [Ku1.rd]; exact hrd i hi) haway'
      have Ku2 := Ku1.trans ka2
      obtain ⟨v, ev, Kv⟩ := ih (fun z hz => hqs z (List.mem_cons_of_mem _ hz)) Ku2 hp2 pos2
      have epart : Goes d (part fAbsorb q.1 q.2) u u2 := ew1.seq ea2
      cases hq' : qs.map (fun q => part fAbsorb q.1 q.2) ++ [finish fPermute] with
      | nil => simp at hq'
      | cons hd tl =>
        rw [hq'] at ev
        refine ⟨v, ?_, Kv⟩
        rw [List.map_cons, List.cons_append, hq']
        exact epart.seq ev
  obtain ⟨g', etail, Kg'⟩ := goTail ps hps Kbeg hq5 pos5
  cases hp' : ps.map (fun q => part fAbsorb q.1 q.2) ++ [finish fPermute] with
  | nil => simp at hp'
  | cons hd tl =>
    rw [hp'] at etail
    refine ⟨g', ?_, Kg'⟩
    change Goes d (Stm.all (begin fAbsorb label :: (ps.map (fun q => part fAbsorb q.1 q.2) ++ [finish fPermute]))) g g'
    rw [hp']
    exact ebeg.seq etail

/-- Word `j` of a digest `d` as `UInt64`. -/
def dgW (d : Dg) : Nat → UInt64
  | 0 => .ofBitVec d.a
  | 1 => .ofBitVec d.b
  | 2 => .ofBitVec d.c
  | _ => .ofBitVec d.d

private theorem dgB_word {g : GuestMem} (F : Flat g) {p : Nat} {d : Dg}
    (hb : bytesAt g (.ofNat p) 32 = dgB d) (hr : Readable g (.ofNat p) 32) {j : Nat} (hj : j < 4) :
    wd g (p + 8 * j) = some (dgW d j) := by
  have r8 : Readable g (.ofNat (p + 8 * j)) 8 := fun k hk => by
    have := hr (8 * j + k) (by omega)
    rw [ofNat_add] at this; rw [ofNat_add]; rwa [show p + 8 * j + k = p + (8 * j + k) by omega]
  have bw : bytesAt g (.ofNat (p + 8 * j)) 8 = leB 8 (dgW d j) := by
    have sub : bytesAt g (.ofNat (p + 8 * j)) 8 = ((bytesAt g (.ofNat p) 32).drop (8 * j)).take 8 := by
      refine List.ext_getElem (by simp [bytesAt]; omega) fun k hk1 hk2 => ?_
      simp only [bytesAt, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
      rw [ofNat_add, ofNat_add, show p + 8 * j + k = p + (8 * j + k) by omega]
    rw [sub, hb]
    have e : dgB d = leB 8 (dgW d 0) ++ (leB 8 (dgW d 1) ++ (leB 8 (dgW d 2) ++ leB 8 (dgW d 3))) := rfl
    have d8 : ∀ (n : Nat) (x : UInt64) (xs : List UInt8), 8 ≤ n → (leB 8 x ++ xs).drop n = xs.drop (n - 8) := fun n x xs hn => by
      rw [List.drop_append, List.drop_eq_nil_of_le (by rw [leB_length]; exact hn), List.nil_append, leB_length]
    have t8 : ∀ (x : UInt64) (xs : List UInt8), (leB 8 x ++ xs).take 8 = leB 8 x := fun x xs => by
      rw [List.take_append_of_le_length (by rw [leB_length]; exact Nat.le_refl _),
        List.take_of_length_le (by rw [leB_length]; exact Nat.le_refl _)]
    rw [e]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero, List.drop_zero]; exact t8 _ _
    · rw [d8 8 _ _ (by decide)]; simp only [Nat.sub_self, List.drop_zero]; exact t8 _ _
    · rw [d8 16 _ _ (by decide), d8 8 _ _ (by decide)]; simp only [Nat.sub_self, List.drop_zero]; exact t8 _ _
    · rw [d8 24 _ _ (by decide), d8 16 _ _ (by decide), d8 8 _ _ (by decide)]; simp only [Nat.sub_self, List.drop_zero]
      exact List.take_of_length_le (by rw [leB_length]; exact Nat.le_refl _)
  exact Vault.word_of F bw r8

private theorem dgAt4_of_bytes {g : GuestMem} (F : Flat g) {p : Nat} {d : Dg}
    (hb : bytesAt g (.ofNat p) 32 = dgB d) (hr : Readable g (.ofNat p) 32) :
    dgAt4 g (.ofNat p) = d := by
  have w0 : wd g p = some (dgW d 0) := by simpa only [Nat.mul_zero, Nat.add_zero] using dgB_word F hb hr (j := 0) (by decide)
  rw [dgAt4_of w0 (dgB_word F hb hr (j := 1) (by decide))
    (dgB_word F hb hr (j := 2) (by decide)) (dgB_word F hb hr (j := 3) (by decide))]
  cases d; rfl

private theorem dgAt4_eq_words {g : GuestMem} (F : Flat g) {p : Nat} {d : Dg}
    (h : dgAt4 g (.ofNat p) = d) (hr : Readable g (.ofNat p) 32) {j : Nat} (hj : j < 4) :
    wd g (p + 8 * j) = some (dgW d j) := by
  have r8 : ∀ i, i < 4 → Readable g (.ofNat (p + 8 * i)) 8 := fun i hi k hk => by
    have := hr (8 * i + k) (by omega)
    rw [ofNat_add] at this; rw [ofNat_add]; rwa [show p + 8 * i + k = p + (8 * i + k) by omega]
  have l0 : wd g p = some (wordOf (memOf g).byte (.ofNat p) .b8) := by
    have h0 := load_word F (w := .b8) (r8 0 (by decide))
    rw [Nat.mul_zero, Nat.add_zero] at h0; exact h0
  have l1 : wd g (p + 8) = some (wordOf (memOf g).byte (.ofNat (p + 8)) .b8) := load_word F (w := .b8) (r8 1 (by decide))
  have l2 : wd g (p + 16) = some (wordOf (memOf g).byte (.ofNat (p + 16)) .b8) := load_word F (w := .b8) (r8 2 (by decide))
  have l3 : wd g (p + 24) = some (wordOf (memOf g).byte (.ofNat (p + 24)) .b8) := load_word F (w := .b8) (r8 3 (by decide))
  have eqd := dgAt4_of l0 l1 l2 l3
  rw [h] at eqd
  cases d with
  | mk a b c e =>
    cases eqd
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
    · exact l3

/-- **Concrete real example meeting EVERY hypothesis of `open_ok`**:
3 accounts (`payer`, `run`, `System`), `opOpen` instruction with `kNote`, `dAmount = 400`,
and an opened shielded account record holding `portTag = 1`, `held = 1000`.
Proves `Began`, full end-to-end `open_.eval exOpenRuntime functions (n + 1) 1 g = .ok g'`,
applies `open_ok` to recover `Opened` (`0 < 400 < limit_` and `400 ≤ 1000`), and confirms
that `g'` writes `1000` to `nrun (nw 0)` and `400` to `nrun (nw 1)`. -/
theorem open_example :
    ∃ g0 g g' A L D n,
      Began g0 g 3 A L D 1930 ∧
      open_.eval exOpenRuntime functions (n + 1) 1 g = .ok g' ∧
      Opened g 3 A D 1930 ∧
      wd g (D + dAmount) = some 400 ∧
      wd g (D + dMore + moreLen + keyLen + 96 + 168) = some 1000 ∧
      wd g' (A 1 + nw 0) = some 1000 ∧
      wd g' (A 1 + nw 1) = some 400 := by
  let g0 := Vault.inputOf exWorld exProgK exSlots exData
  let P := slotAt exWorld exSlots
  let A := headOf exWorld exSlots
  let L := lenOf exWorld exSlots
  let D := dataOf exWorld exSlots
  obtain ⟨F0, La, W0, hprog, hbytes, hread⟩ := input_laid (I := exProgK) ex_allowed (data := exData) (by rw [exData_len]; decide)
  have hfirst : g0.load .b1 (.ofNat D) = some (.ofNat opOpen) := by
    have r1 : Readable g0 (.ofNat D) 1 := fun k hk => hread k (by rw [exData_len]; omega)
    rw [load_word F0 (w := .b1) r1]
    have b0 : (memOf g0).byte (.ofNat D) = .ofNat opOpen := by
      have := congrArg (fun l : List UInt8 => l[0]?) hbytes
      change (bytesAt g0 (.ofNat D) exData.length)[0]? = some (.ofNat opOpen) at this
      simp only [bytesAt, exData_len, List.getElem?_map, List.getElem?_range (show 0 < 1930 by decide),
        Option.map_some, Option.some.injEq] at this
      rwa [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at this
    change some ((memOf g0).byte (.ofNat D)).toUInt64 = some (.ofNat opOpen)
    rw [b0]; rfl
  obtain ⟨m0, g, -, -, -, -, -, -, B, Wg⟩ := starts (S := exOpenRuntime) F0 La W0 (by rw [exData_len]; decide) hfirst
  rw [exData_len] at B hbytes hread
  have F := B.flat
  have W := B.walked
  have K0 : Keeps own_ g0 g := B.kept
  obtain ⟨_, hheap⟩ := Wg.heap
  have R0 : Roomy 32768 g := roomy_of F (o := 32760) (by decide) hheap
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have haK : aKey = 8 := rfl; have haO : aOwner = 40 := rfl; have haL : aLen = 80 := rfl; have haD : aData = 88 := rfl
  have hGr : growth = 10240 := rfl
  have hD_lo : input ≤ D := by have := W.low; dsimp only [D]; omega
  have hD_hi : D + 1930 + 32 < 2 ^ 42 := by have := W.high; dsimp only [D]; omega
  have rA : ∀ i, i < 3 → input ≤ A i ∧ A i < 2 ^ 40 := fun i hi => by
    have h1 : input + 8 ≤ A i := W.walk.low i hi
    have h2 : A i + span (L i) ≤ D - 8 := W.walk.top i hi
    have h3 := W.high
    simp only [span] at h2; omega
  have inG_wd : ∀ {p : Nat}, input ≤ p → p < 2 ^ 42 → wd g p = wd g0 p :=
    fun h1 h2 => input_same F0 K0 h1 h2
  -- Extract byte slices of `exData` inside `g`!
  have dPart : ∀ (a b c : List UInt8), exData = a ++ (b ++ c) →
      bytesAt g (.ofNat (D + a.length)) b.length = b ∧ Readable g (.ofNat (D + a.length)) b.length := fun a b c e => by
    have hlen_d : 1930 = a.length + b.length + c.length := by rw [← exData_len, e]; simp only [List.length_append]; omega
    have hrg : Readable g (.ofNat (D + a.length)) b.length := fun i hi => by
      rw [K0.rd]; have := hread (a.length + i) (by omega)
      rw [ofNat_add] at this; rw [ofNat_add]; rwa [show D + a.length + i = D + (a.length + i) by omega]
    refine ⟨List.ext_getElem (by simp [bytesAt]) fun i hi1 hi2 => ?_, hrg⟩
    simp only [bytesAt, List.getElem_map, List.getElem_range]
    have hi : i < b.length := by simp [bytesAt] at hi1; exact hi1
    have hKb : (memOf g).byte (.ofNat (D + a.length) + .ofNat i) = (memOf g0).byte (.ofNat (D + a.length) + .ofNat i) :=
      K0.byte _ fun ⟨w, hw, a1, a2⟩ => by
        cases List.mem_singleton.1 hw; rw [ofNat_add, lit_toNat (by have := W.high; omega)] at a2
        have := W.low; omega
    have g0i := congrArg (fun l : List UInt8 => l[a.length + i]?) hbytes
    simp only [bytesAt, List.getElem?_map, List.getElem?_range (show a.length + i < 1930 by omega), Option.map_some] at g0i
    have hrh : exData[a.length + i]? = some b[i] := by
      rw [e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    rw [hrh] at g0i
    have := Option.some.inj g0i
    rw [hKb, ofNat_add, show D + a.length + i = D + (a.length + i) by omega, ← ofNat_add]; exact this
  have hRdData : Readable g (.ofNat D) 1930 := fun i hi => by rw [K0.rd]; exact hread i hi
  -- Account properties from `input_shows`.
  have acc_was : ∀ {k : Nat} {x : Dg} {s w : Bool}, exSlots[k]? = some (.new x s w) →
      AsWas g0 (A k) (exWorld x) x s w := fun {k x s w} hk => by
    have : A k = P k := by unfold A headOf; rw [hk]
    rw [this]; exact input_shows (I := exProgK) ex_allowed (by rw [exData_len]; decide) hk
  have w0 := acc_was (k := 0) (x := exPayerK) (s := true) (w := true) rfl
  have w1 := acc_was (k := 1) (x := exRunK) (s := false) (w := true) rfl
  have w2 := acc_was (k := 2) (x := Dg.zero) (s := false) (w := false) rfl
  have rAcc : ∀ {k : Nat} {x : Dg} {s w : Bool}, k < 3 → exSlots[k]? = some (.new x s w) →
      Readable g0 (.ofNat (A k)) (aData + growth) := fun {k x s w} hk hs => by
    have short := input_short (I := exProgK) ex_allowed (data := exData) (by rw [exData_len]; decide)
    obtain ⟨a, c, e, at_⟩ := input_cut (I := exProgK) (data := exData) hs
    have hAk : A k = input + a.length := by unfold A headOf; rw [hs, ← at_]
    intro j hj
    have hlt : a.length + j < (inputBytes exWorld exProgK exSlots exData).length := by
      rw [e, List.length_append, List.length_append]
      have sl : (slotBytes exWorld (.new x s w)).length = stride (exWorld x).len := accBytes_length _ _ _ _
      simp only [stride, aData, growth] at sl hj; omega
    have mb := (mem_byte short hlt).2
    rwa [hAk, ofNat_add, Nat.add_assoc]
  have rAccG : ∀ {k : Nat} {x : Dg} {s w : Bool}, k < 3 → exSlots[k]? = some (.new x s w) →
      Readable g (.ofNat (A k)) (aData + growth) := fun hk hs j hj => by rw [K0.rd]; exact rAcc hk hs j hj
  have rProg_ : Readable g (.ofNat (D + 1930)) 32 := fun j hj => by
    rw [K0.rd]
    have e4 : inputBytes exWorld exProgK exSlots exData =
        (leB 8 (.ofNat exSlots.length) ++ exSlots.flatMap (slotBytes exWorld) ++ leB 8 (.ofNat exData.length) ++ exData) ++ (dgB exProgK ++ []) := by
      simp only [inputBytes, List.append_assoc, List.append_nil]
    have short := input_short (I := exProgK) ex_allowed (data := exData) (by rw [exData_len]; decide)
    have p := (mem_part (by rw [← e4]; exact short)).2
    rw [← e4] at p
    simp only [List.length_append, leB_length, dgB_length, exData_len] at p
    have hD : input + (8 + (exSlots.flatMap (slotBytes exWorld)).length + 8 + 1930) = D + 1930 := by
      have : D = input + 8 + (exSlots.flatMap (slotBytes exWorld)).length + 8 := by
        show dataOf exWorld exSlots = _; unfold dataOf slotAt; rw [List.take_length]
      rw [this]; simp only [Nat.add_assoc]
    rw [hD] at p; exact p j hj
  -- Concrete fields in `g`!
  have hSys2 : ∀ j, j < 4 → wd g (A 2 + (aKey + 8 * j)) = some 0 := fun j hj => by
    have hr2 : Readable g0 (.ofNat (A 2 + aKey)) 32 := fun k hk => by
      have := rAcc (by decide) (k := 2) rfl (aKey + k) (by have : aKey = 8 := rfl; have : aData = 88 := rfl; have : growth = 10240 := rfl; omega)
      rw [ofNat_add] at this; rw [ofNat_add]; rwa [show A 2 + aKey + k = A 2 + (aKey + k) by omega]
    rw [← Nat.add_assoc, inG_wd (by have := rA 2 (by decide); omega) (by have := rA 2 (by decide); omega)]
    have hb : bytesAt g0 (.ofNat (A 2 + aKey)) 32 = dgB Dg.zero := by rw [bytes_dg, w2.key]
    have := dgB_word F0 hb hr2 hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> exact this
  have hKindG : g.load .b1 (.ofNat (D + dKind)) = some (.ofNat kNote) := by
    obtain ⟨hb, hr⟩ := dPart ([.ofNat opOpen] ++ List.replicate 8 0) [.ofNat kNote] _ (by simp only [exData, List.append_assoc]; rfl)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, Nat.zero_add, Nat.reduceAdd] at hb hr
    rw [show D + dKind = D + 9 from rfl, load_word F (w := .b1) hr]
    have b0 : (memOf g).byte (.ofNat (D + 9)) = .ofNat kNote := by
      have := congrArg (fun l : List UInt8 => l[0]?) hb
      simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at this
      rwa [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at this
    change some ((memOf g).byte (.ofNat (D + 9))).toUInt64 = _; rw [b0]; rfl
  have hRootG : dgAt4 g (.ofNat (D + dRoot)) = exStateRoot := by
    obtain ⟨hb, hr⟩ := dPart ([.ofNat opOpen] ++ List.replicate 8 0 ++ [.ofNat kNote] ++ List.replicate 32 0) (dgB exStateRoot) _
      (by simp only [exData, List.append_assoc]; rfl)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, dgB_length, Nat.zero_add, Nat.reduceAdd] at hb hr
    exact dgAt4_of_bytes F hb hr
  have hInboxG : wd g (D + dInbox) = some 0 := by
    obtain ⟨hb, hr⟩ := dPart ([.ofNat opOpen] ++ List.replicate 8 0 ++ [.ofNat kNote] ++ List.replicate 32 0 ++ dgB exStateRoot) (leB 8 0) _
      (by simp only [exData, List.append_assoc]; rfl)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, dgB_length, leB_length, Nat.zero_add, Nat.reduceAdd] at hb hr
    exact Vault.word_of F hb hr
  have hPinsTier : wd g (D + dPins + 128) = some 1 := by
    obtain ⟨hb, hr⟩ := dPart ([.ofNat opOpen] ++ List.replicate 8 0 ++ [.ofNat kNote] ++ List.replicate 32 0 ++ dgB exStateRoot ++ leB 8 0 ++ List.replicate 128 0) (leB 8 1) _
      (by simp only [exData, List.append_assoc]; rfl)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, dgB_length, leB_length, Nat.zero_add, Nat.reduceAdd] at hb hr
    rw [show D + dPins + 128 = D + 210 by have : dPins = 82 := rfl; omega]
    exact Vault.word_of F hb hr
  have hAmtG : wd g (D + dAmount) = some 400 := by
    obtain ⟨hb, hr⟩ := dPart ([.ofNat opOpen] ++ List.replicate 8 0 ++ [.ofNat kNote] ++ List.replicate 32 0 ++ dgB exStateRoot ++ leB 8 0 ++ List.replicate 128 0 ++ leB 8 1 ++ List.replicate 32 0) (leB 8 400) _
      (by simp only [exData, List.append_assoc]; rfl)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, dgB_length, leB_length, Nat.zero_add, Nat.reduceAdd] at hb hr
    exact Vault.word_of F hb hr
  have hItemG : wd g (D + dItem) = some 1 := by
    obtain ⟨hb, hr⟩ := dPart ([.ofNat opOpen] ++ List.replicate 8 0 ++ [.ofNat kNote] ++ List.replicate 32 0 ++ dgB exStateRoot ++ leB 8 0 ++ List.replicate 128 0 ++ leB 8 1 ++ List.replicate 32 0 ++ leB 8 400) (leB 8 1) _
      (by simp only [exData, List.append_assoc]; rfl)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, dgB_length, leB_length, Nat.zero_add, Nat.reduceAdd] at hb hr
    exact Vault.word_of F hb hr
  -- Key bytes at `D + 323` (`dMore + moreLen = 323`)
  have hKeyBytes : bytesAt g (.ofNat (D + 323)) keyLen = exKey ∧ Readable g (.ofNat (D + 323)) keyLen := by
    obtain ⟨hb, hr⟩ := dPart ([.ofNat opOpen] ++ List.replicate 8 0 ++ [.ofNat kNote] ++ List.replicate 32 0 ++ dgB exStateRoot ++ leB 8 0 ++ List.replicate 128 0 ++ leB 8 1 ++ List.replicate 32 0 ++ leB 8 400 ++ leB 8 1 ++ List.replicate 24 0 ++ List.replicate 33 0) exKey _
      (by simp only [exData, List.append_assoc]; rfl)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, dgB_length, leB_length, exKey_len, Nat.zero_add, Nat.reduceAdd] at hb hr
    exact ⟨hb, hr⟩
  have hKeySlice : ∀ (a b c : List UInt8), exKey = a ++ (b ++ c) →
      bytesAt g (.ofNat (D + 323 + a.length)) b.length = b ∧ Readable g (.ofNat (D + 323 + a.length)) b.length := fun a b c e => by
    have hlen_k : keyLen = a.length + b.length + c.length := by rw [← exKey_len, e]; simp only [List.length_append]; omega
    have hrg : Readable g (.ofNat (D + 323 + a.length)) b.length := fun i hi => by
      have := hKeyBytes.2 (a.length + i) (by omega)
      rw [ofNat_add] at this; rw [ofNat_add]; rwa [show D + 323 + a.length + i = D + 323 + (a.length + i) by omega]
    refine ⟨List.ext_getElem (by simp [bytesAt]) fun i hi1 hi2 => ?_, hrg⟩
    simp only [bytesAt, List.getElem_map, List.getElem_range]
    have hi : i < b.length := by simp [bytesAt] at hi1; exact hi1
    have gk := congrArg (fun l : List UInt8 => l[a.length + i]?) hKeyBytes.1
    simp only [bytesAt, List.getElem?_map, List.getElem?_range (show a.length + i < keyLen by omega), Option.map_some] at gk
    rw [e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at gk
    have := Option.some.inj gk
    rw [ofNat_add, show D + 323 + a.length + i = D + 323 + (a.length + i) by omega, ← ofNat_add]; exact this
  -- Opening bytes at `D + 610` (`dMore + moreLen + keyLen = 610`), record at `D + 706`, `M = 1` at `D + 898`, siblings at `D + 906`
  have hOpenHdr : bytesAt g (.ofNat (D + 610)) 96 = List.replicate 96 0 ∧ Readable g (.ofNat (D + 610)) 96 := by
    obtain ⟨hb, hr⟩ := dPart ([.ofNat opOpen] ++ List.replicate 8 0 ++ [.ofNat kNote] ++ List.replicate 32 0 ++ dgB exStateRoot ++ leB 8 0 ++ List.replicate 128 0 ++ leB 8 1 ++ List.replicate 32 0 ++ leB 8 400 ++ leB 8 1 ++ List.replicate 24 0 ++ List.replicate 33 0 ++ exKey) (List.replicate 96 0) _
      (by simp only [exData, List.append_assoc]; rfl)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, dgB_length, leB_length, exKey_len, keyLen, Nat.zero_add, Nat.reduceAdd] at hb hr
    exact ⟨hb, hr⟩
  have hRecBytes : bytesAt g (.ofNat (D + 706)) 192 = exRec ∧ Readable g (.ofNat (D + 706)) 192 := by
    obtain ⟨hb, hr⟩ := dPart ([.ofNat opOpen] ++ List.replicate 8 0 ++ [.ofNat kNote] ++ List.replicate 32 0 ++ dgB exStateRoot ++ leB 8 0 ++ List.replicate 128 0 ++ leB 8 1 ++ List.replicate 32 0 ++ leB 8 400 ++ leB 8 1 ++ List.replicate 24 0 ++ List.replicate 33 0 ++ exKey ++ List.replicate 96 0) exRec _
      (by simp only [exData, List.append_assoc]; rfl)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, dgB_length, leB_length, exKey_len, keyLen, exRec_len, Nat.zero_add, Nat.reduceAdd] at hb hr
    exact ⟨hb, hr⟩
  have hTreeM : wd g (D + 898) = some 1 := by
    obtain ⟨hb, hr⟩ := dPart ([.ofNat opOpen] ++ List.replicate 8 0 ++ [.ofNat kNote] ++ List.replicate 32 0 ++ dgB exStateRoot ++ leB 8 0 ++ List.replicate 128 0 ++ leB 8 1 ++ List.replicate 32 0 ++ leB 8 400 ++ leB 8 1 ++ List.replicate 24 0 ++ List.replicate 33 0 ++ exKey ++ List.replicate 96 0 ++ exRec) (leB 8 1) _
      (by simp only [exData, List.append_assoc]; rfl)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, dgB_length, leB_length, exKey_len, keyLen, exRec_len, Nat.zero_add, Nat.reduceAdd] at hb hr
    exact Vault.word_of F hb hr
  have hSibsBytes : bytesAt g (.ofNat (D + 906)) 1024 = List.replicate 1024 0 ∧ Readable g (.ofNat (D + 906)) 1024 := by
    obtain ⟨hb, hr⟩ := dPart ([.ofNat opOpen] ++ List.replicate 8 0 ++ [.ofNat kNote] ++ List.replicate 32 0 ++ dgB exStateRoot ++ leB 8 0 ++ List.replicate 128 0 ++ leB 8 1 ++ List.replicate 32 0 ++ leB 8 400 ++ leB 8 1 ++ List.replicate 24 0 ++ List.replicate 33 0 ++ exKey ++ List.replicate 96 0 ++ exRec ++ leB 8 1) (List.replicate 1024 0) []
      (by simp only [exData, List.append_assoc, List.append_nil])
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, dgB_length, leB_length, exKey_len, keyLen, exRec_len, Nat.zero_add, Nat.reduceAdd] at hb hr
    exact ⟨hb, hr⟩
  -- Helper: extract 32-byte digest from `hRecBytes` at block `i ∈ {0..5}`
  have hRecBlk : ∀ (i : Nat) (d : Dg), i < 6 →
      ((exRec.drop (32 * i)).take 32 = dgB d) →
      dgAt4 g (.ofNat (D + 706 + 32 * i)) = d ∧ ∀ j, j < 4 → wd g (D + 706 + 32 * i + 8 * j) = some (dgW d j) := fun i d hi hed => by
    have hr32 : Readable g (.ofNat (D + 706 + 32 * i)) 32 := fun k hk => by
      have := hRecBytes.2 (32 * i + k) (by omega)
      rw [ofNat_add] at this; rw [ofNat_add]; rwa [show D + 706 + 32 * i + k = D + 706 + (32 * i + k) by omega]
    have hb32 : bytesAt g (.ofNat (D + 706 + 32 * i)) 32 = dgB d := by
      rw [← hed, ← hRecBytes.1]
      refine List.ext_getElem (by simp [bytesAt]; omega) fun k hk1 hk2 => ?_
      simp only [bytesAt, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
      rw [ofNat_add, ofNat_add, show D + 706 + 32 * i + k = D + 706 + (32 * i + k) by omega]
    exact ⟨dgAt4_of_bytes F hb32 hr32, fun j hj => dgB_word F hb32 hr32 hj⟩
  have d32 : ∀ (n : Nat) (d : Dg) (xs : List UInt8), 32 ≤ n → (dgB d ++ xs).drop n = xs.drop (n - 32) := fun n d xs hn => by
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [dgB_length]; exact hn), List.nil_append, dgB_length]
  have t32 : ∀ (d : Dg) (xs : List UInt8), (dgB d ++ xs).take 32 = dgB d := fun d xs => by
    rw [List.take_append_of_le_length (by rw [dgB_length]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [dgB_length]; exact Nat.le_refl _)]
  have hRec0 := hRecBlk 0 exRec0 (by decide) (by unfold exRec; simp only [Nat.mul_zero, List.drop_zero]; exact t32 _ _)
  have hRec1 := hRecBlk 1 exRec1 (by decide) (by unfold exRec; rw [d32 32 _ _ (by decide)]; simp only [Nat.sub_self, List.drop_zero]; exact t32 _ _)
  have hRec2 := hRecBlk 2 exRec2 (by decide) (by unfold exRec; rw [d32 64 _ _ (by decide), d32 32 _ _ (by decide)]; simp only [Nat.sub_self, List.drop_zero]; exact t32 _ _)
  have hRec3 := hRecBlk 3 exRec3 (by decide) (by unfold exRec; rw [d32 96 _ _ (by decide), d32 64 _ _ (by decide), d32 32 _ _ (by decide)]; simp only [Nat.sub_self, List.drop_zero]; exact t32 _ _)
  have hRec4 := hRecBlk 4 exRec4 (by decide) (by unfold exRec; rw [d32 128 _ _ (by decide), d32 96 _ _ (by decide), d32 64 _ _ (by decide), d32 32 _ _ (by decide)]; simp only [Nat.sub_self, List.drop_zero]; exact t32 _ _)
  have hRec5 := hRecBlk 5 exRec5 (by decide) (by
    unfold exRec; rw [d32 160 _ _ (by decide), d32 128 _ _ (by decide), d32 96 _ _ (by decide), d32 64 _ _ (by decide), d32 32 _ _ (by decide)]
    simp only [Nat.sub_self, List.drop_zero]; exact List.take_of_length_le (by rw [dgB_length]; exact Nat.le_refl _))
  have hRecTag5 : wd g (D + 706 + 64) = some 5 := by simpa [exRec2, dgW] using hRec2.2 0 (by decide)
  have hRecPort1 : wd g (D + 706 + 160) = some 1 := by simpa [exRec5, dgW] using hRec5.2 0 (by decide)
  have hRecHeld : wd g (D + 706 + 168) = some 1000 := by simpa [exRec5, dgW] using hRec5.2 1 (by decide)
  -- Zero chunks in `hOpenHdr` and `hSibsBytes`
  have hZeroSlice : ∀ {base len off : Nat}, bytesAt g (.ofNat base) len = List.replicate len 0 →
      Readable g (.ofNat base) len → off + 32 ≤ len → dgAt4 g (.ofNat (base + off)) = Dg.zero := fun {base len off} hb hr ho => by
    have hr32 : Readable g (.ofNat (base + off)) 32 := fun k hk => by
      have := hr (off + k) (by omega)
      rw [ofNat_add] at this; rw [ofNat_add]; rwa [show base + off + k = base + (off + k) by omega]
    have hb32 : bytesAt g (.ofNat (base + off)) 32 = dgB Dg.zero := by
      have hz : dgB Dg.zero = List.replicate 32 0 := rfl
      rw [hz]
      refine List.ext_getElem (by simp [bytesAt]) fun k hk1 hk2 => ?_
      simp only [bytesAt, List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hk : k < 32 := by simp [bytesAt] at hk1; exact hk1
      have gk := congrArg (fun l : List UInt8 => l[off + k]?) hb
      simp only [bytesAt, List.getElem?_map, List.getElem?_range (show off + k < len by omega),
        Option.map_some, List.getElem?_replicate, show off + k < len by omega, ite_true, Option.some.injEq] at gk
      rw [ofNat_add, show base + off + k = base + (off + k) by omega, ← ofNat_add]; exact gk
    exact dgAt4_of_bytes F hb32 hr32
  have hZeroWord : ∀ {base len off : Nat}, bytesAt g (.ofNat base) len = List.replicate len 0 →
      Readable g (.ofNat base) len → off + 8 ≤ len → wd g (base + off) = some 0 := fun {base len off} hb hr ho => by
    have hr8 : Readable g (.ofNat (base + off)) 8 := fun k hk => by
      have := hr (off + k) (by omega)
      rw [ofNat_add] at this; rw [ofNat_add]; rwa [show base + off + k = base + (off + k) by omega]
    have hb8 : bytesAt g (.ofNat (base + off)) 8 = leB 8 0 := by
      have hz : leB 8 (0 : UInt64) = List.replicate 8 0 := rfl
      rw [hz]
      refine List.ext_getElem (by simp [bytesAt]) fun k hk1 hk2 => ?_
      simp only [bytesAt, List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hk : k < 8 := by simp [bytesAt] at hk1; exact hk1
      have gk := congrArg (fun l : List UInt8 => l[off + k]?) hb
      simp only [bytesAt, List.getElem?_map, List.getElem?_range (show off + k < len by omega),
        Option.map_some, List.getElem?_replicate, show off + k < len by omega, ite_true, Option.some.injEq] at gk
      rw [ofNat_add, show base + off + k = base + (off + k) by omega, ← ofNat_add]; exact gk
    exact Vault.word_of F hb8 hr8
  -- Helper shortcuts for heap preservation in `laterW`
  have toH : ∀ {u v : GuestMem}, Keeps laterW u v → Keeps laterW u v := id
  have dAddr : ∀ {u : GuestMem} {o : Nat}, Keeps laterW g u → o < 2 ^ 20 → (dat o).val u = some (.ofNat (D + o)) := fun {u o} Ku ho => by
    rw [← ofNat_add]; exact val2 (op := .add) ((at_val u dataAt).trans (wk_later Ku F (by decide) W.data)) rfl
  have dLd : ∀ {u : GuestMem} {o : Nat} (w : MemWidth), Keeps laterW g u → o < 2 ^ 20 →
      (E.ld w (dat o) 0).val u = g.load w (.ofNat (D + o)) := fun {u o} w Ku ho => by
    show ((dat o).val u).bind (fun a => u.load w (a + off (.ofNat 0))) = _
    rw [dAddr Ku ho, Option.bind_some, off_zero, UInt64.add_zero]
    exact in_later Ku F ⟨by have := W.low; omega, by have := W.high; omega⟩ w
  -- ===== STEP 1–10 OF `open_` =====
  have e1 : Goes 1 (need 1210 [Kit.eq (at_ countAt) 3, Kit.eq (at_ countAt) 4]) g g :=
    Goes.unless_skip (by rw [test_val ((at_val g countAt).trans W.count) rfl]; decide)
  have e2 : Goes 1 (isSystem 1211 (acct 2)) g g := by
    have one : ∀ j, j < 4 → Goes 1 (must 1211 (Kit.eq (w8 (acct 2) (aKey + 8 * j)) 0)) g g := fun j hj =>
      Goes.must_ (by
        have hj' : (w8 (acct 2) (aKey + 8 * j)).val g = some 0 := by
          rw [show w8 (acct 2) (aKey + 8 * j) = .ld .b8 (at_ (table + 8 * 2)) (aKey + 8 * j) from rfl,
            ld_at (W.walk.table 2 (by decide)), ofNat_off _ (by have : aKey = 8 := rfl; omega)]
          exact hSys2 j hj
        rw [test_val hj' rfl]; rfl)
    exact (one 0 (by decide)).seq ((one 1 (by decide)).seq ((one 2 (by decide)).seq (one 3 (by decide))))
  obtain ⟨m3, e3, k3, hs3⟩ := heap_put_go (d := 1) (p := bRun) F R0 (by decide)
    ((at_val g _).trans (W.walk.table 1 (by decide)))
  have wbRun3 : wd m3 bRun = some (.ofNat (A 1)) := store_load F hs3
  have G3 : Keeps laterW g m3 := to_laterW k3 (by decide)
  obtain ⟨m4, e4, k4, hs4⟩ := heap_put_go (d := 1) (p := bKind) G3.flat (R0.keeps (toH G3)) (by decide)
    ((dLd .b1 G3 (by decide)).trans hKindG)
  have wbKind4 : wd m4 bKind = some (.ofNat kNote) := store_load G3.flat hs4
  have G4 : Keeps laterW g m4 := G3.trans (to_laterW k4 (by decide))
  have e5 : Goes 1 (need 1212 [Kit.eq (at_ bKind) (lit kNote), Kit.eq (at_ bKind) (lit kLeg)]) m4 m4 :=
    Goes.unless_skip (by rw [test_val ((at_val m4 bKind).trans wbKind4) rfl]; decide)
  -- Step 6: `.ite (eq countAt 3)` true branch
  have e6a : Goes 1 (must 1210 (Kit.le (lit (dMore + moreLen + keyLen)) ixl)) m4 m4 :=
    Goes.must_ (by rw [test_val rfl ((at_val m4 lenAt).trans (wk_later G4 F (by decide) W.long))]; decide)
  obtain ⟨m6b, e6b, k6b, hs6b⟩ := heap_put_go (d := 1) (p := bKey) G4.flat (R0.keeps (toH G4)) (by decide)
    (dAddr (o := dMore + moreLen) G4 (by decide))
  have wbKey6b : wd m6b bKey = some (.ofNat (D + 323)) := store_load G4.flat hs6b
  have G6b := G4.trans (to_laterW k6b (by decide))
  obtain ⟨m6c, e6c, k6c, hs6c⟩ := heap_put_go (d := 1) (p := xAt) G6b.flat (R0.keeps (toH G6b)) (by decide)
    (dAddr (o := dMore + moreLen + keyLen) G6b (by decide))
  have wxAt6c : wd m6c xAt = some (.ofNat (D + 610)) := store_load G6b.flat hs6c
  have G6c := G6b.trans (to_laterW k6c (by decide))
  obtain ⟨m6, e6d, k6d, hs6d⟩ := heap_put_go (d := 1) (p := xLeft) G6c.flat (R0.keeps (toH G6c)) (by decide)
    (val2 (op := .sub) ((at_val m6c lenAt).trans (wk_later G6c F (by decide) W.long)) (b := lit (dMore + moreLen + keyLen)) rfl)
  have wxLeft6 : wd m6 xLeft = some (.ofNat 1320) := (store_load G6c.flat hs6d).trans rfl
  have G6 := G6c.trans (to_laterW k6d (by decide))
  have e6 : Goes 1 (.ite (Kit.eq (at_ countAt) 3)
      (.all [must 1210 (Kit.le (lit (dMore + moreLen + keyLen)) ixl), put bKey (dat (dMore + moreLen)),
             put xAt (dat (dMore + moreLen + keyLen)), put xLeft (ixl - lit (dMore + moreLen + keyLen))])
      (.all [must 1210 (Kit.lt (lit (dMore + moreLen)) ixl), put xFrom (acct 3),
             put xAt (dat (dMore + moreLen)), put xLeft (ixl - lit (dMore + moreLen)), brought,
             put xAt (at_ xBytes), put xLeft (at_ xLen), Crossing.next 1210 bKey keyLen])) m4 m6 :=
    Goes.ite_true (by rw [test_val ((at_val m4 countAt).trans (wk_later G4 F (by decide) W.count)) rfl]; decide)
      (e6a.seq (e6b.seq (e6c.seq e6d)))
  have wbRun6 : wd m6 bRun = some (.ofNat (A 1)) := by
    rw [k6d.wd G6c.flat (by decide) (by decide), k6c.wd G6b.flat (by decide) (by decide), k6b.wd G4.flat (by decide) (by decide),
      k4.wd G3.flat (by decide) (by decide), wbRun3]
  have wbKind6 : wd m6 bKind = some (.ofNat kNote) := by
    rw [k6d.wd G6c.flat (by decide) (by decide), k6c.wd G6b.flat (by decide) (by decide), k6b.wd G4.flat (by decide) (by decide), wbKind4]
  have wbKey6 : wd m6 bKey = some (.ofNat (D + 323)) := by
    rw [k6d.wd G6c.flat (by decide) (by decide), k6c.wd G6b.flat (by decide) (by decide), wbKey6b]
  have wxAt6 : wd m6 xAt = some (.ofNat (D + 610)) := by rw [k6d.wd G6c.flat (by decide) (by decide), wxAt6c]
  -- Steps 7–10: `put qO`, `zero 32 bZero`, `copy 32 zState`, `put zInbox`
  obtain ⟨m7, e7, k7, hs7⟩ := heap_put_go (d := 1) (p := qO) G6.flat (R0.keeps (toH G6)) (by decide)
    ((at_val m6 bKey).trans wbKey6)
  have wqO7 : wd m7 qO = some (.ofNat (D + 323)) := store_load G6.flat hs7
  have G7 := G6.trans (to_laterW k7 (by decide))
  obtain ⟨m8, e8, k8, -⟩ := zero32_heap_goes (d := 1) (dst := bZero) G7.flat (R0.keeps (toH G7)) (by decide)
  have G8 := G7.trans (to_laterW k8 (by decide))
  have rRoot8 : Readable m8 (.ofNat (D + dRoot) + off (.ofNat 0)) 32 := by
    rw [off_zero, UInt64.add_zero]
    intro k hk; rw [G8.rd]; have := hRdData (dRoot + k) (by have : dRoot = 42 := rfl; omega)
    rw [ofNat_add] at this; rw [ofNat_add]; rwa [show D + dRoot + k = D + (dRoot + k) by omega]
  obtain ⟨m9, e9, k9⟩ := copy_heap_goes (d := 1) (k := 32) (dst := zState) (oa := 0) (ob := 0) (b := dat dRoot) (B := .ofNat (D + dRoot))
    G8.flat (R0.keeps (toH G8)) (fun m km => dAddr (G8.trans (to_laterW km (by decide))) (by decide)) (by decide) ⟨by decide, rRoot8⟩
  have G9 := G8.trans (to_laterW k9 (by decide))
  have hzState9 : dgAt4 m9 (.ofNat zState) = exStateRoot := by
    -- Unpack `copy 32 (lit zState) (dat dRoot) 0` into its 4 word stores!
    obtain ⟨nc, hnc⟩ := e9
    rw [copy32] at hnc
    obtain ⟨u1, s1, hnc⟩ := all_ok hnc; obtain ⟨u2, s2, hnc⟩ := all_ok hnc; obtain ⟨u3, s3, s4⟩ := all_ok hnc
    have st4 : ∀ {u v : GuestMem} (j : Nat), j < 4 → Keeps laterW g u →
        (Stm.st .b8 (lit zState) (0 + 8 * j) (.ld .b8 (dat dRoot) (0 + 8 * j))).eval exOpenRuntime functions (nc + 1) 1 u = .ok v →
        wd v (zState + 8 * j) = some (dgW exStateRoot j) ∧ Keeps [(zState + 8 * j, 8)] u v := fun {u v} j hj Ku e => by
      obtain ⟨val, hv, wl, kl⟩ := put_ok Ku.flat e
      have hzs : zState + 32 < 2 ^ 40 := by decide
      rw [Nat.zero_add, ofNat_off _ (by omega), lit_toNat (by omega)] at wl kl
      have hval : val = dgW exStateRoot j := by
        change ((dat dRoot).val u).bind (fun a => u.load .b8 (a + off (.ofNat (8 * j)))) = some val at hv
        rw [dAddr Ku (by decide), Option.bind_some, ofNat_off _ (by omega),
          in_later Ku F ⟨by have := W.low; omega, by have := W.high; omega⟩ .b8,
          dgAt4_eq_words F hRootG (fun i hi => by
            have := hRdData (dRoot + i) (by have : dRoot = 42 := rfl; omega)
            rw [ofNat_add] at this; rw [ofNat_add]; rwa [show D + dRoot + i = D + (dRoot + i) by omega]) hj] at hv
        exact (Option.some.inj hv).symm
      exact ⟨hval ▸ wl, kl⟩
    obtain ⟨w0_, ku1⟩ := st4 0 (by decide) G8 s1; have Gu1 := G8.trans (to_laterW ku1 (by decide))
    obtain ⟨w1_, ku2⟩ := st4 1 (by decide) Gu1 s2; have Gu2 := Gu1.trans (to_laterW ku2 (by decide))
    obtain ⟨w2_, ku3⟩ := st4 2 (by decide) Gu2 s3; have Gu3 := Gu2.trans (to_laterW ku3 (by decide))
    obtain ⟨w3_, ku4⟩ := st4 3 (by decide) Gu3 s4
    have st_ : ∀ {u v : GuestMem} {i j : Nat}, i < 4 → j < 4 → i ≠ j → Flat u → Keeps [(zState + 8 * j, 8)] u v → wd v (zState + 8 * i) = wd u (zState + 8 * i) :=
      fun hi hj ne Fu k => k.wd Fu (by have : zState + 32 < 2 ^ 40 := by decide; omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
    have r0 : wd m9 (zState + 8 * 0) = some (dgW exStateRoot 0) := by rw [st_ (by decide) (by decide) (by decide) ku3.flat ku4, st_ (by decide) (by decide) (by decide) ku2.flat ku3, st_ (by decide) (by decide) (by decide) ku1.flat ku2, w0_]
    have r1 : wd m9 (zState + 8 * 1) = some (dgW exStateRoot 1) := by rw [st_ (by decide) (by decide) (by decide) ku3.flat ku4, st_ (by decide) (by decide) (by decide) ku2.flat ku3, w1_]
    have r2 : wd m9 (zState + 8 * 2) = some (dgW exStateRoot 2) := by rw [st_ (by decide) (by decide) (by decide) ku3.flat ku4, w2_]
    rw [dgAt4_of (by simpa using r0) r1 r2 w3_]; cases exStateRoot; rfl
  obtain ⟨m10, e10, k10, hs10⟩ := heap_put_go (d := 1) (p := zInbox) G9.flat (R0.keeps (toH G9)) (by decide)
    ((dLd .b8 G9 (by decide)).trans hInboxG)
  have wzInbox10 : wd m10 zInbox = some 0 := store_load G9.flat hs10
  have G10 := G9.trans (to_laterW k10 (by decide))
  have K610 : Keeps [(qO, 8), (bZero, 32), (zState, 32), (zInbox, 8)] m6 m10 :=
    (((k7.mono (by simp)).trans (k8.mono (by simp))).trans (k9.mono (by simp))).trans (k10.mono (by simp))
  have wxAt10 : wd m10 xAt = some (.ofNat (D + 610)) := (K610.wd G6.flat (by decide) (by decide)).trans wxAt6
  have wxLeft10 : wd m10 xLeft = some (.ofNat 1320) := (K610.wd G6.flat (by decide) (by decide)).trans wxLeft6
  have hzState10 : dgAt4 m10 (.ofNat zState) = exStateRoot := by
    have := k10.dg4At G9.flat (p := zState) (by decide) (by decide); rwa [hzState9] at this
  -- ===== STEP 11: `.call Crossing.fAccount` (symbolically!) =====
  have nextGo : ∀ {u : GuestMem} {r out N a lf : Nat},
      Flat u → Roomy 32768 u → heap ≤ out ∧ out + 8 ≤ heap + 32768 →
      Off [(out, 8)] xAt 8 ∧ Off [(out, 8)] xLeft 8 → Off [(xAt, 8), (xLeft, 8)] out 8 →
      N ≤ lf → lf < 2 ^ 40 → wd u xAt = some (.ofNat a) → wd u xLeft = some (.ofNat lf) →
      ∃ v, Goes 2 (Crossing.next r out N) u v ∧ wd v out = some (.ofNat a) ∧
        wd v xAt = some (.ofNat (a + N)) ∧ wd v xLeft = some (.ofNat (lf - N)) ∧
        Keeps [(out, 8), (xAt, 8), (xLeft, 8)] u v := fun {u r out N a lf} Fu Ru hout ho oo hNl hlf ha hl => by
    have e_m : Goes 2 (must r (.mk .ge (at_ xLeft) (lit N))) u u :=
      Goes.must_ (by rw [test_val ((at_val u xLeft).trans hl) rfl]; simp [evalJcc64, UInt64.le_iff_toNat_le, lit_toNat (by omega), lit_toNat (by omega)]; exact hNl)
    obtain ⟨v1, ev1, kv1, hsv1⟩ := heap_put_go (d := 2) (p := out) Fu Ru hout ((at_val u xAt).trans ha)
    have ha1 := (kv1.wd Fu (by decide) ho.1).trans ha
    have hl1 := (kv1.wd Fu (by decide) ho.2).trans hl
    have Rv1 := Ru.keeps (kv1.widen (W' := [(heap, 32768)]) fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, hout.1, hout.2⟩)
    obtain ⟨v2, ev2, kv2, hsv2⟩ := heap_put_go (d := 2) (p := xAt) kv1.flat Rv1 (by decide)
      (val2 (op := .add) ((at_val v1 xAt).trans ha1) rfl)
    have hl2 := (kv2.wd kv1.flat (by decide) (by decide)).trans hl1
    have Rv2 := Rv1.keeps (kv2.widen (W' := [(heap, 32768)]) fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)
    obtain ⟨v3, ev3, kv3, hsv3⟩ := heap_put_go (d := 2) (p := xLeft) kv2.flat Rv2 (by decide)
      (val2 (op := .sub) ((at_val v2 xLeft).trans hl2) rfl)
    have wout : wd v3 out = some (.ofNat a) := by
      rw [kv3.wd kv2.flat (by omega) (fun w hw => oo w (by cases List.mem_singleton.1 hw; simp)),
        kv2.wd kv1.flat (by omega) (fun w hw => oo w (by cases List.mem_singleton.1 hw; simp)), store_load Fu hsv1]
    have wx : wd v3 xAt = some (.ofNat (a + N)) := by
      rw [kv3.wd kv2.flat (by decide) (by decide), store_load kv1.flat hsv2, ofNat_add]
    have wlf : wd v3 xLeft = some (.ofNat (lf - N)) := (store_load kv2.flat hsv3).trans (congrArg some (by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, lit_toNat (by omega), lit_toNat (by omega)]; omega),
        lit_toNat (by omega), lit_toNat (by omega), lit_toNat (by omega)]))
    exact ⟨v3, e_m.seq (ev1.seq (ev2.seq ev3)), wout, wx, wlf, ((kv1.mono (by simp)).trans (kv2.mono (by simp))).trans (kv3.mono (by simp))⟩
  -- Execute `accountF` inside a clean `have` block
  obtain ⟨m11, e11, wopen11, wxLeft11, G11⟩ :
      ∃ m11, Goes 1 (.call fAccount) m10 m11 ∧ wd m11 zOpening = some (.ofNat (D + 610)) ∧
        wd m11 xLeft = some 0 ∧ Keeps laterW g m11 := by
    have rdD : ∀ {u : GuestMem} {o len : Nat}, Keeps laterW g u → o + len ≤ 1930 → Readable u (.ofNat (D + o)) len := fun Ku ho k hk => by
      rw [Ku.rd]; have := hRdData (o + k) (by omega)
      rw [ofNat_add] at this; rw [ofNat_add]; rwa [show D + o + k = D + (o + k) by omega]
    have offIn : ∀ {p : Nat}, input ≤ p → Off [(lanes, 448)] p 32 := fun hp w hw => by
      cases List.mem_singleton.1 hw; have : lanes + 448 ≤ input := by decide; dsimp only; omega
    -- 11a. `next 340 zOpening 288`
    obtain ⟨a1, ea1, wop1, wx1, wlf1, ka1⟩ := nextGo G10.flat (R0.keeps (toH G10)) (out := zOpening) (N := 288) (r := 340)
      (by decide) (by decide) (by decide) (by decide) (by decide) wxAt10 wxLeft10
    have Ga1 := G10.trans (to_laterW ka1 (by decide))
    -- 11b. `zero 32 (lit xNode)`
    obtain ⟨a2, ea2, ka2, hn2⟩ := zero32_heap_goes (d := 2) (dst := xNode) Ga1.flat (R0.keeps (toH Ga1)) (by decide)
    have Ga2 := Ga1.trans (to_laterW ka2 (by decide))
    have wop2 : wd a2 zOpening = some (.ofNat (D + 610)) := (ka2.wd Ga1.flat (by decide) (by decide)).trans wop1
    -- Helper: `compress fPermute (lit xNode) (lit xNode) rec_ 0 0 (32 * i)`
    have recComp : ∀ {u : GuestMem} (i : Nat) (cur blk : Dg), i < 6 → Keeps laterW g u →
        wd u zOpening = some (.ofNat (D + 610)) → dgAt4 u (.ofNat xNode) = cur → dgAt4 g (.ofNat (D + 706 + 32 * i)) = blk →
        ∃ v, Goes 2 (compress fPermute (lit xNode) (lit xNode) rec_ 0 0 (32 * i)) u v ∧
          dgAt4 v (.ofNat xNode) = turbo cur blk ∧ Keeps [(lanes, 448), (xNode, 32)] u v := fun {u} i cur blk hi Ku wop hcur hblk => by
      have hrec : ∀ m, Keeps [(lanes, 448)] u m → rec_.val m = some (.ofNat (D + 706)) := fun m km => by
        rw [show D + 706 = D + 610 + 96 by omega, ← ofNat_add]
        exact val2 (op := .add) ((at_val m zOpening).trans ((km.wd Ku.flat (by decide) (by decide)).trans wop)) rfl
      have hA : Readable u (.ofNat xNode + off (.ofNat 0)) 32 := by
        rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH Ku)) (by decide)
      have hB : Readable u (.ofNat (D + 706) + off (.ofNat (32 * i))) 32 := by
        rw [ofNat_off _ (by omega)]; exact rdD Ku (o := 706 + 32 * i) (len := 32) (by omega)
      obtain ⟨v, ev, hdg, kv⟩ := compress_goes (d := 2) (dst := xNode) (oa := 0) (ob := 32 * i) (a := lit xNode) (b := rec_)
        (A := .ofNat xNode) (B := .ofNat (D + 706)) (by decide) Ku.flat (R0.keeps (toH Ku))
        (fun _ _ => rfl) hrec (by decide)
        ⟨by decide, hA, by rw [off_zero, UInt64.add_zero]; decide, by rw [off_zero, UInt64.add_zero]; decide⟩
        ⟨by omega, hB, by rw [ofNat_off _ (by omega), lit_toNat (by have := W.high; omega)]; have := W.high; omega,
          by rw [ofNat_off _ (by omega), lit_toNat (by have := W.high; omega)]; exact offIn (by have := W.low; omega)⟩
      rw [off_zero, UInt64.add_zero, ofNat_off _ (by omega), hcur,
        Ku.dg4At F (by have := W.high; omega) (fun w hw => by cases List.mem_singleton.1 hw; have := W.low; omega), hblk] at hdg
      exact ⟨v, ev, hdg, kv⟩
    -- 11c. `compress xNode xNode rec_` (`exHome`)
    obtain ⟨a3, ea3, hn3, ka3⟩ := recComp 0 Dg.zero exRec0 (by decide) Ga2 wop2 hn2 hRec0.1
    have Ga3 := Ga2.trans (to_laterW ka3 (by decide))
    have wop3 : wd a3 zOpening = some (.ofNat (D + 610)) := (ka3.wd Ga2.flat (by decide) (by decide)).trans wop2
    -- 11d. `copy 32 (lit zHome) (lit xNode)`
    obtain ⟨a4, ea4, ka4⟩ := copy_heap_goes (d := 2) (k := 32) (dst := zHome) (oa := 0) (ob := 0) (b := lit xNode) (B := .ofNat xNode)
      Ga3.flat (R0.keeps (toH Ga3)) (fun _ _ => rfl) (by decide)
      ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH Ga3)) (by decide)⟩
    have Ga4 := Ga3.trans (to_laterW ka4 (by decide))
    have wop4 : wd a4 zOpening = some (.ofNat (D + 610)) := (ka4.wd Ga3.flat (by decide) (by decide)).trans wop3
    have hn4 : dgAt4 a4 (.ofNat xNode) = exHome := (ka4.dg4At Ga3.flat (by decide) (by decide)).trans hn3
    have hHome4 : dgAt4 a4 (.ofNat zHome) = exHome := by
      obtain ⟨nc, hnc⟩ := ea4; rw [copy32] at hnc
      obtain ⟨u1, s1, hnc⟩ := all_ok hnc; obtain ⟨u2, s2, hnc⟩ := all_ok hnc; obtain ⟨u3, s3, s4⟩ := all_ok hnc
      have hxn : ∀ j, j < 4 → wd a3 (xNode + 8 * j) = some (dgW exHome j) :=
        fun j hj => dgAt4_eq_words Ga3.flat hn3 (heap_there (R0.keeps (toH Ga3)) (by decide)) hj
      have st4 : ∀ {u v : GuestMem} (j : Nat), j < 4 → Keeps [(zHome, 32)] a3 u →
          (Stm.st .b8 (lit zHome) (0 + 8 * j) (.ld .b8 (lit xNode) (0 + 8 * j))).eval exOpenRuntime functions (nc + 1) 2 u = .ok v →
          wd v (zHome + 8 * j) = some (dgW exHome j) ∧ Keeps [(zHome + 8 * j, 8)] u v := fun {u v} j hj Ku e => by
        obtain ⟨val, hv, wl, kl⟩ := put_ok Ku.flat e
        have hzh : zHome + 32 < 2 ^ 40 := by decide
        have hxn_ : xNode + 32 < 2 ^ 40 := by decide
        rw [Nat.zero_add, ofNat_off _ (by omega), lit_toNat (by omega)] at wl kl
        have hval : val = dgW exHome j := by
          change u.load .b8 (.ofNat xNode + off (.ofNat (8 * j))) = some val at hv
          rw [ofNat_off _ (by omega), Ku.wd Ga3.flat (by omega) (by decide), hxn j hj] at hv
          exact (Option.some.inj hv).symm
        exact ⟨hval ▸ wl, kl⟩
      have wideH : ∀ {u v : GuestMem} {j : Nat}, j < 4 → Keeps [(zHome + 8 * j, 8)] u v → Keeps [(zHome, 32)] u v :=
        fun hj k => k.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by omega⟩
      obtain ⟨w0_, ku1⟩ := st4 0 (by decide) (.refl Ga3.flat) s1; have Ku1 := wideH (by decide) ku1
      obtain ⟨w1_, ku2⟩ := st4 1 (by decide) Ku1 s2; have Ku2 := Ku1.trans (wideH (by decide) ku2)
      obtain ⟨w2_, ku3⟩ := st4 2 (by decide) Ku2 s3; have Ku3 := Ku2.trans (wideH (by decide) ku3)
      obtain ⟨w3_, ku4⟩ := st4 3 (by decide) Ku3 s4
      have st_ : ∀ {u v : GuestMem} {i j : Nat}, i < 4 → j < 4 → i ≠ j → Flat u → Keeps [(zHome + 8 * j, 8)] u v → wd v (zHome + 8 * i) = wd u (zHome + 8 * i) :=
        fun hi hj ne Fu k => k.wd Fu (by have : zHome + 32 < 2 ^ 40 := by decide; omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
      have r0 : wd a4 (zHome + 8 * 0) = some (dgW exHome 0) := by rw [st_ (by decide) (by decide) (by decide) ku3.flat ku4, st_ (by decide) (by decide) (by decide) ku2.flat ku3, st_ (by decide) (by decide) (by decide) ku1.flat ku2, w0_]
      have r1 : wd a4 (zHome + 8 * 1) = some (dgW exHome 1) := by rw [st_ (by decide) (by decide) (by decide) ku3.flat ku4, st_ (by decide) (by decide) (by decide) ku2.flat ku3, w1_]
      have r2 : wd a4 (zHome + 8 * 2) = some (dgW exHome 2) := by rw [st_ (by decide) (by decide) (by decide) ku3.flat ku4, w2_]
      rw [dgAt4_of (by simpa using r0) r1 r2 w3_]; cases exHome; rfl
    -- 11e. 5 compressions over `rec_[32*1..32*5]` → `exLeaf`
    obtain ⟨b1, eb1, hnb1, kb1⟩ := recComp 1 exHome exRec1 (by decide) Ga4 wop4 hn4 hRec1.1
    have Gb1 := Ga4.trans (to_laterW kb1 (by decide))
    have wopb1 := (kb1.wd Ga4.flat (by decide) (by decide)).trans wop4
    obtain ⟨b2, eb2, hnb2, kb2⟩ := recComp 2 _ exRec2 (by decide) Gb1 wopb1 hnb1 hRec2.1
    have Gb2 := Gb1.trans (to_laterW kb2 (by decide))
    have wopb2 := (kb2.wd Gb1.flat (by decide) (by decide)).trans wopb1
    obtain ⟨b3, eb3, hnb3, kb3⟩ := recComp 3 _ exRec3 (by decide) Gb2 wopb2 hnb2 hRec3.1
    have Gb3 := Gb2.trans (to_laterW kb3 (by decide))
    have wopb3 := (kb3.wd Gb2.flat (by decide) (by decide)).trans wopb2
    obtain ⟨b4, eb4, hnb4, kb4⟩ := recComp 4 _ exRec4 (by decide) Gb3 wopb3 hnb3 hRec4.1
    have Gb4 := Gb3.trans (to_laterW kb4 (by decide))
    have wopb4 := (kb4.wd Gb3.flat (by decide) (by decide)).trans wopb3
    obtain ⟨b5, eb5, hnb5, kb5⟩ := recComp 5 _ exRec5 (by decide) Gb4 wopb4 hnb4 hRec5.1
    have Gb5 := Gb4.trans (to_laterW kb5 (by decide))
    have e5c : Goes 2 (.all <| (List.range' 1 5).map fun i => compress fPermute (lit xNode) (lit xNode) rec_ 0 0 (32 * i)) a4 b5 :=
      eb1.seq (eb2.seq (eb3.seq (eb4.seq eb5)))
    have Ka1b5 : Keeps [(xNode, 32), (lanes, 448), (zHome, 32)] a1 b5 :=
      (((((((ka2.mono (by simp)).trans (ka3.mono (by simp))).trans (ka4.mono (by simp))).trans (kb1.mono (by simp))).trans (kb2.mono (by simp))).trans (kb3.mono (by simp))).trans (kb4.mono (by simp))).trans (kb5.mono (by simp))
    have wopb5 : wd b5 zOpening = some (.ofNat (D + 610)) := (Ka1b5.wd Ga1.flat (by decide) (by decide)).trans wop1
    have wx5 : wd b5 xAt = some (.ofNat (D + 898)) := (Ka1b5.wd Ga1.flat (by decide) (by decide)).trans wx1
    have wlf5 : wd b5 xLeft = some (.ofNat 1032) := (Ka1b5.wd Ga1.flat (by decide) (by decide)).trans wlf1
    have hHome5 : dgAt4 b5 (.ofNat zHome) = exHome := by
      have Kb : Keeps [(lanes, 448), (xNode, 32)] a4 b5 := (((kb1.trans kb2).trans kb3).trans kb4).trans kb5
      exact (Kb.dg4At Ga4.flat (by decide) (by decide)).trans hHome4
    -- 11f. `rise` (`M = 1` tree, 32 zero siblings!)
    obtain ⟨r1, er1, wzT1, wxr1, wlfr1, kr1⟩ := nextGo Gb5.flat (R0.keeps (toH Gb5)) (out := zTree) (N := 8) (r := 336)
      (by decide) (by decide) (by decide) (by decide) (by decide) wx5 wlf5
    have Gr1 := Gb5.trans (to_laterW kr1 (by decide))
    obtain ⟨r2, er2, kr2, hsr2⟩ := heap_put_go (d := 2) (p := zTree) Gr1.flat (R0.keeps (toH Gr1)) (by decide)
      (by show ((at_ zTree).val r1).bind (fun p => r1.load .b8 (p + off (.ofNat 0))) = some 1
          rw [at_val, wzT1, Option.bind_some, off_zero, UInt64.add_zero, in_later Gr1 F ⟨by have := W.low; omega, by have := W.high; omega⟩ .b8]; exact hTreeM)
    have wzT2 : wd r2 zTree = some 1 := store_load Gr1.flat hsr2
    have Gr2 := Gr1.trans (to_laterW kr2 (by decide))
    have er3 : Goes 2 (must 337 (Kit.ne (at_ zTree) 0)) r2 r2 := Goes.must_ (by rw [test_val ((at_val r2 zTree).trans wzT2) rfl]; decide)
    have er4 : Goes 2 (must 337 (Kit.le (at_ zTree) 8)) r2 r2 := Goes.must_ (by rw [test_val ((at_val r2 zTree).trans wzT2) rfl]; decide)
    -- `tree` (1 iteration, `zTree: 1 → 0`)
    obtain ⟨t1, et1, kt1, hst1⟩ := heap_put_go (d := 2) (p := zTree) Gr2.flat (R0.keeps (toH Gr2)) (by decide)
      (val2 (op := .sub) ((at_val r2 zTree).trans wzT2) rfl)
    have wzTt1 : wd t1 zTree = some 0 := store_load Gr2.flat hst1
    have Gt1 := Gr2.trans (to_laterW kt1 (by decide))
    have wxt1 : wd t1 xAt = some (.ofNat (D + 906)) := (kt1.wd Gr2.flat (by decide) (by decide)).trans ((kr2.wd Gr1.flat (by decide) (by decide)).trans wxr1)
    have wlft1 : wd t1 xLeft = some (.ofNat 1024) := (kt1.wd Gr2.flat (by decide) (by decide)).trans ((kr2.wd Gr1.flat (by decide) (by decide)).trans wlfr1)
    obtain ⟨t2, et2, wzSib2, wxt2, wlft2, kt2⟩ := nextGo Gt1.flat (R0.keeps (toH Gt1)) (out := zSibs) (N := 1024) (r := 338)
      (by decide) (by decide) (by decide) (by decide) (by decide) wxt1 wlft1
    have Gt2 := Gt1.trans (to_laterW kt2 (by decide))
    have wzTt2 : wd t2 zTree = some 0 := (kt2.wd Gt1.flat (by decide) (by decide)).trans wzTt1
    have Kr5t2 : Keeps [(zTree, 8), (xAt, 8), (xLeft, 8), (zSibs, 8)] b5 t2 :=
      (((kr1.mono (by simp)).trans (kr2.mono (by simp))).trans (kt1.mono (by simp))).trans (kt2.mono (by simp))
    have hHome_t2 : dgAt4 t2 (.ofNat zHome) = exHome := (Kr5t2.dg4At Gb5.flat (by decide) (by decide)).trans hHome5
    have hLeaf_t2 : dgAt4 t2 (.ofNat xNode) = exLeaf := (Kr5t2.dg4At Gb5.flat (by decide) (by decide)).trans hnb5
    -- `put zPlace (w4 (lit zHome + lsh (at_ zTree) 2))`
    have hpl_val : t2.load .b4 (.ofNat zHome) = some (.ofNat (digit 0 exHome.nat)) := by
      have r4 : Readable t2 (.ofNat zHome) 4 := heap_there (R0.keeps (toH Gt2)) (by decide)
      have l4 := load_word Gt2.flat (w := .b4) r4
      have l8 := dgAt4_eq_words Gt2.flat hHome_t2 (heap_there (R0.keeps (toH Gt2)) (by decide)) (j := 0) (by decide)
      have slo := slot_low Gt2.flat (by simpa using l8) l4
      have hd0 : digit 0 exHome.nat = (dgW exHome 0).toNat % 2 ^ 32 := by
        cases exHome with
        | mk a b c e =>
          simp only [digit, Dg.nat, dgW, Nat.pow_zero, Nat.div_one]
          have : (UInt64.ofBitVec a).toNat = a.toNat := rfl
          rw [this]; omega
      rw [← UInt64.ofNat_toNat (n := wordOf (memOf t2).byte (.ofNat zHome) .b4), slo, ← hd0] at l4
      exact l4
    have epl_e : (w4 (lit zHome + .bin .lsh (at_ zTree) 2)).val t2 = some (.ofNat (digit 0 exHome.nat)) := by
      show ((lit zHome + .bin .lsh (at_ zTree) 2).val t2).bind (fun p => t2.load .b4 (p + off (.ofNat 0))) = _
      have hv : (lit zHome + .bin .lsh (at_ zTree) 2).val t2 = some (.ofNat zHome) := by
        rw [val2 (op := .add) rfl (val2 (op := .lsh) ((at_val t2 zTree).trans wzTt2) rfl)]; rfl
      rw [hv, Option.bind_some, off_zero, UInt64.add_zero]; exact hpl_val
    obtain ⟨t3, et3, kt3, hst3⟩ := heap_put_go (d := 2) (p := zPlace) Gt2.flat (R0.keeps (toH Gt2)) (by decide) epl_e
    have wzPl3 : wd t3 zPlace = some (.ofNat (digit 0 exHome.nat)) := store_load Gt2.flat hst3
    have Gt3 := Gt2.trans (to_laterW kt3 (by decide))
    obtain ⟨t4, et4, kt4, hst4⟩ := heap_put_go (d := 2) (p := zLevel) (e := 0) Gt3.flat (R0.keeps (toH Gt3)) (by decide) rfl
    have wzLv4 : wd t4 zLevel = some 0 := store_load Gt3.flat hst4
    have Gt4 := Gt3.trans (to_laterW kt4 (by decide))
    have Kt24 : Keeps [(zPlace, 8), (zLevel, 8)] t2 t4 := (kt3.mono (by simp)).trans (kt4.mono (by simp))
    -- 32-level loop induction!
    have levelsGo : ∀ (rem l : Nat) {u : GuestMem} {cur : Dg},
        l + rem = 32 → 0 < rem → Keeps laterW g u →
        wd u zSibs = some (.ofNat (D + 906)) → wd u zPlace = some (.ofNat (digit 0 exHome.nat)) →
        wd u zLevel = some (.ofNat l) → dgAt4 u (.ofNat xNode) = cur →
        ∃ v, Goes 2 (.loop level (Kit.lt (at_ zLevel) 32)) u v ∧
          dgAt4 v (.ofNat xNode) = climb turbo (List.replicate rem Dg.zero) (digit 0 exHome.nat / 2 ^ l) cur ∧
          Keeps [(lanes, 448), (xNode, 32), (zLevel, 8), (zOne, 8)] u v := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ h; omega
      | succ rem ih =>
        intro l u cur hsum _ Ku hsib hpl hlv hcur
        have hl : l < 32 := by omega
        have hpl_lt : digit 0 exHome.nat < 2 ^ 32 := by unfold digit; exact Nat.mod_lt _ (by decide)
        let bit := digit 0 exHome.nat / 2 ^ l % 2
        have hbit_e : (E.bin .and (.bin .rsh (at_ zPlace) (at_ zLevel)) 1).val u = some (.ofNat bit) := by
          rw [val2 (op := .and) (val2 (op := .rsh) ((at_val u zPlace).trans hpl) ((at_val u zLevel).trans hlv)) rfl]
          congr 1; apply UInt64.toNat_inj.mp
          have s : ∀ l', l' < 32 → (l' &&& (63 : UInt64).toNat) % 64 = l' := by decide
          rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_and, lit_toNat (by omega), lit_toNat (by omega),
            s l hl, Nat.shiftRight_eq_div_pow, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod, lit_toNat (by omega)]
        obtain ⟨u1, el1, kl1, hsl1⟩ := heap_put_go (d := 2) (p := zOne) Ku.flat (R0.keeps (toH Ku)) (by decide) hbit_e
        have wone1 : wd u1 zOne = some (.ofNat bit) := store_load Ku.flat hsl1
        have Ku1 := Ku.trans (to_laterW kl1 (by decide))
        have hsib1 : wd u1 zSibs = some (.ofNat (D + 906)) := (kl1.wd Ku.flat (by decide) (by decide)).trans hsib
        have hlv1 : wd u1 zLevel = some (.ofNat l) := (kl1.wd Ku.flat (by decide) (by decide)).trans hlv
        have hcur1 : dgAt4 u1 (.ofNat xNode) = cur := (kl1.dg4At Ku.flat (by decide) (by decide)).trans hcur
        have hsib_val : ∀ m, Keeps [(lanes, 448)] u1 m → (at_ zSibs + .bin .lsh (at_ zLevel) 5).val m = some (.ofNat (D + 906 + 32 * l)) := fun m km => by
          have hs := (km.wd Ku1.flat (by decide) (by decide)).trans hsib1
          have hl' := (km.wd Ku1.flat (by decide) (by decide)).trans hlv1
          rw [val2 (op := .add) ((at_val m zSibs).trans hs) (val2 (op := .lsh) ((at_val m zLevel).trans hl') rfl)]
          have : UInt64.ofNat l <<< ((5 : UInt64) &&& 63) = .ofNat (32 * l) := by
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_shiftLeft, show ((5 : UInt64) &&& 63).toNat % 64 = 5 from by decide, lit_toNat (by omega), lit_toNat (by omega), Nat.shiftLeft_eq]; omega
          rw [this, ofNat_add]
        have hSibZ : dgAt4 u1 (.ofNat (D + 906 + 32 * l)) = Dg.zero := by
          rw [Ku1.dg4At F (by have := W.high; omega) (fun w hw => by cases List.mem_singleton.1 hw; have := W.low; omega)]
          exact hZeroSlice hSibsBytes.1 hSibsBytes.2 (by omega)
        have hSibRd : Readable u1 (.ofNat (D + 906 + 32 * l) + off (.ofNat 0)) 32 := by
          rw [off_zero, UInt64.add_zero]; exact rdD Ku1 (o := 906 + 32 * l) (len := 32) (by omega)
        have hNodeRd : Readable u1 (.ofNat xNode + off (.ofNat 0)) 32 := by
          rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH Ku1)) (by decide)
        -- Step the two `.unless` branches according to `bit = 0` or `bit = 1`
        let newCur := if bit = 1 then turbo Dg.zero cur else turbo cur Dg.zero
        obtain ⟨u2, u3, el2, el3, ku3, hdg3⟩ :
            ∃ u2 u3,
              Goes 2 (.unless (Kit.ne (at_ zOne) 0) <| compress fPermute (lit xNode) (lit xNode) (at_ zSibs + .bin .lsh (at_ zLevel) 5)) u1 u2 ∧
              Goes 2 (.unless (Kit.ne (at_ zOne) 1) <| compress fPermute (lit xNode) (at_ zSibs + .bin .lsh (at_ zLevel) 5) (lit xNode)) u2 u3 ∧
              Keeps [(lanes, 448), (xNode, 32)] u1 u3 ∧ dgAt4 u3 (.ofNat xNode) = newCur := by
          rcases (by omega : bit = 0 ∨ bit = 1) with hb0 | hb1
          · obtain ⟨u2, ec, hdg, kc⟩ := compress_goes (d := 2) (dst := xNode) (oa := 0) (ob := 0)
              (a := lit xNode) (b := at_ zSibs + .bin .lsh (at_ zLevel) 5) (A := .ofNat xNode) (B := .ofNat (D + 906 + 32 * l))
              (by decide) Ku1.flat (R0.keeps (toH Ku1)) (fun _ _ => rfl) hsib_val (by decide)
              ⟨by decide, hNodeRd, by rw [off_zero, UInt64.add_zero]; decide, by rw [off_zero, UInt64.add_zero]; decide⟩
              ⟨by decide, hSibRd, by rw [off_zero, UInt64.add_zero, lit_toNat (by omega)]; omega,
                by rw [off_zero, UInt64.add_zero, lit_toNat (by omega)]; exact offIn (by omega)⟩
            rw [off_zero, UInt64.add_zero, hcur1, hSibZ] at hdg
            have wone2 : wd u2 zOne = some 0 := (kc.wd Ku1.flat (by decide) (by decide)).trans (by rw [wone1, hb0]; rfl)
            refine ⟨u2, u2,
              Goes.unless_run (by rw [test_val ((at_val u1 zOne).trans (by rw [wone1, hb0]; rfl)) rfl]; decide) ec,
              Goes.unless_skip (by rw [test_val ((at_val u2 zOne).trans wone2) rfl]; decide),
              kc, by simp only [newCur, hb0]; exact hdg⟩
          · obtain ⟨u3, ec, hdg, kc⟩ := compress_goes (d := 2) (dst := xNode) (oa := 0) (ob := 0)
              (a := at_ zSibs + .bin .lsh (at_ zLevel) 5) (b := lit xNode) (A := .ofNat (D + 906 + 32 * l)) (B := .ofNat xNode)
              (by decide) Ku1.flat (R0.keeps (toH Ku1)) hsib_val (fun _ _ => rfl) (by decide)
              ⟨by decide, hSibRd, by rw [off_zero, UInt64.add_zero, lit_toNat (by omega)]; omega,
                by rw [off_zero, UInt64.add_zero, lit_toNat (by omega)]; exact offIn (by omega)⟩
              ⟨by decide, hNodeRd, by rw [off_zero, UInt64.add_zero]; decide, by rw [off_zero, UInt64.add_zero]; decide⟩
            rw [off_zero, UInt64.add_zero, hcur1, hSibZ] at hdg
            refine ⟨u1, u3,
              Goes.unless_skip (by rw [test_val ((at_val u1 zOne).trans (by rw [wone1, hb1]; rfl)) rfl]; decide),
              Goes.unless_run (by rw [test_val ((at_val u1 zOne).trans (by rw [wone1, hb1]; rfl)) rfl]; decide) ec,
              kc, by simp only [newCur, hb1]; exact hdg⟩
        have Ku3 := Ku1.trans (to_laterW ku3 (by decide))
        have hlv3 : wd u3 zLevel = some (.ofNat l) := (ku3.wd Ku1.flat (by decide) (by decide)).trans hlv1
        obtain ⟨u4, el4, kl4, hsl4⟩ := heap_put_go (d := 2) (p := zLevel) Ku3.flat (R0.keeps (toH Ku3)) (by decide)
          (val2 (op := .add) ((at_val u3 zLevel).trans hlv3) rfl)
        have hlv4 : wd u4 zLevel = some (.ofNat (l + 1)) := (store_load Ku3.flat hsl4).trans (congrArg some (ofNat_add l 1))
        have Ku14 : Keeps [(lanes, 448), (xNode, 32), (zLevel, 8), (zOne, 8)] u u4 :=
          ((kl1.mono (by simp)).trans (ku3.mono (by simp))).trans (kl4.mono (by simp))
        have elvl : Goes 2 level u u4 := el1.seq (el2.seq (el3.seq el4))
        have hdg4 : dgAt4 u4 (.ofNat xNode) = newCur := (kl4.dg4At Ku3.flat (by decide) (by decide)).trans hdg3
        have hstep : climb turbo (List.replicate (rem + 1) Dg.zero) (digit 0 exHome.nat / 2 ^ l) cur =
            climb turbo (List.replicate rem Dg.zero) (digit 0 exHome.nat / 2 ^ (l + 1)) newCur := by
          rw [List.replicate_succ, climb, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        cases rem with
        | zero =>
          have hl32 : l + 1 = 32 := by omega
          have htest : (Kit.lt (at_ zLevel) 32).val u4 = some false := by
            rw [test_val ((at_val u4 zLevel).trans hlv4) rfl, hl32]; decide
          refine ⟨u4, Goes.loop_last elvl htest, ?_, Ku14⟩
          rw [hstep, List.replicate_zero, climb]; exact hdg4
        | succ rem' =>
          have hl32 : l + 1 < 32 := by omega
          have htest : (Kit.lt (at_ zLevel) 32).val u4 = some true := by
            rw [test_val ((at_val u4 zLevel).trans hlv4) rfl]
            simp only [Kit.lt, evalJcc64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, lit_toNat (by omega)]
            exact hl32
          have Ku4 := Ku3.trans (to_laterW kl4 (by decide))
          have hsib4 : wd u4 zSibs = some (.ofNat (D + 906)) := (Ku14.wd Ku.flat (by decide) (by decide)).trans hsib
          have hpl4 : wd u4 zPlace = some (.ofNat (digit 0 exHome.nat)) := (Ku14.wd Ku.flat (by decide) (by decide)).trans hpl
          obtain ⟨v, ev, hdgv, kv⟩ := ih (l + 1) (by omega) (by omega) Ku4 hsib4 hpl4 hlv4 hdg4
          exact ⟨v, Goes.loop_step elvl htest ev, by rw [hstep]; exact hdgv, Ku14.trans kv⟩
    obtain ⟨t5, et5, hRoot_t5, kt45⟩ := levelsGo 32 0 rfl (by decide) Gt4
      ((Kt24.wd Gt2.flat (by decide) (by decide)).trans wzSib2)
      ((kt4.wd Gt3.flat (by decide) (by decide)).trans wzPl3) wzLv4
      ((Kt24.dg4At Gt2.flat (by decide) (by decide)).trans hLeaf_t2)
    rw [Nat.pow_zero, Nat.div_one] at hRoot_t5
    have Gt5 := Gt4.trans (to_laterW kt45 (by decide))
    have Kt25 : Keeps [(zPlace, 8), (zLevel, 8), (lanes, 448), (xNode, 32), (zOne, 8)] t2 t5 :=
      (Kt24.mono (by simp)).trans (kt45.mono (by simp))
    have wzTt5 : wd t5 zTree = some 0 := (Kt25.wd Gt2.flat (by decide) (by decide)).trans wzTt2
    have wlft5 : wd t5 xLeft = some 0 := (Kt25.wd Gt2.flat (by decide) (by decide)).trans wlft2
    have et6 : Goes 2 (.unless (Kit.eq (at_ zTree) 0) (.all [zero 32 (lit xDigest), compress fPermute (lit xNode) (lit xDigest) (lit xNode)])) t5 t5 :=
      Goes.unless_skip (by rw [test_val ((at_val t5 zTree).trans wzTt5) rfl]; decide)
    have etree : Goes 2 tree r2 t5 := et1.seq (et2.seq (et3.seq (et4.seq (et5.seq et6))))
    have erise : Goes 2 rise b5 t5 := er1.seq (er2.seq (er3.seq (er4.seq (Goes.loop_last etree
      (by rw [test_val ((at_val t5 zTree).trans wzTt5) rfl]; decide)))))
    have Kb5t5 : Keeps [(zTree, 8), (xAt, 8), (xLeft, 8), (zSibs, 8), (zPlace, 8), (zLevel, 8), (lanes, 448), (xNode, 32), (zOne, 8)] b5 t5 :=
      (Kr5t2.mono (by simp)).trans (Kt25.mono (by simp))
    have wopt5 : wd t5 zOpening = some (.ofNat (D + 610)) := (Kb5t5.wd Gb5.flat (by decide) (by decide)).trans wopb5
    have hInb_t5 : wd t5 zInbox = some 0 := by
      have K10t5 : Keeps [(zOpening, 8), (xAt, 8), (xLeft, 8), (xNode, 32), (lanes, 448), (zHome, 32), (zTree, 8), (zSibs, 8), (zPlace, 8), (zLevel, 8), (zOne, 8)] m10 t5 :=
        ((ka1.mono (by simp)).trans (Ka1b5.mono (by simp))).trans (Kb5t5.mono (by simp))
      exact (K10t5.wd G10.flat (by decide) (by decide)).trans wzInbox10
    have hzSt_t5 : dgAt4 t5 (.ofNat zState) = exStateRoot := by
      have K10t5 : Keeps [(zOpening, 8), (xAt, 8), (xLeft, 8), (xNode, 32), (lanes, 448), (zHome, 32), (zTree, 8), (zSibs, 8), (zPlace, 8), (zLevel, 8), (zOne, 8)] m10 t5 :=
        ((ka1.mono (by simp)).trans (Ka1b5.mono (by simp))).trans (Kb5t5.mono (by simp))
      exact (K10t5.dg4At G10.flat (by decide) (by decide)).trans hzState10
    -- 11g. Final 6 compressions of `accountF` → `exStateRoot`!
    have hO_val : ∀ {u : GuestMem}, wd u zOpening = some (.ofNat (D + 610)) → Flat u →
        ∀ m, Keeps [(lanes, 448)] u m → (at_ zOpening).val m = some (.ofNat (D + 610)) := fun wo Fu m km =>
      (at_val m zOpening).trans ((km.wd Fu (by decide) (by decide)).trans wo)
    have hO_0 : dgAt4 g (.ofNat (D + 610)) = Dg.zero := by
      simpa using hZeroSlice hOpenHdr.1 hOpenHdr.2 (off := 0) (by decide)
    have hO_32 : dgAt4 g (.ofNat (D + 610 + 32)) = Dg.zero := hZeroSlice hOpenHdr.1 hOpenHdr.2 (off := 32) (by decide)
    -- c1: `zero 32 xDigest`, `compress xNode xDigest xNode`
    obtain ⟨c1, ec1, kc1, hdgD1⟩ := zero32_heap_goes (d := 2) (dst := xDigest) Gt5.flat (R0.keeps (toH Gt5)) (by decide)
    have Gc1 := Gt5.trans (to_laterW kc1 (by decide))
    have hNc1 : dgAt4 c1 (.ofNat xNode) = exRoot1 := (kc1.dg4At Gt5.flat (by decide) (by decide)).trans hRoot_t5
    obtain ⟨c2, ec2, hNc2, kc2⟩ := compress_goes (d := 2) (dst := xNode) (oa := 0) (ob := 0) (a := lit xDigest) (b := lit xNode)
      (A := .ofNat xDigest) (B := .ofNat xNode) (by decide) Gc1.flat (R0.keeps (toH Gc1)) (fun _ _ => rfl) (fun _ _ => rfl) (by decide)
      ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH Gc1)) (by decide), by rw [off_zero, UInt64.add_zero]; decide, by rw [off_zero, UInt64.add_zero]; decide⟩
      ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH Gc1)) (by decide), by rw [off_zero, UInt64.add_zero]; decide, by rw [off_zero, UInt64.add_zero]; decide⟩
    rw [off_zero, UInt64.add_zero, hdgD1, hNc1] at hNc2
    have Gc2 := Gc1.trans (to_laterW kc2 (by decide))
    have wopc2 : wd c2 zOpening = some (.ofNat (D + 610)) := (kc2.wd Gc1.flat (by decide) (by decide)).trans ((kc1.wd Gt5.flat (by decide) (by decide)).trans wopt5)
    -- c3: `compress xNode xNode (at_ zOpening)`
    obtain ⟨c3, ec3, hNc3, kc3⟩ := compress_goes (d := 2) (dst := xNode) (oa := 0) (ob := 0) (a := lit xNode) (b := at_ zOpening)
      (A := .ofNat xNode) (B := .ofNat (D + 610)) (by decide) Gc2.flat (R0.keeps (toH Gc2)) (fun _ _ => rfl) (hO_val wopc2 Gc2.flat) (by decide)
      ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH Gc2)) (by decide), by rw [off_zero, UInt64.add_zero]; decide, by rw [off_zero, UInt64.add_zero]; decide⟩
      ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact rdD Gc2 (o := 610) (len := 32) (by decide),
        by rw [off_zero, UInt64.add_zero, lit_toNat (by omega)]; omega, by rw [off_zero, UInt64.add_zero, lit_toNat (by omega)]; exact offIn (by omega)⟩
    rw [off_zero, UInt64.add_zero, hNc2, Gc2.dg4At F (by omega) (fun w hw => by cases List.mem_singleton.1 hw; omega), hO_0] at hNc3
    have Gc3 := Gc2.trans (to_laterW kc3 (by decide))
    have wopc3 : wd c3 zOpening = some (.ofNat (D + 610)) := (kc3.wd Gc2.flat (by decide) (by decide)).trans wopc2
    have hDc3 : dgAt4 c3 (.ofNat xDigest) = Dg.zero := (kc3.dg4At Gc2.flat (by decide) (by decide)).trans ((kc2.dg4At Gc1.flat (by decide) (by decide)).trans hdgD1)
    have hInb_c3 : wd c3 zInbox = some 0 := (kc3.wd Gc2.flat (by decide) (by decide)).trans ((kc2.wd Gc1.flat (by decide) (by decide)).trans ((kc1.wd Gt5.flat (by decide) (by decide)).trans hInb_t5))
    -- c4-c5: `put xDigest (w8 o 72)`, `put (xDigest + 8) (at_ zInbox)` (both 0, so `xDigest` stays `Dg.zero`!)
    have hO72 : (w8 (at_ zOpening) 72).val c3 = some 0 := by
      rw [show w8 (at_ zOpening) 72 = .ld .b8 (at_ zOpening) 72 from rfl, ld_at wopc3, ofNat_off _ (by decide),
        in_later Gc3 F ⟨by omega, by omega⟩ .b8]; exact hZeroWord hOpenHdr.1 hOpenHdr.2 (off := 72) (by decide)
    obtain ⟨c4, ec4, kc4, hsc4⟩ := heap_put_go (d := 2) (p := xDigest) Gc3.flat (R0.keeps (toH Gc3)) (by decide) hO72
    have Gc4 := Gc3.trans (to_laterW kc4 (by decide))
    obtain ⟨c5, ec5, kc5, hsc5⟩ := heap_put_go (d := 2) (p := xDigest + 8) Gc4.flat (R0.keeps (toH Gc4)) (by decide)
      ((at_val c4 zInbox).trans ((kc4.wd Gc3.flat (by decide) (by decide)).trans hInb_c3))
    have Gc5 := Gc4.trans (to_laterW kc5 (by decide))
    have hDc5 : dgAt4 c5 (.ofNat xDigest) = Dg.zero := by
      have hd0 : wd c5 (xDigest + 8 * 0) = some 0 := (kc5.wd Gc4.flat (by decide) (by decide)).trans (store_load Gc3.flat hsc4)
      have hd1 : wd c5 (xDigest + 8 * 1) = some 0 := store_load Gc4.flat hsc5
      have hd2 : wd c5 (xDigest + 8 * 2) = some 0 := (kc5.wd Gc4.flat (by decide) (by decide)).trans ((kc4.wd Gc3.flat (by decide) (by decide)).trans (dgAt4_eq_words Gc3.flat hDc3 (heap_there (R0.keeps (toH Gc3)) (by decide)) (j := 2) (by decide)))
      have hd3 : wd c5 (xDigest + 8 * 3) = some 0 := (kc5.wd Gc4.flat (by decide) (by decide)).trans ((kc4.wd Gc3.flat (by decide) (by decide)).trans (dgAt4_eq_words Gc3.flat hDc3 (heap_there (R0.keeps (toH Gc3)) (by decide)) (j := 3) (by decide)))
      rw [dgAt4_of (by simpa using hd0) hd1 hd2 hd3]; rfl
    have hNc5 : dgAt4 c5 (.ofNat xNode) = turbo (turbo Dg.zero exRoot1) Dg.zero :=
      (kc5.dg4At Gc4.flat (by decide) (by decide)).trans ((kc4.dg4At Gc3.flat (by decide) (by decide)).trans hNc3)
    -- c6: `compress xNode xNode xDigest`
    obtain ⟨c6, ec6, hNc6, kc6⟩ := compress_goes (d := 2) (dst := xNode) (oa := 0) (ob := 0) (a := lit xNode) (b := lit xDigest)
      (A := .ofNat xNode) (B := .ofNat xDigest) (by decide) Gc5.flat (R0.keeps (toH Gc5)) (fun _ _ => rfl) (fun _ _ => rfl) (by decide)
      ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH Gc5)) (by decide), by rw [off_zero, UInt64.add_zero]; decide, by rw [off_zero, UInt64.add_zero]; decide⟩
      ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH Gc5)) (by decide), by rw [off_zero, UInt64.add_zero]; decide, by rw [off_zero, UInt64.add_zero]; decide⟩
    rw [off_zero, UInt64.add_zero, hNc5, hDc5] at hNc6
    have Gc6 := Gc5.trans (to_laterW kc6 (by decide))
    -- c7-c8: `zero 32 xDigest`, `compress xNode xDigest xNode`
    obtain ⟨c7, ec7, kc7, hDc7⟩ := zero32_heap_goes (d := 2) (dst := xDigest) Gc6.flat (R0.keeps (toH Gc6)) (by decide)
    have Gc7 := Gc6.trans (to_laterW kc7 (by decide))
    have hNc7 : dgAt4 c7 (.ofNat xNode) = turbo (turbo (turbo Dg.zero exRoot1) Dg.zero) Dg.zero := (kc7.dg4At Gc6.flat (by decide) (by decide)).trans hNc6
    obtain ⟨c8, ec8, hNc8, kc8⟩ := compress_goes (d := 2) (dst := xNode) (oa := 0) (ob := 0) (a := lit xDigest) (b := lit xNode)
      (A := .ofNat xDigest) (B := .ofNat xNode) (by decide) Gc7.flat (R0.keeps (toH Gc7)) (fun _ _ => rfl) (fun _ _ => rfl) (by decide)
      ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH Gc7)) (by decide), by rw [off_zero, UInt64.add_zero]; decide, by rw [off_zero, UInt64.add_zero]; decide⟩
      ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH Gc7)) (by decide), by rw [off_zero, UInt64.add_zero]; decide, by rw [off_zero, UInt64.add_zero]; decide⟩
    rw [off_zero, UInt64.add_zero, hDc7, hNc7] at hNc8
    have Gc8 := Gc7.trans (to_laterW kc8 (by decide))
    have Kc3c8 : Keeps [(xDigest, 32), (lanes, 448), (xNode, 32)] c3 c8 :=
      ((((kc4.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_cons_self, by decide⟩).trans
        (kc5.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_cons_self, by decide⟩)).trans
        (kc6.mono (by simp))).trans (kc7.mono (by simp))).trans (kc8.mono (by simp))
    have wopc8 : wd c8 zOpening = some (.ofNat (D + 610)) := (Kc3c8.wd Gc3.flat (by decide) (by decide)).trans wopc3
    -- c9: `compress xNode xNode (at_ zOpening) 0 0 32`
    obtain ⟨c9, ec9, hNc9, kc9⟩ := compress_goes (d := 2) (dst := xNode) (oa := 0) (ob := 32) (a := lit xNode) (b := at_ zOpening)
      (A := .ofNat xNode) (B := .ofNat (D + 610)) (by decide) Gc8.flat (R0.keeps (toH Gc8)) (fun _ _ => rfl) (hO_val wopc8 Gc8.flat) (by decide)
      ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH Gc8)) (by decide), by rw [off_zero, UInt64.add_zero]; decide, by rw [off_zero, UInt64.add_zero]; decide⟩
      ⟨by decide, by rw [ofNat_off _ (by decide)]; exact rdD Gc8 (o := 610 + 32) (len := 32) (by decide),
        by rw [ofNat_off _ (by decide), lit_toNat (by omega)]; omega, by rw [ofNat_off _ (by decide), lit_toNat (by omega)]; exact offIn (by omega)⟩
    rw [off_zero, UInt64.add_zero, ofNat_off _ (by decide), hNc8, Gc8.dg4At F (by omega) (fun w hw => by cases List.mem_singleton.1 hw; omega), hO_32] at hNc9
    have Gc9 := Gc8.trans (to_laterW kc9 (by decide))
    have wopc9 : wd c9 zOpening = some (.ofNat (D + 610)) := (kc9.wd Gc8.flat (by decide) (by decide)).trans wopc8
    have hDc9 : dgAt4 c9 (.ofNat xDigest) = Dg.zero := (kc9.dg4At Gc8.flat (by decide) (by decide)).trans ((kc8.dg4At Gc7.flat (by decide) (by decide)).trans hDc7)
    -- c10-c12: `put xDigest (w8 o 64)`, `put (xDigest + 8) (w8 o 80)`, `put (xDigest + 16) (w8 o 88)` (all 0!)
    have hOw : ∀ {u : GuestMem} {off : Nat}, Keeps laterW g u → wd u zOpening = some (.ofNat (D + 610)) → off + 8 ≤ 96 → (w8 (at_ zOpening) off).val u = some 0 := fun Ku wop ho => by
      rw [show w8 (at_ zOpening) off = .ld .b8 (at_ zOpening) off from rfl, ld_at wop, ofNat_off _ (by omega),
        in_later Ku F ⟨by omega, by omega⟩ .b8]; exact hZeroWord hOpenHdr.1 hOpenHdr.2 ho
    obtain ⟨c10, ec10, kc10, hsc10⟩ := heap_put_go (d := 2) (p := xDigest) Gc9.flat (R0.keeps (toH Gc9)) (by decide) (hOw Gc9 wopc9 (by decide))
    have Gc10 := Gc9.trans (to_laterW kc10 (by decide))
    have wopc10 : wd c10 zOpening = some (.ofNat (D + 610)) := (kc10.wd Gc9.flat (by decide) (by decide)).trans wopc9
    obtain ⟨c11, ec11, kc11, hsc11⟩ := heap_put_go (d := 2) (p := xDigest + 8) Gc10.flat (R0.keeps (toH Gc10)) (by decide) (hOw Gc10 wopc10 (by decide))
    have Gc11 := Gc10.trans (to_laterW kc11 (by decide))
    have wopc11 : wd c11 zOpening = some (.ofNat (D + 610)) := (kc11.wd Gc10.flat (by decide) (by decide)).trans wopc10
    obtain ⟨c12, ec12, kc12, hsc12⟩ := heap_put_go (d := 2) (p := xDigest + 16) Gc11.flat (R0.keeps (toH Gc11)) (by decide) (hOw Gc11 wopc11 (by decide))
    have Gc12 := Gc11.trans (to_laterW kc12 (by decide))
    have hDc12 : dgAt4 c12 (.ofNat xDigest) = Dg.zero := by
      have hd0 : wd c12 (xDigest + 8 * 0) = some 0 := (kc12.wd Gc11.flat (by decide) (by decide)).trans ((kc11.wd Gc10.flat (by decide) (by decide)).trans (store_load Gc9.flat hsc10))
      have hd1 : wd c12 (xDigest + 8 * 1) = some 0 := (kc12.wd Gc11.flat (by decide) (by decide)).trans (store_load Gc10.flat hsc11)
      have hd2 : wd c12 (xDigest + 8 * 2) = some 0 := store_load Gc11.flat hsc12
      have hd3 : wd c12 (xDigest + 8 * 3) = some 0 := (kc12.wd Gc11.flat (by decide) (by decide)).trans ((kc11.wd Gc10.flat (by decide) (by decide)).trans ((kc10.wd Gc9.flat (by decide) (by decide)).trans
        (dgAt4_eq_words Gc9.flat hDc9 (heap_there (R0.keeps (toH Gc9)) (by decide)) (j := 3) (by decide))))
      rw [dgAt4_of (by simpa using hd0) hd1 hd2 hd3]; rfl
    have hNc12 : dgAt4 c12 (.ofNat xNode) = turbo (turbo Dg.zero (turbo (turbo (turbo Dg.zero exRoot1) Dg.zero) Dg.zero)) Dg.zero :=
      (kc12.dg4At Gc11.flat (by decide) (by decide)).trans ((kc11.dg4At Gc10.flat (by decide) (by decide)).trans ((kc10.dg4At Gc9.flat (by decide) (by decide)).trans hNc9))
    -- c13: `compress xNode xNode xDigest` → `exStateRoot`!
    obtain ⟨c13, ec13, hNc13, kc13⟩ := compress_goes (d := 2) (dst := xNode) (oa := 0) (ob := 0) (a := lit xNode) (b := lit xDigest)
      (A := .ofNat xNode) (B := .ofNat xDigest) (by decide) Gc12.flat (R0.keeps (toH Gc12)) (fun _ _ => rfl) (fun _ _ => rfl) (by decide)
      ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH Gc12)) (by decide), by rw [off_zero, UInt64.add_zero]; decide, by rw [off_zero, UInt64.add_zero]; decide⟩
      ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH Gc12)) (by decide), by rw [off_zero, UInt64.add_zero]; decide, by rw [off_zero, UInt64.add_zero]; decide⟩
    rw [off_zero, UInt64.add_zero, hNc12, hDc12] at hNc13
    have Gc13 := Gc12.trans (to_laterW kc13 (by decide))
    have Kt5c13 : Keeps [(xDigest, 32), (lanes, 448), (xNode, 32)] t5 c13 :=
      ((((((kc1.mono (by simp)).trans (kc2.mono (by simp))).trans (kc3.mono (by simp))).trans Kc3c8).trans (kc9.mono (by simp))).trans
        (((kc10.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_cons_self, by decide⟩).trans
          (kc11.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_cons_self, by decide⟩)).trans
          (kc12.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_cons_self, by decide⟩))).trans (kc13.mono (by simp))
    have hzSt_c13 : dgAt4 c13 (.ofNat zState) = exStateRoot := (Kt5c13.dg4At Gt5.flat (by decide) (by decide)).trans hzSt_t5
    -- `same 341 32 (lit xNode) (lit zState)`
    have ec14 : Goes 2 (same 341 32 (lit xNode) (lit zState)) c13 c13 := same32_goes fun j hj => by
      refine ⟨dgW exStateRoot j, ?_, ?_⟩
      · show c13.load .b8 (.ofNat xNode + off (.ofNat (0 + 8 * j))) = some (dgW exStateRoot j)
        rw [Nat.zero_add, ofNat_off _ (by omega)]
        exact dgAt4_eq_words Gc13.flat hNc13 (heap_there (R0.keeps (toH Gc13)) (by decide)) hj
      · show c13.load .b8 (.ofNat zState + off (.ofNat (0 + 8 * j))) = some (dgW exStateRoot j)
        rw [Nat.zero_add, ofNat_off _ (by omega)]
        exact dgAt4_eq_words Gc13.flat hzSt_c13 (heap_there (R0.keeps (toH Gc13)) (by decide)) hj
    have eacc : Goes 2 accountF m10 c13 :=
      ea1.seq (ea2.seq (ea3.seq (ea4.seq (e5c.seq (erise.seq (ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (ec6.seq
        (ec7.seq (ec8.seq (ec9.seq (ec10.seq (ec11.seq (ec12.seq (ec13.seq ec14))))))))))))))))))
    exact ⟨c13, Goes.call_ (by decide) fn_account eacc,
      (Kt5c13.wd Gt5.flat (by decide) (by decide)).trans wopt5,
      (Kt5c13.wd Gt5.flat (by decide) (by decide)).trans wlft5, Gc13⟩
  -- `K11_pres`: everything written in step 11 (`accountF`) spares `bRun`, `bKind`, `bKey`, `qO`!
  have K1011_sp : ∀ {p : Nat}, p ∈ [bRun, bKind, bKey, qO] → wd m11 p = wd m10 p := fun {p} hp => by
    obtain ⟨n11, hn11⟩ := e11
    have hn11 := called_ok fn_account hn11
    cases n11 with
    | zero => cases hn11
    | succ n11 =>
      rw [accountF_eq] at hn11
      obtain ⟨u, h1, h2⟩ := Res.bind_ok hn11
      obtain ⟨-, -, -, K1⟩ := next_fs G10.flat (by decide) (by decide) (by decide) wxAt10 h1
      have K2 := footPure_keeps permCalls (fun f W k d' x y hf Fx hc => by
        unfold permCalls at hf; split at hf
        · rename_i ef; subst ef; cases hf; cases k with | zero => cases hc | succ k => exact (permute_ok fn_round Fx (called_ok fn_permute hc)).2
        · cases hf) (n11 + 1) 2 accountTail accountTailW accountTail_foot u m11 K1.flat h2
      have hsp1 : ∀ q ∈ [bRun, bKind, bKey, qO], ∀ w ∈ ([(zOpening, 8), (xAt, 8), (xLeft, 8)] : List (Nat × Nat)), w.1 + w.2 ≤ q ∨ q + 8 ≤ w.1 := by decide +kernel
      have hsp2 : ∀ q ∈ [bRun, bKind, bKey, qO], ∀ w ∈ accountTailW, w.1 + w.2 ≤ q ∨ q + 8 ≤ w.1 := by decide +kernel
      have hlt : p < 2 ^ 40 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> decide
      exact (K2.wd K1.flat (by omega) (hsp2 p hp)).trans (K1.wd G10.flat (by omega) (hsp1 p hp))
  have wbRun11 : wd m11 bRun = some (.ofNat (A 1)) := (K1011_sp (by simp)).trans ((K610.wd G6.flat (by decide) (by decide)).trans wbRun6)
  have wbKind11 : wd m11 bKind = some (.ofNat kNote) := (K1011_sp (by simp)).trans ((K610.wd G6.flat (by decide) (by decide)).trans wbKind6)
  have wbKey11 : wd m11 bKey = some (.ofNat (D + 323)) := (K1011_sp (by simp)).trans ((K610.wd G6.flat (by decide) (by decide)).trans wbKey6)
  have wqO11 : wd m11 qO = some (.ofNat (D + 323)) := (K1011_sp (by simp)).trans
    ((k10.wd G9.flat (by decide) (by decide)).trans ((k9.wd G8.flat (by decide) (by decide)).trans ((k8.wd G7.flat (by decide) (by decide)).trans wqO7)))
  -- Helper: `r = rec_ = at_ zOpening + 96` loads from `D + 706 + o`
  have rLd : ∀ {u : GuestMem} {o : Nat}, Keeps laterW g u → wd u zOpening = some (.ofNat (D + 610)) → o < 200 →
      (w8 rec_ o).val u = wd g (D + 706 + o) := fun {u o} Ku wop ho => by
    have rv : rec_.val u = some (.ofNat (D + 706)) := by
      rw [show D + 706 = D + 610 + 96 by omega, ← ofNat_add]; exact val2 (op := .add) ((at_val u zOpening).trans wop) rfl
    show (rec_.val u).bind (fun a => u.load .b8 (a + off (.ofNat o))) = _
    rw [rv, Option.bind_some, ofNat_off _ (by omega)]; exact in_later Ku F ⟨by omega, by omega⟩ .b8
  -- ===== STEPS 12–13 =====
  have e12 : Goes 1 (must 1213 (Kit.eq (at_ xLeft) 0)) m11 m11 := Goes.must_ (by rw [test_val ((at_val m11 xLeft).trans wxLeft11) rfl]; decide)
  have e13 : Goes 1 (need 1214 [Kit.eq (w8 rec_ 64) 5, Kit.eq (w8 rec_ 64) 6]) m11 m11 :=
    Goes.unless_skip (by rw [test_val ((rLd G11 wopen11 (by decide)).trans hRecTag5) rfl]; decide)
  -- ===== STEP 14: `.call fVk` (symbolically via `framed_goes` + `Absorb.{begin_ok,part_ok,finish_ok}`!) =====
  have hqO_f : ∀ m, Keeps Absorb.frameWords m11 m → (at_ qO).val m = some (.ofNat (D + 323)) := fun m km =>
    (at_val m qO).trans ((km.wd G11.flat (by decide) (by decide)).trans wqO11)
  have hVkParts : ∀ p ∈ ([(at_ qO, (50 : E)), (at_ qO + lit kClear, 50), (at_ qO + lit kPool, 50), (at_ qO + lit kAsset, 72), (at_ qO + lit kVerifier, 65)] : List (E × E)),
      ∃ (A : UInt64) (l : Nat), (∀ m, Keeps Absorb.frameWords m11 m → p.1.val m = some A ∧ p.2.val m = some (.ofNat l)) ∧
        A.toNat + l < 2 ^ 63 ∧ Readable m11 A l ∧ Off Absorb.frameWords A.toNat l := by
    intro p hp
    have mkP : ∀ (off len : Nat), off + len ≤ keyLen →
        ∃ (A : UInt64) (l : Nat),
          (∀ m, Keeps Absorb.frameWords m11 m → (at_ qO + lit off).val m = some A ∧ (lit len).val m = some (.ofNat l)) ∧
          A.toNat + l < 2 ^ 63 ∧ Readable m11 A l ∧ Off Absorb.frameWords A.toNat l := fun off len hol => by
      refine ⟨.ofNat (D + 323 + off), len, fun m km => ⟨by rw [← ofNat_add]; exact val2 (op := .add) (hqO_f m km) rfl, rfl⟩,
        by rw [lit_toNat (by omega)]; omega, fun i hi => by
          rw [G11.rd]; have := hKeyBytes.2 (off + i) (by omega)
          rw [ofNat_add] at this; rw [ofNat_add]; rwa [show D + 323 + off + i = D + 323 + (off + i) by omega],
        fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; have : lanes + 520 ≤ input := by decide; dsimp only; omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨.ofNat (D + 323), 50, fun m km => ⟨hqO_f m km, rfl⟩, by rw [lit_toNat (by omega)]; omega,
        fun i hi => by rw [G11.rd]; exact hKeyBytes.2 i (by have : keyLen = 287 := rfl; omega),
        fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; have : lanes + 520 ≤ input := by decide; dsimp only; omega⟩
    · exact mkP kClear 50 (by decide)
    · exact mkP kPool 50 (by decide)
    · exact mkP kAsset 72 (by decide)
    · exact mkP kVerifier 65 (by decide)
  obtain ⟨m14, e14_body, K14⟩ := framed_goes (d := 2) (by decide) G11.flat (R0.keeps (toH G11)) (by decide) hVkParts
  have e14 : Goes 1 (.call fVk) m11 m14 := Goes.call_ (by decide) fn_vk e14_body
  have G14 := G11.trans (to_laterW K14 (by decide))
  have wopen14 : wd m14 zOpening = some (.ofNat (D + 610)) := (K14.wd G11.flat (by decide) (by decide)).trans wopen11
  have wbRun14 : wd m14 bRun = some (.ofNat (A 1)) := (K14.wd G11.flat (by decide) (by decide)).trans wbRun11
  have wbKind14 : wd m14 bKind = some (.ofNat kNote) := (K14.wd G11.flat (by decide) (by decide)).trans wbKind11
  have wbKey14 : wd m14 bKey = some (.ofNat (D + 323)) := (K14.wd G11.flat (by decide) (by decide)).trans wbKey11
  -- Extract exact symbolic lanes `exVkDg` from `e14_body` via `Absorb.{begin_ok, part_ok, finish_ok}`!
  have hVkLanes : ∀ j, j < 4 → wd m14 (lanes + 8 * j) = some (dgW exVkDg j) := by
    obtain ⟨nvk, hvk⟩ := e14_body
    obtain ⟨v0, hv0, hvk⟩ := all_ok hvk; obtain ⟨v1, hv1, hvk⟩ := all_ok hvk
    obtain ⟨v2, hv2, hvk⟩ := all_ok hvk; obtain ⟨v3, hv3, hvk⟩ := all_ok hvk
    obtain ⟨v4, hv4, hvk⟩ := all_ok hvk; obtain ⟨v5, hv5, hv6⟩ := all_ok hvk
    have o11 : Absorb.Open_ m11 := heap_there (R0.keeps (toH G11)) (by decide)
    obtain ⟨T0, Kv0⟩ := Absorb.begin_ok fn_round fn_permute fn_absorb G11.flat o11 (by decide) hv0
    have offInF : ∀ (off len : Nat), Off Absorb.frameWords (UInt64.ofNat (D + 323 + off)).toNat len := fun off len w hw => by
      cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; have : lanes + 520 ≤ input := by decide; dsimp only; omega
    have bytesEq : ∀ {u : GuestMem} {off len : Nat}, Keeps laterW g u → off + len ≤ keyLen →
        bytesAt u (.ofNat (D + 323 + off)) len = bytesAt g (.ofNat (D + 323 + off)) len := fun Ku hol =>
      Ku.bytes (fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; omega) (by rw [lit_toNat (by omega)]; omega)
    have pk : ∀ {u v : GuestMem} {msg : List UInt8} {off len : Nat} {a : E},
        Keeps Absorb.frameWords m11 u → Absorb.Took msg u → off + len ≤ keyLen →
        (∀ m, Keeps Absorb.frameWords u m → a.val m = some (.ofNat (D + 323 + off))) →
        (part fAbsorb a (lit len)).eval exOpenRuntime functions (nvk + 1) 2 u = .ok v →
        Absorb.Took (msg ++ Absorb.lenBytes (bytesAt g (.ofNat (D + 323 + off)) len)) v ∧ Keeps Absorb.frameWords m11 v := fun Ku Tu hol ha e => by
      obtain ⟨Tv, Kv⟩ := Absorb.part_ok (l := len) fn_round fn_permute fn_absorb Ku.flat Tu ha (fun _ _ => rfl)
        (by rw [lit_toNat (by omega)]; omega) (offInF off len) e
      rw [bytesEq (G11.trans (to_laterW Ku (by decide))) hol] at Tv
      exact ⟨Tv, Ku.trans Kv⟩
    obtain ⟨T1, Kv1⟩ := pk Kv0 T0 (off := 0) (len := 50) (by decide) (fun m km => by simpa using hqO_f m (Kv0.trans km)) hv1
    obtain ⟨T2, Kv2⟩ := pk Kv1 T1 (off := kClear) (len := 50) (by decide) (fun m km => by rw [← ofNat_add]; exact val2 (op := .add) (hqO_f m (Kv1.trans km)) rfl) hv2
    obtain ⟨T3, Kv3⟩ := pk Kv2 T2 (off := kPool) (len := 50) (by decide) (fun m km => by rw [← ofNat_add]; exact val2 (op := .add) (hqO_f m (Kv2.trans km)) rfl) hv3
    obtain ⟨T4, Kv4⟩ := pk Kv3 T3 (off := kAsset) (len := 72) (by decide) (fun m km => by rw [← ofNat_add]; exact val2 (op := .add) (hqO_f m (Kv3.trans km)) rfl) hv4
    obtain ⟨T5, Kv5⟩ := pk Kv4 T4 (off := kVerifier) (len := 65) (by decide) (fun m km => by rw [← ofNat_add]; exact val2 (op := .add) (hqO_f m (Kv4.trans km)) rfl) hv5
    obtain ⟨L6, -⟩ := Absorb.finish_ok fn_round fn_permute Kv5.flat T5 hv6
    have b0 : bytesAt g (.ofNat (D + 323 + 0)) 50 = exKey0 := (hKeySlice [] exKey0 _ (by simp only [exKey, List.nil_append]; rfl)).1
    have b1 : bytesAt g (.ofNat (D + 323 + kClear)) 50 = exKey1 := (hKeySlice exKey0 exKey1 _ (by simp only [exKey]; rfl)).1
    have b2 : bytesAt g (.ofNat (D + 323 + kPool)) 50 = exKey2 := (hKeySlice (exKey0 ++ exKey1) exKey2 _ (by simp only [exKey, List.append_assoc]; rfl)).1
    have b3 : bytesAt g (.ofNat (D + 323 + kAsset)) 72 = exKey3 := (hKeySlice (exKey0 ++ exKey1 ++ exKey2) exKey3 _ (by simp only [exKey, List.append_assoc]; rfl)).1
    have b4 : bytesAt g (.ofNat (D + 323 + kVerifier)) 65 = exKey4 := (hKeySlice (exKey0 ++ exKey1 ++ exKey2 ++ exKey3) exKey4 [] (by simp only [exKey, List.append_assoc, List.append_nil]; rfl)).1
    rw [b0, b1, b2, b3, b4] at L6
    intro j hj
    have r8 : Readable m14 (.ofNat (lanes + 8 * j)) 8 := heap_there (R0.keeps (toH G14)) (by
      have : heap ≤ lanes ∧ lanes + 32 ≤ heap + 32768 ∧ lanes + 32 < 2 ^ 64 := by decide
      rw [lit_toNat (by omega)]; omega)
    have lw := load_word G14.flat (w := .b8) r8
    have lj := L6 j (by omega)
    unfold lane at lj
    rw [show wd m14 (lanes + 8 * j) = some _ from lw, Option.getD_some] at lj
    have eqw : wordOf (memOf m14).byte (.ofNat (lanes + 8 * j)) .b8 = dgW exVkDg j := by
      apply UInt64.toBitVec_inj.1
      rw [lj]; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
    rwa [eqw] at lw
  -- ===== STEPS 15–18: `same 1215`, `kShape`, `kShape + 8`, `kTier` =====
  have e15 : Goes 1 (same 1215 32 (lit lanes) rec_ 0 32) m14 m14 := same32_goes fun j hj => by
    refine ⟨dgW exVkDg j, ?_, ?_⟩
    · show m14.load .b8 (.ofNat lanes + off (.ofNat (0 + 8 * j))) = some (dgW exVkDg j)
      rw [Nat.zero_add, ofNat_off _ (by omega)]; exact hVkLanes j hj
    · rw [rLd G14 wopen14 (by omega), show D + 706 + (32 + 8 * j) = D + 706 + 32 * 1 + 8 * j by omega]
      exact hRec1.2 j hj
  have kLd : ∀ {o : Nat} (w : MemWidth), o < 300 → (E.ld w (at_ bKey) o).val m14 = g.load w (.ofNat (D + 323 + o)) := fun w ho => by
    rw [ld_at wbKey14, ofNat_off _ (by omega)]; exact in_later G14 F ⟨by omega, by omega⟩ w
  have e16 : Goes 1 (must 1215 (Kit.eq (w8 (at_ bKey) kShape) (lit startDepth))) m14 m14 := Goes.must_ (by
    obtain ⟨hb, hr⟩ := hKeySlice (exKey0 ++ exKey1 ++ exKey2 ++ List.replicate 40 0) (leB 8 (.ofNat startDepth)) _ (by simp only [exKey, exKey3, List.append_assoc]; rfl)
    simp only [List.length_append, List.length_replicate, exKey0, exKey1, exKey2, leB_length, Nat.reduceAdd] at hb hr
    rw [test_val ((kLd .b8 (by decide)).trans (Vault.word_of F hb hr)) rfl]; decide)
  have e17 : Goes 1 (must 1215 (Kit.eq (w8 (at_ bKey) (kShape + 8)) (lit maxDepth))) m14 m14 := Goes.must_ (by
    obtain ⟨hb, hr⟩ := hKeySlice (exKey0 ++ exKey1 ++ exKey2 ++ List.replicate 40 0 ++ leB 8 (.ofNat startDepth)) (leB 8 (.ofNat maxDepth)) _ (by simp only [exKey, exKey3, List.append_assoc]; rfl)
    simp only [List.length_append, List.length_replicate, exKey0, exKey1, exKey2, leB_length, Nat.reduceAdd] at hb hr
    rw [test_val ((kLd .b8 (by decide)).trans (Vault.word_of F hb hr)) rfl]; decide)
  have e18 : Goes 1 (need 1215 [Kit.eq (w1 (at_ bKey) kTier) 1, Kit.eq (w1 (at_ bKey) kTier) 2]) m14 m14 := Goes.unless_skip (by
    obtain ⟨hb, hr⟩ := hKeySlice (exKey0 ++ exKey1 ++ exKey2 ++ exKey3 ++ List.replicate 64 0) [1] [] (by simp only [exKey, exKey4, List.append_assoc, List.append_nil]; rfl)
    simp only [List.length_append, List.length_replicate, exKey0, exKey1, exKey2, exKey3, leB_length, List.length_singleton, Nat.reduceAdd] at hb hr
    have htier : g.load .b1 (.ofNat (D + 323 + kTier)) = some 1 := by
      rw [show D + 323 + kTier = D + 323 + (50 + 50 + 50 + (40 + 8 + 8 + 16) + 64) from rfl, load_word F (w := .b1) hr]
      have b0 : (memOf g).byte (.ofNat (D + 323 + (50 + 50 + 50 + (40 + 8 + 8 + 16) + 64))) = 1 := by
        have := congrArg (fun l : List UInt8 => l[0]?) hb
        simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at this
        rwa [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at this
      change some ((memOf g).byte _).toUInt64 = some 1; rw [b0]; rfl
    rw [test_val ((kLd .b1 (by decide)).trans htier) rfl]; decide)
  -- ===== STEPS 19–24: `bPort := 1000`, `must 1216` (400 ≠ 0, 400 < limit, 400 ≤ 1000), `nonzero 1217` =====
  obtain ⟨m19, e19, k19, -⟩ := heap_put_go (d := 1) (p := bPort) (e := 0) G14.flat (R0.keeps (toH G14)) (by decide) rfl
  have G19 := G14.trans (to_laterW k19 (by decide))
  have wopen19 : wd m19 zOpening = some (.ofNat (D + 610)) := (k19.wd G14.flat (by decide) (by decide)).trans wopen14
  obtain ⟨m20, e20_put, k20, hs20⟩ := heap_put_go (d := 1) (p := bPort) G19.flat (R0.keeps (toH G19)) (by decide)
    ((rLd G19 wopen19 (by decide)).trans hRecHeld)
  have e20 : Goes 1 (.unless (Kit.eq (w8 rec_ 160) 0) <| put bPort (w8 rec_ 168)) m19 m20 :=
    Goes.unless_run (by rw [test_val ((rLd G19 wopen19 (by decide)).trans hRecPort1) rfl]; decide) e20_put
  have wport20 : wd m20 bPort = some 1000 := store_load G19.flat hs20
  have G20 := G19.trans (to_laterW k20 (by decide))
  have wopen20 : wd m20 zOpening = some (.ofNat (D + 610)) := (k20.wd G19.flat (by decide) (by decide)).trans wopen19
  have wbRun20 : wd m20 bRun = some (.ofNat (A 1)) := (k20.wd G19.flat (by decide) (by decide)).trans ((k19.wd G14.flat (by decide) (by decide)).trans wbRun14)
  have wbKind20 : wd m20 bKind = some (.ofNat kNote) := (k20.wd G19.flat (by decide) (by decide)).trans ((k19.wd G14.flat (by decide) (by decide)).trans wbKind14)
  have e21 : Goes 1 (must 1216 (Kit.ne (w8 (dat dAmount)) 0)) m20 m20 :=
    Goes.must_ (by rw [test_val ((dLd .b8 G20 (by decide)).trans hAmtG) rfl]; decide)
  have e22 : Goes 1 (must 1216 (Kit.lt (w8 (dat dAmount)) limit)) m20 m20 :=
    Goes.must_ (by rw [test_val ((dLd .b8 G20 (by decide)).trans hAmtG) rfl]; decide)
  have e23 : Goes 1 (must 1216 (Kit.le (w8 (dat dAmount)) (at_ bPort))) m20 m20 :=
    Goes.must_ (by rw [test_val ((dLd .b8 G20 (by decide)).trans hAmtG) ((at_val m20 bPort).trans wport20)]; decide)
  have e24 : Goes 1 (nonzero 1217 32 (dat dItem)) m20 m20 :=
    Goes.unless_skip (by rw [test_val ((dLd .b8 G20 (by decide)).trans hItemG) rfl]; decide)
  -- ===== STEPS 25–31: `pins`, `need 1218`, `qScope`, `bound`, `noteStatement`, `putName`, `create` =====
  -- Helper: `hash (lit dst) l` with `exOpenRuntime` writes `[(slices, 192), (dst, 32)]`.
  have hashGo : ∀ {u : GuestMem} {dst : Nat} {l : List (E × E)},
      Flat u → Roomy 32768 u → heap ≤ dst ∧ dst + 32 ≤ heap + 32768 → l.length ≤ 12 →
      (∀ x ∈ l, ∃ v1 v2, ∀ m, Keeps [(slices, 192)] u m → x.1.val m = some v1 ∧ x.2.val m = some v2) →
      ∃ v, Goes 1 (hash (lit dst) l) u v ∧ Keeps [(slices, 192), (dst, 32)] u v := by
    intro u dst l Fu Ru hdst hlen hl
    have goSl : ∀ (ps : List (E × E)) (k : Nat) {m : GuestMem}, k + ps.length ≤ 12 →
        (∀ x ∈ ps, ∃ v1 v2, ∀ q, Keeps [(slices, 192)] u q → x.1.val q = some v1 ∧ x.2.val q = some v2) →
        Keeps [(slices, 192)] u m →
        ∃ m', Goes 1 (.all ((ps.zipIdx k).map fun ((a, n), i) => slice i a n)) m m' ∧ Keeps [(slices, 192)] u m' := fun ps => by
      induction ps with
      | nil => intro _ m _ _ Km; exact ⟨m, ⟨0, rfl⟩, Km⟩
      | cons x xs ih =>
        intro k m hk hps Km
        obtain ⟨v1, v2, hv⟩ := hps x List.mem_cons_self
        have Rm := Ru.keeps (Km.widen (W' := [(heap, 32768)]) fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)
        obtain ⟨m1, e1, k1, -⟩ := heap_st_go (d := 1) (w := .b8) (p := slices) (o := 16 * k) Km.flat Rm (by omega)
          (by have : heap ≤ slices ∧ slices + 192 ≤ heap + 32768 := by decide; simp [size]; omega) (hv m Km).1
        have Km1 := Km.trans (k1.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by simp [size]; omega⟩)
        have Rm1 := Ru.keeps (Km1.widen (W' := [(heap, 32768)]) fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)
        obtain ⟨m2, e2, k2, -⟩ := heap_st_go (d := 1) (w := .b8) (p := slices) (o := 16 * k + 8) Km1.flat Rm1 (by omega)
          (by have : heap ≤ slices ∧ slices + 192 ≤ heap + 32768 := by decide; simp [size]; omega) (hv m1 Km1).2
        have Km2 := Km1.trans (k2.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by simp [size]; omega⟩)
        cases xs with
        | nil => exact ⟨m2, e1.seq e2, Km2⟩
        | cons y ys =>
          obtain ⟨m', em', Km'⟩ := ih (k + 1) (by simp at hk ⊢; omega) (fun z hz => hps z (List.mem_cons_of_mem _ hz)) Km2
          exact ⟨m', (e1.seq e2).seq em', Km'⟩
    obtain ⟨m1, e1, Km1⟩ := goSl l 0 (by omega) hl (.refl Fu)
    have Rm1 := Ru.keeps (Km1.widen (W' := [(heap, 32768)]) fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)
    obtain ⟨v, hv⟩ := Vault.write_goes (l := List.replicate 32 0) Km1.flat (a := .ofNat dst)
      (heap_there Rm1 (by rw [List.length_replicate, lit_toNat (by omega)]; exact hdst)) (.inr (by rw [lit_toNat (by omega)]; omega))
    have Kv : Keeps [(dst, 32)] m1 v := by
      have := (Vault.write_ok Km1.flat hv).1; simpa [lit_toNat (by omega)] using this
    have esys : Goes 1 (.sys sysKeccak [lit slices, lit l.length, lit dst]) m1 v := ⟨0, by
      show Res.of ((vals m1 [lit slices, lit l.length, lit dst]).bind fun vs =>
        (exOpenRuntime sysKeccak vs m1).bind fun (r, m) => if r = 0 then some m else none) = .ok v
      simp only [vals, E.val, lit, Option.bind_some, Option.map_some]
      unfold exOpenRuntime
      rw [ite_eq_left Km1.flat, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hv]; rfl⟩
    exact ⟨v, e1.seq esys, (Km1.mono (by simp)).trans (Kv.mono (by simp))⟩
  -- 25. `pins`
  obtain ⟨m25a, e25a, k25a, -⟩ := heap_put_go (d := 1) (p := nameAt 0) (e := .lit (word "SSQESCK1")) G20.flat (R0.keeps (toH G20)) (by decide) rfl
  have G25a := G20.trans (to_laterW k25a (by decide))
  obtain ⟨m25, e25b, k25b⟩ := hashGo G25a.flat (R0.keeps (toH G25a)) (dst := bName) (l := [(lit (nameAt 0), 8), (dat dPins, lit pinsLen)])
    (by decide) (by decide) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨.ofNat (nameAt 0), 8, fun _ _ => ⟨rfl, rfl⟩⟩
      · exact ⟨.ofNat (D + dPins), .ofNat pinsLen, fun m km => ⟨dAddr (G25a.trans (to_laterW km (by decide))) (by decide), rfl⟩⟩)
  have e25 : Goes 1 pins m20 m25 := e25a.seq e25b
  have K2025 : Keeps [(nameAt 0, 8), (slices, 192), (bName, 32)] m20 m25 := (k25a.mono (by simp)).trans (k25b.mono (by simp))
  have G25 := G20.trans (to_laterW K2025 (by decide))
  -- 26. `need 1218`
  have e26 : Goes 1 (need 1218 [Kit.eq (w8 (dat dPins) 128) 1, Kit.eq (w8 (dat dPins) 128) 2]) m25 m25 :=
    Goes.unless_skip (by
      rw [test_val (x := 1) (y := 1) (by
        show ((dat dPins).val m25).bind (fun a => m25.load .b8 (a + off (.ofNat 128))) = some 1
        rw [dAddr G25 (by decide), Option.bind_some, ofNat_off _ (by decide), in_later G25 F ⟨by omega, by omega⟩ .b8]; exact hPinsTier) rfl]; decide)
  -- 27. `framedTo (lit qScope) "solana-squared.shielded-scope/v1" [(dat dPins, 32), (r, 32)]`
  have wopen25 : wd m25 zOpening = some (.ofNat (D + 610)) := (K2025.wd G20.flat (by decide) (by decide)).trans wopen20
  obtain ⟨m27a, e27a, k27a⟩ := framed_goes (d := 1) (by decide) G25.flat (R0.keeps (toH G25)) (by decide)
    (label := "solana-squared.shielded-scope/v1") (ps := [(dat dPins, 32), (rec_, 32)]) (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨.ofNat (D + dPins), 32, fun m km => ⟨dAddr (G25.trans (to_laterW km (by decide))) (by decide), rfl⟩,
          by rw [lit_toNat (by omega)]; omega, fun i hi => by
            rw [G25.rd]; have := hRdData (dPins + i) (by have : dPins = 82 := rfl; omega)
            rw [ofNat_add] at this; rw [ofNat_add]; rwa [show D + dPins + i = D + (dPins + i) by omega],
          fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; have : lanes + 520 ≤ input := by decide; dsimp only; omega⟩
      · refine ⟨.ofNat (D + 706), 32, fun m km => ⟨by
          rw [show D + 706 = D + 610 + 96 by omega, ← ofNat_add]
          exact val2 (op := .add) ((at_val m zOpening).trans ((km.wd G25.flat (by decide) (by decide)).trans wopen25)) rfl, rfl⟩,
          by rw [lit_toNat (by omega)]; omega, fun i hi => by rw [G25.rd]; exact hRecBytes.2 i (by omega),
          fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; have : lanes + 520 ≤ input := by decide; dsimp only; omega⟩)
  have G27a := G25.trans (to_laterW k27a (by decide))
  obtain ⟨m27, e27b, k27b⟩ := copy_heap_goes (d := 1) (k := 32) (dst := qScope) (oa := 0) (ob := 0) (b := lit lanes) (B := .ofNat lanes)
    G27a.flat (R0.keeps (toH G27a)) (fun _ _ => rfl) (by decide) ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH G27a)) (by decide)⟩
  have e27 : Goes 1 (framedTo (lit qScope) "solana-squared.shielded-scope/v1" [(dat dPins, 32), (rec_, 32)]) m25 m27 := e27a.seq e27b
  have G27 := G27a.trans (to_laterW k27b (by decide))
  -- 28. `bound (dat dTo) (dat dAmount)`
  obtain ⟨m28a, e28a, k28a⟩ := framed_goes (d := 1) (by decide) G27.flat (R0.keeps (toH G27)) (by decide)
    (label := "solana-squared.frozen-escape/v1") (ps := [(lit qScope, 32), (dat dTo, 32), (dat dAmount, 8)]) (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · refine ⟨.ofNat qScope, 32, fun _ _ => ⟨rfl, rfl⟩, by rw [lit_toNat (by decide)]; decide,
          heap_there (R0.keeps (toH G27)) (by decide), by decide⟩
      · refine ⟨.ofNat (D + dTo), 32, fun m km => ⟨dAddr (G27.trans (to_laterW km (by decide))) (by decide), rfl⟩,
          by rw [lit_toNat (by omega)]; omega, fun i hi => by
            rw [G27.rd]; have := hRdData (dTo + i) (by have : dTo = 218 := rfl; omega)
            rw [ofNat_add] at this; rw [ofNat_add]; rwa [show D + dTo + i = D + (dTo + i) by omega],
          fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; have : lanes + 520 ≤ input := by decide; dsimp only; omega⟩
      · refine ⟨.ofNat (D + dAmount), 8, fun m km => ⟨dAddr (G27.trans (to_laterW km (by decide))) (by decide), rfl⟩,
          by rw [lit_toNat (by omega)]; omega, fun i hi => by
            rw [G27.rd]; have := hRdData (dAmount + i) (by have : dAmount = 250 := rfl; omega)
            rw [ofNat_add] at this; rw [ofNat_add]; rwa [show D + dAmount + i = D + (dAmount + i) by omega],
          fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)]; have : lanes + 520 ≤ input := by decide; dsimp only; omega⟩)
  have G28a := G27.trans (to_laterW k28a (by decide))
  obtain ⟨m28, e28b, k28b⟩ := copy_heap_goes (d := 1) (k := 32) (dst := qBind) (oa := 0) (ob := 0) (b := lit lanes) (B := .ofNat lanes)
    G28a.flat (R0.keeps (toH G28a)) (fun _ _ => rfl) (by decide) ⟨by decide, by rw [off_zero, UInt64.add_zero]; exact heap_there (R0.keeps (toH G28a)) (by decide)⟩
  have e28 : Goes 1 (bound (dat dTo) (dat dAmount)) m27 m28 := e28a.seq e28b
  have G28 := G28a.trans (to_laterW k28b (by decide))
  have K2028 : Keeps [(nameAt 0, 8), (slices, 192), (bName, 32), (lanes, 520), (qScope, 32), (qBind, 32)] m20 m28 :=
    ((((K2025.mono (by simp)).trans (k27a.mono (by simp))).trans (k27b.mono (by simp))).trans (k28a.mono (by simp))).trans (k28b.mono (by simp))
  -- 29. `.ite (eq (at_ bKind) (lit kNote)) (noteStatement ...) ...`
  have wbKind28 : wd m28 bKind = some (.ofNat kNote) := (K2028.wd G20.flat (by decide) (by decide)).trans wbKind20
  have pWGo : ∀ {u : GuestMem} {idx : Nat} {v : E} {x : UInt64},
      Flat u → Roomy 32768 u → idx < 25 → (∀ m, Keeps [(pBuf, 260)] u m → v.val m = some x) →
      ∃ u', Goes 1 (pW idx v) u u' ∧ Keeps [(pBuf, 260)] u u' := fun {u idx v x} Fu Ru hidx hv => by
    have hpb : heap ≤ pBuf ∧ pBuf + 260 ≤ heap + 32768 := by decide
    obtain ⟨u1, e1, k1, -⟩ := heap_st_go (d := 1) (w := .b2) (p := pBuf) (o := 2 + 10 * idx) (e := lit idx) Fu Ru (by omega)
      (by simp [size]; omega) rfl
    have K1 : Keeps [(pBuf, 260)] u u1 := k1.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by simp [size]; omega⟩
    have Ru1 := Ru.keeps (K1.widen (W' := [(heap, 32768)]) fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)
    obtain ⟨u2, e2, k2, -⟩ := heap_st_go (d := 1) (w := .b8) (p := pBuf) (o := 4 + 10 * idx) K1.flat Ru1 (by omega)
      (by simp [size]; omega) (hv u1 K1)
    exact ⟨u2, e1.seq e2, K1.trans (k2.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by simp [size]; omega⟩)⟩
  have pDGo : ∀ {u : GuestMem} {idx : Nat} {a : E} {A : UInt64},
      Flat u → Roomy 32768 u → idx + 4 ≤ 25 → (∀ m, Keeps [(pBuf, 260)] u m → a.val m = some A) →
      Readable u A 32 → Off [(pBuf, 260)] A.toNat 32 → A.toNat + 32 < 2 ^ 64 →
      ∃ u', Goes 1 (pD idx a) u u' ∧ Keeps [(pBuf, 260)] u u' := fun {u idx a A} Fu Ru hidx ha hru hoff hsm => by
    have one : ∀ {m : GuestMem} (j : Nat), j < 4 → Keeps [(pBuf, 260)] u m →
        ∃ m', Goes 1 (pW (idx + j) (w8 a (0 + 8 * j))) m m' ∧ Keeps [(pBuf, 260)] u m' := fun {m} j hj Km => by
      have rm : Readable u (A + .ofNat (8 * j)) 8 := fun k hk => by
        have := hru (8 * j + k) (by omega); rwa [UInt64.add_assoc, ofNat_add]
      have vld : ∀ q, Keeps [(pBuf, 260)] m q → (w8 a (0 + 8 * j)).val q = some (wordOf (memOf u).byte (A + .ofNat (8 * j)) .b8) := fun q kq => by
        have Kq := Km.trans kq
        show (a.val q).bind (fun p => q.load .b8 (p + off (.ofNat (0 + 8 * j)))) = _
        rw [ha q Kq, Option.bind_some, Nat.zero_add, off_nat (by omega)]
        rw [Kq.load Fu (w := .b8) fun w hw => by have := hoff w hw; rw [add_toNat (by omega)]; simp [size]; omega]
        exact load_word Fu rm
      obtain ⟨m', em', km'⟩ := pWGo Km.flat (Ru.keeps (Km.widen (W' := [(heap, 32768)]) fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)) (by omega) vld
      exact ⟨m', em', Km.trans km'⟩
    obtain ⟨u1, e1, K1⟩ := one 0 (by decide) (.refl Fu)
    obtain ⟨u2, e2, K2⟩ := one 1 (by decide) K1
    obtain ⟨u3, e3, K3⟩ := one 2 (by decide) K2
    obtain ⟨u4, e4, K4⟩ := one 3 (by decide) K3
    exact ⟨u4, e1.seq (e2.seq (e3.seq e4)), K4⟩
  obtain ⟨m29, e29, K2829⟩ : ∃ m29, Goes 1 (.ite (Kit.eq (at_ bKind) (lit kNote)) (noteStatement (dat dMore) (dat dItem) (w8 (dat dAmount)))
      (.all [must 1219 (Kit.lt (w1 (dat dMore)) 128), must 1219 (Kit.ne (w8 (dat dMore) 1) 0), must 1219 (Kit.ne (w8 (dat dMore) 9) 0),
        must 1219 (Kit.le (w8 (dat dMore) 17) 256), must 1219 (Kit.le (w8 (dat dMore) 25) 256), legStatement (at_ bKey) (dat dMore) (dat dItem) (w8 (dat dAmount))])) m28 m29 ∧
      Keeps [(pBuf, 260), (slices, 192), (pOut, 32), (qU, 8)] m28 m29 := by
    have toH28 : ∀ {u : GuestMem}, Keeps [(pBuf, 260)] m28 u → Roomy 32768 u := fun K =>
      R0.keeps (G28.trans (to_laterW K (by decide)))
    have rdD28 : ∀ {u : GuestMem} {o : Nat}, Keeps [(pBuf, 260)] m28 u → o + 32 ≤ 1930 → Readable u (.ofNat (D + o)) 32 := fun Ku ho i hi => by
      rw [Ku.rd, G28.rd]; have := hRdData (o + i) (by omega)
      rw [ofNat_add] at this; rw [ofNat_add]; rwa [show D + o + i = D + (o + i) by omega]
    have offP : ∀ {o : Nat}, o < 1930 → Off [(pBuf, 260)] (UInt64.ofNat (D + o)).toNat 32 := fun {o} ho w hw => by
      cases List.mem_singleton.1 hw
      have h1 : pBuf + 260 ≤ input := by decide
      rw [lit_toNat (by omega)]; dsimp only; omega
    have m29a_d : ∀ {u : GuestMem} {o : Nat}, Keeps [(pBuf, 260)] m28 u → o < 1930 →
        ∀ m, Keeps [(pBuf, 260)] u m → (dat o).val m = some (.ofNat (D + o)) := fun Ku ho m km =>
      dAddr (G28.trans (to_laterW (Ku.trans km) (by decide))) (by omega)
    obtain ⟨n1, en1, kn1⟩ := pDGo (idx := 0) G28.flat (R0.keeps (toH G28)) (by decide) (m29a_d (.refl G28.flat) (by decide))
      (rdD28 (.refl G28.flat) (by decide)) (offP (by decide)) (by rw [lit_toNat (by omega)]; omega)
    obtain ⟨n2, en2, kn2⟩ := pDGo (idx := 4) kn1.flat (toH28 kn1) (by decide) (a := lit qScope) (A := .ofNat qScope)
      (fun _ _ => rfl) (heap_there (toH28 kn1) (by decide)) (by decide) (by decide)
    have K12 := kn1.trans kn2
    obtain ⟨n3, en3, kn3⟩ := pDGo (idx := 8) K12.flat (toH28 K12) (by decide) (m29a_d K12 (by decide))
      (rdD28 K12 (by decide)) (offP (by decide)) (by rw [lit_toNat (by omega)]; omega)
    have K13 := K12.trans kn3
    obtain ⟨n4, en4, kn4⟩ := pDGo (idx := 12) K13.flat (toH28 K13) (by decide) (a := lit bZero) (A := .ofNat bZero)
      (fun _ _ => rfl) (heap_there (toH28 K13) (by decide)) (by decide) (by decide)
    have K14 := K13.trans kn4
    obtain ⟨n5, en5, kn5⟩ := pWGo (idx := 16) K14.flat (toH28 K14) (by decide) (v := w8 (dat dAmount)) (x := 400)
      (fun m km => (dLd .b8 (G28.trans (to_laterW (K14.trans km) (by decide))) (by decide)).trans hAmtG)
    have K15 := K14.trans kn5
    obtain ⟨n6, en6, kn6⟩ := pDGo (idx := 17) K15.flat (toH28 K15) (by decide) (a := lit qBind) (A := .ofNat qBind)
      (fun _ _ => rfl) (heap_there (toH28 K15) (by decide)) (by decide) (by decide)
    have K16 := K15.trans kn6
    -- `pRoot 21`
    obtain ⟨n7, en7, kn7, -⟩ := heap_st_go (d := 1) (w := .b2) (p := pBuf) (o := 0) (e := lit 21) K16.flat (toH28 K16) (by decide) (by decide) rfl
    have K17 := K16.trans (kn7.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)
    obtain ⟨n8, en8, kn8⟩ := hashGo K17.flat (toH28 K17) (dst := pOut) (l := [(lit pBuf, lit (2 + 10 * 21))]) (by decide) (by decide)
      (fun x hx => by cases List.mem_singleton.1 hx; exact ⟨.ofNat pBuf, .ofNat (2 + 10 * 21), fun _ _ => ⟨rfl, rfl⟩⟩)
    have Rn8 := (toH28 K17).keeps (kn8.widen (W' := [(heap, 32768)]) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact ⟨_, List.mem_singleton_self _, by decide⟩)
    obtain ⟨n9, en9, kn9, -⟩ := heap_put_go (d := 1) (p := qU) (e := 1) kn8.flat Rn8 (by decide) rfl
    have Rn9 := Rn8.keeps (kn9.widen (W' := [(heap, 32768)]) fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)
    obtain ⟨n10, en10, kn10⟩ := hashGo kn9.flat Rn9 (dst := pOut) (l := [(lit qU, 2), (lit pOut, 32)]) (by decide) (by decide)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨.ofNat qU, 2, fun _ _ => ⟨rfl, rfl⟩⟩
        · exact ⟨.ofNat pOut, 32, fun _ _ => ⟨rfl, rfl⟩⟩)
    have enote : Goes 1 (noteStatement (dat dMore) (dat dItem) (w8 (dat dAmount))) m28 n10 :=
      en1.seq (en2.seq (en3.seq (en4.seq (en5.seq (en6.seq (en7.seq (en8.seq (en9.seq en10))))))))
    exact ⟨n10, Goes.ite_true (by rw [test_val ((at_val m28 bKind).trans wbKind28) rfl]; decide) enote,
      ((((K17.mono (by simp)).trans (kn8.mono (by simp))).trans (kn9.mono (by simp))).trans (kn10.mono (by simp)))⟩
  have G29 := G28.trans (to_laterW K2829 (by decide))
  have K2029 : Keeps [(nameAt 0, 8), (slices, 192), (bName, 32), (lanes, 520), (qScope, 32), (qBind, 32), (pBuf, 260), (pOut, 32), (qU, 8)] m20 m29 :=
    (K2028.mono (by simp)).trans (K2829.mono (by simp))
  -- 30. `putName 0 rTag`
  obtain ⟨m30, e30, k30, -⟩ := heap_put_go (d := 1) (p := nameAt 0) (e := .lit (word rTag)) G29.flat (R0.keeps (toH G29)) (by decide) rfl
  have G30 := G29.trans (to_laterW k30 (by decide))
  have K2030 : Keeps [(nameAt 0, 8), (slices, 192), (bName, 32), (lanes, 520), (qScope, 32), (qBind, 32), (pBuf, 260), (pOut, 32), (qU, 8)] m20 m30 :=
    K2029.trans (k30.mono (by simp))
  have wbRun30 : wd m30 bRun = some (.ofNat (A 1)) := (K2030.wd G20.flat (by decide) (by decide)).trans wbRun20
  have wbKind30 : wd m30 bKind = some (.ofNat kNote) := (K2030.wd G20.flat (by decide) (by decide)).trans wbKind20
  have wport30 : wd m30 bPort = some 1000 := (K2030.wd G20.flat (by decide) (by decide)).trans wport20
  have wopen30 : wd m30 zOpening = some (.ofNat (D + 610)) := (K2030.wd G20.flat (by decide) (by decide)).trans wopen20
  -- 31. `create (acct 0) nrun [(lit (nameAt 0), 8), (acct 0 + lit aKey, 32), (ixd + 1, 8)] (lit nLen)`
  -- Everything written by `create` lies inside `[(slices, own - slices)]`!
  obtain ⟨m31, e31, K3031⟩ : ∃ m31, Goes 1 (create (acct 0) nrun [(lit (nameAt 0), 8), (acct 0 + lit aKey, 32), (ixd + 1, 8)] (lit nLen)) m30 m31 ∧
      Keeps [(slices, own - slices)] m30 m31 := by
    let CW : List (Nat × Nat) := [(slices, own - slices)]
    have cw2L : ∀ {u v : GuestMem}, Keeps CW u v → Keeps laterW u v := fun K => to_laterW K (by decide)
    have cw2H : ∀ {u v : GuestMem}, Keeps CW u v → Keeps laterW u v := cw2L
    have stepCW : ∀ {d' : Nat} {u : GuestMem} {w : MemWidth} {p o : Nat} {e : E} {v : UInt64},
        Keeps CW m30 u → o < 32768 → slices ≤ p + o → p + o + size w ≤ own → e.val u = some v →
        ∃ m, Goes d' (.st w (lit p) o e) u m ∧ Keeps CW m30 m ∧ u.store w (.ofNat (p + o)) v = some m := fun {d' u w p o e v} Ku ho hlo hhi he => by
      have Ru := (R0.keeps (toH G30)).keeps (cw2H Ku)
      have hso : heap ≤ slices ∧ own ≤ heap + 32768 ∧ slices ≤ own := by decide
      have hfit : heap ≤ p + o ∧ p + o + size w ≤ heap + 32768 := by omega
      obtain ⟨m, hm, km, hs⟩ := heap_st_go (d := d') (w := w) (p := p) (o := o) Ku.flat Ru ho hfit he
      have km' : Keeps CW u m := km.widen fun x hx => by cases List.mem_singleton.1 hx; exact ⟨_, List.mem_singleton_self _, hlo, by omega⟩
      exact ⟨m, hm, Ku.trans km', hs⟩
    have cw_bRun : ∀ {u : GuestMem}, Keeps CW m30 u → wd u bRun = some (.ofNat (A 1)) := fun Ku =>
      (Ku.wd G30.flat (by decide) (by decide)).trans wbRun30
    have cw_t0 : ∀ {u : GuestMem}, Keeps CW m30 u → wd u (table + 8 * 0) = some (.ofNat (A 0)) := fun Ku =>
      wk_later (G30.trans (cw2L Ku)) F (by decide) (W.walk.table 0 (by decide))
    have cw_ixd : ∀ {u : GuestMem}, Keeps CW m30 u → wd u dataAt = some (.ofNat D) := fun Ku =>
      wk_later (G30.trans (cw2L Ku)) F (by decide) W.data
    have cw_pid : ∀ {u : GuestMem}, Keeps CW m30 u → wd u idAt = some (.ofNat (D + 1930)) := fun Ku =>
      wk_later (G30.trans (cw2L Ku)) F (by decide) W.prog
    -- Outer `create`: `slicesOf` (6 stores), `put cPayer`, `put cTarget`, `put cSeeds`, `put cLen`
    obtain ⟨s1, es1, Ks1, -⟩ := stepCW (d' := 1) (w := .b8) (p := slices) (o := 0) (e := lit (nameAt 0)) (.refl G30.flat) (by decide) (by decide) (by decide) rfl
    obtain ⟨s2, es2, Ks2, -⟩ := stepCW (d' := 1) (w := .b8) (p := slices) (o := 8) (e := 8) Ks1 (by decide) (by decide) (by decide) rfl
    obtain ⟨s3, es3, Ks3, -⟩ := stepCW (d' := 1) (w := .b8) (p := slices) (o := 16) Ks2 (by decide) (by decide) (by decide)
      (by rw [← ofNat_add]; exact val2 (op := .add) ((at_val s2 _).trans (cw_t0 Ks2)) rfl)
    obtain ⟨s4, es4, Ks4, -⟩ := stepCW (d' := 1) (w := .b8) (p := slices) (o := 24) (e := 32) Ks3 (by decide) (by decide) (by decide) rfl
    obtain ⟨s5, es5, Ks5, -⟩ := stepCW (d' := 1) (w := .b8) (p := slices) (o := 32) Ks4 (by decide) (by decide) (by decide)
      (by rw [← ofNat_add]; exact val2 (op := .add) ((at_val s4 _).trans (cw_ixd Ks4)) rfl)
    obtain ⟨s6, es6, Ks6, -⟩ := stepCW (d' := 1) (w := .b8) (p := slices) (o := 40) (e := 8) Ks5 (by decide) (by decide) (by decide) rfl
    obtain ⟨s7, es7, Ks7, hss7⟩ := stepCW (d' := 1) (w := .b8) (p := cPayer) (o := 0) Ks6 (by decide) (by decide) (by decide) ((at_val s6 _).trans (cw_t0 Ks6))
    obtain ⟨s8, es8, Ks8, hss8⟩ := stepCW (d' := 1) (w := .b8) (p := cTarget) (o := 0) Ks7 (by decide) (by decide) (by decide) ((at_val s7 _).trans (cw_bRun Ks7))
    obtain ⟨s9, es9, Ks9, hss9⟩ := stepCW (d' := 1) (w := .b8) (p := cSeeds) (o := 0) (e := lit 3) Ks8 (by decide) (by decide) (by decide) rfl
    obtain ⟨s10, es10, Ks10, hss10⟩ := stepCW (d' := 1) (w := .b8) (p := cLen) (o := 0) (e := lit nLen) Ks9 (by decide) (by decide) (by decide) rfl
    have hcp10 : wd s10 cPayer = some (.ofNat (A 0)) := by
      have k7 := store_keeps Ks6.flat hss7; have k8 := store_keeps Ks7.flat hss8; have k9 := store_keeps Ks8.flat hss9; have k10 := store_keeps Ks9.flat hss10
      rw [lit_toNat (by decide)] at k8 k9 k10
      rw [k10.wd Ks9.flat (by decide) (by decide), k9.wd Ks8.flat (by decide) (by decide), k8.wd Ks7.flat (by decide) (by decide), store_load Ks6.flat hss7]
    have hct10 : wd s10 cTarget = some (.ofNat (A 1)) := by
      have k9 := store_keeps Ks8.flat hss9; have k10 := store_keeps Ks9.flat hss10
      rw [lit_toNat (by decide)] at k9 k10
      rw [k10.wd Ks9.flat (by decide) (by decide), k9.wd Ks8.flat (by decide) (by decide), store_load Ks7.flat hss8]
    have hcs10 : wd s10 cSeeds = some 3 := by
      have k10 := store_keeps Ks9.flat hss10; rw [lit_toNat (by decide)] at k10
      rw [k10.wd Ks9.flat (by decide) (by decide), store_load Ks8.flat hss9]
    have hcl10 : wd s10 cLen = some (.ofNat nLen) := store_load Ks9.flat hss10
    -- Inside `createF` at depth 2!
    have hA0ne1 : UInt64.ofNat (A 0) ≠ .ofNat (A 1) := fun e => by
      have eqA : A 0 = A 1 := by
        have := congrArg UInt64.toNat e
        have r0 := rA 0 (by decide); have r1 := rA 1 (by decide)
        rwa [lit_toNat (by omega), lit_toNat (by omega)] at this
      have hA01 : A 0 < A 1 := by
        have h0' : A 0 = P 0 := rfl; have h1' : A 1 = P 1 := rfl
        rw [h0', h1', place_next (W := exWorld) (ns := exSlots) (i := 0) (s := .new exPayerK true true) rfl]
        show P 0 < P 0 + (accBytes ..).length; rw [accBytes_length]; simp only [stride]; omega
      omega
    have hL0 : wd g (A 0 + aLen) = some 0 := by
      rw [inG_wd (by have := rA 0 (by decide); omega) (by have := rA 0 (by decide); omega)]
      have fu := (exAcc_full (o := Dg.zero) (lam := 1000) (d := []) (by decide))
      have hln : (exAcc Dg.zero 1000 []).len = 0 := by unfold Acc.len; rw [fu.2.1]; rfl
      exact (w0.word F0 fu.1 (o := aLen) (by decide) (by rw [hln]; decide)).1.trans fu.2.1
    have hL1 : wd g (A 1 + aLen) = some 0 := by
      rw [inG_wd (by have := rA 1 (by decide); omega) (by have := rA 1 (by decide); omega)]
      have fu := (exAcc_full (o := Dg.zero) (lam := 1000) (d := []) (by decide))
      have hln : (exAcc Dg.zero 1000 []).len = 0 := by unfold Acc.len; rw [fu.2.1]; rfl
      exact (w1.word F0 fu.1 (o := aLen) (by decide) (by rw [hln]; decide)).1.trans fu.2.1
    have hLam1 : wd g (A 1 + aLamports) = some 1000 := by
      rw [inG_wd (by have := rA 1 (by decide); omega) (by have := rA 1 (by decide); omega)]
      have fu := (exAcc_full (o := Dg.zero) (lam := 1000) (d := []) (by decide))
      have hln : (exAcc Dg.zero 1000 []).len = 0 := by unfold Acc.len; rw [fu.2.1]; rfl
      exact (w1.word F0 fu.1 (o := aLamports) (by decide) (by rw [hln]; decide)).1.trans fu.2.2.1
    have hOwn1 : ∀ j, j < 4 → wd g (A 1 + (aOwner + 8 * j)) = some 0 := fun j hj => by
      rw [inG_wd (by have := rA 1 (by decide); omega) (by have := rA 1 (by decide); omega)]
      have fu := (exAcc_full (o := Dg.zero) (lam := 1000) (d := []) (by decide))
      have hln : (exAcc Dg.zero 1000 []).len = 0 := by unfold Acc.len; rw [fu.2.1]; rfl
      rw [(w1.word F0 fu.1 (o := aOwner + 8 * j) (by omega) (by rw [hln]; omega)).1, fu.2.2.2 j hj]
      have sh0 : (dgB Dg.zero).length < 2 ^ 31 := by rw [dgB_length]; decide
      have Fdg := mem_flat sh0
      have mp := mem_part (a := []) (b := dgB Dg.zero) (c := []) (by simpa [dgB_length] using sh0)
      simp only [List.length_nil, Nat.add_zero, List.nil_append, List.append_nil, dgB_length] at mp
      have w := dgB_word Fdg mp.1 mp.2 hj
      rw [wAt_load Fdg w]; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
    have hKey1 : ∀ j, j < 4 → wd g (A 1 + (aKey + 8 * j)) = some (dgW exRunK j) := fun j hj => by
      have hr1 : Readable g0 (.ofNat (A 1 + aKey)) 32 := fun k hk => by
        have := rAcc (by decide) (k := 1) rfl (aKey + k) (by omega)
        rw [ofNat_add] at this; rw [ofNat_add]; rwa [show A 1 + aKey + k = A 1 + (aKey + k) by omega]
      rw [← Nat.add_assoc, inG_wd (by have := rA 1 (by decide); omega) (by have := rA 1 (by decide); omega)]
      exact dgB_word F0 (by rw [bytes_dg, w1.key]) hr1 hj
    have hSign0 : g.load .b1 (.ofNat (A 0 + aSigner)) = some 1 := by
      rw [input_same F0 K0 (by have := rA 0 (by decide); omega) (by have := rA 0 (by decide); omega)]
      exact w0.signs
    have cf1 : Goes 2 (must 24 (Kit.ne (at_ cPayer) (at_ cTarget))) s10 s10 :=
      Goes.must_ (by rw [test_val ((at_val s10 cPayer).trans hcp10) ((at_val s10 cTarget).trans hct10)]; simp [Kit.ne, evalJcc64, hA0ne1])
    have cf2 : Goes 2 (must 25 (Kit.eq (w8 (at_ cPayer) aLen) 0)) s10 s10 :=
      Goes.must_ (by
        rw [test_val (x := 0) (y := 0) (by
          rw [show w8 (at_ cPayer) aLen = .ld .b8 (at_ cPayer) aLen from rfl, ld_at hcp10, ofNat_off _ (by decide),
            in_later (G30.trans (cw2L Ks10)) F ⟨by have := rA 0 (by decide); omega, by have := rA 0 (by decide); omega⟩ .b8]; exact hL0) rfl]; decide)
    have cf3 : Goes 2 (signer 20 (at_ cPayer)) s10 s10 :=
      Goes.must_ (by
        rw [test_val (x := 1) (y := 0) (by
          rw [show w1 (at_ cPayer) aSigner = .ld .b1 (at_ cPayer) aSigner from rfl, ld_at hcp10, ofNat_off _ (by decide),
            in_later (G30.trans (cw2L Ks10)) F ⟨by have := rA 0 (by decide); omega, by have := rA 0 (by decide); omega⟩ .b1]; exact hSign0) rfl]; decide)
    -- `sysFindPda`
    have Rs10 := (R0.keeps (toH G30)).keeps (cw2H Ks10)
    obtain ⟨p1, hp1⟩ := Vault.write_goes (l := dgB exRunK) Ks10.flat (a := .ofNat pdaAt) (heap_there Rs10 (by rw [dgB_length]; decide)) (.inr (by decide))
    have Kp1 := (Vault.write_ok Ks10.flat hp1).1
    obtain ⟨f1, hp2⟩ := Vault.write_goes (l := [255]) Kp1.flat (a := .ofNat bumpAt)
      (heap_there (Rs10.keeps (Kp1.widen (W' := [(heap, 32768)]) fun w hw => by cases List.mem_singleton.1 hw; rw [dgB_length]; exact ⟨_, List.mem_singleton_self _, by decide⟩)) (by decide)) (.inr (by decide))
    have hp12 : (Vault.write (dgB exRunK) (.ofNat pdaAt) s10).bind (Vault.write [255] (.ofNat bumpAt)) = some f1 := by rw [hp1]; exact hp2
    obtain ⟨Kp12, hdgf1, -⟩ := found_put Ks10.flat pda_apart hp12
    have Kf1 := Ks10.trans (Kp12.widen fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact ⟨_, List.mem_singleton_self _, by decide⟩)
    have cf4 : Goes 2 (.sys sysFindPda [lit slices, at_ cSeeds, pid, lit pdaAt, lit bumpAt]) s10 f1 := ⟨0, by
      show Res.of ((vals s10 [lit slices, at_ cSeeds, pid, lit pdaAt, lit bumpAt]).bind fun vs =>
        (exOpenRuntime sysFindPda vs s10).bind fun (r, m) => if r = 0 then some m else none) = .ok f1
      simp only [vals, E.val, lit, show (at_ cSeeds).val s10 = some 3 from (at_val s10 cSeeds).trans hcs10,
        show pid.val s10 = some (.ofNat (D + 1930)) from (at_val s10 idAt).trans (cw_pid Ks10), Option.bind_some, Option.map_some]
      unfold exOpenRuntime; rw [ite_eq_left Ks10.flat, ite_eq_left rfl, hp12]; rfl⟩
    have hct_f1 : wd f1 cTarget = some (.ofNat (A 1)) := (Kp12.wd Ks10.flat (by decide) (by decide)).trans hct10
    have hcp_f1 : wd f1 cPayer = some (.ofNat (A 0)) := (Kp12.wd Ks10.flat (by decide) (by decide)).trans hcp10
    have hcs_f1 : wd f1 cSeeds = some 3 := (Kp12.wd Ks10.flat (by decide) (by decide)).trans hcs10
    have hcl_f1 : wd f1 cLen = some (.ofNat nLen) := (Kp12.wd Ks10.flat (by decide) (by decide)).trans hcl10
    -- `isPda 21`, `allZero 22`, `must 23`
    have cf5 : Goes 2 (isPda 21 (at_ cTarget)) f1 f1 := same32_goes fun j hj => by
      refine ⟨dgW exRunK j, ?_, ?_⟩
      · rw [show w8 (at_ cTarget) (aKey + 8 * j) = .ld .b8 (at_ cTarget) (aKey + 8 * j) from rfl, ld_at hct_f1,
          ofNat_off _ (by omega), in_later (G30.trans (cw2L Kf1)) F ⟨by have := rA 1 (by decide); omega, by have := rA 1 (by decide); omega⟩ .b8]
        exact hKey1 j hj
      · show f1.load .b8 (.ofNat pdaAt + off (.ofNat (0 + 8 * j))) = some (dgW exRunK j)
        rw [Nat.zero_add, ofNat_off _ (by omega)]
        exact dgB_word Kf1.flat (by rw [bytes_dg, hdgf1]) (heap_there ((R0.keeps (toH G30)).keeps (cw2H Kf1)) (by decide)) hj
    have cf6 : Goes 2 (allZero 22 32 (at_ cTarget) aOwner) f1 f1 := by
      have one : ∀ j, j < 4 → Goes 2 (must 22 (Kit.eq (w8 (at_ cTarget) (aOwner + 8 * j)) 0)) f1 f1 := fun j hj =>
        Goes.must_ (by
          rw [test_val (x := 0) (y := 0) (by
            rw [show w8 (at_ cTarget) (aOwner + 8 * j) = .ld .b8 (at_ cTarget) (aOwner + 8 * j) from rfl, ld_at hct_f1,
              ofNat_off _ (by omega), in_later (G30.trans (cw2L Kf1)) F ⟨by have := rA 1 (by decide); omega, by have := rA 1 (by decide); omega⟩ .b8]
            exact hOwn1 j hj) rfl]; decide)
      exact (one 0 (by decide)).seq ((one 1 (by decide)).seq ((one 2 (by decide)).seq (one 3 (by decide))))
    have cf7 : Goes 2 (must 23 (Kit.eq (w8 (at_ cTarget) aLen) 0)) f1 f1 :=
      Goes.must_ (by
        rw [test_val (x := 0) (y := 0) (by
          rw [show w8 (at_ cTarget) aLen = .ld .b8 (at_ cTarget) aLen from rfl, ld_at hct_f1, ofNat_off _ (by decide),
            in_later (G30.trans (cw2L Kf1)) F ⟨by have := rA 1 (by decide); omega, by have := rA 1 (by decide); omega⟩ .b8]; exact hL1) rfl]; decide)
    -- `rent`
    have Rf1 := (R0.keeps (toH G30)).keeps (cw2H Kf1)
    obtain ⟨f2, hf2⟩ := Vault.write_goes (l := leB 8 1 ++ leB 8 0x3FF0000000000000 ++ List.replicate 8 0) Kf1.flat (a := .ofNat rentAt)
      (heap_there Rf1 (by simp [leB_length]; decide)) (.inr (by decide))
    have Kf12 : Keeps [(rentAt, 24)] f1 f2 := by
      have := (Vault.write_ok Kf1.flat hf2).1; simpa [leB_length, lit_toNat (show rentAt < 2 ^ 64 by decide)] using this
    have Kf2 := Kf1.trans (Kf12.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)
    have hrent0 : wd f2 rentAt = some 1 := by
      obtain ⟨hf, s⟩ := Vault.write_fill hf2
      rw [lit_toNat (show rentAt < 2 ^ 64 by decide)] at hf s
      simpa using fill_word (a := []) (c := leB 8 0x3FF0000000000000 ++ List.replicate 8 0) (v := 1) Kf1.flat (by simpa [List.append_assoc] using s) (by simpa [List.append_assoc] using hf)
    have hrent8 : wd f2 (rentAt + 8) = some 0x3FF0000000000000 := by
      obtain ⟨hf, s⟩ := Vault.write_fill hf2
      rw [lit_toNat (show rentAt < 2 ^ 64 by decide)] at hf s
      have := fill_word (a := leB 8 1) (c := List.replicate 8 0) (v := 0x3FF0000000000000) Kf1.flat (by simpa [List.append_assoc] using s) (by simpa [List.append_assoc] using hf)
      simpa [leB_length] using this
    have er_sys : Goes 2 (.sys sysRent [lit rentAt]) f1 f2 := ⟨0, by
      show Res.of ((vals f1 [lit rentAt]).bind fun vs =>
        (exOpenRuntime sysRent vs f1).bind fun (r, m) => if r = 0 then some m else none) = .ok f2
      simp only [vals, E.val, lit, Option.bind_some, Option.map_some]
      unfold exOpenRuntime; rw [ite_eq_left Kf1.flat, ite_eq_right (by decide), ite_eq_left rfl, hf2]; rfl⟩
    obtain ⟨f3, er_pb, Kf3, hsf3⟩ := stepCW (d' := 2) (w := .b8) (p := perByteAt) (o := 0) Kf2 (by decide) (by decide) (by decide) ((at_val f2 rentAt).trans hrent0)
    have k23 := store_keeps Kf2.flat hsf3; rw [lit_toNat (by decide)] at k23
    have hrent8_3 : wd f3 (rentAt + 8) = some 0x3FF0000000000000 := (k23.wd Kf2.flat (by decide) (by decide)).trans hrent8
    have hpb3 : wd f3 perByteAt = some 1 := store_load Kf2.flat hsf3
    have er_need : Goes 2 (need 4 [Kit.eq (at_ (rentAt + 8)) (.lit 0x3FF0000000000000), Kit.eq (at_ (rentAt + 8)) (.lit 0x4000000000000000)]) f3 f3 :=
      Goes.unless_skip (by rw [test_val ((at_val f3 _).trans hrent8_3) rfl]; decide)
    have er_when : Goes 2 (when (Kit.eq (at_ (rentAt + 8)) (.lit 0x4000000000000000)) (put perByteAt (at_ perByteAt + at_ perByteAt))) f3 f3 :=
      Goes.unless_skip (by rw [test_val ((at_val f3 _).trans hrent8_3) rfl]; decide)
    have cf8 : Goes 2 rent f1 f3 := er_sys.seq (er_pb.seq (er_need.seq er_when))
    have Kf13 : Keeps [(rentAt, 24), (perByteAt, 8)] f1 f3 := (Kf12.mono (by simp)).trans (k23.mono (by simp [size]))
    have hct_f3 : wd f3 cTarget = some (.ofNat (A 1)) := (Kf13.wd Kf1.flat (by decide) (by decide)).trans hct_f1
    have hcp_f3 : wd f3 cPayer = some (.ofNat (A 0)) := (Kf13.wd Kf1.flat (by decide) (by decide)).trans hcp_f1
    have hcs_f3 : wd f3 cSeeds = some 3 := (Kf13.wd Kf1.flat (by decide) (by decide)).trans hcs_f1
    have hcl_f3 : wd f3 cLen = some (.ofNat nLen) := (Kf13.wd Kf1.flat (by decide) (by decide)).trans hcl_f1
    -- `put cNeed (least (at_ cLen))` → `744`, `.unless (lt 1000 744) (put cNeed 1000)`, `put cNeed (1000 - 1000)` → `0`
    obtain ⟨f4, cf9, Kf4, hsf4⟩ := stepCW (d' := 2) (w := .b8) (p := cNeed) (o := 0) Kf3 (by decide) (by decide) (by decide)
      (val2 (op := .mul) (val2 (op := .add) ((at_val f3 cLen).trans hcl_f3) rfl) ((at_val f3 perByteAt).trans hpb3))
    have k34 := store_keeps Kf3.flat hsf4; rw [lit_toNat (by decide)] at k34
    have hcn4 : wd f4 cNeed = some 744 := (store_load Kf3.flat hsf4).trans rfl
    have hct_f4 : wd f4 cTarget = some (.ofNat (A 1)) := (k34.wd Kf3.flat (by decide) (by decide)).trans hct_f3
    have hlam_f4 : (w8 (at_ cTarget) aLamports).val f4 = some 1000 := by
      rw [show w8 (at_ cTarget) aLamports = .ld .b8 (at_ cTarget) aLamports from rfl, ld_at hct_f4, ofNat_off _ (by decide),
        in_later (G30.trans (cw2L Kf4)) F ⟨by have := rA 1 (by decide); omega, by have := rA 1 (by decide); omega⟩ .b8]; exact hLam1
    obtain ⟨f5, cf10_p, Kf5, hsf5⟩ := stepCW (d' := 2) (w := .b8) (p := cNeed) (o := 0) Kf4 (by decide) (by decide) (by decide) hlam_f4
    have cf10 : Goes 2 (.unless (Kit.lt (w8 (at_ cTarget) aLamports) (at_ cNeed)) <| put cNeed (w8 (at_ cTarget) aLamports)) f4 f5 :=
      Goes.unless_run (by rw [test_val hlam_f4 ((at_val f4 cNeed).trans hcn4)]; decide) cf10_p
    have k45 := store_keeps Kf4.flat hsf5; rw [lit_toNat (by decide)] at k45
    have hcn5 : wd f5 cNeed = some 1000 := store_load Kf4.flat hsf5
    have hct_f5 : wd f5 cTarget = some (.ofNat (A 1)) := (k45.wd Kf4.flat (by decide) (by decide)).trans hct_f4
    have hlam_f5 : (w8 (at_ cTarget) aLamports).val f5 = some 1000 := by
      rw [show w8 (at_ cTarget) aLamports = .ld .b8 (at_ cTarget) aLamports from rfl, ld_at hct_f5, ofNat_off _ (by decide),
        in_later (G30.trans (cw2L Kf5)) F ⟨by have := rA 1 (by decide); omega, by have := rA 1 (by decide); omega⟩ .b8]; exact hLam1
    obtain ⟨f6, cf11, Kf6, hsf6⟩ := stepCW (d' := 2) (w := .b8) (p := cNeed) (o := 0) Kf5 (by decide) (by decide) (by decide)
      (val2 (op := .sub) ((at_val f5 cNeed).trans hcn5) hlam_f5)
    have k56 := store_keeps Kf5.flat hsf6; rw [lit_toNat (by decide)] at k56
    have Kf36 : Keeps [(cNeed, 8)] f3 f6 := ((k34.trans k45).trans k56).mono (by simp [size])
    have hcn6 : wd f6 cNeed = some 0 := (store_load Kf5.flat hsf6).trans rfl
    have hct_f6 : wd f6 cTarget = some (.ofNat (A 1)) := (Kf36.wd Kf3.flat (by decide) (by decide)).trans hct_f3
    have hcp_f6 : wd f6 cPayer = some (.ofNat (A 0)) := (Kf36.wd Kf3.flat (by decide) (by decide)).trans hcp_f3
    have hcs_f6 : wd f6 cSeeds = some 3 := (Kf36.wd Kf3.flat (by decide) (by decide)).trans hcs_f3
    have hcl_f6 : wd f6 cLen = some (.ofNat nLen) := (Kf36.wd Kf3.flat (by decide) (by decide)).trans hcl_f3
    -- 2 bump-seed slice stores (`slices + 48`, `slices + 56`)
    have sl3_6 : (lit slices + .bin .lsh (at_ cSeeds) 4).val f6 = some (.ofNat (slices + 48)) := by
      rw [val2 (op := .add) rfl (val2 (op := .lsh) ((at_val f6 cSeeds).trans hcs_f6) rfl)]; decide
    obtain ⟨f7, cf12, hsf7⟩ := st_go (d := 2) (w := .b8) (a := lit slices + .bin .lsh (at_ cSeeds) 4) (o := 0) (e := lit bumpAt)
      Kf6.flat sl3_6 rfl (by rw [off_zero, UInt64.add_zero]; exact heap_there ((R0.keeps (toH G30)).keeps (cw2H Kf6)) (by decide))
      (by rw [off_zero, UInt64.add_zero]; decide)
    rw [off_zero, UInt64.add_zero] at hsf7
    have k67 := store_keeps Kf6.flat hsf7; rw [lit_toNat (by decide)] at k67
    have Kf7 := Kf6.trans (k67.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)
    have hcs_f7 : wd f7 cSeeds = some 3 := (k67.wd Kf6.flat (by decide) (by decide)).trans hcs_f6
    have sl3_7 : (lit slices + .bin .lsh (at_ cSeeds) 4).val f7 = some (.ofNat (slices + 48)) := by
      rw [val2 (op := .add) rfl (val2 (op := .lsh) ((at_val f7 cSeeds).trans hcs_f7) rfl)]; decide
    obtain ⟨f8, cf13, hsf8⟩ := st_go (d := 2) (w := .b8) (a := lit slices + .bin .lsh (at_ cSeeds) 4) (o := 8) (e := 1)
      Kf7.flat sl3_7 rfl (by rw [ofNat_off _ (by decide)]; exact heap_there ((R0.keeps (toH G30)).keeps (cw2H Kf7)) (by decide))
      (by rw [ofNat_off _ (by decide)]; decide)
    rw [ofNat_off _ (by decide)] at hsf8
    have k78 := store_keeps Kf7.flat hsf8; rw [lit_toNat (by decide)] at k78
    have Kf8 := Kf7.trans (k78.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)
    have Kf68 : Keeps [(slices + 48, 8), (slices + 56, 8)] f6 f8 := (k67.mono (by simp [size])).trans (k78.mono (by simp [size]))
    -- `ixAccount 0 (at_ cTarget) true true`, `ixAccount 1 (at_ cPayer) true true`
    have ixGo : ∀ {u : GuestMem} {i addr : Nat} {a : E} {wr sg : Bool},
        Keeps CW m30 u → i < 2 → (∀ q, Keeps [(metasAt, 64), (infosAt, 168)] u q → a.val q = some (.ofNat addr)) →
        Readable g (.ofNat addr) aData → input ≤ addr ∧ addr < 2 ^ 40 →
        ∃ v, Goes 2 (ixAccount i a wr sg) u v ∧ Keeps [(metasAt, 64), (infosAt, 168)] u v := fun {u i addr a wr sg} Ku hi ha rda haddr => by
      let IW : List (Nat × Nat) := [(metasAt, 64), (infosAt, 168)]
      have iwCW : ∀ {x y : GuestMem}, Keeps IW x y → Keeps CW x y := fun K =>
        K.widen fun w hw => by simp only [IW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> exact ⟨_, List.mem_singleton_self _, by decide⟩
      have stI : ∀ {x : GuestMem} {w : MemWidth} {p o : Nat} {e : E} {v : UInt64},
          Keeps IW u x → o < 32768 → ((metasAt ≤ p + o ∧ p + o + size w ≤ metasAt + 64) ∨ (infosAt ≤ p + o ∧ p + o + size w ≤ infosAt + 168)) →
          e.val x = some v → ∃ y, Goes 2 (.st w (lit p) o e) x y ∧ Keeps IW u y := fun {x w p o e v} Kx ho hbox he => by
        have hmi : slices ≤ metasAt ∧ metasAt + 64 ≤ own ∧ slices ≤ infosAt ∧ infosAt + 168 ≤ own ∧ own < 2 ^ 64 := by decide
        have hbox' : slices ≤ p + o ∧ p + o + size w ≤ own := by rcases hbox with h | h <;> omega
        obtain ⟨y, ey, -, hs⟩ := stepCW (d' := 2) (Ku.trans (iwCW Kx)) ho hbox'.1 hbox'.2 he
        have ky := store_keeps Kx.flat hs; rw [lit_toNat (by omega)] at ky
        exact ⟨y, ey, Kx.trans (ky.widen fun z hz => by
          cases List.mem_singleton.1 hz
          rcases hbox with h | h
          · exact ⟨(metasAt, 64), by simp [IW], h⟩
          · exact ⟨(infosAt, 168), by simp [IW], h⟩)⟩
      have rdI : ∀ {x : GuestMem} (w : MemWidth) (o : Nat), Keeps IW u x → o + size w ≤ aData → ∃ val, (E.ld w a o).val x = some val := fun {x} w o Kx ho => by
        have r : Readable x (.ofNat (addr + o)) (size w) := fun k hk => by
          rw [(G30.trans (cw2L (Ku.trans (iwCW Kx)))).rd]
          have := rda (o + k) (by omega); rw [ofNat_add] at this; rw [ofNat_add]; rwa [show addr + o + k = addr + (o + k) by omega]
        refine ⟨wordOf (memOf x).byte (.ofNat (addr + o)) w, ?_⟩
        show (a.val x).bind (fun p => x.load w (p + off (.ofNat o))) = _
        rw [ha x Kx, Option.bind_some, ofNat_off _ (by omega)]; exact load_word Kx.flat r
      have addI : ∀ {x : GuestMem} (o : Nat), Keeps IW u x → (a + lit o).val x = some (.ofNat (addr + o)) := fun o Kx => by
        rw [← ofNat_add]; exact val2 (op := .add) (ha x Kx) rfl
      have hm : metasAt ≤ metasAt + 16 * i ∧ metasAt + 16 * i + 16 ≤ metasAt + 64 := by omega
      have hf : infosAt ≤ infosAt + 56 * i ∧ infosAt + 56 * i + 56 ≤ infosAt + 168 := by omega
      obtain ⟨y1, e1, K1⟩ := stI (w := .b8) (p := metasAt + 16 * i) (o := 0) (.refl Ku.flat) (by decide) (.inl (by simp [size]; omega)) (addI aKey (.refl Ku.flat))
      obtain ⟨y2, e2, K2⟩ := stI (w := .b1) (p := metasAt + 16 * i) (o := 8) (e := if wr then 1 else 0) K1 (by decide) (.inl (by simp [size]; omega)) (v := if wr then 1 else 0) (by cases wr <;> rfl)
      obtain ⟨y3, e3, K3⟩ := stI (w := .b1) (p := metasAt + 16 * i) (o := 9) (e := if sg then 1 else 0) K2 (by decide) (.inl (by simp [size]; omega)) (v := if sg then 1 else 0) (by cases sg <;> rfl)
      obtain ⟨y4, e4, K4⟩ := stI (w := .b8) (p := infosAt + 56 * i) (o := 0) K3 (by decide) (.inr (by simp [size]; omega)) (addI aKey K3)
      obtain ⟨y5, e5, K5⟩ := stI (w := .b8) (p := infosAt + 56 * i + 8) (o := 0) K4 (by decide) (.inr (by simp [size]; omega)) (addI aLamports K4)
      obtain ⟨v6, hv6⟩ := rdI .b8 aLen K5 (by decide)
      obtain ⟨y6, e6, K6⟩ := stI (w := .b8) (p := infosAt + 56 * i + 16) (o := 0) K5 (by decide) (.inr (by simp [size]; omega)) hv6
      obtain ⟨y7, e7, K7⟩ := stI (w := .b8) (p := infosAt + 56 * i + 24) (o := 0) K6 (by decide) (.inr (by simp [size]; omega)) (addI aData K6)
      obtain ⟨y8, e8, K8⟩ := stI (w := .b8) (p := infosAt + 56 * i + 32) (o := 0) K7 (by decide) (.inr (by simp [size]; omega)) (addI aOwner K7)
      obtain ⟨y9, e9, K9⟩ := stI (w := .b8) (p := infosAt + 56 * i + 40) (o := 0) (e := 0) K8 (by decide) (.inr (by simp [size]; omega)) (v := 0) rfl
      obtain ⟨v10, hv10⟩ := rdI .b1 aSigner K9 (by decide)
      obtain ⟨y10, e10, K10⟩ := stI (w := .b1) (p := infosAt + 56 * i) (o := 48) K9 (by decide) (.inr (by simp [size]; omega)) hv10
      obtain ⟨v11, hv11⟩ := rdI .b1 aWritable K10 (by decide)
      obtain ⟨y11, e11, K11⟩ := stI (w := .b1) (p := infosAt + 56 * i) (o := 49) K10 (by decide) (.inr (by simp [size]; omega)) hv11
      obtain ⟨v12, hv12⟩ := rdI .b1 aExecutable K11 (by decide)
      obtain ⟨y12, e12, K12⟩ := stI (w := .b1) (p := infosAt + 56 * i) (o := 50) K11 (by decide) (.inr (by simp [size]; omega)) hv12
      exact ⟨y12, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq (e11.seq e12)))))))))), K12⟩
    have rHdr1 : Readable g (.ofNat (A 1)) aData := fun j hj => rAccG (by decide) (k := 1) rfl j (by omega)
    have rHdr0 : Readable g (.ofNat (A 0)) aData := fun j hj => rAccG (by decide) (k := 0) rfl j (by omega)
    obtain ⟨f9, cf14, kf89⟩ := ixGo Kf8 (i := 0) (by decide) (a := at_ cTarget) (addr := A 1)
      (fun q kq => (at_val q cTarget).trans ((kq.wd Kf8.flat (by decide) (by decide)).trans ((Kf68.wd Kf6.flat (by decide) (by decide)).trans hct_f6)))
      rHdr1 (rA 1 (by decide))
    have Kf9 := Kf8.trans (kf89.widen fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> exact ⟨_, List.mem_singleton_self _, by decide⟩)
    obtain ⟨f10, cf15, kf910⟩ := ixGo Kf9 (i := 1) (by decide) (a := at_ cPayer) (addr := A 0)
      (fun q kq => (at_val q cPayer).trans ((kq.wd Kf9.flat (by decide) (by decide)).trans ((kf89.wd Kf8.flat (by decide) (by decide)).trans ((Kf68.wd Kf6.flat (by decide) (by decide)).trans hcp_f6))))
      rHdr0 (rA 0 (by decide))
    have Kf10 := Kf9.trans (kf910.widen fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> exact ⟨_, List.mem_singleton_self _, by decide⟩)
    have Kf610 : Keeps [(slices + 48, 8), (slices + 56, 8), (metasAt, 64), (infosAt, 168)] f6 f10 :=
      (Kf68.mono (by simp)).trans ((kf89.trans kf910).mono (by simp))
    have hcn10 : wd f10 cNeed = some 0 := (Kf610.wd Kf6.flat (by decide) (by decide)).trans hcn6
    have hcl10' : wd f10 cLen = some (.ofNat nLen) := (Kf610.wd Kf6.flat (by decide) (by decide)).trans hcl_f6
    have hcs10' : wd f10 cSeeds = some 3 := (Kf610.wd Kf6.flat (by decide) (by decide)).trans hcs_f6
    -- `ixData`, `cSeeds`, `systemId`, `cMetas`, `ixAt`, `signersAt`, `sysInvoke`
    obtain ⟨f11, cf16, Kf11, hs16⟩ := stepCW (d' := 2) (w := .b4) (p := ixData) (o := 0) (e := 13) Kf10 (by decide) (by decide) (by decide) rfl
    have k1011 := store_keeps Kf10.flat hs16; rw [lit_toNat (by decide)] at k1011
    obtain ⟨f12, cf17, Kf12', hs17⟩ := stepCW (d' := 2) (w := .b8) (p := ixData) (o := 4) Kf11 (by decide) (by decide) (by decide) ((at_val f11 cNeed).trans ((k1011.wd Kf10.flat (by decide) (by decide)).trans hcn10))
    have k1112 := store_keeps Kf11.flat hs17; rw [lit_toNat (by decide)] at k1112
    obtain ⟨f13, cf18, Kf13', hs18⟩ := stepCW (d' := 2) (w := .b8) (p := ixData) (o := 12) Kf12' (by decide) (by decide) (by decide)
      ((at_val f12 cLen).trans ((k1112.wd Kf11.flat (by decide) (by decide)).trans ((k1011.wd Kf10.flat (by decide) (by decide)).trans hcl10')))
    have k1213 := store_keeps Kf12'.flat hs18; rw [lit_toNat (by decide)] at k1213
    have Rf13 := (R0.keeps (toH G30)).keeps (cw2H Kf13')
    obtain ⟨f14, cf19, kf1314⟩ := copy_heap_goes (d := 2) (k := 32) (dst := ixData) (oa := 20) (ob := 0) (b := pid) (B := .ofNat (D + 1930))
      Kf13'.flat Rf13 (fun m km => (at_val m idAt).trans (cw_pid (Kf13'.trans (km.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩))))
      (by decide) ⟨by decide, by rw [off_zero, UInt64.add_zero]; intro j hj; rw [(G30.trans (cw2L Kf13')).rd]; exact rProg_ j hj⟩
    have Kf14 := Kf13'.trans (kf1314.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)
    have Kf1014 : Keeps [(ixData, 4), (ixData + 4, 8), (ixData + 12, 8), (ixData + 20, 32)] f10 f14 :=
      (((k1011.mono (by simp [size])).trans (k1112.mono (by simp [size]))).trans (k1213.mono (by simp [size]))).trans (kf1314.mono (by simp))
    obtain ⟨f15, cf20, Kf15, hs20⟩ := stepCW (d' := 2) (w := .b8) (p := cSeeds) (o := 0) Kf14 (by decide) (by decide) (by decide)
      (val2 (op := .add) ((at_val f14 cSeeds).trans ((Kf1014.wd Kf10.flat (by decide) (by decide)).trans hcs10')) rfl)
    have k1415 := store_keeps Kf14.flat hs20; rw [lit_toNat (by decide)] at k1415
    have hcs15 : wd f15 cSeeds = some 4 := (store_load Kf14.flat hs20).trans rfl
    obtain ⟨f16, cf21, kf1516, -⟩ := zero32_heap_goes (d := 2) (dst := systemId) Kf15.flat ((R0.keeps (toH G30)).keeps (cw2H Kf15)) (by decide)
    have Kf16 := Kf15.trans (kf1516.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by decide⟩)
    obtain ⟨f17, cf22, Kf17, hs22⟩ := stepCW (d' := 2) (w := .b8) (p := createF.cMetas) (o := 0) (e := 2) Kf16 (by decide) (by decide) (by decide) rfl
    have k1617 := store_keeps Kf16.flat hs22; rw [lit_toNat (by decide)] at k1617
    have hcn17 : wd f17 cNeed = some 0 :=
      (k1617.wd Kf16.flat (by decide) (by decide)).trans ((kf1516.wd Kf15.flat (by decide) (by decide)).trans
        ((k1415.wd Kf14.flat (by decide) (by decide)).trans ((Kf1014.wd Kf10.flat (by decide) (by decide)).trans hcn10)))
    obtain ⟨f18, cf23_p, Kf18, hs23⟩ := stepCW (d' := 2) (w := .b8) (p := createF.cMetas) (o := 0) (e := 1) Kf17 (by decide) (by decide) (by decide) rfl
    have cf23 : Goes 2 (.unless (Kit.ne (at_ cNeed) 0) <| put createF.cMetas 1) f17 f18 :=
      Goes.unless_run (by rw [test_val ((at_val f17 cNeed).trans hcn17) rfl]; decide) cf23_p
    have k1718 := store_keeps Kf17.flat hs23; rw [lit_toNat (by decide)] at k1718
    have hcm18 : wd f18 createF.cMetas = some 1 := store_load Kf17.flat hs23
    have hcs18 : wd f18 cSeeds = some 4 :=
      (k1718.wd Kf17.flat (by decide) (by decide)).trans ((k1617.wd Kf16.flat (by decide) (by decide)).trans ((kf1516.wd Kf15.flat (by decide) (by decide)).trans hcs15))
    obtain ⟨v1, cv1, Kv1, hs_v1⟩ := stepCW (d' := 2) (w := .b8) (p := ixAt) (o := 0) (e := lit systemId) Kf18 (by decide) (by decide) (by decide) rfl
    obtain ⟨v2, cv2, Kv2, hs_v2⟩ := stepCW (d' := 2) (w := .b8) (p := ixAt + 8) (o := 0) (e := lit metasAt) Kv1 (by decide) (by decide) (by decide) rfl
    have kv12 : Keeps [(ixAt, 8), (ixAt + 8, 8)] f18 v2 :=
      ((store_keeps Kf18.flat hs_v1).widen fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by decide)]; exact ⟨_, List.mem_cons_self, by decide⟩).trans
      ((store_keeps Kv1.flat hs_v2).widen fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by decide)]; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩)
    obtain ⟨v3, cv3, Kv3, hs_v3⟩ := stepCW (d' := 2) (w := .b8) (p := ixAt + 16) (o := 0) Kv2 (by decide) (by decide) (by decide)
      ((at_val v2 createF.cMetas).trans ((kv12.wd Kf18.flat (by decide) (by decide)).trans hcm18))
    obtain ⟨v4, cv4, Kv4, hs_v4⟩ := stepCW (d' := 2) (w := .b8) (p := ixAt + 24) (o := 0) (e := lit ixData) Kv3 (by decide) (by decide) (by decide) rfl
    obtain ⟨v5, cv5, Kv5, hs_v5⟩ := stepCW (d' := 2) (w := .b8) (p := ixAt + 32) (o := 0) (e := 52) Kv4 (by decide) (by decide) (by decide) rfl
    obtain ⟨v6, cv6, Kv6, hs_v6⟩ := stepCW (d' := 2) (w := .b8) (p := signersAt) (o := 0) (e := lit slices) Kv5 (by decide) (by decide) (by decide) rfl
    have kv26 : Keeps [(ixAt, 40), (signersAt, 8)] f18 v6 :=
      ((kv12.widen fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> exact ⟨_, List.mem_cons_self, by decide⟩).trans
       ((store_keeps Kv2.flat hs_v3).widen fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by decide)]; exact ⟨_, List.mem_cons_self, by decide⟩)).trans
      ((((store_keeps Kv3.flat hs_v4).widen fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by decide)]; exact ⟨_, List.mem_cons_self, by decide⟩).trans
       ((store_keeps Kv4.flat hs_v5).widen fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by decide)]; exact ⟨_, List.mem_cons_self, by decide⟩)).trans
       ((store_keeps Kv5.flat hs_v6).widen fun w hw => by cases List.mem_singleton.1 hw; rw [lit_toNat (by decide)]; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩))
    obtain ⟨v7, cv7, Kv7, hs_v7⟩ := stepCW (d' := 2) (w := .b8) (p := signersAt + 8) (o := 0) Kv6 (by decide) (by decide) (by decide)
      ((at_val v6 cSeeds).trans ((kv26.wd Kf18.flat (by decide) (by decide)).trans hcs18))
    have k67_ := store_keeps Kv6.flat hs_v7; rw [lit_toNat (by decide)] at k67_
    have hcm_v7 : wd v7 createF.cMetas = some 1 := (k67_.wd Kv6.flat (by decide) (by decide)).trans ((kv26.wd Kf18.flat (by decide) (by decide)).trans hcm18)
    have cv8 : Goes 2 (.sys sysInvoke [lit ixAt, lit infosAt, at_ createF.cMetas, lit signersAt, 1]) v7 v7 := ⟨0, by
      show Res.of ((vals v7 [lit ixAt, lit infosAt, at_ createF.cMetas, lit signersAt, 1]).bind fun vs =>
        (exOpenRuntime sysInvoke vs v7).bind fun (r, m) => if r = 0 then some m else none) = .ok v7
      simp only [vals, E.val, lit, show (at_ createF.cMetas).val v7 = some 1 from (at_val v7 createF.cMetas).trans hcm_v7, Option.bind_some, Option.map_some]
      unfold exOpenRuntime; rw [ite_eq_left Kv7.flat, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; rfl⟩
    have ecf : Goes 2 createF s10 v7 :=
      cf1.seq (cf2.seq (cf3.seq (cf4.seq (cf5.seq (cf6.seq (cf7.seq (cf8.seq (cf9.seq (cf10.seq (cf11.seq (cf12.seq
        (cf13.seq (cf14.seq (cf15.seq (cf16.seq (cf17.seq (cf18.seq (cf19.seq (cf20.seq (cf21.seq (cf22.seq (cf23.seq
          (cv1.seq (cv2.seq (cv3.seq (cv4.seq (cv5.seq (cv6.seq (cv7.seq cv8)))))))))))))))))))))))))))))
    exact ⟨v7, ((es1.seq es2).seq ((es3.seq es4).seq (es5.seq es6))).seq (es7.seq (es8.seq (es9.seq (es10.seq (Goes.call_ (by decide) fn_create ecf))))), Kv7⟩
  have G31 := G30.trans (to_laterW K3031 (by decide))
  have wbRun31 : wd m31 bRun = some (.ofNat (A 1)) := (K3031.wd G30.flat (by decide) (by decide)).trans wbRun30
  have wbKind31 : wd m31 bKind = some (.ofNat kNote) := (K3031.wd G30.flat (by decide) (by decide)).trans wbKind30
  have wport31 : wd m31 bPort = some 1000 := (K3031.wd G30.flat (by decide) (by decide)).trans wport30
  have wopen31 : wd m31 zOpening = some (.ofNat (D + 610)) := (K3031.wd G30.flat (by decide) (by decide)).trans wopen30
  -- ===== STEPS 32–37: Populate `nrun = A 1` (`nw 0 := 1000`, `nw 1 := 400`, etc.) =====
  let NW : List (Nat × Nat) := [(A 1 + aData, nLen)]
  have hA1_lo := rA 1 (by decide)
  have hA0_A1 : A 0 + span (L 0) ≤ A 1 := by
    rcases W.walk.apart 0 1 (by decide) (by decide) with ⟨eA, -⟩ | hlt | hlt
    · exfalso
      have h0' : A 0 = P 0 := rfl; have h1' : A 1 = P 1 := rfl
      rw [h0', h1', place_next (W := exWorld) (ns := exSlots) (i := 0) (s := .new exPayerK true true) rfl] at eA
      have : 0 < (slotBytes exWorld (.new exPayerK true true)).length := by
        show 0 < (accBytes ..).length; rw [accBytes_length]; simp only [stride]; omega
      omega
    · exact hlt
    · exfalso
      have h0' : A 0 = P 0 := rfl; have h1' : A 1 = P 1 := rfl
      rw [h0', h1', place_next (W := exWorld) (ns := exSlots) (i := 0) (s := .new exPayerK true true) rfl] at hlt
      have : 0 < span (L 1) := by simp [span, aData, growth]
      omega
  have hA1_D : A 1 + span (L 1) ≤ D - 8 := W.walk.top 1 (by decide)
  have hNW_heap : ∀ {u : GuestMem} {p : Nat}, Keeps NW m31 u → p < 2 ^ 35 → p + 8 ≤ input → wd u p = wd m31 p := fun Ku hp hi =>
    Ku.wd G31.flat (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
  have hNW_D : ∀ {u : GuestMem} {o : Nat}, Keeps NW m31 u → o < 1930 → wd u (D + o) = wd g (D + o) := fun Ku ho =>
    (Ku.wd G31.flat (by omega) fun w hw => by
      cases List.mem_singleton.1 hw; simp only [span] at hA1_D; have : nLen = 616 := rfl; dsimp only; omega).trans
      (in_later G31 F ⟨by omega, by omega⟩ .b8)
  have nrunSt : ∀ {u : GuestMem} {o : Nat} {e : E} {v : UInt64},
      Keeps NW m31 u → aData ≤ o → o + 8 ≤ aData + nLen → e.val u = some v →
      ∃ u', Goes 1 (.st .b8 nrun o e) u u' ∧ Keeps [(A 1 + o, 8)] u u' ∧ wd u' (A 1 + o) = some v := fun {u o e v} Ku h1 h2 he => by
    have hrun : nrun.val u = some (.ofNat (A 1)) := (at_val u bRun).trans ((hNW_heap Ku (by decide) (by decide)).trans wbRun31)
    have rd : Readable u (.ofNat (A 1) + off (.ofNat o)) 8 := by
      rw [ofNat_off _ (by have : nLen = 616 := rfl; omega)]
      intro k hk; rw [Ku.rd, G31.rd]; have := rAccG (by decide) (k := 1) rfl (o + k) (by have : nLen = 616 := rfl; omega)
      rw [ofNat_add] at this; rw [ofNat_add]; rwa [show A 1 + o + k = A 1 + (o + k) by omega]
    obtain ⟨u', eu', hs⟩ := st_go (d := 1) (w := .b8) (a := nrun) (o := o) Ku.flat hrun he rd
      (by rw [ofNat_off _ (by have : nLen = 616 := rfl; omega), lit_toNat (by have : nLen = 616 := rfl; omega)]; omega)
    rw [ofNat_off _ (by have : nLen = 616 := rfl; omega)] at hs
    have ku' := store_keeps Ku.flat hs; rw [lit_toNat (by have : nLen = 616 := rfl; omega)] at ku'
    exact ⟨u', eu', by simpa [size] using ku', store_load Ku.flat hs⟩
  have toNW : ∀ {u v : GuestMem} {o c : Nat}, Keeps [(A 1 + o, c)] u v → aData ≤ o → o + c ≤ aData + nLen → Keeps NW u v :=
    fun K h1 h2 => K.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by omega⟩
  have nrunCopy32 : ∀ {u : GuestMem} {oa ob : Nat} {src : E} {S_ : UInt64},
      Keeps NW m31 u → aData ≤ oa → oa + 32 ≤ aData + nLen → ob + 32 < 32768 →
      (∀ q, Keeps [(A 1 + oa, 32)] u q → src.val q = some S_) → Readable u (S_ + off (.ofNat ob)) 32 →
      ∃ u', Goes 1 (copy 32 nrun src oa ob) u u' ∧ Keeps [(A 1 + oa, 32)] u u' := fun {u oa ob src S_} Ku h1 h2 hob hsrc hrd => by
    have one : ∀ {x : GuestMem} (j : Nat), j < 4 → Keeps [(A 1 + oa, 32)] u x →
        ∃ y, Goes 1 (.st .b8 nrun (oa + 8 * j) (.ld .b8 src (ob + 8 * j))) x y ∧ Keeps [(A 1 + oa, 32)] u y := fun {x} j hj Kx => by
      have r8 : Readable x (S_ + off (.ofNat (ob + 8 * j))) 8 := fun k hk => by
        rw [Kx.rd]; have := hrd (8 * j + k) (by omega); rwa [add_off S_ (by omega), UInt64.add_assoc, ofNat_add]
      have lv : (E.ld .b8 src (ob + 8 * j)).val x = some (wordOf (memOf x).byte (S_ + off (.ofNat (ob + 8 * j))) .b8) := by
        show (src.val x).bind (fun p => x.load .b8 (p + off (.ofNat (ob + 8 * j)))) = _
        rw [hsrc x Kx, Option.bind_some]; exact load_word Kx.flat r8
      obtain ⟨y, ey, ky, -⟩ := nrunSt (Ku.trans (toNW Kx h1 h2)) (by omega) (by omega) lv
      exact ⟨y, ey, Kx.trans (ky.widen fun w hw => by cases List.mem_singleton.1 hw; exact ⟨_, List.mem_singleton_self _, by omega, by omega⟩)⟩
    obtain ⟨y1, e1, K1⟩ := one 0 (by decide) (.refl Ku.flat)
    obtain ⟨y2, e2, K2⟩ := one 1 (by decide) K1
    obtain ⟨y3, e3, K3⟩ := one 2 (by decide) K2
    obtain ⟨y4, e4, K4⟩ := one 3 (by decide) K3
    exact ⟨y4, e1.seq (e2.seq (e3.seq e4)), K4⟩
  have nw_dAddr : ∀ {u : GuestMem} {o : Nat}, Keeps NW m31 u → o < 1930 → (dat o).val u = some (.ofNat (D + o)) := fun Ku ho => by
    rw [← ofNat_add]; exact val2 (op := .add) ((at_val u dataAt).trans ((hNW_heap Ku (by decide) (by decide)).trans (wk_later G31 F (by decide) W.data))) rfl
  have nw_rAddr : ∀ {u : GuestMem}, Keeps NW m31 u → rec_.val u = some (.ofNat (D + 706)) := fun Ku => by
    rw [show D + 706 = D + 610 + 96 by omega, ← ofNat_add]
    exact val2 (op := .add) ((at_val u zOpening).trans ((hNW_heap Ku (by decide) (by decide)).trans wopen31)) rfl
  have nw_rdD : ∀ {u : GuestMem} {o : Nat}, Keeps NW m31 u → o + 32 ≤ 1930 → Readable u (.ofNat (D + o) + off (.ofNat 0)) 32 := fun Ku ho k hk => by
    rw [off_zero, UInt64.add_zero, Ku.rd, G31.rd]
    have := hRdData (o + k) (by omega); rw [ofNat_add] at this; rw [ofNat_add]; rwa [show D + o + k = D + (o + k) by omega]
  have nw_rdD_off : ∀ {u : GuestMem} {o ob : Nat}, Keeps NW m31 u → ob < 32768 → o + ob + 32 ≤ 1930 → Readable u (.ofNat (D + o) + off (.ofNat ob)) 32 := fun Ku hob ho k hk => by
    rw [ofNat_off _ hob, Ku.rd, G31.rd]
    have := hRdData (o + ob + k) (by omega); rw [ofNat_add] at this; rw [ofNat_add]; rwa [show D + o + ob + k = D + (o + ob + k) by omega]
  -- 32. Tag + `nk 0..4, 6..8, 10`
  obtain ⟨r0, er0, kr0, -⟩ := nrunSt (o := aData) (e := .lit (word rTag)) (.refl G31.flat) (by decide) (by decide) rfl
  have Kr0 := toNW kr0 (by decide) (by decide)
  obtain ⟨r1, er1, kr1⟩ := nrunCopy32 (oa := nk 0) (ob := aKey) (src := acct 0) (S_ := .ofNat (A 0)) Kr0 (by decide) (by decide) (by decide)
    (fun q kq => (at_val q _).trans ((hNW_heap (Kr0.trans (toNW kq (by decide) (by decide))) (by decide) (by decide)).trans (wk_later G31 F (by decide) (W.walk.table 0 (by decide)))))
    (by rw [ofNat_off _ (by decide)]; intro k hk; rw [Kr0.rd, G31.rd]; have := rAccG (by decide) (k := 0) rfl (aKey + k) (by omega); rw [ofNat_add] at this; rw [ofNat_add]; rwa [show A 0 + aKey + k = A 0 + (aKey + k) by omega])
  have Kr1 := Kr0.trans (toNW kr1 (by decide) (by decide))
  obtain ⟨r2, er2, kr2⟩ := nrunCopy32 (oa := nk 1) (ob := 0) (src := dat dVault) (S_ := .ofNat (D + dVault)) Kr1 (by decide) (by decide) (by decide)
    (fun q kq => nw_dAddr (Kr1.trans (toNW kq (by decide) (by decide))) (by decide)) (nw_rdD Kr1 (by decide))
  have Kr2 := Kr1.trans (toNW kr2 (by decide) (by decide))
  obtain ⟨r3, er3, kr3⟩ := nrunCopy32 (oa := nk 2) (ob := 0) (src := rec_) (S_ := .ofNat (D + 706)) Kr2 (by decide) (by decide) (by decide)
    (fun q kq => nw_rAddr (Kr2.trans (toNW kq (by decide) (by decide)))) (nw_rdD Kr2 (by decide))
  have Kr3 := Kr2.trans (toNW kr3 (by decide) (by decide))
  obtain ⟨r4, er4, kr4⟩ := nrunCopy32 (oa := nk 3) (ob := 0) (src := dat dTo) (S_ := .ofNat (D + dTo)) Kr3 (by decide) (by decide) (by decide)
    (fun q kq => nw_dAddr (Kr3.trans (toNW kq (by decide) (by decide))) (by decide)) (nw_rdD Kr3 (by decide))
  have Kr4 := Kr3.trans (toNW kr4 (by decide) (by decide))
  obtain ⟨r5, er5, kr5⟩ := nrunCopy32 (oa := nk 4) (ob := 32) (src := dat dPins) (S_ := .ofNat (D + dPins)) Kr4 (by decide) (by decide) (by decide)
    (fun q kq => nw_dAddr (Kr4.trans (toNW kq (by decide) (by decide))) (by decide)) (nw_rdD_off Kr4 (by decide) (by decide))
  have Kr5 := Kr4.trans (toNW kr5 (by decide) (by decide))
  obtain ⟨r6, er6, kr6⟩ := nrunCopy32 (oa := nk 6) (ob := 0) (src := lit pOut) (S_ := .ofNat pOut) Kr5 (by decide) (by decide) (by decide)
    (fun _ _ => rfl) (by rw [off_zero, UInt64.add_zero]; intro k hk; rw [Kr5.rd]; exact heap_there (R0.keeps (toH G31)) (by decide) k hk)
  have Kr6 := Kr5.trans (toNW kr6 (by decide) (by decide))
  obtain ⟨r7, er7, kr7⟩ := nrunCopy32 (oa := nk 7) (ob := 0) (src := dat dItem) (S_ := .ofNat (D + dItem)) Kr6 (by decide) (by decide) (by decide)
    (fun q kq => nw_dAddr (Kr6.trans (toNW kq (by decide) (by decide))) (by decide)) (nw_rdD Kr6 (by decide))
  have Kr7 := Kr6.trans (toNW kr7 (by decide) (by decide))
  obtain ⟨r8, er8, kr8⟩ := nrunCopy32 (oa := nk 8) (ob := 0) (src := lit bName) (S_ := .ofNat bName) Kr7 (by decide) (by decide) (by decide)
    (fun _ _ => rfl) (by rw [off_zero, UInt64.add_zero]; intro k hk; rw [Kr7.rd]; exact heap_there (R0.keeps (toH G31)) (by decide) k hk)
  have Kr8 := Kr7.trans (toNW kr8 (by decide) (by decide))
  obtain ⟨r9, er9, kr9⟩ := nrunCopy32 (oa := nk 10) (ob := 128) (src := rec_) (S_ := .ofNat (D + 706)) Kr8 (by decide) (by decide) (by decide)
    (fun q kq => nw_rAddr (Kr8.trans (toNW kq (by decide) (by decide)))) (nw_rdD_off Kr8 (by decide) (by decide))
  have Kr9 := Kr8.trans (toNW kr9 (by decide) (by decide))
  -- 33-34. `.st .b8 nrun (nw 0) (at_ bPort)` (= 1000) and `.st .b8 nrun (nw 1) out` (= 400)!
  obtain ⟨r10, er10, kr10, wnw0⟩ := nrunSt (o := nw 0) (e := at_ bPort) (v := 1000) Kr9 (by decide) (by decide)
    ((at_val r9 bPort).trans ((hNW_heap Kr9 (by decide) (by decide)).trans wport31))
  have Kr10 := Kr9.trans (toNW kr10 (by decide) (by decide))
  have hout10 : (w8 (dat dAmount)).val r10 = some 400 := by
    show ((dat dAmount).val r10).bind (fun a => r10.load .b8 (a + off (.ofNat 0))) = some 400
    rw [nw_dAddr Kr10 (by decide), Option.bind_some, off_zero, UInt64.add_zero]
    exact (hNW_D Kr10 (by decide)).trans hAmtG
  obtain ⟨r11, er11, kr11, wnw1⟩ := nrunSt (o := nw 1) (e := w8 (dat dAmount)) (v := 400) Kr10 (by decide) (by decide) hout10
  have Kr11 := Kr10.trans (toNW kr11 (by decide) (by decide))
  have wnw0_11 : wd r11 (A 1 + nw 0) = some 1000 :=
    (kr11.wd Kr10.flat (by omega) fun w hw => by cases List.mem_singleton.1 hw; have : nw 0 = aData + 448 := rfl; have : nw 1 = aData + 456 := rfl; dsimp only; omega).trans wnw0
  -- 35-37. `nw 2`, `nRoot`, and `.ite (eq bKind kNote)` true branch (`nk 5`, `nk 9`, `nItem`, `nw 7`) — ALL disjoint from `nw 0` and `nw 1`!
  have htier11 : (w8 (dat dPins) 128).val r11 = some 1 := by
    show ((dat dPins).val r11).bind (fun a => r11.load .b8 (a + off (.ofNat 128))) = some 1
    rw [nw_dAddr Kr11 (by decide), Option.bind_some, ofNat_off _ (by decide), show D + dPins + 128 = D + (dPins + 128) by omega]
    exact (hNW_D Kr11 (by decide)).trans (by simpa [Nat.add_assoc] using hPinsTier)
  obtain ⟨r12, er12, kr12, -⟩ := nrunSt (o := nw 2) (e := w8 (dat dPins) 128) (v := 1) Kr11 (by decide) (by decide) htier11
  have Kr12 := Kr11.trans (toNW kr12 (by decide) (by decide))
  obtain ⟨r13, er13, kr13⟩ := nrunCopy32 (oa := nRoot) (ob := 0) (src := dat dRoot) (S_ := .ofNat (D + dRoot)) Kr12 (by decide) (by decide) (by decide)
    (fun q kq => nw_dAddr (Kr12.trans (toNW kq (by decide) (by decide))) (by decide)) (nw_rdD Kr12 (by decide))
  have Kr13 := Kr12.trans (toNW kr13 (by decide) (by decide))
  obtain ⟨r14, er14, kr14⟩ := nrunCopy32 (oa := nk 5) (ob := 64) (src := dat dPins) (S_ := .ofNat (D + dPins)) Kr13 (by decide) (by decide) (by decide)
    (fun q kq => nw_dAddr (Kr13.trans (toNW kq (by decide) (by decide))) (by decide)) (nw_rdD_off Kr13 (by decide) (by decide))
  have Kr14 := Kr13.trans (toNW kr14 (by decide) (by decide))
  obtain ⟨r15, er15, kr15⟩ := nrunCopy32 (oa := nk 9) (ob := 0) (src := dat dMore) (S_ := .ofNat (D + dMore)) Kr14 (by decide) (by decide) (by decide)
    (fun q kq => nw_dAddr (Kr14.trans (toNW kq (by decide) (by decide))) (by decide)) (nw_rdD Kr14 (by decide))
  have Kr15 := Kr14.trans (toNW kr15 (by decide) (by decide))
  obtain ⟨r16, er16, kr16⟩ := nrunCopy32 (oa := nItem) (ob := 0) (src := dat dItem) (S_ := .ofNat (D + dItem)) Kr15 (by decide) (by decide) (by decide)
    (fun q kq => nw_dAddr (Kr15.trans (toNW kq (by decide) (by decide))) (by decide)) (nw_rdD Kr15 (by decide))
  have Kr16 := Kr15.trans (toNW kr16 (by decide) (by decide))
  obtain ⟨g', er17, kr17, -⟩ := nrunSt (o := nw 7) (e := lit pState) (v := .ofNat pState) Kr16 (by decide) (by decide) rfl
  have er_ite : Goes 1 (.ite (Kit.eq (at_ bKind) (lit kNote))
      (.all [copy 32 nrun (dat dPins) (nk 5) 64, copy 32 nrun (dat dMore) (nk 9), copy 32 nrun (dat dItem) nItem, .st .b8 nrun (nw 7) (lit pState)])
      (.all [copy 32 nrun (dat dPins) (nk 5) 96, putName 1 "SSQEPNDM", hash (nrun + lit nItem) [(lit (nameAt 1), 8), (dat dItem, 32)], copy 33 nrun (dat dMore) nClear, .st .b8 nrun (nw 7) (lit pWaits)])) r13 g' :=
    Goes.ite_true (by rw [test_val ((at_val r13 bKind).trans ((hNW_heap Kr13 (by decide) (by decide)).trans wbKind31)) rfl]; decide)
      (er14.seq (er15.seq (er16.seq er17)))
  have Ktail : Keeps [(A 1 + nw 2, 8), (A 1 + nRoot, 32), (A 1 + nk 5, 32), (A 1 + nk 9, 32), (A 1 + nItem, 32), (A 1 + nw 7, 8)] r11 g' :=
    (((((kr12.mono (by simp)).trans (kr13.mono (by simp))).trans (kr14.mono (by simp))).trans (kr15.mono (by simp))).trans (kr16.mono (by simp))).trans (kr17.mono (by simp))
  have wnw0_fin : wd g' (A 1 + nw 0) = some 1000 :=
    (Ktail.wd Kr11.flat (by omega) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      have : nw 0 = aData + 448 := rfl; have : nw 2 = aData + 464 := rfl; have : nw 7 = aData + 504 := rfl
      have : nRoot = aData + 512 := rfl; have : nk 5 = aData + 168 := rfl; have : nk 9 = aData + 296 := rfl; have : nItem = aData + 544 := rfl
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)).trans wnw0_11
  have wnw1_fin : wd g' (A 1 + nw 1) = some 400 :=
    (Ktail.wd Kr11.flat (by omega) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      have : nw 1 = aData + 456 := rfl; have : nw 2 = aData + 464 := rfl; have : nw 7 = aData + 504 := rfl
      have : nRoot = aData + 512 := rfl; have : nk 5 = aData + 168 := rfl; have : nk 9 = aData + 296 := rfl; have : nItem = aData + 544 := rfl
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)).trans wnw1
  -- Assemble all 37 steps of `EscapeItem.open_`!
  have hopen : Goes 1 open_ g g' :=
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq (e11.seq (e12.seq
      (e13.seq (e14.seq (e15.seq (e16.seq (e17.seq (e18.seq (e19.seq (e20.seq (e21.seq (e22.seq (e23.seq
        (e24.seq (e25.seq (e26.seq (e27.seq (e28.seq (e29.seq (e30.seq (e31.seq
          (er0.seq (er1.seq (er2.seq (er3.seq (er4.seq (er5.seq (er6.seq (er7.seq (er8.seq (er9.seq
            (er10.seq (er11.seq (er12.seq (er13.seq er_ite))))))))))))))))))))))))))))))))))))))))))))
  obtain ⟨n, hn⟩ := hopen
  exact ⟨g0, g, g', A, L, D, n, B, hn, open_ok B hn, hAmtG,
    by simpa [Nat.add_assoc] using hRecHeld, wnw0_fin, wnw1_fin⟩

end OpenExample

#assert_std_axioms footPure_keeps fn_round fn_permute fn_absorb fn_create fn_account fn_vk fn_handler accountF_opens framed_foot OpenedRecordAt.unique open_ok open_positive_held open_refuses_over_held escape_item_opens OpenExample.open_example

end SolanaLift.Shown.EscapeItem

