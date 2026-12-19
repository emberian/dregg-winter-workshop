
section model20
open Dsig.Compiler.Arx Dsig.Compiler.SlabCall
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

open Classical in
/-- **One instance of an `arx2` family**: its check passes exactly when its advice is the
registers the program writes and its output words are `arxCoPacked`'s relation of its input words. -/
theorem at_arxInst1 (p : Prog 32) (hp : ProgFits p) (q : UInt64) (lq : List UInt8)
    (hq : At m q ((encode p).data.toList ++ lq)) (fam : Family) (hfi : p.inputs = 2 * fam.ins.length)
    (hfo : p.outputs.length = 2 * fam.outs.length) (hpf : ∀ x ∈ fam.ins ++ fam.outs, x.1 < 2 ^ 32 ∧ x.2 < 2 ^ 32)
    (f : UInt64) (lf : List UInt8) (hf : At m f (famBytes fam ++ lf)) (r : Nat) (hr : r < 2 ^ 32) (a : UInt64) :
    (arxOps (M m) 1 q (f + 4) (UInt64.ofNat r) a (q + 24) 0 (UInt64.ofNat p.ops.length) != bad
      && arxOuts (M m) 1 q (f + 4) (f + 4 + 8 * UInt64.ofNat fam.ins.length) (UInt64.ofNat r) a
        (arxOps (M m) 1 q (f + 4) (UInt64.ofNat r) a (q + 24) 0 (UInt64.ofNat p.ops.length)) 0
        (UInt64.ofNat fam.outs.length))
      = decide (AdvOk m p (unpackList ((fam.inWords r).map m.w)) a
          ∧ (arxCoPacked p).Rel ((fam.inWords r).map m.w) ((fam.outWords r).map m.w)) := by
  obtain ⟨hw, ⟨hwf, hout⟩, hfit, hn1, hn2⟩ := hp
  obtain ⟨hq8, hq12, hq16, hq20, hops⟩ := at_prog m hb p (by decide) (by omega) (by omega) hn2 q lq hq
  have hfl := at_len m hf
  unfold famBytes at hf hfl
  simp only [List.length_append, len_u32, flatMap_pair_len] at hfl
  have hf4 := (at_split m (l1 := u32Bytes fam.count) hf).2 (f + 4) (by rw [UInt64.toNat_add]; simp; omega)
  let inp := unpackList ((fam.inWords r).map m.w)
  have hinl : inp.length = p.inputs := by simp [inp, unpackList_length, Family.inWords, hfi]
  have hin : InOk m 1 q (f + 4) (UInt64.ofNat r) a inp p.inputs := by
    intro i hi
    unfold regW
    dsimp only
    rw [hq12, if_pos (by rw [UInt64.lt_iff_toNat_lt]; simp; omega)]
    simp only [show ((1 : UInt64) == 1) = true from rfl, ite_true]
    have hin2 : (UInt64.ofNat i / 2) = UInt64.ofNat (i / 2) := by apply UInt64.toNat_inj.1; simp; omega
    have hsh : (32 * (UInt64.ofNat i % 2)).toNat = 32 * (i % 2) := by simp; omega
    have hpw := at_pair m hb (fam.ins ++ fam.outs) hpf (f + 4) lf hf4 (i / 2) (by simp; omega) r hr
    rw [List.getElem_append_left (by omega)] at hpw
    rw [hin2]
    unfold Rep
    rw [UInt64.toNat_and, ← UInt64.toNat_toBitVec, shr64 _ _ (by rw [hsh]; omega), hpw, hsh]
    rw [show inp.getD i 0 = _ from unpackList_getD _ i (by simp [Family.inWords]; omega)]
    simp [List.getD_eq_getElem?_getD, Family.inWords, show i / 2 < fam.ins.length by omega, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight]
    rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hopsr := at_arxOps m hb (Or.inl rfl) (1 : UInt64) q (f + 4) (UInt64.ofNat r) a p.inputs (by omega) hq8 hq12
    inp hinl hin p.ops 0 inp (q + 24) _ (by simp [hinl]) (by omega) (fun i _ => rfl)
    (fun k hk => absurd hk (Nat.not_lt_zero _)) (by simpa using hwf) hfit hops
  have hopsr' : arxOps (M m) 1 q (f + 4) (UInt64.ofNat r) a (q + 24) 0 (UInt64.ofNat p.ops.length)
      = if ∀ k, k < p.ops.length → Rep (Src.wit (M m) (a + UInt64.ofNat (0 + k))) ((evalOps inp p.ops).getD (p.inputs + 0 + k) 0)
        then UInt64.ofNat ((q + 24).toNat + (p.ops.flatMap encodeOp).length) else bad := hopsr
  rw [hopsr']
  have hA_iff : (∀ k, k < p.ops.length → Rep (Src.wit (M m) (a + UInt64.ofNat (0 + k)))
      ((evalOps inp p.ops).getD (p.inputs + 0 + k) 0)) ↔ AdvOk m p inp a := by
    simp only [AdvOk, Nat.zero_add, Nat.add_zero]
  by_cases hA : AdvOk m p inp a
  · rw [if_pos (hA_iff.2 hA)]
    have hol := at_len m hops
    simp only [List.length_append, flatMap_u32_len] at hol
    have hX : (UInt64.ofNat ((q + 24).toNat + (p.ops.flatMap encodeOp).length)).toNat
        = (q + 24).toNat + (p.ops.flatMap encodeOp).length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hnb : (UInt64.ofNat ((q + 24).toNat + (p.ops.flatMap encodeOp).length) != bad) = true := by
      rw [bne_iff_ne, ne_eq]; intro e; have := congrArg UInt64.toNat e; rw [hX] at this
      have : bad.toNat = 2 ^ 64 - 1 := rfl; omega
    rw [hnb, Bool.true_and]
    let R := evalOps inp p.ops
    have hR : RegsOk m 1 q (f + 4) (UInt64.ofNat r) a R (p.inputs + p.ops.length) := by
      intro i hi
      by_cases hii : i < p.inputs
      · obtain ⟨t, ht, -⟩ := evalOps_prefix p.ops inp
        have : R.getD i 0 = inp.getD i 0 := by
          show (evalOps inp p.ops).getD i 0 = _; rw [ht, getD_append_lt (by omega)]
        rw [this]; exact hin i hii
      · rw [regW_adv m (1 : UInt64) q (f + 4) (UInt64.ofNat r) a p.inputs i hq12 (by omega) (by omega)]
        have := hA (i - p.inputs) (by omega)
        rwa [show p.inputs + (i - p.inputs) = i by omega] at this
    have houts := (at_split m hops).2 _ hX
    have hres := at_arxOuts1 m hb q (f + 4) (f + 4 + 8 * UInt64.ofNat fam.ins.length) (UInt64.ofNat r) a R
      (p.inputs + p.ops.length) hR p.outputs hq20 (fun x hx => ⟨hout x hx, by have := hout x hx; omega⟩) hn2
      fam.outs.length (by omega) hfo
      (fun k => m.w (portWord r (fam.outs.getD k (0, 0))))
      (fun j hj => by
        rw [portW_shift m (f + 4) (UInt64.ofNat r) fam.ins.length j (by omega)]
        have hpw := at_pair m hb (fam.ins ++ fam.outs) hpf (f + 4) lf hf4 (fam.ins.length + j) (by simp; omega) r hr
        rw [List.getElem_append_right (by omega)] at hpw
        rw [hpw]; congr 2; simp [List.getD_eq_getElem?_getD, show j < fam.outs.length by omega])
      _ lq houts fam.outs.length 0 (by omega)
    erw [hres]
    apply decide_eq_decide.2
    refine Iff.trans ?_ (and_iff_right hA).symm
    unfold arxCoPacked
    dsimp only
    unfold Prog.eval
    have hev : (p.outputs.map fun o => (evalOps inp p.ops).getD o 0).length % 2 = 0 := by simp; omega
    have hlen : ((fam.outWords r).map m.w).length = fam.outs.length := by simp [Family.outWords]
    constructor
    · intro h'
      apply ext_getD 0 _ _ (by rw [hlen, packList_length _ hev]; simp; omega)
      intro k h1
      have hk : k < fam.outs.length := by omega
      rw [packList_getD _ k hev (by simp; omega)]
      have := h' k (Nat.zero_le _) hk
      unfold packAt at this
      rw [if_pos (by omega)] at this
      simp only [Family.outWords, List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
      simp [hk, show 2 * k < p.outputs.length by omega, show 2 * k + 1 < p.outputs.length by omega] at this ⊢
      exact this
    · intro h' k _ hk
      have := congrArg (fun l => l.getD k 0) h'
      rw [packList_getD _ k hev (by simp; omega)] at this
      unfold packAt
      rw [if_pos (by omega)]
      simp only [Family.outWords, List.getD_eq_getElem?_getD, List.getElem?_map] at this
      simp [hk, show 2 * k < p.outputs.length by omega, show 2 * k + 1 < p.outputs.length by omega] at this ⊢
      exact this
  · rw [if_neg (fun h' => hA (hA_iff.1 h'))]
    simp only [bne_self_eq_false, Bool.false_and]
    symm; apply decide_eq_false; exact fun h' => hA h'.1

end model20
