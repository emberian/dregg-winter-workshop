
section model19
open Dsig.Compiler.Arx Dsig.Compiler.SlabCall
variable (m : Model) (hb : m.bytes.length < 2 ^ 64 - 1)
include hb

/-- A program within the format: counts within a `u32`, its ops and outputs well formed. -/
def ProgFits {w : Nat} (p : Prog w) : Prop :=
  (w = 32 ∨ w = 64) ∧ p.WF ∧ (∀ op ∈ p.ops, OpFits op) ∧ p.inputs + p.ops.length < 2 ^ 32 ∧ p.outputs.length < 2 ^ 32

/-- The advice of an instance at `a` is the registers its ops write. -/
def AdvOk {w : Nat} (p : Prog w) (inp : List (BitVec w)) (a : UInt64) : Prop :=
  ∀ k, k < p.ops.length → Rep (Src.wit (M m) (a + UInt64.ofNat k)) ((evalOps inp p.ops).getD (p.inputs + k) 0)

omit hb in
theorem portW_shift (fo r : UInt64) (ni k : Nat) (hk : 8 * (ni + k) < 2 ^ 64) :
    portW (M m) (fo + 8 * UInt64.ofNat ni) r (UInt64.ofNat k) = portW (M m) fo r (UInt64.ofNat (ni + k)) := by
  unfold portW
  have e : fo + 8 * UInt64.ofNat ni + 8 * UInt64.ofNat k = fo + 8 * UInt64.ofNat (ni + k) := by
    apply UInt64.toNat_inj.1
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
    simp; omega
  rw [e]

open Classical in
/-- **One instance of an `arx` family**: its check passes exactly when its advice is the
registers the program writes and its outputs are `arxCo`'s relation of its inputs. -/
theorem at_arxInst0 {w : Nat} (p : Prog w) (hp : ProgFits p) (q : UInt64) (lq : List UInt8)
    (hq : At m q ((encode p).data.toList ++ lq)) (fam : Family) (hfi : fam.ins.length = p.inputs)
    (hfo : fam.outs.length = p.outputs.length) (hpf : ∀ x ∈ fam.ins ++ fam.outs, x.1 < 2 ^ 32 ∧ x.2 < 2 ^ 32)
    (f : UInt64) (lf : List UInt8) (hf : At m f (famBytes fam ++ lf)) (r : Nat) (hr : r < 2 ^ 32) (a : UInt64) :
    (arxOps (M m) 0 q (f + 4) (UInt64.ofNat r) a (q + 24) 0 (UInt64.ofNat p.ops.length) != bad
      && arxOuts (M m) 0 q (f + 4) (f + 4 + 8 * UInt64.ofNat p.inputs) (UInt64.ofNat r) a
        (arxOps (M m) 0 q (f + 4) (UInt64.ofNat r) a (q + 24) 0 (UInt64.ofNat p.ops.length)) 0
        (UInt64.ofNat p.outputs.length))
      = decide (AdvOk m p ((((fam.inWords r).map m.w).map (·.setWidth w))) a
          ∧ (arxCo w p).Rel ((fam.inWords r).map m.w) ((fam.outWords r).map m.w)) := by
  obtain ⟨hw, ⟨hwf, hout⟩, hfit, hn1, hn2⟩ := hp
  have hw32 : w < 2 ^ 32 := by rcases hw with rfl | rfl <;> omega
  obtain ⟨hq8, hq12, hq16, hq20, hops⟩ := at_prog m hb p hw32 (by omega) (by omega) hn2 q lq hq
  have hfl := at_len m hf
  unfold famBytes at hf hfl
  simp only [List.length_append, len_u32, flatMap_pair_len] at hfl
  have hf4 := (at_split m (l1 := u32Bytes fam.count) hf).2 (f + 4) (by rw [UInt64.toNat_add]; simp; omega)
  let inp := ((fam.inWords r).map m.w).map (·.setWidth w)
  have hinl : inp.length = p.inputs := by simp [inp, Family.inWords, hfi]
  have hin : InOk m 0 q (f + 4) (UInt64.ofNat r) a inp p.inputs := by
    intro i hi
    unfold regW
    dsimp only
    rw [hq12, if_pos (by rw [UInt64.lt_iff_toNat_lt]; simp; omega), hq8]
    simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
    have hpw := at_pair m hb (fam.ins ++ fam.outs) hpf (f + 4) lf hf4 i (by simp; omega) r hr
    rw [List.getElem_append_left (by omega)] at hpw
    unfold Rep
    rw [and_wmask w hw, ← UInt64.toNat_toBitVec, hpw]
    simp [inp, Family.inWords, List.getD_eq_getElem?_getD, hfi, hi, BitVec.toNat_setWidth]
  have hopsr := at_arxOps m hb hw (0 : UInt64) q (f + 4) (UInt64.ofNat r) a p.inputs (by omega) hq8 hq12 inp hinl hin
    p.ops 0 inp (q + 24) _ (by simp [hinl]) (by omega) (fun i _ => rfl) (fun k hk => absurd hk (Nat.not_lt_zero _))
    (by simpa using hwf) hfit hops
  have hopsr' : arxOps (M m) 0 q (f + 4) (UInt64.ofNat r) a (q + 24) 0 (UInt64.ofNat p.ops.length)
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
    have hRl : R.length = p.inputs + p.ops.length := by simp [R, evalOps_length, hinl]
    have hR : RegsOk m 0 q (f + 4) (UInt64.ofNat r) a R (p.inputs + p.ops.length) := by
      intro i hi
      by_cases hii : i < p.inputs
      · obtain ⟨t, ht, -⟩ := evalOps_prefix p.ops inp
        have : R.getD i 0 = inp.getD i 0 := by
          show (evalOps inp p.ops).getD i 0 = _; rw [ht, getD_append_lt (by omega)]
        rw [this]; exact hin i hii
      · rw [regW_adv m (0 : UInt64) q (f + 4) (UInt64.ofNat r) a p.inputs i hq12 (by omega) (by omega)]
        have := hA (i - p.inputs) (by omega)
        rwa [show p.inputs + (i - p.inputs) = i by omega] at this
    have houts := (at_split m hops).2 _ hX
    have hres := at_arxOuts0 m hb hw q (f + 4) (f + 4 + 8 * UInt64.ofNat p.inputs) (UInt64.ofNat r) a R
      (p.inputs + p.ops.length) hR hq8 p.outputs (fun x hx => ⟨hout x hx, by have := hout x hx; omega⟩) hn2
      (fun k => m.w (portWord r (fam.outs.getD k (0, 0))))
      (fun j hj => by
        rw [portW_shift m (f + 4) (UInt64.ofNat r) p.inputs j (by rw [hfi, hfo] at hfl; omega)]
        have hpw := at_pair m hb (fam.ins ++ fam.outs) hpf (f + 4) lf hf4 (p.inputs + j) (by simp; omega) r hr
        rw [List.getElem_append_right (by omega)] at hpw
        rw [hpw]; congr 2; simp [List.getD_eq_getElem?_getD, hfi, show j < fam.outs.length by omega])
      _ lq houts p.outputs.length 0 (by omega)
    rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl] at hres
    erw [hres]
    apply decide_eq_decide.2
    refine Iff.trans ?_ (and_iff_right hA).symm
    unfold arxCo
    dsimp only
    rw [show ((fam.inWords r).map m.w).map (·.setWidth w) = inp from rfl]
    unfold Prog.eval
    constructor
    · intro h'
      apply List.ext_getElem (by simp [Family.outWords, hfo])
      intro k h1 h2
      simp only [List.getElem_map, Family.outWords]
      have := h' k (Nat.zero_le _) (by simp at h2; omega)
      rw [← this]; simp [List.getD_eq_getElem?_getD, show k < fam.outs.length by simp [Family.outWords] at h1; omega]
    · intro h' k _ hk
      have := congrArg (fun l => l.getD k 0) h'
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Family.outWords] at this
      simp [List.getD_eq_getElem?_getD, show k < fam.outs.length by omega, hk] at this ⊢
      exact this
  · rw [if_neg (fun h' => hA (hA_iff.1 h'))]
    simp only [bne_self_eq_false, Bool.false_and]
    symm; apply decide_eq_false; exact fun h' => hA h'.1

end model19
