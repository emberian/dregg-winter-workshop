-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredGiftDelivery
import PanZk.Zkvm.SolanaSquaredGiftLegSound
import PanZk.Zkvm.SolanaSquaredNoteBoxSound
import PanZk.Zkvm.SolanaSquaredBook.Pays

/-! Soundness of the paired delivery book. Its entire input is read
from the original arena. The helper returns the unchanged notes address,
zero gains, the exact ordered transaction and the required credit. -/
namespace PanZk.Zkvm.SolanaSquared.GiftDelivery

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open Book Fold
open DirectoryFrame (Wire header_bwp headerBlock_eq headerBlock)
open GiftLeg (Laid noteOf noteM_bwp shieldSalt shieldSaltM_bwp twoLegsM_bwp)
open PanZk.Zkvm.MlDsaBook (wd)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {sp : SpongeRel}

def tx (H : Comp) (salt directory helper notes : Dg) : Dg :=
  chain H [H salt Dg.zero, directory, helper, notes]

structure TxIn (H : Comp) (Q : Asked) (salt directory helper notes : Dg) : Prop where
  first : Q salt Dg.zero
  all : ChainIn H Q Dg.zero [H salt Dg.zero, directory, helper, notes]

theorem TxIn.opens (nb : ¬ Book.Broken H Q) {salt directory helper notes s : Dg}
    (q : TxIn H Q salt directory helper notes) {xs : List Crossing} {ks : List Dg}
    (eq : tx H salt directory helper notes = chain H (H s (owed H xs) :: ks))
    (qs : Q s (owed H xs)) (qo : OwedIn H Q xs)
    (qk : ChainIn H Q Dg.zero (H s (owed H xs) :: ks)) :
    s = salt ∧ xs = [] ∧ ks = [directory, helper, notes] := by
  obtain ⟨first, keys⟩ := List.cons.inj (chain_eq nb qk q.all eq.symm)
  obtain ⟨saltEq, exits⟩ := block_inj nb qs q.first first
  exact ⟨saltEq, owed_inj nb qo (m := []) trivial exits, keys⟩

def helperNote (P : Permutation) (mem : Heap) : Dg :=
  noteOf P (mem 5#64).2 (headerBlock mem 0#64 3) (mem 8#64).1 (mem 8#64).2 (mem 9#64).1

def helperSalt (P : Permutation) (mem : Heap) : Dg :=
  shieldSalt P (helperNote P mem) (mem 5#64).1

def helperTx (H : Comp) (P : Permutation) (mem : Heap) (directory notes : Dg) : Dg :=
  tx H (helperSalt P mem) directory (headerBlock mem 0#64 0) notes

structure Delivery (H : Comp) (Q : Asked) (P : Permutation) (mem : Heap)
    (notes directory : Dg) (ret : Word) : Prop where
  pad : (mem 9#64).2 = 0#64
  pos : 0 < (mem 5#64).2.toNat
  small : (mem 5#64).2.toNat < lim
  asked : TxIn H Q (helperSalt P mem) directory (headerBlock mem 0#64 0) notes
  unchanged : recAt mem (mem ret).1 = notes
  outs : (List.range 22).map (spineWord mem (mem ret).2) =
    [0#64, 0#64, 0#64] ++ (helperTx H P mem directory notes).words ++
      [(mem 4#64).1, (mem 4#64).2] ++ (headerBlock mem 0#64 0).words ++
      (headerBlock mem 0#64 1).words ++ notes.words ++ [(mem 5#64).2]

section
variable {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {x : Laid}

theorem positiveM_bwp {zero value : Wire} (hz : zero.id < n) (hv : value.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sp C V g true n es (positiveM zero value) (fun _ m _ =>
      n ≤ m ∧ 0 < (V value.id).toNat ∧ (V value.id).toNat < lim) := by
  unfold positiveM
  refine (SemBWP.of_semWP (wp_requireLtW hz hv)).step ?_
  intro _ _ _ _ ⟨l₁, _, pos⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro bound _ _ _ ⟨l₂, hb, _, eb⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) hb)).weaken ?_
  intro _ _ _ _ ⟨l₃, _, small⟩
  have a := pos rfl
  have b := small rfl
  rw [z] at a
  rw [eb] at b
  exact ⟨by omega, a, b⟩

theorem txM_bwp (hs : IsComp H Q sp) (hx : x.Ok V n) {salt directory helper notes : DW}
    (h₀ : salt.Lt n) (h₁ : directory.Lt n) (h₂ : helper.Lt n) (h₃ : notes.Lt n) :
    SemBWP mem sp C V g true n es (txM x.z salt directory helper notes) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.v V = tx H (salt.v V) (directory.v V) (helper.v V) (notes.v V) ∧
      TxIn H Q (salt.v V) (directory.v V) (helper.v V) (notes.v V)) := by
  unfold txM
  refine (twoLegsM_bwp hs hx h₀ h₁ h₂).step ?_
  intro a _ _ _ ⟨l, ha, ea, q₀, q₁, q₂, q₃⟩
  refine (hashD_bwp hs ha (h₃.mono l)).weaken ?_
  intro o _ _ _ ⟨_, ho, e⟩
  obtain ⟨eo, qo⟩ := e rfl
  rw [ea] at eo qo
  exact ⟨by omega, ho, eo, q₀, q₁, q₂, q₃, qo, trivial⟩

private theorem readHelperM_bwp :
    SemBWP mem sp C V g true n es readHelperM (fun o m _ =>
      n ≤ m ∧ o.Ok V m ∧ ∀ i < 20, V (o.w i).id = wd mem 0#64 i) := by
  unfold readHelperM
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro zero _ _ _ ⟨_, hz, _, z⟩
  refine (header_bwp 10 zero hz).step ?_
  intro ws m _ _ ⟨l, hw, read⟩
  rw [z] at read
  refine .pure fun _ _ _ => ⟨by omega, ⟨Nat.lt_of_lt_of_le hz l, fun i => ?_, z⟩, read⟩
  change (ws.toArray[i]?.getD zero).id < m
  rw [show ws.toArray[i]? = ws[i]? by simp]
  cases h : ws[i]? with
  | none => exact Nat.lt_of_lt_of_le hz l
  | some w => exact hw w (List.mem_of_getElem? h)

theorem helperM_bwp (hs : IsComp H Q sp) (hp : Book.IsPerm P sp)
    (len : ∀ l, l.length = 25 → (P l).length = 25) (hn : 11 ≤ n) :
    SemBWP mem sp C V g true n es helperM (fun r _ _ =>
      Delivery H Q P mem ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold helperM
  refine readHelperM_bwp.step ?_
  intro x m _ _ ⟨l, hx, read⟩
  have blk : ∀ i, 4*i+3 < 20 → (x.b i).v V = headerBlock mem 0#64 i :=
    headerBlock_eq (w := x.w) read
  unfold deliverM
  refine (SemBWP.of_semWP (wp_requireEqW (hx.w 19) hx.zero)).step ?_
  intro _ n₁ _ _ ⟨l₁, _, epad⟩
  have h₁ := hx.mono (Nat.le_of_lt l₁)
  refine (positiveM_bwp h₁.zero (h₁.w 11) hx.is0).step ?_
  intro _ n₂ _ _ ⟨l₂, pos, small⟩
  have h₂ := h₁.mono l₂
  refine (noteM_bwp hp (h₂.w 11) (h₂.b 3) (h₂.w 16) (h₂.w 17) (h₂.w 18) h₂.zero hx.is0).step ?_
  intro note n₃ _ _ ⟨l₃, hnote, enote⟩
  have h₃ := h₂.mono l₃
  refine (shieldSaltM_bwp hp len hnote (h₃.w 10) h₃.zero hx.is0).step ?_
  intro salt n₄ _ _ ⟨l₄, hsalt, esalt⟩
  have h₄ := h₃.mono l₄
  have pre : (dwAt 2).Lt n₄ := by constructor <;> simp only [dwAt] <;> omega
  have terms : (dwAt 6).Lt n₄ := by constructor <;> simp only [dwAt] <;> omega
  refine (txM_bwp hs h₄ hsalt terms (h₄.b 0) pre).step ?_
  intro out n₅ _ _ ⟨l₅, hout, eout, qt⟩
  have h₅ := h₄.mono l₅
  refine (NoteBox.resultM_bwp (pre.mono l₅) h₅.zero hout (h₅.b 0) (h₅.b 1) (pre.mono l₅)
    (h₅.w 11) (h₅.w 8) (h₅.w 9) h₅.zero hx.is0).weaken ?_
  intro r _ _ _ ⟨_, _, same, outs⟩
  have pad := epad rfl
  rw [read 19 (by decide), hx.is0] at pad
  rw [read 11 (by decide)] at pos small
  rw [read 11 (by decide), blk 3 (by decide), read 16 (by decide), read 17 (by decide), read 18 (by decide)] at enote
  rw [enote, read 10 (by decide)] at esalt
  rw [esalt, blk 0 (by decide)] at eout qt
  rw [hx.is0, eout, read 8 (by decide), read 9 (by decide), blk 0 (by decide), blk 1 (by decide), read 11 (by decide)] at outs
  exact ⟨pad, pos, small, qt, same, outs⟩

end

/-- Single-region entry with four pre-state and four argument words. -/
theorem single_run {name : String} {body : SemM Wire} {post : Dg → Dg → Word → Prop}
    {r : SRec} (run : BookSem (single name body) mem sp r) (ok : r.status = 0#64)
    (proof : ∀ (V : Nat → Word) (es : ESt), SemBWP mem sp (BookSem (single name body) mem sp)
      V ⟨10⟩ true 11 es body (fun o _ _ => post ((dwAt 2).v V) ((dwAt 6).v V) (V o.id))) :
    post (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  cases run with
  | mk _ calls runs called =>
    obtain ⟨src, m, _, clen, rs, ret, _, status, filt, logOk⟩ := runs
    have e : src = SemM.regionC 0 name 1 8 body := List.mem_singleton.mp m
    subst e
    have log : ∀ qr ∈ (evalSrc (SemM.regionC 0 name 1 8 body) r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sp (BookSem (single name body) mem sp) qr := fun qr h =>
      ⟨logOk qr h, fun c hc => called c (by rw [← filt]; exact List.mem_filterMap.mpr ⟨qr, h, hc⟩)⟩
    have res := Closing.meets_of_bwp (sponge := sp) (K := BookSem (single name body) mem sp)
      (mem := mem) (P := fun _ _ cs => post (dgAt cs 0) (dgAt cs 4)) 0 name 1 8 body
      (fun _ _ cs _ V es _ _ hvc => by
        have pre : (dwAt 2).v V = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have cfg : (dwAt 6).v V = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        rw [← pre, ← cfg]
        exact proof V es)
      r.arg0 r.arg1 r.fuelIn r.carry rs clen (status.trans ok) log
    rwa [ret] at res

theorem helper_run (hs : IsComp H Q sp) (hp : Book.IsPerm P sp)
    (len : ∀ l, l.length = 25 → (P l).length = 25) {r : SRec}
    (run : BookSem helperBook mem sp r) (ok : r.status = 0#64) :
    Delivery H Q P mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret :=
  single_run (post := Delivery H Q P mem) run ok fun _ _ => helperM_bwp hs hp len (Nat.le_refl _)

#assert_std_axioms TxIn.opens helper_run

end PanZk.Zkvm.SolanaSquared.GiftDelivery
