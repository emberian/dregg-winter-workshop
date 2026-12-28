-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryClockRules
import PanZk.Zkvm.SolanaSquaredDirectoryBookSound
import PanZk.Zkvm.SolanaSquaredDirectoryHeader
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound

/-! The dispatched run, including its branch, input words and output spine. -/
namespace PanZk.Zkvm.SolanaSquared.DirectoryClock

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open DirectoryFrame (Wire Frame commitM_bwp resultM_bwp header_bwp)
open DirectoryEditChild
open DirectoryIndex (Canonical d50Zero sameNodeM_bwp zeroNodeM_bwp)
open PanZk.Zkvm.MlDsaBook (wd bwp_sameL vs)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open Closing (meets_of_bwp regionC_id)

set_option autoImplicit false

def readInput (mem : Heap) : Input := fun i => if i < 432 then wd mem 0#64 i else 0#64
def before (x : Input) (config : Dg) : Frame := ⟨blk x 7, blk x 8, blk x 9, config⟩
def after (H : Comp) (x : Input) (config b : Dg) : Frame :=
  { before x config with directory := H b (blk x 11) }
def outs (x : Input) : List Word :=
  [0#64,0#64,0#64] ++ (blk x 0).words ++ [x 8, x 9] ++ (blk x 1).words ++ (blk x 12).words

structure Bound (H : Comp) (Q : Asked) (x : Input) (mem : Heap) (a b pre config : Dg)
    (ret : Word) : Prop where
  terms : config = chain H [blk x 3, blk x 4, blk x 5, blk x 6]
  termsAsked : ChainIn H Q Dg.zero [blk x 3, blk x 4, blk x 5, blk x 6]
  old : pre = (before x config).commit H
  oldAsked : (before x config).AskedIn H Q
  leaf : blk x 7 = H a (blk x 10)
  oldLeafAsked : Q a (blk x 10)
  newLeafAsked : Q b (blk x 11)
  newAsked : (after H x config b).AskedIn H Q
  claimed : blk x 15 = (after H x config b).commit H
  settled : recAt mem (mem ret).1 = (after H x config b).commit H
  outputs : (List.range 17).map (spineWord mem (mem ret).2) = outs x

variable {mem : Heap} {sp : SpongeRel} {C : SRec → Prop} {V : Nat → Word} {g : W .mask}
  {n : Nat} {es : ESt} {H : Comp} {Q : Asked} {P : Permutation}

set_option maxHeartbeats 1200000 in
theorem frameM_bwp {x : Nat → Wire} {a b z pre cfg : DW} {zero : Wire}
    (hs : IsComp H Q sp) (hx : Small x n) (ha : a.Lt n) (hb : b.Lt n) (hz : z.Lt n)
    (hp : pre.Lt n) (hc : cfg.Lt n) (hz0 : zero.id < n)
    (ez : z.v V = Dg.zero) (ez0 : V zero.id = 0#64) :
    SemBWP mem sp C V g true n es (frameM x a b z pre cfg zero) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧ Bound H Q (values V x) mem (a.v V) (b.v V) (pre.v V) (cfg.v V) (V r.id)) := by
  unfold frameM
  refine (chainM_bwp hs _ hz (fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> exact hx.bl _)).step ?_
  intro config _ _ _ ⟨_, bc, ec⟩
  have terms := ec rfl
  rw [ez] at terms
  refine (sameD_bwp bc (hc.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, cc⟩
  have cfgEq := cc rfl
  refine (commitM_bwp hs ((hx.bl 7).mono (by omega)) ((hx.bl 8).mono (by omega))
    ((hx.bl 9).mono (by omega)) (bc.mono (by omega))).step ?_
  intro old _ _ _ ⟨_, bo, eo, qo⟩
  refine (sameD_bwp bo (hp.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, co⟩
  refine (hashD_bwp hs (ha.mono (by omega)) ((hx.bl 10).mono (by omega))).step ?_
  intro dir _ _ _ ⟨_, bd, ed⟩
  refine (sameD_bwp ((hx.bl 7).mono (by omega)) bd).step ?_
  intro _ _ _ _ ⟨_, cd⟩
  refine (hashD_bwp hs (hb.mono (by omega)) ((hx.bl 11).mono (by omega))).step ?_
  intro dir' _ _ _ ⟨_, bd', ed'⟩
  refine (commitM_bwp hs bd' ((hx.bl 8).mono (by omega)) ((hx.bl 9).mono (by omega))
    (bc.mono (by omega))).step ?_
  intro post _ _ _ ⟨_, bp, ep, qp⟩
  refine (sameD_bwp bp ((hx.bl 15).mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, cp⟩
  refine (resultM_bwp (bp.mono (by omega)) ((hx.bl 0).mono (by omega))
    ((hx.bl 1).mono (by omega)) ((hx.bl 12).mono (by omega))
    (Nat.lt_of_lt_of_le (hx 8) (by omega)) (Nat.lt_of_lt_of_le (hx 9) (by omega))
    (by omega) ez0).weaken ?_
  intro _ _ _ _ ⟨_, br, hr, spine⟩
  rw [cfgEq] at eo qo
  rw [cfgEq, (ed' rfl).1] at ep qp
  exact ⟨by omega, br, cfgEq.symm.trans terms.1, terms.2, (co rfl).symm.trans eo, qo,
    (cd rfl).trans (ed rfl).1, (ed rfl).2, (ed' rfl).2, qp, (cp rfl).symm.trans ep, hr.trans ep, spine⟩

def fields (x : Input) := extractStateFields (ws x)

structure Tick (H : Comp) (Q : Asked) (P : Permutation) (x : Input) (mem : Heap)
    (pre cfg : Dg) (ret : Word) : Prop where
  replay : Replay P x
  valid : ValidPreimage397 (ws x)
  top : Canonical (fields x).toprfKey
  wheel : (fields x).wheel = d50Zero
  padding : ws x 39 >>> 8 = 0#64 ∧ ws x 40 = 0#64 ∧ (ws x 41 &&& 0xffffff#64) = 0#64
  window : 0 < (fields x).window.toNat
  drained : (fields x).queueHead = d50Zero
  authority : Authority H Q x (fields x).toprfKey
  metadata : Metadata H Q x (fields x).gapRoot (fields x).recRoot (fields x).nfRoot
  bound : Bound H Q x mem (hash397 P (ws x) (x 65)) (hash397 P (ws x) (x 9)) pre cfg ret

set_option maxHeartbeats 1300000 in
theorem tickM_bwp (hs : IsComp H Q sp) (hp : Book.IsPerm P sp)
    (len : ∀ l, l.length = 25 → (P l).length = 25) (hn : 11 ≤ n) :
    SemBWP mem sp C V g true n es tickM (fun r m _ => n ≤ m ∧ r.id < m ∧
      Tick H Q P (readInput mem) mem ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold tickM
  bstep z ez
  refine (header_bwp 216 z (by omega)).step ?_
  intro data k _ _ ⟨_, small, read⟩
  let x := fun i => if i < 432 then data.toArray[i]?.getD z else z
  have hx : Small x k := by
    intro i
    unfold x
    split
    · cases h : data.toArray[i]? with
      | none => simp; omega
      | some w => exact small w (by simpa using Array.mem_of_getElem? h)
    · omega
  have input : values V x = readInput mem := by
    funext i
    unfold values x readInput
    split
    · rename_i hi
      rw [read i hi, ez]
    · exact ez
  have hw : Small (fun i => x (84+i)) k := fun i => hx _
  refine (replayM_bwp hp len hx (by omega) ez).step ?_
  intro _ _ _ _ ⟨_, rep⟩
  refine (hash397M_bwp hp len (hw.mono (by omega)) (Nat.lt_of_lt_of_le (hx 65) (by omega))
    (by omega) ez).step ?_
  intro a _ _ _ ⟨_, ba, valid, ea⟩
  refine (hash397M_bwp hp len (hw.mono (by omega)) (Nat.lt_of_lt_of_le (hx 9) (by omega))
    (by omega) ez).step ?_
  intro b _ _ _ ⟨_, bb, _, eb⟩
  refine (extractStateFieldsM_bwp (hw.mono (by omega)) (by omega) ez).step ?_
  intro sf _ _ _ ⟨_, bs, eg, _, er, _, wh, eq, _, et, ct, ef, p1, p2, p3, _, _, _, win⟩
  refine zeroNodeM_bwp.step ?_
  intro empty _ _ _ ⟨_, be, ee⟩
  refine (sameNodeM_bwp (bs.2.2.1.mono (by omega)) be).step ?_
  intro _ _ _ _ ⟨_, emptyQ⟩
  refine (authorityM_bwp hs (hx.mono (by omega)) (bs.2.2.2.1.mono (by omega)) (by omega) ez).step ?_
  intro _ _ _ _ ⟨_, auth⟩
  refine (metadataM_bwp hs (hx.mono (by omega)) (bs.mono (by omega)) (by omega) ez).step ?_
  intro _ _ _ _ ⟨_, md⟩
  have vz : (⟨z,z,z,z⟩ : DW).v V = Dg.zero := Dg.ext ez ez ez ez
  refine (frameM_bwp hs (hx.mono (by omega)) (ba.mono (by omega)) (bb.mono (by omega))
    (by dlt) (by dlt) (by dlt) (by omega) vz ez).weaken ?_
  intro _ _ _ _ ⟨_, br, bound⟩
  rw [← input]
  rw [et] at auth ct
  rw [eg, er, ef] at md
  rw [ea, eb] at bound
  exact ⟨by omega, br, rep, valid, ct, wh, ⟨p1,p2,p3⟩, win, eq.symm.trans (emptyQ.trans ee),
    auth, md, bound⟩

def readSeal (mem : Heap) : Input := fun i => if i < 184 then wd mem 0#64 i else 0#64
def ws' (x : Input) : Input := fun i => x (134+i)

structure Sequenced (w w' : Input) : Prop where
  next : extractWord w' 273 = extractWord w 273 + 1#64
  low : w' 34 &&& 0xff#64 = w 34 &&& 0xff#64
  high : w' 35 &&& 0xffffffffffffff00#64 = w 35 &&& 0xffffffffffffff00#64
  early : ∀ i < 34, w' i = w i
  late : ∀ i < 14, w' (36+i) = w (36+i)

/-- What an accepted end of a batch says. -/
structure Sealed (H : Comp) (Q : Asked) (P : Permutation) (x : Input) (mem : Heap)
    (pre cfg : Dg) (ret : Word) : Prop where
  mono : (x 65).toNat ≤ (x 9).toNat
  valid : ValidPreimage397 (ws x)
  validNext : ValidPreimage397 (ws' x)
  sequence : Sequenced (ws x) (ws' x)
  drained : extractNode (ws x) 165 = d50Zero
  metadata : blk x 11 = blk x 10
  bound : Bound H Q x mem (hash397 P (ws x) (x 65)) (hash397 P (ws' x) (x 9)) pre cfg ret

theorem sequenceM_bwp {w w' : Nat → Wire} (hw : Small w n) (hw' : Small w' n) :
    SemBWP mem sp C V g true n es (sequenceM w w') (fun _ m _ =>
      n ≤ m ∧ Sequenced (values V w) (values V w')) := by
  unfold sequenceM
  refine (extractWordM_bwp hw 273).step ?_
  intro old _ _ _ ⟨_, _, eo⟩
  refine (extractWordM_bwp (hw'.mono (by omega)) 273).step ?_
  intro new _ _ _ ⟨_, _, en⟩
  bstep more em
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, one⟩
  bstep low el
  bstep high eh
  have a := hw' 34; have b := hw 34; have c := hw' 35; have d := hw 35
  bstep la ela
  bstep lb elb
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, l⟩
  bstep ha eha
  bstep hb ehb
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, h⟩
  refine (bwp_sameL rfl _ _ (by
    intro u hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact Nat.lt_of_lt_of_le (hw' _) (by omega)) (by
    intro u hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact Nat.lt_of_lt_of_le (hw _) (by omega))).step ?_
  intro _ _ _ _ ⟨_, early⟩
  refine (bwp_sameL rfl _ _ (by
    intro u hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact Nat.lt_of_lt_of_le (hw' _) (by omega)) (by
    intro u hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact Nat.lt_of_lt_of_le (hw _) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, late⟩
  refine ⟨by omega, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have := one rfl
    rw [en, em, eo] at this
    exact this
  · have := l rfl
    rw [ela, elb, el] at this
    exact this
  · have := h rfl
    rw [eha, ehb, eh] at this
    exact this
  · simpa [vs, List.getD_eq_getElem?_getD, hi] using! early i (by simpa using hi) (by simpa using hi)
  · simpa [vs, List.getD_eq_getElem?_getD, hi] using! late i (by simpa using hi) (by simpa using hi)

set_option maxHeartbeats 1300000 in
theorem sealM_bwp (hs : IsComp H Q sp) (hp : Book.IsPerm P sp)
    (len : ∀ l, l.length = 25 → (P l).length = 25) (hn : 11 ≤ n) :
    SemBWP mem sp C V g true n es sealM (fun r m _ => n ≤ m ∧ r.id < m ∧
      Sealed H Q P (readSeal mem) mem ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold sealM
  bstep z ez
  refine (header_bwp 92 z (by omega)).step ?_
  intro data k _ _ ⟨_, small, read⟩
  let x := fun i => if i < 184 then data.toArray[i]?.getD z else z
  have hx : Small x k := by
    intro i
    unfold x
    split
    · cases h : data.toArray[i]? with
      | none => simp; omega
      | some w => exact small w (by simpa using Array.mem_of_getElem? h)
    · omega
  have input : values V x = readSeal mem := by
    funext i
    unfold values x readSeal
    split
    · rename_i hi
      rw [read i hi, ez]
    · exact ez
  have hw : Small (fun i => x (84+i)) k := fun i => hx _
  have hw' : Small (fun i => x (134+i)) k := fun i => hx _
  have o := hx 65; have t := hx 9
  refine (SemBWP.of_semWP (wp_requireLeW o t)).step ?_
  intro _ _ _ _ ⟨_, _, le⟩
  refine (sequenceM_bwp (hw.mono (by omega)) (hw'.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, sequence⟩
  refine (hash397M_bwp hp len (hw.mono (by omega)) (Nat.lt_of_lt_of_le o (by omega)) (by omega) ez).step ?_
  intro a _ _ _ ⟨_, ba, valid, ea⟩
  refine (hash397M_bwp hp len (hw'.mono (by omega)) (Nat.lt_of_lt_of_le t (by omega)) (by omega) ez).step ?_
  intro b _ _ _ ⟨_, bb, valid', eb⟩
  refine (extractNodeM_bwp (hw.mono (by omega)) 165).step ?_
  intro queue _ _ _ ⟨_, bq, eq, _⟩
  refine zeroNodeM_bwp.step ?_
  intro empty _ _ _ ⟨_, be, ee⟩
  refine (sameNodeM_bwp (bq.mono (by omega)) be).step ?_
  intro _ _ _ _ ⟨_, emptyQ⟩
  refine (sameD_bwp ((hx.bl 11).mono (by omega)) ((hx.bl 10).mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, md⟩
  have vz : (⟨z,z,z,z⟩ : DW).v V = Dg.zero := Dg.ext ez ez ez ez
  refine (frameM_bwp hs (hx.mono (by omega)) (ba.mono (by omega)) (bb.mono (by omega))
    (by dlt) (by dlt) (by dlt) (by omega) vz ez).weaken ?_
  intro _ _ _ _ ⟨_, br, bound⟩
  rw [← input]
  rw [ea, eb] at bound
  exact ⟨by omega, br, le rfl, valid, valid', sequence, eq.symm.trans (emptyQ.trans ee), md rfl, bound⟩

/-- The dispatch forwards both roots, with no choice of where the tag is read. -/
def Called (C : SRec → Prop) (mem : Heap) (pre cfg : Dg) (ret : Word) : Prop :=
  ∃ r, C r ∧ r.status = 0#64 ∧ r.ret = ret ∧ dgAt r.carry 0 = pre ∧ dgAt r.carry 4 = cfg ∧
    (((mem 5#64).2 = 0#64 ∧ r.region = 1#64) ∨ ((mem 5#64).2 = 1#64 ∧ r.region = 2#64))

theorem dispatchM_bwp (hn : 11 ≤ n) :
    SemBWP mem sp C V g true n es dispatchM (fun r _ _ =>
      Called C mem ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold dispatchM
  bstep z ez
  bstep one eo
  bstep five ef
  bstep t et
  have tag : V t.2.id = (mem 5#64).2 := by rw [← ef]; exact et.2
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, ht⟩
  bstep callee ec
  refine (bwp_callW (by omega) (by omega) (by omega) (by
    intro w hw
    simp only [dwAt, DW.wires, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega)).weaken ?_
  intro _ _ _ _ ⟨_, _, call, _⟩
  refine ⟨_, call rfl, rfl, rfl, rfl, rfl, ?_⟩
  have le := ht rfl
  rw [eo, tag] at le
  change ((mem 5#64).2 = 0#64 ∧ V callee.id = 1#64) ∨
    ((mem 5#64).2 = 1#64 ∧ V callee.id = 2#64)
  rw [ec, tag, eo]
  have cases' : (mem 5#64).2 = 0#64 ∨ (mem 5#64).2 = 1#64 := by
    change (mem 5#64).2.toNat ≤ 1 at le
    by_cases h : (mem 5#64).2.toNat = 0
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (BitVec.eq_of_toNat_eq (show (mem 5#64).2.toNat = 1 by omega))
  rcases cases' with h | h
  · exact .inl ⟨h, by rw [h]; rfl⟩
  · exact .inr ⟨h, by rw [h]; rfl⟩

private theorem region {r : SRec} {i : Nat} {name : String} {prog : SemM Wire}
    {post : Dg → Dg → Word → Prop}
    (d : BookSem book mem sp r) (st : r.status = 0#64)
    (srcAt : ∀ s ∈ book.srcs, BitVec.ofNat 64 s.regionId = r.region →
      s = SemM.regionC i name 1 8 prog)
    (rule : ∀ (v : Nat → Word) (e : ESt), SemBWP mem sp (BookSem book mem sp) v ⟨10⟩ true 11 e
      prog (fun ret _ _ => post ((dwAt 2).v v) ((dwAt 6).v v) (v ret.id))) :
    post (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  cases d with
  | mk _ calls runs called =>
    obtain ⟨s, m, id, clen, rs, ret, _, status, filt, logOk⟩ := runs
    rw [srcAt s m id] at clen ret status filt logOk
    have log : ∀ qr ∈ (evalSrc (SemM.regionC i name 1 8 prog)
        r.arg0 r.arg1 r.fuelIn r.carry rs).log, EnvLogOk mem sp (BookSem book mem sp) qr :=
      fun qr h => ⟨logOk qr h, fun c hc => called c (by
        rw [← filt]; exact List.mem_filterMap.mpr ⟨qr,h,hc⟩)⟩
    have res := meets_of_bwp (sponge := sp) (K := BookSem book mem sp) (mem := mem)
      (P := fun _ _ cs out => post (dgAt cs 0) (dgAt cs 4) out) i name 1 8 prog
      (fun _ _ cs _ v e _ _ h => by
        have pre : (dwAt 2).v v = dgAt cs 0 :=
          Dg.ext (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))
        have cfg : (dwAt 6).v v = dgAt cs 4 :=
          Dg.ext (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide))
        rw [← pre, ← cfg]
        exact rule v e)
      r.arg0 r.arg1 r.fuelIn r.carry rs clen (status.trans st) log
    rwa [ret] at res

def Run (H : Comp) (Q : Asked) (P : Permutation) (mem : Heap)
    (pre cfg : Dg) (ret : Word) : Prop :=
  ((mem 5#64).2 = 0#64 ∧ Sealed H Q P (readSeal mem) mem pre cfg ret) ∨
  ((mem 5#64).2 = 1#64 ∧ Tick H Q P (readInput mem) mem pre cfg ret)

local macro "identify_clock_region" reg:ident : tactic => `(tactic| (
  intro s hm hi
  simp only [book, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h <;> subst s <;> rw [regionC_id, ($reg)] at hi <;> first | (exfalso; exact absurd hi (by decide)) | rfl))

theorem run (hs : IsComp H Q sp) (hp : Book.IsPerm P sp)
    (len : ∀ l, l.length = 25 → (P l).length = 25) {r : SRec}
    (d : BookSem book mem sp r) (entry : r.region = 0#64) (ok : r.status = 0#64) :
    Run H Q P mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  obtain ⟨c, dc, st, ret, pre, cfg, branch⟩ := region (post := Called (BookSem book mem sp) mem)
    (i := 0) (name := "directory_seal_clock") (prog := dispatchM) d ok
    (by identify_clock_region entry) (fun _ _ => dispatchM_bwp (by decide))
  rw [← ret, ← pre, ← cfg]
  rcases branch with ⟨tag, id⟩ | ⟨tag, id⟩
  · refine .inl ⟨tag, ?_⟩
    exact region (i := 1) (name := "directory_seal") (prog := sealM)
      dc st (by identify_clock_region id)
      (fun _ _ => (sealM_bwp hs hp len (Nat.le_refl 11)).weaken fun _ _ _ _ h => h.2.2)
  · refine .inr ⟨tag, ?_⟩
    exact region (i := 2) (name := "directory_clock") (prog := tickM) dc st
      (by identify_clock_region id)
      (fun _ _ => (tickM_bwp hs hp len (Nat.le_refl 11)).weaken fun _ _ _ _ h => h.2.2)

/-- Both kinds of sponge rows come from the same trace, with their actual domain. -/
theorem run_real {r : SRec} (real : ∀ io, sp io → realSponge 12 0x1f io)
    (d : BookSem book mem sp r) (entry : r.region = 0#64) (ok : r.status = 0#64) :
    Run (DirectoryFrame.rowComp 0x1f) (DirectoryFrame.rowQueries sp) (keccakPerm 12)
      mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret :=
  run (DirectoryFrame.compression_of_rows real)
    (fun a b ha hb h => isPerm_real 12 0x1f a b ha hb (real _ h))
    (by intros; simp [keccakPerm]) d entry ok

#assert_std_axioms frameM_bwp tickM_bwp sequenceM_bwp sealM_bwp dispatchM_bwp run run_real
end PanZk.Zkvm.SolanaSquared.DirectoryClock
