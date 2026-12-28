-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredGiftDeliverySound

/-! The two opt-in exits close an approved or open leaf, respectively.
The hash queries of the derived home and all three keys are retained
for the closing proof. -/
namespace PanZk.Zkvm.SolanaSquared.GiftDelivery

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open Book Fold GiftBoard
open DirectoryFrame (Wire headerBlock)
open GiftLeg (Laid Account Opened Place accountAt termsAt placeAt payeeAt targetAt actAt noteAt
  layM_bwp openM_bwp termsM_bwp ofValueM_bwp climbM_bwp tellM_bwp accountM_bwp chain0_bwp
  shieldSalt shieldSaltM_bwp)
open Closing (pairedKey pairedHead provenBlocks)

set_option autoImplicit false
variable {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {sp : SpongeRel}

def vk (H : Comp) (pin directory : Dg) : Dg := pairedKey H (chain H [pin]) directory 0#64

def home (H : Comp) (pin directory notes : Dg) : Dg :=
  chain H (homeOf false (vk H pin directory) Dg.zero notes 0#64)

structure HomeIn (H : Comp) (Q : Asked) (pin directory notes : Dg) : Prop where
  names : ChainIn H Q Dg.zero [pin]
  key : ChainIn H Q (pairedHead 0#64) (provenBlocks (chain H [pin]) directory)
  address : ChainIn H Q Dg.zero (homeOf false (vk H pin directory) Dg.zero notes 0#64)

def Payment.kind : Payment → GiftLeg.Kind
  | .graduate => .graduate
  | .refund => .refund

def Payment.due (k : Payment) (H : Comp) (Q : Asked) (t : Terms) (slot : Word) : Prop :=
  match k with
  | .graduate => (∃ seed, t.lock = H seed t.id ∧ Q seed t.id) ∨ t.expires.toNat ≤ slot.toNat
  | .refund => t.expires.toNat ≤ slot.toNat

def Payment.memo (k : Payment) (mem : Heap) : Dg :=
  match k with
  | .graduate => (payeeAt mem).memo
  | .refund => (termsAt mem).backMemo

def saltAt (P : Permutation) (mem : Heap) (k : Payment) : Dg :=
  shieldSalt P (targetAt mem k.kind) (placeAt mem).nonce

def homeAt (H : Comp) (pin : Dg) (mem : Heap) : Dg :=
  home H pin (placeAt mem).key (termsAt mem).notes

structure PaymentRun (H : Comp) (Q : Asked) (P : Permutation) (mem : Heap)
    (pin : Dg) (k : Payment) (pre config : Dg) (ret : Word) (root : Dg) (held : Word) : Prop where
  before : pre = (accountAt mem config).commit H
  after : recAt mem (mem ret).1 =
    ({ accountAt mem config with root := root, held := held } : GiftLeg.Account).commit H
  asked : (accountAt mem config).AskedIn H Q
  asked' : ({ accountAt mem config with root := root, held := held } : GiftLeg.Account).AskedIn H Q
  blocks : ChainIn H Q Dg.zero (termsAt mem).blocks
  found : ChainIn H Q Dg.zero ((actAt mem k.kind).before H)
  closed : ChainIn H Q Dg.zero (closedBlocks H (termsAt mem))
  path : ∃ l : List Dg, l.length = 64 ∧
    Path H Q l (slotOf H (termsAt mem).id) (chain H ((actAt mem k.kind).before H)) (accountAt mem config).root ∧
    Path H Q l (slotOf H (termsAt mem).id) (closedLeaf H (termsAt mem)) root
  due : k.due H Q (termsAt mem) (placeAt mem).slot
  pos : 0 < (termsAt mem).value.toNat
  small : (termsAt mem).value.toNat < lim
  enough : (termsAt mem).value.toNat ≤ (accountAt mem config).held.toNat
  debit : held = (accountAt mem config).held - (termsAt mem).value
  opening : targetAt mem k.kind = noteAt P mem
  receiver : HomeIn H Q pin (placeAt mem).key (termsAt mem).notes
  queries : TxIn H Q (saltAt P mem k) (placeAt mem).key (homeAt H pin mem) (termsAt mem).notes
  transaction : (placeAt mem).tx =
    tx H (saltAt P mem k) (placeAt mem).key (homeAt H pin mem) (termsAt mem).notes
  outs : (List.range 17).map (spineWord mem (mem ret).2) =
    [0#64, 0#64 - (termsAt mem).value, 0#64] ++ (placeAt mem).tx.words ++
      [(placeAt mem).nonce, (placeAt mem).slot] ++ (placeAt mem).key.words ++ (placeAt mem).inst.words

def Paid (H : Comp) (Q : Asked) (P : Permutation) (mem : Heap)
    (pin : Dg) (k : Payment) (pre config : Dg) (ret : Word) : Prop :=
  ∃ root held, PaymentRun H Q P mem pin k pre config ret root held

section
variable {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {x : Laid}

private theorem literalM_bwp (d : Dg) :
    SemBWP mem sp C V g true n es (literalM d) (fun o m _ => n ≤ m ∧ o.Lt m ∧ o.v V = d) := by
  unfold literalM
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro a _ _ _ ⟨_, ha, _, ea⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro b _ _ _ ⟨_, hb, _, eb⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c _ _ _ ⟨_, hc, _, ec⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro e _ _ _ ⟨_, he, _, ee⟩
  exact .pure fun _ _ _ => ⟨by omega, ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, he⟩,
    Dg.ext ea eb ec ee⟩

theorem homeM_bwp (hs : IsComp H Q sp) (pin : Dg) (hx : x.Ok V n) :
    SemBWP mem sp C V g true n es (homeM pin x) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      o.v V = home H pin ((x.b 1).v V) ((x.b 24).v V) ∧ HomeIn H Q pin ((x.b 1).v V) ((x.b 24).v V)) := by
  unfold homeM
  refine (literalM_bwp pin).step ?_
  intro shape _ _ _ ⟨l₀, hs', ep⟩
  refine (hashD_bwp hs (hx.z.mono l₀) hs').step ?_
  intro names _ _ _ ⟨_, hn, en⟩
  obtain ⟨en, qn⟩ := en rfl
  rw [hx.zv, ep] at en qn
  refine (literalM_bwp _).step ?_
  intro head _ _ _ ⟨_, hh, eh⟩
  refine (literalM_bwp _).step ?_
  intro tail m _ _ ⟨_, ht, et⟩
  refine (chainM_bwp hs ([names, x.b 1] ++ List.replicate keyDepth tail) (hh.mono (by omega)) ?_).step ?_
  · refine List.forall_mem_append.2 ⟨?_, fun y hy => ?_⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hn.mono (by omega)
      · exact (hx.b _).mono (by omega)
    · rw [List.eq_of_mem_replicate hy]
      exact ht
  intro key _ _ _ ⟨_, hk, ek⟩
  have ek := ek rfl
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, eh, et, en] at ek
  have ev : key.v V = vk H pin ((x.b 1).v V) := ek.1
  refine (literalM_bwp _).step ?_
  intro tag k _ _ ⟨l, htag, etag⟩
  refine (chain0_bwp hs (hx.mono (by omega : n ≤ k)) [key, x.z, x.b 24, tag] ?_).weaken ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hk.mono l
    · exact hx.z.mono (by omega)
    · exact (hx.b _).mono (by omega)
    · exact htag
  intro o _ _ _ ⟨_, ho, eo, qo⟩
  simp only [List.map_cons, List.map_nil, ev, hx.zv, etag] at eo qo
  exact ⟨by omega, ho, eo, ⟨qn, trivial⟩, ek.2, qo⟩

private theorem payM_bwp (hs : IsComp H Q sp) (hp : Book.IsPerm P sp)
    (len : ∀ l, l.length = 25 → (P l).length = 25) (pin : Dg) (k : Payment)
    (hx : x.Ok V n) (read : x.Read mem V) {config terms prior note : DW}
    (hc : config.Lt n) (ht : terms.Lt n) (h₀ : prior.Lt n) (hw : note.Lt n)
    (ec : config.v V = (dwAt 6).v V) (op : Opened H Q x V ((dwAt 6).v V) ((dwAt 2).v V))
    (et : terms.v V = (x.terms V).commit H) (qt : ChainIn H Q Dg.zero (x.terms V).blocks)
    (e₀ : prior.v V = chain H ((actAt mem k.kind).before H))
    (q₀ : ChainIn H Q Dg.zero ((actAt mem k.kind).before H))
    (atNote : note.v V = targetAt mem k.kind) (due : k.due H Q (x.terms V) (x.place V).slot) :
    SemBWP mem sp C V g true n es (payM pin x config terms prior note) (fun r _ _ =>
      Paid H Q P mem pin k ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold payM
  refine (positiveM_bwp hx.zero (hx.w 108) hx.is0).step ?_
  intro _ n₀ _ _ ⟨l₀, pos, small⟩
  have hx₀ := hx.mono l₀
  refine (SemBWP.of_semWP (wp_requireLeW (hx₀.w 108) (hx₀.w 69))).step ?_
  intro _ n₁ _ _ ⟨l₁, _, le⟩
  refine (ofValueM_bwp hp (hx.mono (by omega)) read (hw.mono (by omega))).step ?_
  intro _ n₁' _ _ ⟨l₁', _, original⟩
  have hx₁ := hx.mono (show n ≤ n₁' by omega)
  refine (shieldSaltM_bwp hp len (hw.mono (by omega)) (hx₁.w 8) hx₁.zero hx.is0).step ?_
  intro salt n₂ _ _ ⟨l₂, hsalt, esalt⟩
  refine (homeM_bwp hs pin (hx₁.mono l₂)).step ?_
  intro helper m _ _ ⟨lh, hh, eh, qh⟩
  have hm := hx.mono (show n ≤ m by omega)
  refine (txM_bwp hs hm (hsalt.mono lh) (hm.b 1) hh (hm.b 24)).step ?_
  intro out n₃ _ _ ⟨l₃, htx, etx, qtx⟩
  refine (sameD_bwp htx ((hm.b 0).mono l₃)).step ?_
  intro _ n₄ _ _ ⟨l₄, stx⟩
  have hx₄ := hx.mono (show n ≤ n₄ by omega)
  refine (chain0_bwp hs hx₄ [terms, terms] ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hy
    exact hy ▸ ht.mono (by omega)
  intro next n₅ _ _ ⟨l₅, hnext, enext, qnext⟩
  have two : [terms, terms].map (DW.v V) = closedBlocks H (x.terms V) := by simp [closedBlocks, et]
  rw [two] at enext qnext
  have hx₅ := hx₄.mono l₅
  refine (climbM_bwp hs hx₅ (h₀.mono (by omega)) hnext).step ?_
  intro root n₆ _ _ ⟨l₆, hroot, path, plen, p, q⟩
  have hx₆ := hx₅.mono l₆
  refine (SemBWP.of_semWP (wp_subW (hx₆.w 69) (hx₆.w 108))).step ?_
  intro held n₇ _ _ ⟨l₇, hheld, _, eheld⟩
  have hx₇ := hx₆.mono (Nat.le_of_lt l₇)
  refine (SemBWP.of_semWP (wp_subW hx₇.zero (hx₇.w 108))).step ?_
  intro gn n₈ _ _ ⟨l₈, hgn, _, egn⟩
  have hx₈ := hx₇.mono (Nat.le_of_lt l₈)
  refine (accountM_bwp hs hx₈ (hc.mono (by omega)) (hroot.mono (by omega))
    (Nat.lt_of_lt_of_le hheld (Nat.le_of_lt l₈))).step ?_
  intro post n₉ _ _ ⟨l₉, hpost, epost, qpost⟩
  refine (tellM_bwp (hx₈.mono l₉) hpost (Nat.lt_of_lt_of_le hgn l₉)).weaken ?_
  intro r _ _ _ ⟨_, _, after, outs⟩
  rw [ec] at epost qpost
  rw [hx.is0] at egn
  rw [egn] at outs
  rw [e₀] at p
  rw [enext] at q
  rw [esalt, atNote, eh] at etx qtx
  refine ⟨root.v V, V held.id, op.pre.trans (congrArg (fun a : GiftLeg.Account => a.commit H) (read.account _)),
    ?_, ?_, ?_, ?_, q₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, atNote.symm.trans original, ?_, ?_, ?_, ?_⟩
  · rw [← read.account]; exact after.trans epost
  · rw [← read.account]; exact op.asked
  · rw [← read.account]; exact qpost
  · rw [← read.terms]; exact qt
  · rw [← read.terms]; exact qnext
  · rw [← read.terms, ← read.account]; exact ⟨path, plen, p, q⟩
  · rw [← read.terms, ← read.place]; exact due
  · rw [← read.terms]; exact pos
  · rw [← read.terms]; exact small
  · rw [← read.terms, ← read.account]; exact le rfl
  · rw [← read.terms, ← read.account]; exact eheld
  · rw [← read.terms, ← read.place]; exact qh
  · unfold homeAt saltAt
    rw [← read.terms, ← read.place]; exact qtx
  · unfold homeAt saltAt
    rw [← read.terms, ← read.place]; exact (stx rfl).symm.trans etx
  · rw [← read.terms, ← read.place]; exact outs

theorem paymentM_bwp (hs : IsComp H Q sp) (hp : Book.IsPerm P sp)
    (len : ∀ l, l.length = 25 → (P l).length = 25) (pin : Dg) (k : Payment) (hn : 11 ≤ n) :
    SemBWP mem sp C V g true n es (paymentM pin k) (fun r _ _ =>
      Paid H Q P mem pin k ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold paymentM
  refine layM_bwp.step ?_
  intro x m _ _ ⟨l, hx, read⟩
  refine (openM_bwp hs hx (by omega)).step ?_
  intro config n₁ _ _ ⟨l₁, hc, ec, op⟩
  refine (termsM_bwp hs (hx.mono l₁)).step ?_
  intro terms n₂ _ _ ⟨l₂, ht, et, qt⟩
  have hx₂ := hx.mono (show m ≤ n₂ by omega)
  cases k with
  | graduate =>
    refine (hashD_bwp hs (hx₂.b 31) (hx₂.b 20)).step ?_
    intro key n₃ _ _ ⟨l₃, hk, ek⟩
    obtain ⟨ek, qk⟩ := ek rfl
    refine (eqD_bwp hk ((hx₂.b 23).mono l₃)).step ?_
    intro opens m₁ _ _ ⟨k₁, hopens, eopens⟩
    refine (SemBWP.of_semWP (wp_leW (Nat.lt_of_lt_of_le (hx₂.w 109) (by omega))
      (Nat.lt_of_lt_of_le (hx₂.w 9) (by omega)))).step ?_
    intro late m₂ _ _ ⟨k₂, hlate, _, elate⟩
    refine (SemBWP.of_semWP (wp_orW (Nat.lt_trans hopens k₂) hlate)).step ?_
    intro either m₃ _ _ ⟨k₃, heither, _, eeither⟩
    refine (SemBWP.of_semWP (wp_requireW heither)).step ?_
    intro _ n₄ _ _ ⟨k₄, _, need⟩
    have hx₄ := hx₂.mono (show n₂ ≤ n₄ by omega)
    refine (chain0_bwp hs hx₄ [terms, x.b 28, x.b 29, x.b 30] ?_).step ?_
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ht.mono (by omega)
      all_goals exact hx₄.b _
    intro prior _ _ _ ⟨l₅, hprior, eprior, qprior⟩
    have eq : [terms, x.b 28, x.b 29, x.b 30].map (DW.v V) =
        approvedBlocks H (x.terms V) (x.payee V) := by simp [approvedBlocks, Laid.payee, et]
    rw [eq, read.terms, read.payee] at eprior qprior
    refine payM_bwp hs hp len pin .graduate (hx₄.mono l₅) read (hc.mono (by omega)) (ht.mono (by omega))
      hprior ((hx₄.b 28).mono l₅) ec op et qt eprior qprior (read.block 28 (by decide)) ?_
    have need := need rfl
    rw [eeither, BitVec.getLsbD_or, eopens, elate, maskOf_getLsbD_zero, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq] at need
    exact need.imp (fun e => ⟨(x.b 31).v V, e.symm.trans ek, qk⟩) id
  | refund =>
    refine (SemBWP.of_semWP (wp_requireLeW (hx₂.w 109) (hx₂.w 9))).step ?_
    intro _ n₃ _ _ ⟨l₃, _, due⟩
    have hx₃ := hx₂.mono (Nat.le_of_lt l₃)
    refine (chain0_bwp hs hx₃ [terms] ?_).step ?_
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      exact hy ▸ ht.mono (Nat.le_of_lt l₃)
    intro prior _ _ _ ⟨l₄, hprior, eprior, qprior⟩
    have eq : [terms].map (DW.v V) = openBlocks H (x.terms V) := by simp [openBlocks, et]
    rw [eq, read.terms] at eprior qprior
    exact payM_bwp hs hp len pin .refund (hx₃.mono l₄) read (hc.mono (by omega)) (ht.mono (by omega))
      hprior ((hx₃.b 25).mono l₄) ec op et qt eprior qprior (read.block 25 (by decide)) (due rfl)

end

theorem payment_run (hs : IsComp H Q sp) (hp : Book.IsPerm P sp)
    (len : ∀ l, l.length = 25 → (P l).length = 25) {r : SRec} {pin : Dg} {k : Payment}
    (run : BookSem (paymentBook pin k) mem sp r) (ok : r.status = 0#64) :
    Paid H Q P mem pin k (dgAt r.carry 0) (dgAt r.carry 4) r.ret :=
  single_run (post := Paid H Q P mem pin k) run ok fun _ _ => paymentM_bwp hs hp len pin k (Nat.le_refl _)

/-- Enter the same board history as ordinary locks and approvals. -/
theorem PaymentRun.taken {pin pre config root : Dg} {ret held : Word} {k : Payment}
    (nb : ¬ Book.Broken H Q) (run : PaymentRun H Q P mem pin k pre config ret root held)
    {f : Nat → Dg} (tree : TreeIn H Q 64 f) (is : (accountAt mem config).root = treeRoot H 64 f) :
    Taken H Q f (accountAt mem config).held held (actAt mem k.kind) := by
  obtain ⟨p, len, one, two⟩ := run.path
  obtain ⟨_, found, _, _⟩ := path_opens nb (f := f) (by rw [len]; exact tree) one two (by rw [len]; exact is)
  cases k <;> exact ⟨found.symm, run.found, run.closed, run.blocks, run.enough, run.debit⟩

#assert_std_axioms homeM_bwp payment_run PaymentRun.taken

end PanZk.Zkvm.SolanaSquared.GiftDelivery
