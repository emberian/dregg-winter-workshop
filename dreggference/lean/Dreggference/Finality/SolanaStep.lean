-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Finality.SolanaChain
import PanZk.Solana.BankStep
import PanZk.Solana.Table

/-!
# The emitted circuit of one bank proves `SolanaChain.Step`

`PanZk.Solana.BankStep.stepCircuit s` is the circuit of one bank whose change table has shape `s`
(per change: the image length on each side, and a word where two equal-length images differ).
`stepCircuit_step`: every satisfying trace is a `SolanaChain.Step` from the parent state its public
words hold (the parent bank hash, the parent lattice vector) to the child state (the bank hash it
outputs, the child lattice vector), for the block whose signature count and last blockhash are
its public inner message words and whose change table is the one the trace holds, decoded into
accounts (`decode`). The table has Agave's shape (`Bank.shape`), so `chain_binds` applies to a
chain of these steps.

Nothing is assumed beyond the circuit: the hash functions are the Lean specifications
(`Blake3.lattice`, `sha256`), and the shape conditions are the rows' own checks.
-/

namespace Dreggference.Finality.SolanaStep

open PanZk.Solana (Account image leBytes)
open PanZk.Solana.BankStep
open PanZk.Solana.LatticeSlab (imageOf imageOf_length)
open PanZk.Solana.BankSlab (Raw serialize le64 bankHash rawOf innerOf)
open SignedDifference (Delta)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-! ## Images and accounts -/

/-- The account a live image holds (its address is `keyOf`). -/
def decode (x : Bytes) : Account :=
  ⟨UInt64.ofNat (lamportsOf x), Bank.data x, x[x.length - 65]? == some 1, Bank.owner x⟩

theorem lamportsOf_lt (x : Bytes) : lamportsOf x < 2 ^ 64 := by
  have h : ∀ (k : Nat) (bs : Bytes), bs.length ≤ k →
      bs.foldr (fun b acc => b.toNat + 256 * acc) 0 < 256 ^ k := by
    intro k
    induction k with
    | zero => intro bs h; cases bs <;> simp_all
    | succ k ih =>
      intro bs h
      cases bs with
      | nil => simp; exact Nat.pow_pos (by decide)
      | cons b bs =>
        simp only [List.foldr_cons, Nat.pow_succ]
        have := ih bs (by simp at h; omega)
        have := b.toNat_lt
        omega
  exact h 8 _ (by simp only [List.length_take]; omega)

theorem leBytes_lamports : ∀ (k : Nat) (bs : Bytes), k ≤ bs.length →
    leBytes k ((bs.take k).foldr (fun b acc => b.toNat + 256 * acc) 0) = bs.take k
  | 0, _, _ => rfl
  | k + 1, [], h => by simp at h
  | k + 1, b :: bs, h => by
    simp only [List.take_succ_cons, List.foldr_cons, leBytes]
    rw [show (b.toNat + 256 * (List.foldr (fun b acc => b.toNat + 256 * acc) 0 (List.take k bs))) / 256 =
        List.foldr (fun b acc => b.toNat + 256 * acc) 0 (List.take k bs) by have := b.toNat_lt; omega,
      leBytes_lamports k bs (by simp at h; omega)]
    congr 1
    apply UInt8.toNat_inj.1
    rw [UInt8.toNat_ofNat']
    have := b.toNat_lt
    omega

theorem image_decode (x : Bytes) (hx : Live x) : image (keyOf x) (decode x) = x := by
  have n73 := hx.len.1
  generalize hn : x.length = n at n73
  have lam : leBytes 8 (decode x).lamports.toNat = x.take 8 := by
    simp only [decode, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (lamportsOf_lt x)]
    exact leBytes_lamports 8 x (by omega)
  have flag : PanZk.Solana.flagByte (decode x).executable = x[n - 65]'(by omega) := by
    have f := hx.flag
    rw [hn] at f
    simp only [decode, hn, PanZk.Solana.flagByte]
    rcases f with f | f <;> rw [List.getElem?_eq_getElem (by omega)] at f <;>
      simp only [Option.some.injEq] at f <;> simp [List.getElem?_eq_getElem (show n - 65 < x.length by omega), f]
  have e3 : x.drop (n - 64) = (x.drop (n - 64)).take 32 ++ x.drop (n - 32) := by
    conv => lhs; rw [← List.take_append_drop 32 (x.drop (n - 64))]
    rw [List.drop_drop]; congr 2; omega
  have e2 : x.drop (n - 65) = [x[n - 65]'(by omega)] ++ x.drop (n - 64) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    simp only [List.singleton_append]
    congr 2; omega
  have e1 : x.drop 8 = (x.drop 8).take (n - 73) ++ x.drop (n - 65) := by
    conv => lhs; rw [← List.take_append_drop (n - 73) (x.drop 8)]
    rw [List.drop_drop]; congr 2; omega
  simp only [image]
  rw [lam, flag]
  simp only [decode, Bank.data, Bank.owner, keyOf, hn]
  conv => rhs; rw [← List.take_append_drop 8 x, e1, e2, e3]
  simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

/-! ## The block a trace holds -/

/-- One change of the table: its address and the accounts its images hold. -/
def changeOf (w : Nat → BitVec 64) (p : Placed) : PanZk.Solana.Change :=
  ⟨keyWords w p, (p.oldImage w).map decode, (p.newImage w).map decode⟩

def changesOf (w : Nat → BitVec 64) (s : List Change) : List PanZk.Solana.Change :=
  (place s changesBase).map (changeOf w)

theorem change_pre (w : Nat → BitVec 64) (p : Placed) (ok : ChangeOk w p) :
    (changeOf w p).pre = p.oldImage w := by
  simp only [changeOf, PanZk.Solana.Change.pre, Option.map_map]
  cases e : p.oldImage w with
  | none => rfl
  | some x =>
    obtain ⟨live, key⟩ := ok.old x e
    simp only [Option.map_some, Function.comp_apply, ← key, image_decode x live]

theorem change_post (w : Nat → BitVec 64) (p : Placed) (ok : ChangeOk w p) :
    (changeOf w p).post = p.newImage w := by
  simp only [changeOf, PanZk.Solana.Change.post, Option.map_map]
  cases e : p.newImage w with
  | none => rfl
  | some x =>
    obtain ⟨live, key⟩ := ok.new x e
    simp only [Option.map_some, Function.comp_apply, ← key, image_decode x live]

theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr' l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem pre_changesOf (w : Nat → BitVec 64) (ps : List Placed) (ok : ∀ p ∈ ps, ChangeOk w p) :
    PanZk.Solana.pre (ps.map (changeOf w)) = ps.filterMap (Placed.oldImage w) := by
  simp only [PanZk.Solana.pre, List.filterMap_map]
  exact filterMap_congr' _ (fun p hp => by simp only [Function.comp_apply]; exact change_pre w p (ok p hp))

theorem post_changesOf (w : Nat → BitVec 64) (ps : List Placed) (ok : ∀ p ∈ ps, ChangeOk w p) :
    PanZk.Solana.post (ps.map (changeOf w)) = ps.filterMap (Placed.newImage w) := by
  simp only [PanZk.Solana.post, List.filterMap_map]
  exact filterMap_congr' _ (fun p hp => by simp only [Function.comp_apply]; exact change_post w p (ok p hp))

/-! ## The table has Agave's shape -/

instance : Trans (· < · : UInt8 → UInt8 → Prop) (· < ·) (· < ·) := ⟨UInt8.lt_trans⟩

theorem pairwise_of_increasing : ∀ (xs : List Bytes), Increasing xs → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, ⟨xy, inc⟩ => by
    have p := pairwise_of_increasing (y :: rest) inc
    refine List.Pairwise.cons (fun z hz => ?_) p
    rcases List.mem_cons.1 hz with rfl | hz
    · exact xy
    · exact List.lt_trans xy (List.rel_of_pairwise_cons p hz)

theorem ordered_of (w : Nat → BitVec 64) (ps : List Placed) (ok : ∀ p ∈ ps, ChangeOk w p)
    (inc : (ps.map (keyWords w)).Pairwise (· < ·)) (f : Placed → Option Bytes)
    (side : ∀ p ∈ ps, ∀ x, f p = some x → keyOf x = keyWords w p) :
    Bank.ordered (ps.filterMap f) := by
  unfold Bank.ordered
  rw [List.pairwise_filterMap]
  rw [List.pairwise_map] at inc
  refine inc.imp_of_mem (fun {a b} ha hb lt => ?_)
  intro x hx y hy
  show keyOf x < keyOf y
  rw [side a ha x hx, side b hb y hy]
  exact lt

theorem balance_eq (x : Bytes) : Bank.balance x = lamportsOf x := by
  simp only [Bank.balance, Bank.le, Bank.be, List.foldl_reverse, lamportsOf]
  congr 1
  funext b acc
  omega

theorem valid_of (x : Bytes) (live : Live x) : Bank.valid x = true := by
  have l := live.len
  have f := live.flag
  have m := live.lamports
  unfold Bank.valid
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Bank.flag,
    balance_eq]
  unfold maxImage at l
  exact ⟨⟨⟨l.1, l.2⟩, m⟩, f⟩

theorem post_not_pre (w : Nat → BitVec 64) : ∀ (ps : List Placed), (∀ p ∈ ps, ChangeOk w p) →
    (ps.map (keyWords w)).Pairwise (· < ·) →
    ∀ x ∈ ps.filterMap (Placed.newImage w), x ∉ ps.filterMap (Placed.oldImage w)
  | [], _, _ => by simp
  | p :: ps, ok, inc => by
    intro x hx hy
    have okp := ok p List.mem_cons_self
    have head : ∀ q ∈ ps, keyWords w p < keyWords w q := by
      intro q hq
      exact List.rel_of_pairwise_cons inc (List.mem_map_of_mem hq)
    have irr : ∀ (q : Placed), q ∈ ps → keyWords w q = keyWords w p → False := by
      intro q hq e
      have := head q hq
      rw [e] at this
      exact List.lt_irrefl _ this
    simp only [List.filterMap_cons] at hx hy
    cases hn : p.newImage w with
    | none =>
      rw [hn] at hx
      cases ho : p.oldImage w with
      | none =>
        rw [ho] at hy
        exact post_not_pre w ps (fun q hq => ok q (List.mem_cons_of_mem _ hq)) (List.pairwise_cons.1 inc).2 x hx hy
      | some o =>
        rw [ho] at hy
        rcases List.mem_cons.1 hy with rfl | hy
        · obtain ⟨q, hq, e⟩ := List.mem_filterMap.1 hx
          have k1 := ((ok q (List.mem_cons_of_mem _ hq)).new _ e).2
          have k2 := (okp.old _ ho).2
          exact irr q hq (k1.symm.trans k2)
        · exact post_not_pre w ps (fun q hq => ok q (List.mem_cons_of_mem _ hq)) (List.pairwise_cons.1 inc).2 x hx hy
    | some n =>
      rw [hn] at hx
      have kn := (okp.new _ hn).2
      cases ho : p.oldImage w with
      | none =>
        rw [ho] at hy
        rcases List.mem_cons.1 hx with rfl | hx
        · obtain ⟨q, hq, e⟩ := List.mem_filterMap.1 hy
          have k1 := ((ok q (List.mem_cons_of_mem _ hq)).old _ e).2
          exact irr q hq (k1.symm.trans kn)
        · exact post_not_pre w ps (fun q hq => ok q (List.mem_cons_of_mem _ hq)) (List.pairwise_cons.1 inc).2 x hx hy
      | some o =>
        rw [ho] at hy
        rcases List.mem_cons.1 hx with rfl | hx
        · rcases List.mem_cons.1 hy with e | hy
          · exact okp.differ (by rw [ho, hn, e])
          · obtain ⟨q, hq, e⟩ := List.mem_filterMap.1 hy
            have k1 := ((ok q (List.mem_cons_of_mem _ hq)).old _ e).2
            exact irr q hq (k1.symm.trans kn)
        · rcases List.mem_cons.1 hy with rfl | hy
          · obtain ⟨q, hq, e⟩ := List.mem_filterMap.1 hx
            have k1 := ((ok q (List.mem_cons_of_mem _ hq)).new _ e).2
            exact irr q hq (k1.symm.trans (okp.old _ ho).2)
          · exact post_not_pre w ps (fun q hq => ok q (List.mem_cons_of_mem _ hq)) (List.pairwise_cons.1 inc).2 x hx hy

theorem nodup_eraseDupsLoop {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l acc : List α), acc.Nodup → (List.eraseDupsBy.loop (· == ·) l acc).Nodup
  | [], acc, h => by
    simp only [List.eraseDupsBy.loop]
    exact List.pairwise_reverse.2 (h.imp fun h' e => h' e.symm)
  | a :: l, acc, h => by
    simp only [List.eraseDupsBy.loop]
    split
    · exact nodup_eraseDupsLoop l acc h
    · rename_i hany
      apply nodup_eraseDupsLoop l (a :: acc)
      refine List.nodup_cons.2 ⟨fun mem => ?_, h⟩
      have : acc.any (fun b => a == b) = true := List.any_eq_true.2 ⟨a, mem, by simp⟩
      rw [this] at hany
      contradiction

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup :=
  nodup_eraseDupsLoop l [] List.nodup_nil

theorem distinct_le (w : Nat → BitVec 64) (ps : List Placed) (ok : ∀ p ∈ ps, ChangeOk w p) :
    ((ps.filterMap (Placed.oldImage w)).map Bank.key ++
      (ps.filterMap (Placed.newImage w)).map Bank.key).eraseDups.length ≤ ps.length := by
  have sub : ((ps.filterMap (Placed.oldImage w)).map Bank.key ++
      (ps.filterMap (Placed.newImage w)).map Bank.key).eraseDups ⊆ ps.map (keyWords w) := by
    intro k hk
    rw [List.mem_eraseDups, List.mem_append] at hk
    rcases hk with hk | hk
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
      obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hx
      exact List.mem_map.2 ⟨p, hp, ((ok p hp).old x e).2.symm⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
      obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hx
      exact List.mem_map.2 ⟨p, hp, ((ok p hp).new x e).2.symm⟩
  have := List.Nodup.length_le_of_subset (nodup_eraseDups _) sub
  simpa using this

theorem shape_of (w : Nat → BitVec 64) (ps : List Placed) (ok : ∀ p ∈ ps, ChangeOk w p)
    (inc : Increasing (ps.map (keyWords w))) (n : ps.length ≤ 65536) :
    Bank.shape ⟨ps.filterMap (Placed.newImage w), ps.filterMap (Placed.oldImage w)⟩ = true := by
  have pw := pairwise_of_increasing _ inc
  have live : ∀ f : Placed → Option Bytes, (∀ p ∈ ps, ∀ x, f p = some x → Live x) →
      ∀ x ∈ ps.filterMap f, Bank.valid x = true := by
    intro f hf x hx
    obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hx
    exact valid_of x (hf p hp x e)
  unfold Bank.shape
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨ordered_of w ps ok pw _ (fun p hp x e => ((ok p hp).old x e).2),
    ordered_of w ps ok pw _ (fun p hp x e => ((ok p hp).new x e).2)⟩,
    live _ (fun p hp x e => ((ok p hp).old x e).1)⟩,
    live _ (fun p hp x e => ((ok p hp).new x e).1)⟩, fun x hx => ?_⟩, ?_⟩
  · have := post_not_pre w ps ok pw x hx
    cases h : (ps.filterMap (Placed.oldImage w)).contains x
    · rfl
    · exact absurd (List.contains_iff_mem.1 h) this
  · have := distinct_le w ps ok
    omega

/-! ## One bank -/

/-- The parent bank as the trace's public words hold it: the first 32 bytes of the inner message
and the parent coordinates. -/
def parentState (w : Nat → BitVec 64) : SolanaChain.State :=
  ⟨(innerOf w 0).take 32, rawOf w parentAcc⟩

/-- The child bank: the hash the circuit outputs and the child coordinates. -/
def childState (w : Nat → BitVec 64) (s : List Change) : SolanaChain.State :=
  ⟨PanZk.Passkey.digestBytes (PanZk.Solana.BankSlab.digestOf 0 w),
   rawOf w (stepCircuitRows s).2⟩

/-- The block: the signature count and last blockhash of the inner message, and the table. -/
def blockOf (w : Nat → BitVec 64) (s : List Change) : SolanaChain.Block :=
  ⟨UInt64.ofNat (lamportsOf ((innerOf w 0).drop 32)), (innerOf w 0).drop 40, changesOf w s⟩

theorem innerOf_length (w : Nat → BitVec 64) : (innerOf w 0).length = 72 := by
  simp [innerOf, PanZk.Passkey.Sha256ArxChain.length_msgBytes]

theorem inner_split (m : Bytes) (len : m.length = 72) :
    m = m.take 32 ++ le64 (UInt64.ofNat (lamportsOf (m.drop 32))) ++ m.drop 40 := by
  have e : le64 (UInt64.ofNat (lamportsOf (m.drop 32))) = (m.drop 32).take 8 := by
    rw [le64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (lamportsOf_lt _), lamportsOf]
    exact leBytes_lamports 8 _ (by simp [len])
  rw [e, List.append_assoc, show m.drop 40 = (m.drop 32).drop 8 by rw [List.drop_drop],
    List.take_append_drop, List.take_append_drop]

theorem place_length : ∀ (s : List Change) (b : Nat), (place s b).length = s.length
  | [], _ => rfl
  | _ :: s, _ => by simp [place, place_length s]

theorem sum_filterMap (ps : List Placed) (f : Placed → Option Bytes) (i : Fin 1024) :
    SignedDifference.sum (ps.filterMap f) (SignedDifference.value SolanaChain.L i) =
      (ps.map fun p => latOpt (f p) i).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [SignedDifference.sum] at ih ⊢
    rw [List.filterMap_cons]
    cases e : f p with
    | none => simp [latOpt, e, ih]
    | some x => simp [latOpt, e, ih, SignedDifference.value, SolanaChain.L]

theorem sum_sub (ps : List Placed) (f g : Placed → Int) :
    (ps.map fun p => f p - g p).sum = (ps.map f).sum - (ps.map g).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- **One bank.** Every trace satisfying the emitted circuit of a well-formed shape with at most
65,536 changes is a `SolanaChain.Step` from its parent state to its child state, for the block of
its signature count, last blockhash and decoded change table. -/
theorem stepCircuit_step (s : List Change) (hs : ∀ c ∈ s, c.WF) (hn : s.length ≤ 65536)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (h : (stepCircuit s).Sat pubIo w) :
    SolanaChain.Step (parentState w) (blockOf w s) (childState w s) := by
  obtain ⟨ok, inc, acc, digest⟩ := stepCircuit_sound s hs pubIo w h
  have hlen : (place s changesBase).length ≤ 65536 := by rw [place_length]; exact hn
  have dlt : SolanaChain.delta (changesOf w s) =
      ⟨(place s changesBase).filterMap (Placed.newImage w),
        (place s changesBase).filterMap (Placed.oldImage w)⟩ := by
    simp only [SolanaChain.delta, changesOf, pre_changesOf w _ ok, post_changesOf w _ ok]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Bank.shape (SolanaChain.delta (changesOf w s)) = true
    rw [dlt]
    exact shape_of w _ ok inc hlen
  · show ((innerOf w 0).drop 40).length = 32
    rw [List.length_drop, innerOf_length]
  · funext i
    apply Fin.ext
    show (w ((stepCircuitRows s).2 i)).toNat % 65536 = _
    simp only [SolanaChain.advance, blockOf, dlt, SignedDifference.advance, SignedDifference.net,
      sum_filterMap, SolanaChain.rawInt, parentState, rawOf]
    have a := acc i
    rw [sum_sub] at a
    omega
  · show PanZk.Passkey.digestBytes _ = bankHash ((innerOf w 0).take 32) _ ((innerOf w 0).drop 40) _
    rw [digest, bankHash]
    show _ = PanZk.Passkey.sha256 (PanZk.Passkey.sha256 ((innerOf w 0).take 32 ++
      le64 (UInt64.ofNat (lamportsOf ((innerOf w 0).drop 32))) ++ (innerOf w 0).drop 40) ++
      serialize (rawOf w (stepCircuitRows s).2))
    rw [← inner_split _ (innerOf_length w)]

/-! ## A step in the circuits' vocabulary

`PanZk.Solana.Table.Step` states one bank over its accounts: a well-formed table (`Table.Ok`), the
child vector by `Table.advance`, the hash by `bankHash`. It is what the runtime side proves of
Svm's block execution (`SolanaLift.Consensus.Step`, which cannot import this project), and
`step_of_table` makes it a `SolanaChain.Step`, deriving Agave's table shape from `Table.Ok`. -/

section Table
open PanZk.Solana.Table (image_live image_key)

/-- The image a side of a well-formed change holds is live and carries the change's address. -/
theorem side_live {c : PanZk.Solana.Change} (wf : c.WF) {a : Option Account} (side : a = c.old ∨ a = c.new)
    (x : Bytes) (h : a.map (image c.key) = some x) : Live x ∧ keyOf x = c.key := by
  obtain ⟨acc, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  have awf : acc.WF := by
    rcases side with rfl | rfl
    · exact wf.old acc ha
    · exact wf.new acc ha
  exact ⟨image_live _ _ wf.key awf, image_key _ _ wf.key⟩

theorem eq_of_key' : ∀ {cs : List PanZk.Solana.Change},
    (cs.map PanZk.Solana.Change.key).Pairwise (· < ·) → ∀ {g g' : PanZk.Solana.Change},
    g ∈ cs → g' ∈ cs → g.key = g'.key → g = g'
  | [], _, _, _, hg, _, _ => by cases hg
  | c :: rest, p, g, g', hg, hg', e => by
    rw [List.map_cons, List.pairwise_cons] at p
    have lt : ∀ h ∈ rest, c.key < h.key := fun h hh => p.1 _ (List.mem_map_of_mem hh)
    rcases List.mem_cons.1 hg with h1 | h1 <;> rcases List.mem_cons.1 hg' with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (e ▸ lt g' h2) (List.lt_irrefl _)
    · subst h2; exact absurd (e.symm ▸ lt g h1) (List.lt_irrefl _)
    · exact eq_of_key' p.2 h1 h2 e

theorem sum_side' (cs : List PanZk.Solana.Change) (f : PanZk.Solana.Change → Option Bytes)
    (i : Fin 1024) :
    SignedDifference.sum (cs.filterMap f) (SignedDifference.value SolanaChain.L i) =
      (cs.map fun c => latOpt (f c) i).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [SignedDifference.sum] at ih ⊢
    rw [List.filterMap_cons]
    cases e : f c with
    | none => simp [latOpt, e, ih]
    | some x => simp [latOpt, e, ih, SignedDifference.value, SolanaChain.L]

/-- **Agave's shape from a well-formed table.** -/
theorem shape_of_table {cs : List PanZk.Solana.Change} (ok : PanZk.Solana.Table.Ok cs) :
    Bank.shape (SolanaChain.delta cs) = true := by
  have pw := pairwise_of_increasing _ ok.increasing
  have post_side : ∀ c ∈ cs, ∀ x, c.post = some x → Live x ∧ keyOf x = c.key :=
    fun c hc x h => side_live (ok.wf c hc) (.inr rfl) x h
  have pre_side : ∀ c ∈ cs, ∀ x, c.pre = some x → Live x ∧ keyOf x = c.key :=
    fun c hc x h => side_live (ok.wf c hc) (.inl rfl) x h
  have ord : ∀ f : PanZk.Solana.Change → Option Bytes,
      (∀ c ∈ cs, ∀ x, f c = some x → keyOf x = c.key) → Bank.ordered (cs.filterMap f) := by
    intro f side
    unfold Bank.ordered
    rw [List.pairwise_filterMap]
    rw [List.pairwise_map] at pw
    refine pw.imp_of_mem (fun {a b} ha hb lt => ?_)
    intro x hx y hy
    show keyOf x < keyOf y
    rw [side a ha x hx, side b hb y hy]
    exact lt
  have live : ∀ f : PanZk.Solana.Change → Option Bytes, (∀ c ∈ cs, ∀ x, f c = some x → Live x) →
      ∀ x ∈ cs.filterMap f, Bank.valid x = true := by
    intro f hf x hx
    obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hx
    exact valid_of x (hf c hc x e)
  have notin : ∀ x ∈ cs.filterMap PanZk.Solana.Change.post,
      x ∉ cs.filterMap PanZk.Solana.Change.pre := by
    intro x hx hy
    obtain ⟨g, hg, e⟩ := List.mem_filterMap.1 hx
    obtain ⟨g', hg', e'⟩ := List.mem_filterMap.1 hy
    have same := eq_of_key' pw hg hg' ((post_side g hg x e).2.symm.trans (pre_side g' hg' x e').2)
    subst same
    have wf := ok.wf g hg
    apply wf.changed
    obtain ⟨a, ha, ia⟩ := Option.map_eq_some_iff.1 e'
    obtain ⟨b, hb, ib⟩ := Option.map_eq_some_iff.1 e
    have := PanZk.Solana.image_injective wf.key wf.key (wf.old a ha).owner (wf.new b hb).owner
      (ia.trans ib.symm)
    rw [ha, hb, this.2]
  have distinct : ((cs.filterMap PanZk.Solana.Change.pre).map Bank.key ++
      (cs.filterMap PanZk.Solana.Change.post).map Bank.key).eraseDups.length ≤ cs.length := by
    have sub : ((cs.filterMap PanZk.Solana.Change.pre).map Bank.key ++
        (cs.filterMap PanZk.Solana.Change.post).map Bank.key).eraseDups ⊆
          cs.map PanZk.Solana.Change.key := by
      intro k hk
      rw [List.mem_eraseDups, List.mem_append] at hk
      rcases hk with hk | hk
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
        obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hx
        exact List.mem_map.2 ⟨c, hc, (pre_side c hc x e).2.symm⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
        obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hx
        exact List.mem_map.2 ⟨c, hc, (post_side c hc x e).2.symm⟩
    have := List.Nodup.length_le_of_subset (nodup_eraseDups _) sub
    simpa using this
  have n := ok.size
  unfold Bank.shape SolanaChain.delta PanZk.Solana.pre PanZk.Solana.post
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨ord _ (fun c hc x e => (pre_side c hc x e).2),
    ord _ (fun c hc x e => (post_side c hc x e).2)⟩,
    live _ (fun c hc x e => (pre_side c hc x e).1)⟩,
    live _ (fun c hc x e => (post_side c hc x e).1)⟩, fun x hx => ?_⟩, by omega⟩
  cases h : (cs.filterMap PanZk.Solana.Change.pre).contains x
  · rfl
  · exact absurd (List.contains_iff_mem.1 h) (notin x hx)

/-- `SolanaChain.advance` is `Table.advance`. -/
theorem advance_table (r : Raw) (cs : List PanZk.Solana.Change) :
    SolanaChain.advance r cs = PanZk.Solana.Table.advance r cs := by
  funext i
  apply Fin.ext
  simp only [SolanaChain.advance, PanZk.Solana.Table.advance, SignedDifference.advance,
    SignedDifference.net, SolanaChain.delta, PanZk.Solana.pre, PanZk.Solana.post, sum_side',
    SolanaChain.rawInt, PanZk.Solana.Table.net]
  have : ((cs.map fun c => latOpt c.post i - latOpt c.pre i).sum) =
      (cs.map fun c => latOpt c.post i).sum - (cs.map fun c => latOpt c.pre i).sum := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [this]

/-- **A step in the circuits' vocabulary is a step of the chain.** -/
theorem step_of_table {p c : SolanaChain.State} {b : SolanaChain.Block}
    (h : PanZk.Solana.Table.Step p.hash p.raw b.signatures b.last b.changes c.hash c.raw) :
    SolanaChain.Step p b c :=
  ⟨shape_of_table h.table, h.lastLength, by rw [h.child, advance_table], h.bank⟩

end Table

end Dreggference.Finality.SolanaStep
