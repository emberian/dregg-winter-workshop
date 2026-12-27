-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSlabTop
import PanZk.Zkvm.SolanaSquaredClosingBound
import PanZk.Zkvm.SolanaSquaredMosaicLegSound
import PanZk.Zkvm.MosaicVkRegistry
import Dsig.Tactics.StdAxioms

/-! # Reading a registered program leg as a Surface call

The descriptor relations below (`Rows` for state-only `ProvenKey` legs, `PortRows` for
transaction/place-bound `boundKey` custody-port legs, and `OpensPayment` for signed
`--mosaic-payment-leg` openings) are established directly from accepted state-entry runs
of `PanZk.Zkvm.SolanaSquared.MosaicLeg.mosaicBook` by `rows_of_book`, `portRows_of_book`,
and `opensPayment_of_book` (using `SolanaSquaredMosaicLegSound`). Composing them with
`program_leg`, `program_port_leg`, and `payment_opening_unique` turns an accepted
closing-book leg into an actual transition of the Surface source program. Extracting the
state-entry trace from a transparent proof's `outOf` record is the proof-system extraction
obligation shared by all closing-book children.
-/

namespace SolanaLift.Surface.MosaicLeg

open Dsig.Compiler PanZk.Zkvm.MosaicVkRegistry
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Closing
open PanZk.Zkvm.SolanaSquared.MosaicLeg
open PanZk.Zkvm.SolanaSquared.Fold (dgS nameWords preAt settledAt instAt outsAt)
open Trjitt.Sbpf
open SolanaLift.Asm (Flat)

set_option autoImplicit false

def terms (c : SlabCall.Circuit) : Dg :=
  let vk := MosaicVk.circuitMosaicVk c
  let w := fun i => packWord64LE ((vk.drop i).take 8)
  ⟨w 0, w 8, w 16, w 24⟩

def stateRoot (H : Comp) (xs : List Word) : Dg :=
  let w := fun i => xs.getD i 0#64
  chainFrom H ⟨w64 xs.length, 0#64, 0#64, 0#64⟩
    ((List.range ((xs.length + 3) / 4)).map fun i =>
      ⟨w (4*i), w (4*i+1), w (4*i+2), w (4*i+3)⟩)

/-- The 16 bound context and gain words immediately preceding `pre ++ post` in the Surface
port layout (`StateAbi ⟨4, 17⟩`, Closing lane 18):
`tx[4] ++ [nonce, slot] ++ account[4] ++ instance[4] ++ [lamports, amount]`. -/
def boundContext (tx key inst : Dg) (nonce slot cash amount : Word) : List Word :=
  tx.words ++ [nonce, slot] ++ key.words ++ inst.words ++ [cash, amount]

theorem boundContext_length (tx key inst : Dg) (nonce slot cash amount : Word) :
    (boundContext tx key inst nonce slot cash amount).length = 16 := by
  simp [boundContext, Dg.words]

/-- The public record of an accepted state-only call under this layout. -/
def Rows (H : Comp) (c : SlabCall.Circuit) (L : Layout) (S : Nat → Word) : Prop :=
  ∃ (args pre post : List Word) (w : Nat → Word),
    args.length = L.args ∧ pre.length = L.states ∧ post.length = L.states ∧
    checkBaseSat c.base (args ++ pre ++ post) w = true ∧
    Gains S (stateRoot H pre) (stateRoot H post) (terms c) 0#64 0#64

/-- **Producer for `Rows`**: an accepted state-entry run of the emitted state-only
`mosaicBook c.base L.states none` whose statement words populate `S` establishes `Rows H c L S`. -/
theorem rows_of_book {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    {c : SlabCall.Circuit} {L : Layout}
    (hcalls : c.calls = []) (hnoShout : c.base.allShoutReads = [])
    (hpub : c.base.pubIoWords.length = L.args + 2 * L.states)
    (obl : Bool) (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ (mosaicBook c.base L.states none).srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit (mosaicAbi none) obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord (mosaicAbi none) obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts (mosaicAbi none) obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64)
    {S : Nat → Word}
    (hSPre : dgS S (nameWords + preAt) = dgAt (entryPreRoots.map we) 0)
    (hSPost : dgS S (nameWords + settledAt) = dgAt (entrySettledRoots.map we) 0)
    (hSTerms : dgS S (nameWords + instAt) = dgAt ((stateEntryArgs (mosaicAbi none) obl).map we) 0)
    (hSOuts : ∀ j, j < 3 → S (nameWords + (outsAt + j)) = we (sOut (mosaicAbi none) obl j)) :
    Rows H c L S := by
  have hlen : 2 * L.states ≤ c.base.pubIoWords.length := by omega
  obtain ⟨hterms, args, pre, post, w, ha, hp, hq, hsat, hpre, hpost, houts⟩ :=
    mosaicBook_sound hs c.base L.states hnoShout hlen obl mem lanes hSat hExec hArena hHash hTable
      we hEntrySat hwe hRoot hEntryArena hEntryReg hOk
  have hcEq : c = ⟨c.base, []⟩ := by cases c; simp only at hcalls; subst hcalls; rfl
  have htEq : mosaicTerms c.base = terms c := by rw [hcEq]; rfl
  simp only [stateEntryOuts, mosaicAbi, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true] at houts
  refine ⟨args, pre, post, w, by omega, hp, hq, hsat, ?_⟩
  exact {
    before := hSPre.trans hpre
    after := hSPost.trans hpost
    terms := hSTerms.trans (hterms.trans htEq)
    lamports := (hSOuts 1 (by decide)).trans houts.2.1
    amount := (hSOuts 2 (by decide)).trans houts.2.2
  }

/-- In the closing book the account pins both the names and the complete
Mosaic terms. A leg under this key is an actual transition of the source
program and cannot debit either custody port. -/
theorem program_leg {H : Comp} {Q : Asked} (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q)
    {p : Program} {n : Nat} {L : Layout} {c : SlabCall.Circuit} {ds : List SlabCall.Def}
    (compiled : p.compileSlab n L = .ok (c, ds))
    {G : GuestMem} (flat : Flat G) (size : G.input.data.size = 8 * L.length)
    {names : List Dg} (hn : ChainIn H Q Dg.zero names)
    (hk : ChainIn H Q (provenHead 0#64) (provenBlocks (chain H names) (terms c)))
    {Says : Dg → (Nat → Word) → Prop}
    (rows : ∀ name ∈ names, ∀ S, Says name S → Rows H c L S)
    {S : Nat → Word} {before after : Dg} {cash asset amount : Word}
    (leg : ProvenBy H Q Says S (provenKey H (chain H names) (terms c) 0#64) before after cash asset amount) :
    asset = 0#64 ∧ cash = 0#64 ∧ amount = 0#64 ∧
    ∃ args pre post : List Word, args.length = L.args ∧ pre.length = L.states ∧ post.length = L.states ∧
      before = stateRoot H pre ∧ after = stateRoot H post ∧
      p.meaning ToSlab.noCalls n (L.guest G args pre) = .ok (L.guest G args post) := by
  obtain ⟨names', terms', name, key, hk', hn', mem, says, gains⟩ := leg
  obtain ⟨rfl, _, zero⟩ := provenKey_inj nb hn hn' hk hk' key
  obtain ⟨args, pre, post, w, ha, hp, hq, sat, bound⟩ := rows name mem S says
  refine ⟨zero.symm, gains.lamports.symm.trans bound.lamports, gains.amount.symm.trans bound.amount,
    args, pre, post, ha, hp, hq, gains.before.symm.trans bound.before, gains.after.symm.trans bound.after, ?_⟩
  apply (Program.compileSlab_iff_meaning compiled flat size ha hp hq).mp
  exact ⟨w, (Program.compileSlab_base compiled _ _).mpr ((checkBaseSat_eq_true_iff _ _ _).mp sat)⟩

/-- The public record of an accepted bound custody-port call under the locked 4/17 ABI:
the last 16 read-only arguments before `pre ++ post` carry `tx[4]`, `nonce`, `slot`,
`account[4]`, `instance[4]`, `lamports`, and `amount`, and `Where` ties the child's
outputs `[3..17)` directly to the closing leg's context. -/
def PortRows (H : Comp) (c : SlabCall.Circuit) (L : Layout) (asset : Word)
    (S : Nat → Word) : Prop :=
  ∃ (args pre post : List Word) (tx key inst : Dg) (nonce slot cash amount : Word) (w : Nat → Word),
    args.length + 16 = L.args ∧ pre.length = L.states ∧ post.length = L.states ∧
    Small cash ∧ Small amount ∧ (asset = 0#64 → amount = 0#64) ∧
    checkBaseSat c.base ((args ++ boundContext tx key inst nonce slot cash amount) ++ pre ++ post) w = true ∧
    Gains S (stateRoot H pre) (stateRoot H post) (terms c) cash amount ∧
    Where S tx key inst nonce slot

/-- **Producer for `PortRows`**: an accepted state-entry run of the emitted bound custody-port
`mosaicBook c.base L.states (some a) payment` whose statement words populate `S` establishes
`PortRows H c L a.toBitVec S`. -/
theorem portRows_of_book {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    {c : SlabCall.Circuit} {L : Layout} (a : UInt64) (payment : Bool := false)
    (hcalls : c.calls = []) (hnoShout : c.base.allShoutReads = [])
    (hpub : c.base.pubIoWords.length = L.args + 2 * L.states) (hargs : 16 ≤ L.args)
    (obl : Bool) (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ (mosaicBook c.base L.states (some a) payment).srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ addr, p.addr = some addr ∧ p.vals.map l.2 = [(mem (l.2 addr)).1, (mem (l.2 addr)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit (mosaicAbi (some a)) obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord (mosaicAbi (some a)) obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts (mosaicAbi (some a)) obl, (we p.en).getLsbD 0 = true →
      ∃ addr, p.addr = some addr ∧ p.vals.map we = [(mem (we addr)).1, (mem (we addr)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64)
    {S : Nat → Word}
    (hSPre : dgS S (nameWords + preAt) = dgAt (entryPreRoots.map we) 0)
    (hSPost : dgS S (nameWords + settledAt) = dgAt (entrySettledRoots.map we) 0)
    (hSTerms : dgS S (nameWords + instAt) = dgAt ((stateEntryArgs (mosaicAbi (some a)) obl).map we) 0)
    (hSOuts : ∀ j, j < 17 → S (nameWords + (outsAt + j)) = we (sOut (mosaicAbi (some a)) obl j)) :
    PortRows H c L a.toBitVec S := by
  have hport : 2 * L.states + boundContextWords ≤ c.base.pubIoWords.length := by
    simp only [boundContextWords]; omega
  obtain ⟨hterms, args, pre, post, tx, key, inst, nonce, slot, cash, amount, w,
    ha, hp, hq, hs0, hs1, hnat, hsat, hpre, hpost, houts⟩ :=
    mosaicPortBook_sound hs c.base L.states a payment hnoShout hport obl mem lanes
      hSat hExec hArena hHash hTable we hEntrySat hwe hRoot hEntryArena hEntryReg hOk
  have hcEq : c = ⟨c.base, []⟩ := by cases c; simp only at hcalls; subst hcalls; rfl
  have htEq : mosaicTerms c.base = terms c := by rw [hcEq]; rfl
  have hnat' : a.toBitVec = 0#64 → amount = 0#64 := fun h => hnat (UInt64.toBitVec_inj.1 h)
  simp only [stateEntryOuts, mosaicAbi, Option.isSome_some, ↓reduceIte,
    List.range, List.range.loop, List.map_cons, List.map_nil,
    Dg.words, List.cons_append, List.nil_append, List.cons.injEq, and_true] at houts
  obtain ⟨_, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14, ho15, ho16⟩ := houts
  have hdg : ∀ (off : Nat) (x : Dg),
      S (nameWords + (outsAt + off)) = x.a →
      S (nameWords + (outsAt + (off + 1))) = x.b →
      S (nameWords + (outsAt + (off + 2))) = x.c →
      S (nameWords + (outsAt + (off + 3))) = x.d →
      dgS S (nameWords + (outsAt + off)) = x := by
    intro off x h0 h1 h2 h3
    unfold dgS
    refine Dg.ext h0 ?_ ?_ ?_
    · simpa [Nat.add_assoc] using h1
    · simpa [Nat.add_assoc] using h2
    · simpa [Nat.add_assoc] using h3
  refine ⟨args, pre, post, tx, key, inst, nonce, slot, cash, amount, w,
    by simp only [boundContextWords] at ha; omega, hp, hq, hs0, hs1, hnat', hsat, ?_, ?_⟩
  · exact {
      before := hSPre.trans hpre
      after := hSPost.trans hpost
      terms := hSTerms.trans (hterms.trans htEq)
      lamports := (hSOuts 1 (by decide)).trans ho1
      amount := (hSOuts 2 (by decide)).trans ho2
    }
  · exact {
      tx := hdg 3 tx ((hSOuts 3 (by decide)).trans ho3) ((hSOuts 4 (by decide)).trans ho4)
        ((hSOuts 5 (by decide)).trans ho5) ((hSOuts 6 (by decide)).trans ho6)
      nonce := (hSOuts 7 (by decide)).trans ho7
      slot := (hSOuts 8 (by decide)).trans ho8
      key := hdg 9 key ((hSOuts 9 (by decide)).trans ho9) ((hSOuts 10 (by decide)).trans ho10)
        ((hSOuts 11 (by decide)).trans ho11) ((hSOuts 12 (by decide)).trans ho12)
      inst := hdg 13 inst ((hSOuts 13 (by decide)).trans ho13) ((hSOuts 14 (by decide)).trans ho14)
        ((hSOuts 15 (by decide)).trans ho15) ((hSOuts 16 (by decide)).trans ho16)
    }

/-- A bound custody-port leg accepted under `boundKey` (Closing lane 18, head 23) is an actual
transition of the Surface source program on the leg's exact transaction, nonce, slot, account,
ledger instance, and signed custody gains. -/
theorem program_port_leg {H : Comp} {Q : Asked} (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q)
    {p : Program} {n : Nat} {L : Layout} {c : SlabCall.Circuit} {ds : List SlabCall.Def}
    (compiled : p.compileSlab n L = .ok (c, ds))
    {G : GuestMem} (flat : Flat G) (size : G.input.data.size = 8 * L.length)
    {names : List Dg} {token : Word} (hn : ChainIn H Q Dg.zero names)
    (hk : ChainIn H Q (boundHead token) (provenBlocks (chain H names) (terms c)))
    {S : Nat → Word} {inst tx account before after : Dg} {cash asset amount nonce slot : Word}
    (leg : BoundBy H Q (fun _ => PortRows H c L token) S inst tx (boundKey H (chain H names) (terms c) token) account before after cash asset amount nonce slot) :
    asset = token ∧ Small cash ∧ Small amount ∧ (asset = 0#64 → amount = 0#64) ∧
    ∃ args pre post : List Word, args.length + 16 = L.args ∧ pre.length = L.states ∧ post.length = L.states ∧
      before = stateRoot H pre ∧ after = stateRoot H post ∧
      p.meaning ToSlab.noCalls n (L.guest G (args ++ boundContext tx account inst nonce slot cash amount) pre) =
        .ok (L.guest G (args ++ boundContext tx account inst nonce slot cash amount) post) := by
  obtain ⟨names', terms', name, key, hk', hn', mem, says, gains, loc⟩ := leg
  obtain ⟨rfl, _, rfl⟩ := boundKey_inj nb hn hn' hk hk' key
  obtain ⟨args, pre, post, tx', acct', inst', nonce', slot', d0, d1, w, ha, hp, hq, s₀, s₁, native, sat, bound, loc'⟩ :=
    says
  have e₀ : cash = d0 := gains.lamports.symm.trans bound.lamports
  have e₁ : amount = d1 := gains.amount.symm.trans bound.amount
  have etx : tx = tx' := loc.tx.symm.trans loc'.tx
  have eacct : account = acct' := loc.key.symm.trans loc'.key
  have einst : inst = inst' := loc.inst.symm.trans loc'.inst
  have enonce : nonce = nonce' := loc.nonce.symm.trans loc'.nonce
  have eslot : slot = slot' := loc.slot.symm.trans loc'.slot
  rw [e₀, e₁, etx, eacct, einst, enonce, eslot]
  refine ⟨rfl, s₀, s₁, native, args, pre, post, ha, hp, hq,
    gains.before.symm.trans bound.before, gains.after.symm.trans bound.after, ?_⟩
  have len : (args ++ boundContext tx' acct' inst' nonce' slot' d0 d1).length = L.args := by
    rw [List.length_append, boundContext_length]; exact ha
  apply (Program.compileSlab_iff_meaning compiled flat size len hp hq).mp
  exact ⟨w, (Program.compileSlab_base compiled _ _).mpr ((checkBaseSat_eq_true_iff _ _ _).mp sat)⟩

/-- The salt opened by the payment variant, in the same order as
`step::span::recursive::mosaic::program_salt`. -/
def paymentBlocks (account vk before after : Dg) (nonce cash asset amount : Word) : List Dg :=
  [⟨0x3154524f50515353#64, 0#64, 0#64, 0#64⟩, account, vk, before, after, ⟨nonce, cash, asset, amount⟩]

/-- A one- or two-leg payment without exits. The hash queries are those
needed to read the transaction and the program's state change from it. -/
def OpensPayment (H : Comp) (Q : Asked) (tx account vk before after : Dg) (nonce cash asset amount : Word)
    (peer : Option Dg) : Prop :=
  let blocks := paymentBlocks account vk before after nonce cash asset amount
  let salt := chain H blocks
  let keys := H salt Dg.zero :: account :: peer.toList
  ChainIn H Q Dg.zero blocks ∧ Q salt Dg.zero ∧ ChainIn H Q Dg.zero keys ∧ chain H keys = tx

/-- **Producer for `OpensPayment`**: an accepted state-entry run of the emitted payment book
`mosaicBook c.base L.states (some a) true` whose statement words populate `S` establishes
`OpensPayment` directly on the statement's transaction, account, pre/post roots, nonce,
and custody gains. -/
theorem opensPayment_of_book {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    {c : SlabCall.Circuit} {L : Layout} (a : UInt64)
    (hnoShout : c.base.allShoutReads = [])
    (hpub : c.base.pubIoWords.length = L.args + 2 * L.states) (hargs : 16 ≤ L.args)
    (obl : Bool) (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ (mosaicBook c.base L.states (some a) true).srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ addr, p.addr = some addr ∧ p.vals.map l.2 = [(mem (l.2 addr)).1, (mem (l.2 addr)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit (mosaicAbi (some a)) obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord (mosaicAbi (some a)) obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts (mosaicAbi (some a)) obl, (we p.en).getLsbD 0 = true →
      ∃ addr, p.addr = some addr ∧ p.vals.map we = [(mem (we addr)).1, (mem (we addr)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64)
    {S : Nat → Word}
    (hSPre : dgS S (nameWords + preAt) = dgAt (entryPreRoots.map we) 0)
    (hSPost : dgS S (nameWords + settledAt) = dgAt (entrySettledRoots.map we) 0)
    (hSOuts : ∀ j, j < 17 → S (nameWords + (outsAt + j)) = we (sOut (mosaicAbi (some a)) obl j)) :
    ∃ vk peer, OpensPayment H Q
      (dgS S (nameWords + (outsAt + 3)))
      (dgS S (nameWords + (outsAt + 9)))
      vk
      (dgS S (nameWords + preAt))
      (dgS S (nameWords + settledAt))
      (S (nameWords + (outsAt + 7)))
      (S (nameWords + (outsAt + 1)))
      a.toBitVec
      (S (nameWords + (outsAt + 2)))
      peer := by
  have hport : 2 * L.states + boundContextWords ≤ c.base.pubIoWords.length := by
    simp only [boundContextWords]; omega
  obtain ⟨hterms, _, _, _, tx, key, _, nonce, _, cash, amount, _,
    _, _, _, _, _, _, _, _, _, houts, names, peer, hpo⟩ :=
    mosaicPaymentBook_sound hs c.base L.states a hnoShout hport obl mem lanes
      hSat hExec hArena hHash hTable we hEntrySat hwe hRoot hEntryArena hEntryReg hOk
  simp only [stateEntryOuts, mosaicAbi, Option.isSome_some, ↓reduceIte,
    List.range, List.range.loop, List.map_cons, List.map_nil,
    Dg.words, List.cons_append, List.nil_append, List.cons.injEq, and_true] at houts
  obtain ⟨_, ho1, ho2, ho3, ho4, ho5, ho6, ho7, _, ho9, ho10, ho11, ho12, _, _, _, _⟩ := houts
  have hdg : ∀ (off : Nat) (x : Dg),
      S (nameWords + (outsAt + off)) = x.a →
      S (nameWords + (outsAt + (off + 1))) = x.b →
      S (nameWords + (outsAt + (off + 2))) = x.c →
      S (nameWords + (outsAt + (off + 3))) = x.d →
      dgS S (nameWords + (outsAt + off)) = x := by
    intro off x h0 h1 h2 h3
    unfold dgS
    refine Dg.ext h0 ?_ ?_ ?_
    · simpa [Nat.add_assoc] using h1
    · simpa [Nat.add_assoc] using h2
    · simpa [Nat.add_assoc] using h3
  have htx : dgS S (nameWords + (outsAt + 3)) = tx :=
    hdg 3 tx ((hSOuts 3 (by decide)).trans ho3) ((hSOuts 4 (by decide)).trans ho4)
      ((hSOuts 5 (by decide)).trans ho5) ((hSOuts 6 (by decide)).trans ho6)
  have hkey : dgS S (nameWords + (outsAt + 9)) = key :=
    hdg 9 key ((hSOuts 9 (by decide)).trans ho9) ((hSOuts 10 (by decide)).trans ho10)
      ((hSOuts 11 (by decide)).trans ho11) ((hSOuts 12 (by decide)).trans ho12)
  have hnonce : S (nameWords + (outsAt + 7)) = nonce := (hSOuts 7 (by decide)).trans ho7
  have hcash : S (nameWords + (outsAt + 1)) = cash := (hSOuts 1 (by decide)).trans ho1
  have hamount : S (nameWords + (outsAt + 2)) = amount := (hSOuts 2 (by decide)).trans ho2
  rw [htx, hkey, hSPre, hSPost, hnonce, hcash, hamount]
  exact ⟨boundKey H names (dgAt ((stateEntryArgs (mosaicAbi (some a)) obl).map we) 0) a.toBitVec, peer, hpo.2⟩

/-- A one- or two-leg payment whose salt key is derived in-circuit as
`boundKey H names terms asset` (matching `SolanaSquaredMosaicLeg.checkPayment`). -/
def OpensBoundPayment (H : Comp) (Q : Asked) (tx account names terms before after : Dg)
    (nonce cash asset amount : Word) (peer : Option Dg) : Prop :=
  ChainIn H Q (boundHead asset) (provenBlocks names terms) ∧
  OpensPayment H Q tx account (boundKey H names terms asset) before after nonce cash asset amount peer

/-- An accepted run of the emitted `--mosaic-payment-leg` book derives `vk`
in-circuit from the circuit's own `terms c` and `a.toBitVec`. -/
theorem opensBoundPayment_of_book {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    {c : SlabCall.Circuit} {L : Layout} (a : UInt64)
    (hcalls : c.calls = []) (hnoShout : c.base.allShoutReads = [])
    (hpub : c.base.pubIoWords.length = L.args + 2 * L.states) (hargs : 16 ≤ L.args)
    (obl : Bool) (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ (mosaicBook c.base L.states (some a) true).srcs ∧
      (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ addr, p.addr = some addr ∧ p.vals.map l.2 = [(mem (l.2 addr)).1, (mem (l.2 addr)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit (mosaicAbi (some a)) obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord (mosaicAbi (some a)) obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts (mosaicAbi (some a)) obl, (we p.en).getLsbD 0 = true →
      ∃ addr, p.addr = some addr ∧ p.vals.map we = [(mem (we addr)).1, (mem (we addr)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64)
    {S : Nat → Word}
    (hSPre : dgS S (nameWords + preAt) = dgAt (entryPreRoots.map we) 0)
    (hSPost : dgS S (nameWords + settledAt) = dgAt (entrySettledRoots.map we) 0)
    (hSOuts : ∀ j, j < 17 → S (nameWords + (outsAt + j)) = we (sOut (mosaicAbi (some a)) obl j)) :
    ∃ names peer, OpensBoundPayment H Q
      (dgS S (nameWords + (outsAt + 3)))
      (dgS S (nameWords + (outsAt + 9)))
      names (terms c)
      (dgS S (nameWords + preAt))
      (dgS S (nameWords + settledAt))
      (S (nameWords + (outsAt + 7)))
      (S (nameWords + (outsAt + 1)))
      a.toBitVec
      (S (nameWords + (outsAt + 2)))
      peer := by
  have hport : 2 * L.states + boundContextWords ≤ c.base.pubIoWords.length := by
    simp only [boundContextWords]; omega
  obtain ⟨hterms, _, _, _, tx, key, _, nonce, _, cash, amount, _,
    _, _, _, _, _, _, _, _, _, houts, names, peer, hpo⟩ :=
    mosaicPaymentBook_sound hs c.base L.states a hnoShout hport obl mem lanes
      hSat hExec hArena hHash hTable we hEntrySat hwe hRoot hEntryArena hEntryReg hOk
  simp only [stateEntryOuts, mosaicAbi, Option.isSome_some, ↓reduceIte,
    List.range, List.range.loop, List.map_cons, List.map_nil,
    Dg.words, List.cons_append, List.nil_append, List.cons.injEq, and_true] at houts
  obtain ⟨_, ho1, ho2, ho3, ho4, ho5, ho6, ho7, _, ho9, ho10, ho11, ho12, _, _, _, _⟩ := houts
  have hdg : ∀ (off : Nat) (x : Dg),
      S (nameWords + (outsAt + off)) = x.a →
      S (nameWords + (outsAt + (off + 1))) = x.b →
      S (nameWords + (outsAt + (off + 2))) = x.c →
      S (nameWords + (outsAt + (off + 3))) = x.d →
      dgS S (nameWords + (outsAt + off)) = x := by
    intro off x h0 h1 h2 h3
    unfold dgS
    refine Dg.ext h0 ?_ ?_ ?_
    · simpa [Nat.add_assoc] using h1
    · simpa [Nat.add_assoc] using h2
    · simpa [Nat.add_assoc] using h3
  have htx : dgS S (nameWords + (outsAt + 3)) = tx :=
    hdg 3 tx ((hSOuts 3 (by decide)).trans ho3) ((hSOuts 4 (by decide)).trans ho4)
      ((hSOuts 5 (by decide)).trans ho5) ((hSOuts 6 (by decide)).trans ho6)
  have hkey : dgS S (nameWords + (outsAt + 9)) = key :=
    hdg 9 key ((hSOuts 9 (by decide)).trans ho9) ((hSOuts 10 (by decide)).trans ho10)
      ((hSOuts 11 (by decide)).trans ho11) ((hSOuts 12 (by decide)).trans ho12)
  have hnonce : S (nameWords + (outsAt + 7)) = nonce := (hSOuts 7 (by decide)).trans ho7
  have hcash : S (nameWords + (outsAt + 1)) = cash := (hSOuts 1 (by decide)).trans ho1
  have hamount : S (nameWords + (outsAt + 2)) = amount := (hSOuts 2 (by decide)).trans ho2
  have htc : mosaicTerms c.base = terms c := by
    cases c with | mk base calls =>
    dsimp only at hcalls; subst hcalls; rfl
  rw [hterms, htc] at hpo
  rw [htx, hkey, hSPre, hSPost, hnonce, hcash, hamount]
  exact ⟨names, peer, hpo⟩

/-- A counterparty who signed this transaction cannot be given a different
program transition, even if both transitions would satisfy the circuit.
As in `program_port_leg`, extraction of the relation is separate. -/
theorem payment_opening_unique {H : Comp} {Q : Asked}
    (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q)
    {tx k v b a k' v' b' a' : Dg} {n l t m n' l' t' m' : Word} {p p' : Option Dg}
    (signed : OpensPayment H Q tx k v b a n l t m p)
    (opened : OpensPayment H Q tx k' v' b' a' n' l' t' m' p') :
    k = k' ∧ v = v' ∧ b = b' ∧ a = a' ∧ n = n' ∧ l = l' ∧ t = t' ∧ m = m' ∧ p = p' := by
  obtain ⟨hs, hq, hk, ht⟩ := signed
  obtain ⟨hs', hq', hk', ht'⟩ := opened
  have txeq := chain_eq nb hk hk' (ht.trans ht'.symm)
  have heq := List.cons.inj txeq
  have salt := (block_inj nb hq hq' heq.1).1
  have fields := chain_eq nb hs hs' salt
  simp only [paymentBlocks, List.cons.injEq, Dg.mk.injEq, true_and, and_true] at fields
  obtain ⟨ek, ev, eb, ea, en, el, et, em⟩ := fields
  refine ⟨ek, ev, eb, ea, en, el, et, em, ?_⟩
  have peers := (List.cons.inj heq.2).2
  have e := congrArg List.head? peers
  cases p <;> cases p' <;> exact e

/-- No different circuit (`terms`) or asset can open a payment transaction
signed for a bound program key unless the ledger hash collided. -/
theorem payment_opening_binds_circuit {H : Comp} {Q : Asked}
    (nb : ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q)
    {tx k ns ts b a k' ns' ts' b' a' : Dg} {n l t m n' l' t' m' : Word} {p p' : Option Dg}
    (signed : OpensBoundPayment H Q tx k ns ts b a n l t m p)
    (opened : OpensBoundPayment H Q tx k' ns' ts' b' a' n' l' t' m' p') :
    k = k' ∧ ns = ns' ∧ ts = ts' ∧ b = b' ∧ a = a' ∧ n = n' ∧ l = l' ∧ t = t' ∧ m = m' ∧ p = p' := by
  obtain ⟨ek, ev, eb, ea, en, el, et, em, ep⟩ := payment_opening_unique nb signed.2 opened.2
  have hblocks := PanZk.Zkvm.SolanaSquared.Closing.chainFrom_inj nb (by simp [provenBlocks]) signed.1 opened.1 ev
  have h1 := List.cons.inj hblocks.2
  have h2 := List.cons.inj h1.2
  exact ⟨ek, h1.1, h2.1, eb, ea, en, el, et, em, ep⟩

/-- Splicing a bound proof into another transaction contradicts `Where`. -/
#tooth port_leg_wrong_tx_refused :
    ∀ {S : Nat → Word} {tx tx' key inst : Dg} {nonce slot : Word},
      Where S tx key inst nonce slot → tx ≠ tx' → ¬ Where S tx' key inst nonce slot := by
  intro S tx tx' key inst nonce slot w hne w'
  exact hne (w.tx.symm.trans w'.tx)

/-- Replaying a bound proof at another account nonce contradicts `Where`. -/
#tooth port_leg_wrong_nonce_refused :
    ∀ {S : Nat → Word} {tx key inst : Dg} {nonce nonce' slot : Word},
      Where S tx key inst nonce slot → nonce ≠ nonce' → ¬ Where S tx key inst nonce' slot := by
  intro S tx key inst nonce nonce' slot w hne w'
  exact hne (w.nonce.symm.trans w'.nonce)

/-- A native-only (`asset = 0`) bound port leg cannot carry a nonzero second-port delta. -/
#tooth port_leg_native_nonzero_amount_refused :
    ∀ {H : Comp} {Q : Asked}, ¬ PanZk.Zkvm.SolanaSquared.Book.Broken H Q →
      ∀ {c : SlabCall.Circuit} {L : Layout} {names : List Dg},
      ChainIn H Q Dg.zero names →
      ChainIn H Q (boundHead 0#64) (provenBlocks (chain H names) (terms c)) →
      ∀ {S : Nat → Word} {inst tx account before after : Dg} {cash nonce slot : Word},
      ¬ BoundBy H Q (fun _ => PortRows H c L 0#64) S inst tx (boundKey H (chain H names) (terms c) 0#64) account before after cash 0#64 1#64 nonce slot := by
  intro H Q nb c L names hn hk S inst tx account before after cash nonce slot leg
  obtain ⟨names', terms', name, key, hk', hn', mem, says, gains, _⟩ := leg
  obtain ⟨rfl, _, _⟩ := boundKey_inj nb hn hn' hk hk' key
  obtain ⟨_, _, _, _, _, _, _, _, _, d1, _, _, _, _, _, _, native, _, bound, _⟩ := says
  have e₁ : (1#64 : Word) = d1 := gains.amount.symm.trans bound.amount
  have h0 : d1 = 0#64 := native rfl
  exact absurd (e₁.trans h0) (by decide)

#assert_std_axioms rows_of_book program_leg portRows_of_book program_port_leg boundContext_length
  opensPayment_of_book opensBoundPayment_of_book payment_opening_unique payment_opening_binds_circuit
  port_leg_wrong_tx_refused port_leg_wrong_nonce_refused port_leg_native_nonzero_amount_refused

end SolanaLift.Surface.MosaicLeg
