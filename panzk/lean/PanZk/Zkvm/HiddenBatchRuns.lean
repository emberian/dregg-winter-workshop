-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HiddenStatementOk
import PanZk.Zkvm.HiddenSpongeProg
import PanZk.Zkvm.HiddenWireLayout
import PanZk.Zkvm.SemVmHiddenSettlement

/-! Concrete hiding runs of a SolanaSquared step proof. Only program and
coin-count membership is required of the chain. In particular the sponge
is the final region of the word batch. All bounds are computed from public
dimensions and the public statement. The opening is still an interface. -/

namespace PanZk.Zkvm.SolanaSquared.Book
open SemVmLinks HiddenPlacement HiddenBookSound HiddenRows HiddenWordRows HiddenSponge
open HiddenStatement HiddenWiring HiddenWireLayout HiddenSpongeProg
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
set_option autoImplicit false

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- Presence of the concrete programs in one chain. The geometry and the
layout used by the block checks are both derived from the same widths. -/
structure ConcreteBatchRuns (cs : List (Co R (List R))) (node : Nat → R)
    (sh : Shape) (logK lv : Nat) (W : Nat → Nat) (a : Params) (p : Batch) : Prop where
  links : let G := HiddenTiled.tiledGeom solanaSquaredStepBook sh logK
          BookRuns cs node G solanaSquaredStepBook (readTrace G solanaSquaredStepBook sh W)
  regions : let G := HiddenTiled.tiledGeom solanaSquaredStepBook sh logK
            IsRun cs (wordRowsProg node G.nv (batch G sh)) (wordCoins (batch G sh))
  wiring : let G := HiddenTiled.tiledGeom solanaSquaredStepBook sh logK
           let w := statement G sh lv a p
           IsRun cs (wiringProg w (wireLayout sh logK)) (wiringCoins w (wireLayout sh logK))

def rowBound (G : Geom) (sh : Shape) (lv : Nat) (a : Params) (p : Batch) :=
  max (wordBound (batch G sh)) (wiringBound (statement G sh lv a p))

/-- Static statement checks. No values read from the committed words. -/
structure StatementOk (sh : Shape) (lv : Nat) : Prop where
  root : Root sh lv
  sponge : sh.spongePresent = true

theorem ConcreteBatchRuns.checked
    (S : List R) (hS : S.Nodup) (h2 : Char2 R) {node : Nat → R}
    (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19)
    {cs : List (Co R (List R))} {sh : Shape} {logK lv : Nat} {W : Nat → Nat} {a : Params} {p : Batch}
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (ok : StatementOk sh lv) (runs : ConcreteBatchRuns cs node sh logK lv W a p) :
    let G := HiddenTiled.tiledGeom solanaSquaredStepBook sh logK
    BatchRuns S Q cs (rowBound G sh lv a p) G sh W p.pre p.inst p.post p.n p.ds p.es p.claims := by
  intro G
  obtain ⟨regions,sp,en⟩ := batch_rows S hS h2 node h0 h1 (nodes_mono hnd (by decide))
    G sh W Q hQ cs runs.regions (show wordBound (batch G sh) ≤ rowBound G sh lv a p from Nat.le_max_left _ _)
  refine ⟨regions,sp,en,HiddenRows.of_run runs.wiring fun bad msg => ?_⟩
  obtain ⟨hl,hb⟩ := wireLayout_ok sh logK
  exact (wiringProg_bound h2 S hS _ (statement_ok sh logK lv a p ok.root) _ hl hb (tableBits W)
    (fun holds => bad (pins_of_holds ok.root holds)) Q hQ msg).mono (Nat.le_max_right _ _)

/-- A batch with no external discharges. Includes the pre-state and the
verifier's lists in the finite collision domain. -/
theorem concrete_tiled_hiding_settles
    (S : List R) (hS : S.Nodup) (h2 : Char2 R) (sh : Shape) (logK lv : Nat)
    (W : Nat → Nat) (hW : ∀ x, W x < 2^64)
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19)
    (cs : List (Co R (List R))) (a : Params) (inst post : Dg) (n : Word) (ds es : List Crossing)
    (bank : Nat → R) (A : List R → Adv R) (s : L2State) (good : Good s)
    (reg : RegisteredMints turbo s) (deposits : List Deposit) :
    let G := HiddenTiled.tiledGeom solanaSquaredStepBook sh logK
    let T := readTrace G solanaSquaredStepBook sh W
    let p : Batch := ⟨rootOf turbo s,inst,post,n,ds,es,Dg.zero⟩
    let D := settlementAsked T s ds es
    let cfg := bookCfg turbo D deposits
    ShapeOk G T → StatementOk sh lv → ConcreteBatchRuns cs node sh logK lv W a p →
    NextDeposits turbo D cfg s.inbox ds →
    (∃ x acts t, BookStep turbo D (rootOf turbo s) inst post x ∧ x.claims = [] ∧ x.deposits = ds ∧ x.exits = es ∧
      applyAll cfg (sigBackend turbo D inst) s acts = some t ∧ Good t ∧ rootOf turbo t = post ∧
      t.inbox = s.inbox + ds.length ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => (native, e.n.toNat)) ∨
    Broken turbo D ∨ Few S Q cs (totalBound R G T (rowBound G sh lv a p)) bank A := by
  intro G T p D cfg hsh ok runs
  exact tiled_hiding_settles S hS h2 sh logK W hW Q hQ node h0 h1 hnd cs _ inst post n ds es bank A s good reg
    deposits hsh runs.links (runs.checked S hS h2 h0 h1 hnd Q hQ ok)

/-- Settlement with the full ordered bundle checked by the backend. Here
coverage is explicit and any break is among the trace's own sponge inputs. -/
theorem concrete_hiding_settles_with_claims {P : Type} [Nonempty P] {cfg : Config} {be : Backend P}
    (S : List R) (hS : S.Nodup) (h2 : Char2 R) (sh : Shape) (logK lv : Nat)
    (W : Nat → Nat) (hW : ∀ x, W x < 2^64)
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19)
    (cs : List (Co R (List R))) (a : Params) (pre inst post : Dg) (n : Word) (ds es : List Crossing)
    (bundle : List (Discharge P)) (bank : Nat → R) (A : List R → Adv R) :
    let G := HiddenTiled.tiledGeom solanaSquaredStepBook sh logK
    let T := readTrace G solanaSquaredStepBook sh W
    let p : Batch := ⟨pre,inst,post,n,ds,es,chain turbo (bundle.map (Discharge.claim turbo inst))⟩
    let D := asked T
    ShapeOk G T → StatementOk sh lv → ConcreteBatchRuns cs node sh logK lv W a p →
    BookCfg turbo D cfg → TakesSigs turbo D be inst →
    bundle.all (Discharge.ok (H := turbo) be) = true → (∀ d ∈ bundle, d.Hashed turbo D inst) →
    ChainIn turbo D Dg.zero (bundle.map (Discharge.claim turbo inst)) →
    ChainIn turbo D Dg.zero (inBlocks ds) → ChainIn turbo D Dg.zero (outBlocks es) →
    ∀ s, Good s → StateIn turbo D s → RootIn turbo D s → rootOf turbo s = pre → NextDeposits turbo D cfg s.inbox ds →
    (∃ x acts t, BookStep turbo D pre inst post x ∧ x.claims = bundle.map (Discharge.claim turbo inst) ∧
      x.deposits = ds ∧ x.exits = es ∧ applyAll cfg be s acts = some t ∧ Good t ∧ rootOf turbo t = post ∧
      t.inbox = s.inbox + ds.length ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => (native, e.n.toNat)) ∨
    Broken turbo D ∨ Few S Q cs (totalBound R G T (rowBound G sh lv a p)) bank A := by
  intro G T p D hsh ok runs
  exact hiding_settles_with_claims S hS h2 G sh W hW hsh (HiddenTiled.step_apart sh logK W).1 Q hQ
    node h0 h1 hnd cs runs.links pre inst post n ds es bundle _ (runs.checked S hS h2 h0 h1 hnd Q hQ ok) bank A

#assert_std_axioms ConcreteBatchRuns.checked concrete_tiled_hiding_settles concrete_hiding_settles_with_claims
end PanZk.Zkvm.SolanaSquared.Book
