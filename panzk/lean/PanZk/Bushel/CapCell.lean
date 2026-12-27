import PanZk.Bushel.ClassCell
import PanZk.Bushel.Cap

/-!
# The capability class in the recursive cycle

`cls` is the capability (`PanZk.Bushel.Cap`) as the cycle registers it:
thirty-six state words; each turn publishes the thirty-eight words of its
call, seven header words and four result words. One registration at the
constant start of thirty-six zero words serves every capability.

`join` is the class's Join as the cycle registers it (`Kit.Join`): the Join
program of `Cap.joinParms`, one argument word and the two states. A Join
node is an accepted run of it (`Kit.Join.relation_join`): a state of a
parent and a state of a child that it vouches for (`Cap.vouches`, so
`Cap.Derived`) leave the child vouched. A Join sees the two states and
nothing else, so everything it compares is a state word: the child's
parent, epoch, deriver and grant, the parent's name, epoch, holder and
grant.

* `run_lineage`: along any history of the registered Step and Join relations
  from vacant starts, the state reached is a capability state that satisfies
  `Sound` of the turns the history published: the turn that made it is among
  them; when it is entitled it has a lineage in them (`Cap.Lin`); its meter
  is within its slice; and its slice ends within a word.
* `exercise_origin`: so an accepted exercise on such a state has a lineage
  in the history's turns, and publishes a root and a slice that an origin
  capability admits whose `mint` by that root is one of those turns.
* `receipt_lineage`: the same of the state an accepted receipt publishes,
  under a tree registration of the two compiled circuits.

A lineage names published calls, one for each link, each with the caller
the link needs. A receiver that holds the turns of a history checks one
signature per link; that the caller word of a published call is a verified
signer is not established here, as for every class.

Open. That the parent state a Join used is the parent's current one is a
statement about an ordering of the parent's turns, which a receipt of the
child does not make (`Cap.revoke_blocks` says what follows once it is).
-/

namespace PanZk.Bushel.Cap

open PanZk.Bushel
open PanZk.Bushel.Kit (W Name pubs joinStep)
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleSound
open PanZk.Zkvm.CycleLanes (Hashed)

set_option autoImplicit false

/-- The capability as the cycle registers it. -/
def cls : Kit.Class Call St Result Why where
  K := shape
  k := 36
  hdr := 7
  parms := parms
  arms := arms
  words := Call.words
  ofWords := Call.ofFn
  cells := St.cells
  ofCells := St.ofFn
  results := Result.results
  after := Result.st
  words_of := Call.words_ofFn
  cells_of := St.cells_ofFn
  cells_len := fun _ => rfl
  cells_inj := fun _ _ h => St.cells_inj h
  env_eq := fun _ _ => rfl
  cells_eq := fun _ => rfl
  run := run_words
  ok := cap_ok
  ticks := cap_ticks
  k_le := by decide
  hdr_le := by decide

/-- The capability's Join as the cycle registers it. -/
def join : Kit.Join cls where
  parms := joinParms
  arms := joins
  run := join_run
  ok := join_ok
  ticks := join_ticks

/-- What every state of a history satisfies once open, of the turns `ps` the
    history published: the turn that made it is among them; entitled, it has
    a lineage in them; its meter is within its slice; its slice ends within
    a word. -/
def Sound (ps : List (List W)) (s : St) : Prop :=
  s.seq ≠ 0 →
    ((s.parent = .zero ∧ s.root = s.holder ∧ MintedIn ps s) ∨ DerivedIn ps s) ∧
      (Entitled s → Lin ps s) ∧ s.spent.toNat ≤ s.cap.toNat ∧
      s.offset.toNat + s.cap.toNat < 2 ^ 64

theorem Sound.mono {a b : List (List W)} (sub : ∀ x ∈ a, x ∈ b) {s : St} (inv : Sound a s) :
    Sound b s := fun opened => by
  obtain ⟨born, lin, rest⟩ := inv opened
  refine ⟨?_, fun ent => (lin ent).mono sub, rest⟩
  rcases born with ⟨none, own, m⟩ | d
  · exact .inl ⟨none, own, m.mono sub⟩
  · exact .inr (d.mono sub)

/-- A successful derive on a vacant cell publishes the identity of its actual
deriver and the name of the new cell. The rest of the log is arbitrary. -/
theorem published_derive {ps : List (List W)} {c : Call} {s : St} {r : Result}
    (header : List W) (ran : step c s = some r) (ok : r.why = 0)
    (vacant : s.seq = 0) (tag : c.tag = 1) :
    DerivedIn (turnWords c header r :: ps) r.st := by
  obtain ⟨_, _, name, _, origin⟩ := accepted_born ⟨ran, ok⟩ vacant
  rcases origin with ⟨mint, _⟩ | ⟨_, caller⟩
  · rw [tag] at mint
    contradiction
  · exact ⟨c, header, r, List.mem_cons_self, ok, tag, caller.symm, name.symm⟩

/-- A step keeps `Sound`, of the turns with its own added. -/
theorem sound_step {ps : List (List W)} {c : Call} {s : St} {r : Result} (header : List W)
    (inv : Sound ps s) (h : step c s = some r) : Sound (turnWords c header r :: ps) r.st := by
  have sub : ∀ x ∈ ps, x ∈ turnWords c header r :: ps := fun _ m => List.mem_cons_of_mem _ m
  by_cases opened : s.seq = 0
  · by_cases code : r.why = 0
    · obtain ⟨unvouched, zero, name, fits, origin⟩ := accepted_born ⟨h, code⟩ opened
      rcases origin with ⟨tag, none, own, caller⟩ | ⟨tag, _⟩
      · have m : MintedIn (turnWords c header r :: ps) r.st :=
          ⟨c, header, r, List.mem_cons_self, code, tag, caller.symm, name.symm⟩
        exact fun _ => ⟨.inl ⟨none, own, m⟩, fun _ => .mint m none own,
          by rw [zero]; exact Nat.zero_le _, fits⟩
      · have d := published_derive (ps := ps) header h code opened tag
        refine fun _ => ⟨.inr d, fun ent => ?_, by rw [zero]; exact Nat.zero_le _, fits⟩
        rcases ent with none | v
        · have : c.tag = 1 := tag
          obtain ⟨all, e⟩ := (show Accepted c s r from ⟨h, code⟩).at (a := derive)
            (by rw [tag]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have parent : c.parentName ≠ .zero := by
            have := all (c.selfName.any != 0 && c.parentName.any != 0, .badParams)
              (by simp [derive])
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Kit.Name.any_eq_zero] at this
            exact this.2
          rw [e] at none
          exact absurd none parent
        · exact absurd unvouched v
    · rw [step_refused h code]
      exact inv.mono sub
  · obtain ⟨born, lin, meter, fits⟩ := inv.mono sub opened
    obtain ⟨same, -, -, meter', ent'⟩ := step_open h opened
    refine fun _ => ⟨?_, fun ent => (lin (ent' ent)).same same, meter' meter, ?_⟩
    · rcases born with ⟨none, own, m⟩ | d
      · exact .inl ⟨same.2.2.2.2.1.trans none,
          (congrArg Grant.root same.1).trans (own.trans same.2.1.symm), m.same same⟩
      · exact .inr (d.same same)
    · have o : r.st.offset = s.offset := congrArg Grant.offset same.1
      have k : r.st.cap = s.cap := congrArg Grant.cap same.1
      rw [o, k]
      exact fits

/-- A Join keeps `Sound`, of the turns of both histories: the vouched child
    has the lineage of its parent extended by its own derivation. -/
theorem sound_join {pl pr : List (List W)} {p c : St} (invp : Sound pl p) (invc : Sound pr c)
    (d : Derived p c) : Sound (pl ++ pr) (vouch c) := by
  obtain ⟨popen, -, pent, copen, from_, -, by_, within⟩ := d
  have subl : ∀ x ∈ pl, x ∈ pl ++ pr := fun _ m => List.mem_append_left _ m
  have subr : ∀ x ∈ pr, x ∈ pl ++ pr := fun _ m => List.mem_append_right _ m
  obtain ⟨born, -, meter, fits⟩ := invc.mono subr copen
  have same : c.Same (vouch c) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have lin : Lin (pl ++ pr) c := by
    rcases born with ⟨none, own, m⟩ | made
    · exact .mint m none own
    · exact .derive (((invp popen).2.1 pent).mono subl) made within by_ from_
  refine fun _ => ⟨?_, fun _ => lin.same same, meter, fits⟩
  rcases born with ⟨none, own, m⟩ | made
  · exact .inl ⟨none, own, m.same same⟩
  · exact .inr (made.same same)

variable {start : List W → Prop} {h : List W → List W}

/-- **Every capability a history can use has a lineage in that history.**
    Along any history of the registered relations, Steps of the compiled
    class and Joins of the compiled Join program, from vacant starts, the
    state reached is a capability state that satisfies `Sound` of the turns
    the history published. -/
theorem run_lineage (zeros : ∀ s, start s → s = List.replicate 36 0#64) {log : Log}
    {t : List W}
    (hr : Run (Hashed.Relation h cls.circuit cls.ports cls.hashPorts)
      (JoinRelation join.circuit join.ports) start log t) :
    ∃ st : St, t = st.cells ∧ Sound (pubs log) st :=
  join.tree_inv (fun log st => Sound (pubs log) st)
    (fun s hs => ⟨cls.vacant, (zeros s hs).trans cls.cells_vacant.symm,
      fun open_ => absurd rfl open_⟩)
    (fun _ _ _ _ header _ inv run => sound_step header inv run)
    (fun _ _ _ _ _ _ invp invc js => by
      obtain ⟨d, rfl⟩ := joined js
      exact sound_join invp invc d)
    hr

/-- **What an accepted exercise rests on.** On a state that satisfies
    `Sound` of the turns `ps`, an accepted exercise is by the holder of a
    capability with a lineage in `ps`, and so with an origin: a capability
    with no parent, held by its own root, whose `mint` by that root is among
    `ps`. The root the turn publishes is that root; the origin's grant
    admits the operations on the target at the verified era; and the slice
    the turn publishes is units of the origin's slice. -/
theorem exercise_origin {ps : List (List W)} {c : Call} {s : St} {r : Result} (inv : Sound ps s)
    (h : Accepted c s r) (ht : c.tag = 2) :
    Lin ps s ∧ c.caller = s.holder ∧
      ∃ o : St, MintedIn ps o ∧ o.parent = .zero ∧ o.root = o.holder ∧ r.root = o.root ∧
        o.grant.Admits c.p0 c.p2 c.target c.era ∧
        o.offset.toNat ≤ r.floor.toNat ∧ r.ceil.toNat ≤ o.offset.toNat + o.cap.toNat := by
  have opened : s.seq ≠ 0 := by
    obtain ⟨all, -⟩ := h.at (a := exercise)
      (by rw [ht]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simpa [exercise, live] using all (s.seq != 0, .vacant) (by simp [exercise, live])
  obtain ⟨-, lin, -, fits⟩ := inv opened
  obtain ⟨caller, -, ent, -, admits, -, -, -, root, floor, ceil⟩ := accepted_exercise h ht
  obtain ⟨o, m, none, own, same, inside, lo, hi⟩ := lin_origin (lin ent)
  refine ⟨lin ent, caller, o, m, none, own, root.trans same, inside _ _ _ _ admits, ?_, ?_⟩
  · rw [floor]
    exact lo
  · rw [ceil, BitVec.toNat_add, Nat.mod_eq_of_lt fits]
    exact hi

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {keys : KeyList ι} {play : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}

/-- **What a receipt of a capability says.** Under a tree registration of
    the capability's circuit and its Join circuit, at the constant start of
    thirty-six zero words, outside the failure event: an accepted receipt of
    size `n` has a history of `n` Steps and Joins whose digest is the
    receipt's, and the state it publishes is a capability state that
    satisfies `Sound` of the turns that history published. So when that
    state is entitled, by a `mint` or by a Join, it has a lineage in those
    turns (`Sound`, `Cap.Lin`), and an exercise on it rests on
    `exercise_origin`.

    Undischarged premises: `Residual` at the two registered relations (its
    docstring names who discharges each field; `CycleJoin`'s last example
    fills `base`, `step`, `join` and `shared` for a tree registration), and
    `zeros`, which `CycleBase.base_constant` proves for a registration at
    `Start::Constant` of thirty-six zero words. -/
theorem receipt_lineage
    (res : Residual (Hashed.Relation h cls.circuit cls.ports cls.hashPorts)
      (JoinRelation join.circuit join.ports) L H G keys play e)
    (accepted : Decision keys e a f κ count coins)
    (clean : ¬ Failure e (Hashed.Relation h cls.circuit cls.ports cls.hashPorts)
      (JoinRelation join.circuit join.ports) L H G keys play κ count coins)
    (zeros : ∀ s, e.start a s → s = List.replicate 36 0#64) :
    ∃ (log : Log) (st : St), log.size = PanZk.Zkvm.CycleCounter.value count ∧
      log.digest L H G = f.digest ∧ f.state = st.cells ∧ Sound (pubs log) st := by
  obtain ⟨log, n, run, d⟩ := join.history res accepted clean
  obtain ⟨st, eq, inv⟩ := run_lineage zeros run
  exact ⟨log, st, n, d, eq, inv⟩

#assert_std_axioms sound_step sound_join run_lineage exercise_origin receipt_lineage


/-- The counters of the class's circuit fit 32 bits: one number read off its entry statement. -/
theorem circuit_cost : progWordCost cls.K.sg cls.padded < 2 ^ 32 := by decide +kernel

/-- The class's circuit fits the `WPRG` format, so its emitted bytes decode to it. -/
theorem circuit_fits : cls.circuit.FitsU32 := cls.circuit_fits circuit_cost

/-- The counters of the Join circuit fit 32 bits. -/
theorem join_cost : progWordCost join.sg join.padded < 2 ^ 32 := by decide +kernel

/-- The Join circuit fits the `WPRG` format. -/
theorem join_fits : join.circuit.FitsU32 := join.circuit_fits join_cost

#assert_std_axioms circuit_fits join_fits

/-- A capability's sequence number is state word `0` and its name words
    `29 .. 35`. -/
def named : Kit.Named cls := ⟨St.seq, St.self, 0, 29, fun _ => rfl, fun _ => rfl⟩

end PanZk.Bushel.Cap
