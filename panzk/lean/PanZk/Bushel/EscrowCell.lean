import PanZk.Bushel.ClassCell
import PanZk.Bushel.EscrowProg

/-!
# The escrow class in the recursive cycle

`circuit` is the compiled circuit of the escrow class (`Escrow.padded`) and
`ports` its registration: the fifty-one state words are the cell's state;
each turn publishes the thirty-four words of its call, seven header words
(the 50-byte digest of the signed call, which no program reads) and the
four result words. `hashPorts` is its one hash port: the call's digest words
`p22 .. p25` are the first four words of the image of nineteen words, the
domain word `p21`, the cell's name (state words `43 .. 50`), the PayWord id
`p0 .. p3`, the allowance `p17 .. p20` and the parties `p15`, `p16`
(`Escrow.chainInput`). Nineteen words are two blocks of the sponge, so the
port is two Keccak instances on every step of the escrow, whatever its
operation.

`relation_step`: the registered relation relates only steps of the escrow
(`Step h`), for every word trace and every image `h`: whatever the trace,
the state before is an escrow state, the published words are a call, a
header and that call's result words, the state after is `Escrow.step`'s,
and the call's digest words are the image of its port's words (`Pinned`).

`history` is `CycleSound.reaches` at this relation: outside the failure
event an accepted receipt of size `n` is a tree of `n` nodes whose every
Step is a `Step h` of the escrow. `accepted_pin`: in every such step an
accepted pin leaves the cell pinned to `chainId h` of its own name.

`receipt_conserves` is what the semantics gives a receiver of a receipt with
no Join: from vacant starts, the cell the receipt publishes holds in escrow
exactly the net of the units its turns published as moved, and once open it
is the object an accepted `open` among those turns named.

Not established here. That a principal authorized a call: the context words
of a call are published, and a receiver compares them with the context it
verified for the call whose digest the header carries. The claims of
`Escrow` a hash port does not carry (`VoucherClaim`, `ActivateClaim`).
`CycleSound.Residual`, which for a registration of the cycle at
`h := CycleWork.portHash perm` includes that the Keccak coprocessor computes
`perm`.
-/

namespace PanZk.Bushel.Escrow

open PanZk.Bushel
open PanZk.Bushel.Kit (W)
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleSound
open PanZk.Zkvm.CycleLanes (HashPort Hashed)

set_option autoImplicit false

/-- The header of a turn: the 50-byte digest of the signed call, as seven
    words. -/
def hdr : Nat := 7

/-- The escrow's hash port: the digest words (arguments `30 .. 33`) are the
    first four words of the image of the domain word (argument `29`), the
    cell's name (state words `43 .. 50`), the PayWord id (arguments
    `8 .. 11`), the allowance (arguments `25 .. 28`) and the two parties
    (arguments `23`, `24`): `Escrow.chainInput` of those words. -/
def chainPort : Kit.Port where
  input := .arg 29 :: (List.range 8).map (fun j => .cell (43 + j)) ++
    (List.range 4).map (fun i => .arg (8 + i)) ++ (List.range 4).map (fun i => .arg (25 + i)) ++
    [.arg 23, .arg 24]
  output := [30, 31, 32, 33]

/-- The escrow as the cycle registers it. -/
def cls : Kit.Class Call St Result Why where
  K := shape
  k := 51
  hdr := hdr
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
  cells_inj := fun _ _ => St.cells_inj
  env_eq := fun _ _ => rfl
  cells_eq := fun _ => rfl
  run := run_words
  ok := escrow_ok
  ticks := escrow_ticks
  k_le := by decide
  hdr_le := by decide
  hashes := [chainPort]

/-- The compiled circuit of the escrow class. -/
def circuit : WordCircuit := cls.circuit

/-- The ports the cycle registers for it. -/
def ports : Ports := cls.ports

/-- The hash ports the cycle registers for it. -/
def hashPorts : List HashPort := cls.hashPorts

/-- A list whose first four words are four words. -/
private theorem take4 {a b c d : W} {o : List W} (e : [a, b, c, d] = o.take 4) :
    (⟨a, b, c, d⟩ : Kit.D4) = first4 o := by
  rcases o with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, o⟩⟩⟩⟩ <;> simp at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  rfl

/-- **The escrow's hash port, in the words of a call.** A call that meets the
    class's hash port at `h` has digest words that are the first four words
    of `h` of `chainInput` of its domain word, the cell's name, its PayWord
    id, its allowance and the two parties it states. -/
theorem ported_pinned {h : List W → List W} {c : Call} {st : St} (hp : cls.Ported h c st) :
    Pinned h c st :=
  take4 (hp chainPort List.mem_cons_self)

/-- One turn of an escrow cell as a step records it, for the image `h` of the
    hash port: from the cells of a state, publishing a call, a header and
    the call's result words, to the cells of the state `Escrow.step` leaves;
    and the call's digest words are the image of its port's words. -/
def Step (h : List W → List W) (s x t : List W) : Prop :=
  ∃ (c : Call) (st : St) (r : Result) (header : List W), header.length = hdr ∧
    s = st.cells ∧ step c st = some r ∧ x = c.words ++ header ++ r.results ∧ t = r.st.cells ∧
    Pinned h c st

/-- **The registered relation of the escrow's circuit relates only steps of
    the escrow**, for every state, published words and successor, and every
    image `h` of its hash port. No assumption is made about how the trace
    was produced. -/
theorem relation_step {h : List W → List W} {s x t : List W}
    (hr : Hashed.Relation h circuit ports hashPorts s x t) : Step h s x t := by
  obtain ⟨c, st, r, header, hlen, es, run, ex, et, hp⟩ := cls.relation_step hr
  exact ⟨c, st, r, header, hlen, es, run, ex, et, ported_pinned hp⟩

/-- **The chain an escrow pins is its own.** In every step of the escrow at
    the image `h`, an accepted pin leaves the cell pinned to `chainId h` of
    the cell's own name, its own PayWord id, the allowance the call states
    and the cell's own two parties. With `relation_step`, this holds of every
    step of the registered relation: a receiver of a receipt does not take
    the chain id from the caller. -/
theorem accepted_pin {h : List W → List W} {s x t : List W} (hs : Step h s x t) :
    ∃ (c : Call) (st : St) (r : Result) (header : List W), s = st.cells ∧
      x = c.words ++ header ++ r.results ∧ t = r.st.cells ∧
      (c.tag = 9 → r.why = 0 →
        r.st.pwChain = chainId h r.st.self r.st.pwId c.allowance r.st.payer r.st.payee) := by
  obtain ⟨c, st, r, header, -, es, run, ex, et, port⟩ := hs
  exact ⟨c, st, r, header, es, ex, et, fun tag why => pin_chain h port ⟨run, why⟩ tag⟩

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {keys : KeyList ι} {play : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}
  {J : List W → List W → List W → List W → Prop}

/-- **The history of an escrow cell.** Outside the failure event, an
    accepted receipt of size `n` under a registration of the escrow's
    circuit is the root of a tree with `n` inner nodes: every leaf at a
    start the registration admits, every Step a step of the escrow, every
    Join an application of the registered join relation, and the tree
    digest is the receipt's.

    Undischarged premise: `Residual` (its docstring names who discharges
    each field). -/
theorem history {h : List W → List W}
    (res : Residual (Hashed.Relation h circuit ports hashPorts) J L H G keys play e)
    (accepted : Decision keys e a f κ count coins)
    (clean : ¬ Failure A (Hashed.Relation h circuit ports hashPorts) J L H G keys play κ count
      coins) :
    ∃ log : Log, log.size = PanZk.Zkvm.CycleCounter.value count ∧
      Run (Step h) J (e.start a) log f.state ∧ log.digest L H G = f.digest := by
  obtain ⟨log, n, run, d⟩ := reaches res accepted clean
  exact ⟨log, n, run.mono (fun _ _ _ r => relation_step r) (fun _ _ _ _ j => j), d⟩

/-! ## What a history without Joins conserves -/

/-- The units one turn published as moved: the amount word of its delta
    when it emitted one. -/
def netOf (x : List W) : Int :=
  if x.getD (34 + hdr + 3) 0 = 1 then (x.getD (34 + hdr + 1) 0).toInt else 0

/-- The net of the units the Steps of a log published as moved. -/
def moved : Log → Int
  | .leaf _ => 0
  | .step p x _ => moved p + netOf x
  | .join l r _ _ => moved l + moved r

private theorem getD_after (a b : List W) (j : Nat) :
    (a ++ b).getD (a.length + j) 0 = b.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem netOf_step (c : Call) (r : Result) (header : List W) (h : header.length = hdr) :
    netOf (c.words ++ header ++ r.results) = net r := by
  have len : (c.words ++ header).length = 41 := by
    rw [List.length_append, h]
    rfl
  have at3 := getD_after (c.words ++ header) r.results 3
  have at1 := getD_after (c.words ++ header) r.results 1
  rw [len] at at3 at1
  unfold netOf net
  rw [show 34 + hdr + 3 = 41 + 3 from rfl, show 34 + hdr + 1 = 41 + 1 from rfl, at3, at1]
  rfl

/-- Among the published turns `ps` is the accepted `open` that named the
    cell of `s`. -/
def OpenedIn (ps : List (List W)) (s : St) : Prop :=
  ∃ (c : Call) (header : List W) (r : Result), c.words ++ header ++ r.results ∈ ps ∧ r.why = 0 ∧
    c.tag = 3 ∧ c.ident = s.self

/-- What a history without Joins keeps, of the log it published: `Inv`, the
    units in escrow are the net of the units its turns published as moved,
    and an open cell is the object an accepted `open` among its turns named. -/
def Kept (log : Log) (s : St) : Prop :=
  Inv s ∧ (escrowed s : Int) = moved log ∧ (s.seq ≠ 0 → OpenedIn (Kit.pubs log) s)

/-- A step keeps `Kept`, of the log with its own turn added. -/
theorem kept_step {p : Log} {c : Call} {s : St} {r : Result} (header : List W)
    (hlen : header.length = hdr) (inv : Kept p s) (h : step c s = some r) :
    Kept (.step p (c.words ++ header ++ r.results) r.st.cells) r.st := by
  obtain ⟨inv, sum, named⟩ := inv
  obtain ⟨inv', sum'⟩ := step_conserves h inv
  refine ⟨inv', ?_, fun opened' => ?_⟩
  · show _ = moved _ + netOf _
    rw [netOf_step c r header hlen, sum', sum]
  · by_cases opened : s.seq = 0
    · have code : r.why = 0 := Classical.byContradiction fun code =>
        opened' (by rw [(step_refused h code).1]; exact opened)
      obtain ⟨tag, self, -⟩ := accepted_born ⟨h, code⟩ opened
      exact ⟨c, header, r, List.mem_cons_self, code, tag, self.symm⟩
    · obtain ⟨c0, h0, r0, mem, code, tag, self⟩ := named opened
      exact ⟨c0, h0, r0, List.mem_cons_of_mem _ mem, code, tag, self.trans (step_self h opened).symm⟩

/-- **A history without Joins conserves the escrowed units and names its
    cell once.** If every leaf is a vacant cell, the state a history of
    escrow steps reaches is an escrow state that meets `Inv` and holds in
    escrow exactly the net of the units its turns published as moved: the
    budget an opening took in, less everything paid out since. If it is
    open, an accepted `open` among the history's turns named the object it
    is, and no later turn changed it.

    `vacant` is a fact about the starts a registration admits; the
    registration's start predicate discharges it (`vacant_of_zeros`). -/
theorem run_conserves {h : List W → List W} {start : List W → Prop}
    (vacant : ∀ s, start s → ∃ st : St, s = st.cells ∧ st.seq = 0)
    {log : Log} {t : List W} (hr : Run (Step h) (fun _ _ _ _ => False) start log t) :
    ∃ st : St, t = st.cells ∧ Kept log st := by
  induction hr with
  | leaf hs =>
    obtain ⟨st, rfl, z⟩ := vacant _ hs
    refine ⟨st, rfl, fun nz => absurd z nz, ?_, fun nz => absurd z nz⟩
    rw [escrowed_vacant st z]
    rfl
  | step _ rel ih =>
    obtain ⟨st, rfl, inv⟩ := ih
    obtain ⟨c, st', r, header, hlen, same, run, rfl, rfl, -⟩ := rel
    obtain rfl := St.cells_inj same
    exact ⟨r.st, rfl, kept_step header hlen inv run⟩
  | join _ _ rel => exact rel.elim

/-- At the constant start of fifty-one zero words every leaf is a vacant
    cell: the `vacant` premise of `run_conserves` and `receipt_conserves`
    for a registration by `cell::Class::kit`, whose Base key
    `CycleBase.base_constant` proves admits that start only. -/
theorem vacant_of_zeros {start : List W → Prop}
    (zeros : ∀ s, start s → s = List.replicate 51 0#64) :
    ∀ s, start s → ∃ st : St, s = st.cells ∧ st.seq = 0 :=
  fun s hs => ⟨cls.vacant, (zeros s hs).trans cls.cells_vacant.symm, rfl⟩

/-- **What a receipt of an escrow cell says.** Under a registration of the
    escrow's circuit and hash port with no Join key whose starts are vacant
    cells, for any image `h` of the port, outside
    the failure event: an accepted receipt of size `n` has a history of `n`
    steps of the escrow whose digest is the receipt's; the state it
    publishes is an escrow state; the units that state holds in escrow are
    the net of the units the `n` turns published as moved; and if the cell
    is open, one of those turns is the accepted `open` that named it.

    Undischarged premises: `Residual`, and `vacant` (the registration's
    start predicate; `vacant_of_zeros` at the constant start). -/
theorem receipt_conserves {h : List W → List W}
    (res : Residual (Hashed.Relation h circuit ports hashPorts) (fun _ _ _ _ => False) L H G keys
      play e)
    (accepted : Decision keys e a f κ count coins)
    (clean : ¬ Failure A (Hashed.Relation h circuit ports hashPorts) (fun _ _ _ _ => False) L H G
      keys play κ count coins)
    (vacant : ∀ s, e.start a s → ∃ st : St, s = st.cells ∧ st.seq = 0) :
    ∃ (log : Log) (st : St), log.size = PanZk.Zkvm.CycleCounter.value count ∧
      log.digest L H G = f.digest ∧ f.state = st.cells ∧ Kept log st := by
  obtain ⟨log, n, run, d⟩ := history res accepted clean
  obtain ⟨st, eq, kept⟩ := run_conserves vacant run
  exact ⟨log, st, n, d, eq, kept⟩

#assert_std_axioms ported_pinned relation_step accepted_pin history kept_step run_conserves
  vacant_of_zeros receipt_conserves


/-- The counters of the class's circuit fit 32 bits: one number read off its entry statement. -/
theorem circuit_cost : progWordCost cls.K.sg cls.padded < 2 ^ 32 := by decide +kernel

/-- The class's circuit fits the `WPRG` format, so its emitted bytes decode to it. -/
theorem circuit_fits : cls.circuit.FitsU32 := cls.circuit_fits circuit_cost

#assert_std_axioms circuit_fits

/-- An escrow's sequence number is state word `8` and its name words
    `44 .. 50`; state word `43` is the class word of the object it is. -/
def named : Kit.Named cls :=
  ⟨St.seq, fun s => s.self.name, 8, 44, fun _ => rfl, fun _ => rfl⟩

end PanZk.Bushel.Escrow
