import Lease

/-!
# Causal authority for one invocation

Check **before** dispatch, when an interruption could leave the effect
visible without a reply. The client may encounter arbitrary Boolean
answers. `false` on a query means a definite negative observation. An RPC
failure or an unparseable answer must interrupt the interpreter.

A trace contains only tags and observations in this invocation. In
particular, the adapter must check that the voucher, journal, raw wire,
receipt and safe lease refer to the same claim. It must not report a
successful persist before durability. This proof does not authenticate
those facts, assume that any RPC will respond, or restore a program
counter across restarts. Each restart begins again with an empty trace.
-/
namespace Lease.Safety

open Activity

abbrev Trace := List (Op × Bool)

def program : Role → Process
  | .worker => worker
  | .relay => relay

/-- Positive and negative *answers*. Absence of a reply is neither. -/
def yes (t : Trace) (op : Op) : Bool := t.contains (op, true)
def no (t : Trace) (op : Op) : Bool := t.contains (op, false)

def terminal : Op → Bool
  | .settled | .expireUsed | .expireUnused | .unearned | .orphaned => true
  | _ => false

/-- Effects must stop at a terminal record or failed prerequisite.
Only a few observations have meaningful negative answers. -/
def continues (o : Op) (b : Bool) : Bool :=
  match o with
  | .finished => !b
  | .early | .earned | .confirmEarly | .claim | .expiredUnpaid
  | .receipt | .known | .hasWire => true
  | _ => b && !terminal o

/-- No choice of a prefix, signature generation (including legacy
reconstruction), or retirement of a nonce in the relay. -/
def workerOnly : Op → Bool
  | .early | .earned | .confirmEarly | .expiredUnpaid
  | .canSelect | .capacity | .estimate | .margin | .sign | .persistClaim
  | .hasWire | .restoreWire | .safeDeadline | .unpaidSafe | .idleNonce
  | .revertedSafe | .nonceEqual | .expireUsed | .expireUnused | .unearned | .orphaned => true
  | .finished | .pin | .claim | .latest | .verifyVoucher | .pinsMatch
  | .readClaim | .receipt | .openForRetry | .known | .nonceMatches | .latestMargin
  | .exactWire | .broadcast | .wait | .succeeded | .paidSafe | .settled => false

/-- The previously selected transaction must be read successfully or a
new selection must already be durable. A signature alone is insufficient. -/
def durable (t : Trace) : Bool :=
  (yes t .claim && yes t .readClaim) || (no t .claim && yes t .persistClaim)

def validated (t : Trace) : Bool :=
  yes t .pin && yes t .verifyVoucher && yes t .pinsMatch

def retryReady (t : Trace) : Bool :=
  validated t && durable t && no t .receipt && yes t .openForRetry &&
    no t .known && yes t .nonceMatches && yes t .latestMargin

def expired (t : Trace) : Bool :=
  yes t .expiredUnpaid && yes t .safeDeadline && yes t .unpaidSafe

/-- The adapter's obligations are independent of the choice of program.
E.g. authentication must precede selection but independent read-only
probes need not have one fixed order. -/
def prerequisites (r : Role) (t : Trace) : Op → Bool
  | .finished => t.isEmpty
  | .early | .earned | .claim | .pin => no t .finished
  | .confirmEarly => yes t .early && yes t .pin
  | .latest => yes t .pin && (r == .relay || no t .early)
  | .verifyVoucher =>
      (yes t .latest || yes t .confirmEarly) &&
      (if r == .relay then yes t .claim else yes t .earned)
  | .expiredUnpaid => yes t .verifyVoucher
  | .pinsMatch => yes t .verifyVoucher && (r == .relay || no t .expiredUnpaid)
  | .canSelect => validated t && no t .claim
  | .capacity => yes t .canSelect
  | .estimate => yes t .capacity
  | .margin => yes t .estimate
  | .sign => validated t && no t .claim && yes t .canSelect && yes t .capacity &&
      yes t .estimate && yes t .margin
  | .persistClaim => yes t .sign
  | .readClaim => yes t .claim && (validated t || expired t)
  | .receipt => durable t && (validated t || (expired t && yes t .idleNonce)) &&
      !yes t .receipt && (!no t .receipt || yes t .known || yes t .wait)
  | .openForRetry => validated t && durable t && no t .receipt
  | .known => no t .receipt && (yes t .openForRetry || yes t .nonceEqual)
  | .nonceMatches => yes t .openForRetry && no t .known
  | .latestMargin => yes t .nonceMatches
  | .hasWire => retryReady t
  | .exactWire => retryReady t && (r == .relay || yes t .hasWire)
  | .restoreWire => retryReady t && no t .hasWire
  | .broadcast => retryReady t && (yes t .exactWire || (r == .worker && yes t .restoreWire))
  | .wait => yes t .broadcast
  | .succeeded => validated t && yes t .receipt
  | .paidSafe => yes t .succeeded
  | .settled => durable t && yes t .receipt && yes t .succeeded && yes t .paidSafe
  | .safeDeadline => yes t .expiredUnpaid
  | .unpaidSafe => yes t .safeDeadline
  | .idleNonce => expired t && yes t .readClaim
  | .revertedSafe => yes t .idleNonce && yes t .receipt
  | .nonceEqual => yes t .idleNonce && no t .receipt
  | .expireUsed => expired t && durable t && yes t .idleNonce && yes t .revertedSafe
  | .expireUnused => expired t && (no t .claim ||
      (durable t && yes t .idleNonce && no t .receipt && yes t .nonceEqual && no t .known))
  | .orphaned => no t .confirmEarly && no t .claim
  | .unearned => yes t .confirmEarly && no t .earned

def allowed (r : Role) (t : Trace) (o : Op) : Bool :=
  (!workerOnly o || r == .worker) &&
  t.all (fun (k, b) => continues k b && (o == .receipt || o != k)) &&
  prerequisites r t o

/-- The worker may have nothing to do. Otherwise a normal return must
follow a successful terminal record. Refusals never imply settlement. -/
def completed (t : Trace) : Bool :=
  yes t .finished || (no t .early && no t .earned) ||
  t.any (fun (o, b) => terminal o && b)

def eligible (r : Role) (t : Trace) : Instr Op → Bool
  | .refuse => true
  | .done => completed t
  | .step op _ _ => allowed r t op

def ready (r : Role) (t : Trace) : Process → Bool
  | .refuse => true
  | .done => completed t
  | .step op _ _ => allowed r t op

/-- All syntactic branches matter. The checker assumes no favored responder. -/
def audit (r : Role) (t : Trace) : Process → Bool
  | .refuse => true
  | .done => completed t
  | .step op y n => allowed r t op &&
      audit r (t ++ [(op,true)]) y && audit r (t ++ [(op,false)]) n

def Checked (r : Role) (h : Trace) (p : Process) : Prop :=
  ∀ t q, seek p t = some q → ready r (h ++ t) q = true

theorem audit_exact (r : Role) (h : Trace) (p : Process) :
    audit r h p = true ↔ Checked r h p := by
  induction p generalizing h with
  | refuse =>
    constructor
    · intro _ t q e
      cases t <;> simp [seek] at e
      subst q
      rfl
    · exact fun _ => rfl
  | done =>
    constructor
    · intro ok t q e
      cases t <;> simp [seek] at e
      subst q
      simpa [audit, ready] using ok
    · intro safe
      simpa [audit, ready] using safe [] .done (by simp [seek])
  | step op y n iy ino =>
    simp only [audit, Bool.and_eq_true, iy, ino]
    constructor
    · intro ok t q e
      cases t with
      | nil =>
        simp [seek] at e
        subst q
        simpa [ready] using ok.1.1
      | cons a t =>
        obtain ⟨k,b⟩ := a
        by_cases eq : op = k
        · subst k
          cases b
          · simpa using ok.2 t q (by simpa [seek] using e)
          · simpa using ok.1.2 t q (by simpa [seek] using e)
        · simp [seek, eq] at e
    · intro safe
      refine ⟨⟨by simpa [ready] using safe [] (.step op y n) (by simp [seek]), ?_⟩, ?_⟩
      · intro t q e
        simpa using safe ((op,true)::t) q (by simpa [seek] using e)
      · intro t q e
        simpa using safe ((op,false)::t) q (by simpa [seek] using e)

theorem audited (r : Role) : audit r [] (program r) = true := by
  cases r <;> decide +kernel

def CheckedPC (r : Role) (c : Code Op) : Prop :=
  ∀ t pc, locate c t = some pc →
    ∃ i, c.rows[pc]? = some i ∧ eligible r t i = true

/-- Exactness includes operation prefixes leading to failure, and states
where a request can be issued but has not yet returned an answer. -/
theorem audit_compiled_iff (r : Role) (p : Process) :
    audit r [] p = true ↔ CheckedPC r (compile p) := by
  rw [audit_exact]
  constructor
  · intro safe t pc here
    rcases compile_prefix p t with ⟨_,bad⟩ | ⟨q,k,src,tgt,sim⟩
    · simp [here] at bad
    have eq := Option.some.inj (tgt.symm.trans here)
    subst k
    have ok : ready r t q = true := safe t q src
    cases sim with
    | done lookup | refuse lookup | step lookup _ _ _ _ => exact ⟨_, lookup, ok⟩
  · intro safe t q src
    rcases compile_prefix p t with ⟨bad,_⟩ | ⟨q',k,hit,tgt,sim⟩
    · simp [src] at bad
    have eq := Option.some.inj (hit.symm.trans src)
    subst q'
    obtain ⟨i,read,ok⟩ := safe t k tgt
    cases sim with
    | done lookup | refuse lookup | step lookup _ _ _ _ =>
      have eq := Option.some.inj (read.symm.trans lookup)
      subst i
      exact ok

theorem compiled_safe (r : Role) : CheckedPC r (compile (program r)) :=
  (audit_compiled_iff r _).mp (audited r)

theorem worker_safe : CheckedPC .worker (compile worker) := compiled_safe .worker
theorem relay_safe : CheckedPC .relay (compile relay) := compiled_safe .relay

theorem permit (r : Role) {t : Trace} {pc y n : Nat} {op : Op}
    (reached : locate (compile (program r)) t = some pc)
    (atPC : (compile (program r)).rows[pc]? = some (.step op y n)) :
    allowed r t op = true := by
  obtain ⟨i,hit,ok⟩ := compiled_safe r t pc reached
  have eq := Option.some.inj (hit.symm.trans atPC)
  subst i
  exact ok

/-- A prefix at which the machine could issue `op`. No assumption about
the next reply, including whether it arrives. -/
def Issues (r : Role) (t : Trace) (op : Op) : Prop :=
  ∃ pc y n, locate (compile (program r)) t = some pc ∧
    (compile (program r)).rows[pc]? = some (.step op y n)

variable {r : Role} {t : Trace} {op : Op}

theorem Issues.licensed (h : Issues r t op) : allowed r t op = true := by
  obtain ⟨_,_,_,reach,hit⟩ := h
  exact permit r reach hit

theorem Issues.requires (h : Issues r t op) : prerequisites r t op = true := by
  have e := h.licensed
  simp only [allowed, Bool.and_eq_true] at e
  exact e.2

theorem relay_no_worker_ops (h : Issues .relay t op) : workerOnly op = false := by
  have e := h.licensed
  simp only [allowed, Bool.and_eq_true] at e
  simpa using e.1.1

theorem signature_after_checks (h : Issues r t .sign) :
    r = .worker ∧ (.claim,false) ∈ t ∧ (.verifyVoucher,true) ∈ t ∧
    (.capacity,true) ∈ t ∧ (.estimate,true) ∈ t ∧ (.margin,true) ∈ t := by
  have e := h.licensed
  simp only [allowed, workerOnly, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq, prerequisites, validated, yes, no, List.contains_iff_mem] at e
  obtain ⟨⟨role,_⟩,⟨⟨⟨⟨⟨⟨⟨_,voucher⟩,_⟩,fresh⟩,_⟩,funds⟩,gas⟩,time⟩⟩ := e
  exact ⟨role, fresh, voucher, funds, gas, time⟩

theorem broadcast_authority (h : Issues r t .broadcast) :
    ((.readClaim,true) ∈ t ∨ (.persistClaim,true) ∈ t) ∧
    (.receipt,false) ∈ t ∧ (.known,false) ∈ t ∧
    (.nonceMatches,true) ∈ t ∧ (.latestMargin,true) ∈ t ∧
    ((.exactWire,true) ∈ t ∨ (r = .worker ∧ (.restoreWire,true) ∈ t)) := by
  have e := h.requires
  simp only [prerequisites, retryReady, durable, yes, no, Bool.and_eq_true,
    Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨_,d⟩,missing⟩,_⟩,absent⟩,nonce⟩,margin⟩,wire⟩ := e
  exact ⟨d.imp And.right And.right, missing, absent, nonce, margin, wire⟩

theorem expiry_requires_safe_absence (h : Issues r t .expireUnused) :
    (.safeDeadline,true) ∈ t ∧ (.unpaidSafe,true) ∈ t ∧
    ((.claim,false) ∈ t ∨ ((.receipt,false) ∈ t ∧ (.nonceEqual,true) ∈ t ∧ (.known,false) ∈ t)) := by
  have e := h.requires
  simp only [prerequisites, expired, yes, no, Bool.and_eq_true, Bool.or_eq_true,
    List.contains_iff_mem] at e
  obtain ⟨⟨⟨_,d⟩,unpaid⟩,accounted⟩ := e
  exact ⟨d,unpaid,accounted.imp_right fun x => ⟨x.1.1.2,x.1.2,x.2⟩⟩


/-- A single invocation cannot dispatch an operation twice, except that a
missing receipt may be polled again. In particular there is at most one
send attempt, even counting an interrupted one. -/
theorem Issues.once (h : Issues r t op) (ne : op ≠ .receipt) (b : Bool) :
    (op,b) ∉ t := by
  intro mem
  have e := h.licensed
  simp only [allowed, Bool.and_eq_true] at e
  have prior := List.all_eq_true.mp e.1.2 _ mem
  simp [ne] at prior

/-- Locate an earlier request from its appearance in a reachable
transcript. This uses protocol semantics, not the checker's guards. -/
private theorem before {rows : List (Instr Op)} {pc k : Nat} {u v : Trace} {b : Bool}
    (here : locateFrom rows pc (u ++ (op,b) :: v) = some k) :
    ∃ i y n, locateFrom rows pc u = some i ∧ rows[i]? = some (.step op y n) := by
  induction u generalizing pc with
  | nil =>
    simp only [List.nil_append, locateFrom] at here
    split at here
    · rename_i name y n lookup
      split at here
      · rename_i eq
        subst name
        exact ⟨pc, y, n, rfl, lookup⟩
      · contradiction
    · contradiction
  | cons e u ih =>
    obtain ⟨a,b'⟩ := e
    simp only [List.cons_append, locateFrom] at here
    split at here
    · rename_i name y n lookup
      split at here
      · rename_i eq
        simpa only [locateFrom, lookup, ite_eq_left eq] using ih here
      · contradiction
    · contradiction

theorem Issues.prior {a : Op} {b : Bool} (h : Issues r t op) (seen : (a,b) ∈ t) :
    ∃ u v : Trace, t = u ++ (a,b)::v ∧ Issues r u a := by
  obtain ⟨u,v,eq⟩ := List.append_of_mem seen
  obtain ⟨pc,_,_,reach,_⟩ := h
  rw [eq] at reach
  exact ⟨u,v,eq,before reach⟩

/-- Settlement needs the durable choice before the positive receipt,
the receipt before its success check, and success before the safe ledger
check. A positive RPC result alone cannot certify this record. -/
theorem settlement_order (h : Issues r t .settled) :
    ∃ a b c d : Trace, durable a = true ∧
      t = a ++ (.receipt,true) :: (b ++ (.succeeded,true) :: (c ++ (.paidSafe,true) :: d)) := by
  have e := h.requires
  simp only [prerequisites, yes, List.contains_iff_mem, Bool.and_eq_true] at e
  obtain ⟨u,d,eq,hp⟩ := h.prior e.2
  have pay := hp.requires
  simp only [prerequisites, yes, List.contains_iff_mem] at pay
  obtain ⟨v,c,eq',hs⟩ := hp.prior pay
  have success := hs.requires
  simp only [prerequisites, yes, List.contains_iff_mem, Bool.and_eq_true] at success
  obtain ⟨a,b,eq'',hr⟩ := hs.prior success.2
  have recd := hr.requires
  simp only [prerequisites, Bool.and_eq_true] at recd
  exact ⟨a,b,c,d,recd.1.1.1,by simp [eq, eq', eq'']⟩

/-- Interrupted external actions may have happened. No purity, honesty
or determinism is required of the host relation for this location fact. -/
private theorem locate_interrupted {S : Type} {f : S → Op → Option Bool → S → Prop}
    {rows : List (Instr Op)} {s u : S} {pc : Nat}
    (h : Executes f rows pc s t (.interrupted op) u) :
    ∃ k y n, locateFrom rows pc t = some k ∧ rows[k]? = some (.step op y n) := by
  generalize eq : Stop.interrupted op = z at h
  induction h with
  | done | refuse => contradiction
  | interrupt hit _ =>
    cases eq
    exact ⟨_,_,_,rfl,hit⟩
  | answer hit _ _ ih =>
    simpa [locateFrom, hit] using ih eq

theorem interrupted_safe {S : Type} {f : S → Op → Option Bool → S → Prop} {s u : S}
    (h : Executes f (compile (program r)).rows (compile (program r)).entry s t (.interrupted op) u) :
    Issues r t op := locate_interrupted h

/-! Negative controls on the actual compiled programs. A rewrite replacing
an operation by its positive arm still produces a well-formed control
table. Each mutation below violates the independent safety contract. -/
private def bypass (o : Op) : Process → Process
  | .done => .done
  | .refuse => .refuse
  | .step k y n =>
    if k = o then bypass o y else .step k (bypass o y) (bypass o n)

theorem unsafe_mutations :
    ¬ CheckedPC .worker (compile (bypass .persistClaim worker)) ∧
    ¬ CheckedPC .relay (compile (bypass .exactWire relay)) ∧
    ¬ CheckedPC .relay (compile (bypass .paidSafe relay)) ∧
    ¬ CheckedPC .worker (compile (bypass .revertedSafe worker)) ∧
    ¬ CheckedPC .relay (compile worker) := by
  simp only [← audit_compiled_iff]
  decide +kernel

end Lease.Safety
