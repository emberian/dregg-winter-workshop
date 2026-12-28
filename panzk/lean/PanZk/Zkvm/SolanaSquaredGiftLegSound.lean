-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredGiftLeg
import PanZk.Zkvm.SolanaSquaredDirectoryHeader

/-!
# What an accepted leg of the gift board says

`Run` is the statement of one accepted run of `GiftLeg.book k`: the account before and after differ in the root of the board and
the word of what is held, and in nothing else. One act of `GiftBoard` was taken on one path of 64 siblings. The outputs name the
gain that the act has, and the transaction is of the two legs that the act requires.

* `book_run`: every accepted run of the four books is a `Run`.
* `Run.step`: over a board whose books are kept (`GiftBoard.Books`), a run is one step of it, and they are kept.
* `Run.approval`: the child of an approval is a proof of the program that the directory's authority pins, of the statement that the web
  account's challenge is of a registration whose fee nullifier is the approved leaf.
-/
namespace PanZk.Zkvm.SolanaSquared.GiftLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.Closing (meets_of_bwp regionC_id)
open PanZk.Zkvm.SolanaSquared.DirectoryFrame
  (Wire Frame header_bwp headerBlock_eq headerBlock commitM commitM_bwp limbM limbM_bwp siblings requireChildM requireChildM_bwp Answers ExtendsPath receiver_proof)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Node)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild
  (ts12Hash32M ts12Hash32M_bwp ts12Perm32 framedSegs framedBytes strBytes leBytesN dgBytes hashRegisterM hashRegisterM_bwp hashRegister
   commitD50M commitD50M_bwp commitD50 SegW keccakP12Perm leBytesN_length dgBytes_length)
open PanZk.Zkvm.SolanaSquared.GiftBoard
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentMachine (IsMachine has_of machineBook ids describes nameOf readBy Child IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## The statement -/

/-- What this program opens of the account that the directory, the studio and the doors share. -/
structure Account where
  state : Dg
  studio : Dg
  doors : Dg
  config : Dg
  names : List Dg
  slot : Word
  held : Word
  root : Dg
  log : Dg

def Account.metaBlocks (a : Account) : List Dg := a.names ++ [⟨a.slot, a.held, 0#64, 0#64⟩, a.root, a.log]
def Account.frame (a : Account) (H : Comp) : Frame := ⟨H a.state (chain H a.metaBlocks), a.studio, a.doors, a.config⟩
def Account.commit (a : Account) (H : Comp) : Dg := (a.frame H).commit H

structure Account.AskedIn (a : Account) (H : Comp) (Q : Asked) : Prop where
  frame : (a.frame H).AskedIn H Q
  leaf : Q a.state (chain H a.metaBlocks)
  parts : ChainIn H Q Dg.zero a.metaBlocks

/-- The digest of a transaction of two legs without exits. -/
def twoLegs (H : Comp) (salt one two : Dg) : Dg := H (H (H Dg.zero (H salt Dg.zero)) one) two

/-- The salt of a payment that makes the note `note`, as `shielded_note::shield_salt` and Solana's reading of the pool's leg have it. -/
def shieldSalt (P : Permutation) (note : Dg) (nonce : Word) : Dg :=
  ts12Perm32 P 0x1F (framedBytes (strBytes "solana-squared.shield/v1") [dgBytes note, leBytesN 8 nonce])

/-- The hashes of `twoLegs` were asked. -/
def TwoLegsIn (H : Comp) (Q : Asked) (salt one two : Dg) : Prop :=
  Q salt Dg.zero ∧ Q Dg.zero (H salt Dg.zero) ∧ Q (H Dg.zero (H salt Dg.zero)) one ∧ Q (H (H Dg.zero (H salt Dg.zero)) one) two

/-- Each word eight bits further on, after `p`. -/
def joins : Word → List Word → List Word
  | _, [] => []
  | p, y :: l => (p >>> 8 ||| y <<< 56) :: joins y l

/-- The commitment of a note of `value` lamports, as `DrgPool5Note::commitment` and Solana's reading of a payment into notes have it. -/
def noteOf (P : Permutation) (value : Word) (owner : Dg) (s0 s1 s2 : Word) : Dg :=
  let o := P (0x01354e50475244#64 :: joins 0#64 ([0#64, 0#64, 0#64, value] ++ owner.words ++ [0#64, 0#64, 0#64, 0#64, s0, s1, s2, 0x9f#64]) ++
    List.replicate 8 0#64)
  ⟨o.getD 0 0#64, o.getD 1 0#64, o.getD 2 0#64, o.getD 3 0#64⟩

/-- `note` is a note of lamports, of `value` of them. -/
def IsOf (P : Permutation) (note : Dg) (value : Word) : Prop := ∃ owner s0 s1 s2, note = noteOf P value owner s0 s1 s2

/-- Where the leg is, as the batch is told. -/
structure Place where
  tx : Dg
  key : Dg
  inst : Dg
  nonce : Word
  slot : Word

/-- Original inputs shared by all four entries, read before the act. -/
def accountAt (mem : Heap) (cfg : Dg) : Account :=
  let b := headerBlock mem 0#64
  ⟨b 8, b 9, b 10, cfg, [b 12, b 13, b 14, b 15, b 16],
    (mem 34#64).1, (mem 34#64).2, b 18, b 19⟩

def placeAt (mem : Heap) : Place :=
  let b := headerBlock mem 0#64
  ⟨b 0, b 1, b 11, (mem 4#64).1, (mem 4#64).2⟩

def termsAt (mem : Heap) : Terms :=
  let b := headerBlock mem 0#64
  ⟨b 20, b 21, b 22, b 23, b 24, b 25, b 26, (mem 54#64).1, (mem 54#64).2⟩

def payeeAt (mem : Heap) : Payee :=
  let b := headerBlock mem 0#64
  ⟨b 28, b 29, b 30⟩

def actAt (mem : Heap) : Kind → Act
  | .lock => .lock (termsAt mem)
  | .approve => .approve (termsAt mem) (payeeAt mem)
  | .graduate => .graduate (termsAt mem) (payeeAt mem)
  | .refund => .refund (termsAt mem)

/-- A lock checks the refund note in advance. Approval checks the note
which graduation will pay. The two payments check their respective notes again. -/
def targetAt (mem : Heap) : Kind → Dg
  | .lock | .refund => (termsAt mem).back
  | .approve | .graduate => (payeeAt mem).note

def noteAt (P : Permutation) (mem : Heap) : Dg :=
  noteOf P (termsAt mem).value (headerBlock mem 0#64 54)
    (mem 110#64).1 (mem 110#64).2 (mem 111#64).1

/-- What the child of an approval was asked, on a claim of the web account behind `t.policy`. -/
structure Claim where
  identity : Dg
  salt : Dg
  name : D50
  home : D50
  toprf : D50
  owner : Dg
  record : Dg
  blob : Dg
  lease : Word

private def nodeAt (mem : Heap) (i : Nat) : D50 :=
  let w := PanZk.Zkvm.MlDsaBook.wd mem 0#64
  ⟨w (4*i), w (4*i+1), w (4*i+2), w (4*i+3), w (4*i+4), w (4*i+5), w (4*i+6)⟩

/-- The registration in blocks 32 through 43 of this approval. -/
def claimAt (mem : Heap) : Claim :=
  let b := headerBlock mem 0#64
  ⟨b 32, b 33, nodeAt mem 34, nodeAt mem 36, nodeAt mem 38, b 40, b 41, b 42, (mem 86#64).1⟩

/-- The registration that the web account's challenge is of. Its fee nullifier is the approved leaf. -/
def Claim.statement (c : Claim) (H : Comp) (P : Permutation) (t : Terms) (p : Payee) : D50 :=
  hashRegister P c.home c.toprf c.name 3#64 c.owner c.record c.blob c.lease ((Stage.approved p).leaf H t)

def Claim.factBlocks (c : Claim) (H : Comp) (P : Permutation) (t : Terms) (p : Payee) : List Dg :=
  [commitD50 H c.name, commitD50 H (c.statement H P t p), c.identity]
def Claim.fact (c : Claim) (H : Comp) (P : Permutation) (t : Terms) (p : Payee) : Dg := chain H (c.factBlocks H P t p)

/-- The compression query of a 50-byte value, including its final limb. -/
def commitAsked (Q : Asked) (d : D50) : Prop :=
  Q ⟨d.a, d.b, d.c, d.d⟩ ⟨d.e, d.f, d.g, 0#64⟩

/-- The receiver needs both inner queries as well as the chain to identify
the exact name and registration from its settled root. The approval program
itself asks all three. -/
structure Claim.AskedIn (c : Claim) (H : Comp) (Q : Asked) (P : Permutation) (t : Terms) (p : Payee) : Prop where
  name : commitAsked Q c.name
  statement : commitAsked Q (c.statement H P t p)
  chain : ChainIn H Q Dg.zero (c.factBlocks H P t p)

/-- The parts of the directory's authority that a registration of a web name is not told: the credential shape, the treasury, the lease,
the roster of the naming seats, the web policy's five blocks, and the name of the receiver of web names. -/
structure Authority where
  credentials : Dg
  treasury : Dg
  lease : Dg
  roster : Dg
  policy : Dg × Dg × Dg × Dg × Dg
  web : Dg

def authorityAt (mem : Heap) : Authority :=
  let b := headerBlock mem 0#64
  ⟨b 44, b 45, b 46, b 47, (b 48, b 49, b 50, b 51, b 52), b 53⟩

def Authority.webBlocks (u : Authority) : List Dg := [u.policy.1, u.policy.2.1, u.policy.2.2.1, u.policy.2.2.2.1, u.policy.2.2.2.2, u.web]
def Authority.directoryBlocks (u : Authority) (H : Comp) (toprf home : D50) : List Dg :=
  [commitD50 H toprf, commitD50 H home, u.treasury, u.lease, u.roster, chain H u.webBlocks]
def Authority.blocks (u : Authority) (H : Comp) (toprf home : D50) : List Dg := [chain H (u.directoryBlocks H toprf home), u.credentials]

structure Authority.AskedIn (u : Authority) (H : Comp) (Q : Asked) (toprf home : D50) : Prop where
  top : ChainIn H Q Dg.zero (u.blocks H toprf home)
  directory : ChainIn H Q Dg.zero (u.directoryBlocks H toprf home)
  web : ChainIn H Q Dg.zero u.webBlocks

/-- An authority is of one receiver of web names, one naming key and one home. -/
theorem Authority.pins (nb : ¬ Book.Broken H Q) {u v : Authority} {t h t' h' : D50} (a : u.AskedIn H Q t h) (b : v.AskedIn H Q t' h')
    (e : chain H (u.blocks H t h) = chain H (v.blocks H t' h')) :
    u.web = v.web ∧ commitD50 H t = commitD50 H t' ∧ commitD50 H h = commitD50 H h' := by
  have e := (List.cons.inj (chain_eq nb a.top b.top e)).1
  have e := chain_eq nb a.directory b.directory e
  simp only [Authority.directoryBlocks, List.cons.injEq, and_true] at e
  have w := chain_eq nb a.web b.web e.2.2.2.2.2
  simp only [Authority.webBlocks, List.cons.injEq, and_true] at w
  exact ⟨w.2.2.2.2.2, e.1, e.2.1⟩

/-- The gift leg checks a note of the exact value and binds its salt and
the two keys. A credit on the notes account needs a separate check. -/
def Pays (H : Comp) (Q : Asked) (P : Permutation) (at_ : Place) (t : Terms) (note : Dg) : Prop :=
  IsOf P note t.value ∧ at_.tx = twoLegs H (shieldSalt P note at_.nonce) at_.key t.notes ∧ TwoLegsIn H Q (shieldSalt P note at_.nonce) at_.key t.notes

/-- What each act has to show beside the board. -/
def Shows (H : Comp) (Q : Asked) (P : Permutation) (C : SRec → Prop) (mem : Heap) (at_ : Place) (auth config : Dg) : Act → Prop
  | .lock t => at_.slot.toNat < t.expires.toNat ∧ IsOf P t.back t.value ∧ ∃ payer, at_.tx = twoLegs H (Stage.open_.leaf H t) payer at_.key ∧
      TwoLegsIn H Q (Stage.open_.leaf H t) payer at_.key
  | .approve t p => at_.slot.toNat < t.expires.toNat ∧ IsOf P p.note t.value ∧
      let c := claimAt mem
      let u := authorityAt mem
      (t.policy = H c.identity c.salt ∧ Q c.identity c.salt) ∧
      auth = chain H (u.blocks H c.toprf c.home) ∧ u.AskedIn H Q c.toprf c.home ∧ c.AskedIn H Q P t p ∧
      Answers C mem (mem 5#64).1 u.web config Dg.zero (c.fact H P t p)
  | .graduate t p => ((∃ seed, t.lock = H seed t.id ∧ Q seed t.id) ∨ t.expires.toNat ≤ at_.slot.toNat) ∧ Pays H Q P at_ t p.note
  | .refund t => t.expires.toNat ≤ at_.slot.toNat ∧ Pays H Q P at_ t t.back

def Kind.of : Act → Kind
  | .lock _ => .lock
  | .approve _ _ => .approve
  | .graduate _ _ => .graduate
  | .refund _ => .refund

/-- **An accepted run.** -/
structure Run (H : Comp) (Q : Asked) (P : Permutation) (C : SRec → Prop) (mem : Heap) (k : Kind) (pre config : Dg) (ret : Word)
    (a : Account) (at_ : Place) (act : Act) (auth root : Dg) (held : Word) : Prop where
  kind : Kind.of act = k
  opened : a.config = config
  terms : ∃ edit gate studio, config = chain H [auth, edit, gate, studio] ∧ ChainIn H Q Dg.zero [auth, edit, gate, studio]
  names : a.names.length = 5
  before : pre = a.commit H
  after : recAt mem (mem ret).1 = ({ a with root := root, held := held } : Account).commit H
  asked : a.AskedIn H Q
  asked' : ({ a with root := root, held := held } : Account).AskedIn H Q
  outs : (List.range 17).map (spineWord mem (mem ret).2) =
    [0#64, act.gain, 0#64] ++ at_.tx.words ++ [at_.nonce, at_.slot] ++ at_.key.words ++ at_.inst.words
  path : ∃ l : List Dg, l.length = 64 ∧ Path H Q l (slotOf H act.terms.id) (chain H (act.before H)) a.root ∧
    Path H Q l (slotOf H act.terms.id) (chain H (act.after H)) root
  blocks : ChainIn H Q Dg.zero act.terms.blocks
  found : ChainIn H Q Dg.zero (act.before H)
  left : ChainIn H Q Dg.zero (act.after H)
  moves : act.Moves a.held held
  shows : Shows H Q P C mem at_ auth config act

/-! ## Fragments -/

/-- The words are defined, and the zero word is zero. -/
structure Laid.Ok (x : Laid) (V : Nat → Word) (n : Nat) : Prop where
  zero : x.zero.id < n
  w : ∀ i, (x.w i).id < n
  is0 : V x.zero.id = 0#64

theorem Laid.Ok.mono {x : Laid} {V : Nat → Word} {n m : Nat} (h : x.Ok V n) (l : n ≤ m) : x.Ok V m :=
  ⟨Nat.lt_of_lt_of_le h.zero l, fun i => Nat.lt_of_lt_of_le (h.w i) l, h.is0⟩
theorem Laid.Ok.b {x : Laid} {V : Nat → Word} {n : Nat} (h : x.Ok V n) (i : Nat) : (x.b i).Lt n := ⟨h.w _, h.w _, h.w _, h.w _⟩
theorem Laid.Ok.z {x : Laid} {V : Nat → Word} {n : Nat} (h : x.Ok V n) : x.z.Lt n := ⟨h.zero, h.zero, h.zero, h.zero⟩
theorem Laid.Ok.zv {x : Laid} {V : Nat → Word} {n : Nat} (h : x.Ok V n) : x.z.v V = Dg.zero := Dg.ext h.is0 h.is0 h.is0 h.is0
theorem Laid.Ok.node {x : Laid} {V : Nat → Word} {n : Nat} (h : x.Ok V n) (i : Nat) : (x.node i).Lt n :=
  ⟨h.b i, h.w _, h.w _, h.w _⟩

/-- The account as the words have it. -/
def Laid.account (x : Laid) (V : Nat → Word) (config : Dg) : Account where
  state := (x.b 8).v V
  studio := (x.b 9).v V
  doors := (x.b 10).v V
  config := config
  names := [(x.b 12).v V, (x.b 13).v V, (x.b 14).v V, (x.b 15).v V, (x.b 16).v V]
  slot := V (x.w 68).id
  held := V x.held.id
  root := (x.b 18).v V
  log := (x.b 19).v V

def Laid.terms (x : Laid) (V : Nat → Word) : Terms :=
  ⟨(x.b 20).v V, (x.b 21).v V, (x.b 22).v V, (x.b 23).v V, (x.b 24).v V, (x.b 25).v V, (x.b 26).v V, V x.value.id, V x.expires.id⟩

def Laid.payee (x : Laid) (V : Nat → Word) : Payee := ⟨(x.b 28).v V, (x.b 29).v V, (x.b 30).v V⟩
def Laid.place (x : Laid) (V : Nat → Word) : Place := ⟨(x.b 0).v V, (x.b 1).v V, (x.b 11).v V, V (x.w 8).id, V x.slot.id⟩

section
variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {x : Laid}

/-- `chainM` from the zero digest. -/
theorem chain0_bwp (hs : IsComp H Q sponge) (hx : x.Ok V n) (l : List DW) (hl : ∀ y ∈ l, y.Lt n) :
    SemBWP mem sponge C V g true n es (chainM x.z l) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      (o.v V = chain H (l.map (DW.v V)) ∧ ChainIn H Q Dg.zero (l.map (DW.v V)))) :=
  (chainM_bwp hs l hx.z hl).weaken fun _ _ _ _ ⟨le, lt, h⟩ => by
    have h := h rfl
    rw [hx.zv] at h
    exact ⟨le, lt, h⟩

def Laid.Read (x : Laid) (mem : Heap) (V : Nat → Word) : Prop :=
  ∀ j < 4 * blocksRead, V (x.w j).id = PanZk.Zkvm.MlDsaBook.wd mem 0#64 j

theorem Laid.Read.block (read : x.Read mem V) (i : Nat) (hi : i < blocksRead) :
    (x.b i).v V = headerBlock mem 0#64 i :=
  headerBlock_eq (w := x.w) read i (by omega)

private theorem Laid.Read.node (read : x.Read mem V) (i : Nat) (hi : i + 1 < blocksRead) :
    (x.node i).val V = nodeAt mem i := by
  unfold DirectoryIndex.Node.val Laid.node Laid.b nodeAt
  dsimp only
  rw [read _ (by omega), read _ (by omega), read _ (by omega), read _ (by omega),
      read _ (by omega), read _ (by omega), read _ (by omega)]

theorem Laid.Read.account (read : x.Read mem V) (cfg : Dg) :
    x.account V cfg = accountAt mem cfg := by
  unfold Laid.account Laid.held
  rw [read.block 8 (by decide), read.block 9 (by decide), read.block 10 (by decide),
    read.block 12 (by decide), read.block 13 (by decide), read.block 14 (by decide),
    read.block 15 (by decide), read.block 16 (by decide), read 68 (by decide), read 69 (by decide),
    read.block 18 (by decide), read.block 19 (by decide)]
  rfl

theorem Laid.Read.terms (read : x.Read mem V) : x.terms V = termsAt mem := by
  unfold Laid.terms Laid.value Laid.expires
  rw [read.block 20 (by decide), read.block 21 (by decide), read.block 22 (by decide),
    read.block 23 (by decide), read.block 24 (by decide), read.block 25 (by decide),
    read.block 26 (by decide), read 108 (by decide), read 109 (by decide)]
  rfl

theorem Laid.Read.payee (read : x.Read mem V) : x.payee V = payeeAt mem := by
  unfold Laid.payee
  rw [read.block 28 (by decide), read.block 29 (by decide), read.block 30 (by decide)]
  rfl

theorem Laid.Read.place (read : x.Read mem V) : x.place V = placeAt mem := by
  unfold Laid.place Laid.slot
  rw [read.block 0 (by decide), read.block 1 (by decide), read.block 11 (by decide),
    read 8 (by decide), read 9 (by decide)]
  rfl

/-- Construct the actual layout returned by `layM`. Even the default
wire must be in scope. All in-range header words read from address zero. -/
private theorem laid_of_header {zero : Wire} {ws : List Wire}
    (hz : zero.id < n) (z : V zero.id = 0#64) (hw : ∀ w ∈ ws, w.id < n)
    (reads : ∀ j < 2 * (2 * blocksRead),
      V (ws.toArray[j]?.getD zero).id = PanZk.Zkvm.MlDsaBook.wd mem (V zero.id) j) :
    let x : Laid := ⟨zero, fun i => ws.toArray[i]?.getD zero⟩
    x.Ok V n ∧ x.Read mem V := by
  rw [z] at reads
  refine ⟨⟨hz, fun i => ?_, z⟩, reads⟩
  have e : ws.toArray[i]? = ws[i]? := by simp
  show (ws.toArray[i]?.getD zero).id < n
  rw [e]
  cases h : ws[i]? with
  | none => exact hz
  | some u => exact hw u (List.mem_of_getElem? h)

theorem layM_bwp : SemBWP mem sponge C V g true n es layM (fun o m _ => n ≤ m ∧ o.Ok V m ∧ o.Read mem V) := by
  unfold layM
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro zero n₁ _ _ ⟨l₁, hz, _, z⟩
  refine (header_bwp (2 * blocksRead) zero hz).step ?_
  intro ws n₂ _ _ ⟨l₂, hw, reads⟩
  exact .pure fun _ _ _ => ⟨by omega, laid_of_header (Nat.lt_of_lt_of_le hz l₂) z hw reads⟩

theorem accountM_bwp (hs : IsComp H Q sponge) (hx : x.Ok V n) {config root : DW} {held : Wire}
    (hc : config.Lt n) (hr : root.Lt n) (hh : held.id < n) :
    let a : Account := { x.account V (config.v V) with root := root.v V, held := V held.id }
    SemBWP mem sponge C V g true n es (accountM x config root held) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      (o.v V = a.commit H ∧ a.AskedIn H Q)) := by
  intro a
  unfold accountM
  refine (chain0_bwp hs hx _ ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hx.b _ | exact hr | exact ⟨hx.w _, hh, hx.zero, hx.zero⟩
  intro mt n₁ _ _ ⟨l₁, hm, em, qm⟩
  refine (hashD_bwp hs ((hx.b 8).mono l₁) hm).step ?_
  intro d n₂ _ _ ⟨l₂, hd, h⟩
  obtain ⟨ed, qd⟩ := h rfl
  refine (commitM_bwp hs hd ((hx.b 9).mono (by omega)) ((hx.b 10).mono (by omega)) (hc.mono (by omega))).weaken ?_
  intro o m _ _ ⟨l₃, ho, eo, qo⟩
  have eq : [(x.b 12), x.b 13, x.b 14, x.b 15, x.b 16, ⟨x.w 68, held, x.zero, x.zero⟩, root, x.b 19].map (DW.v V) = a.metaBlocks := by
    simp only [List.map_cons, List.map_nil, a, Laid.account, Account.metaBlocks, List.cons_append, List.nil_append]
    rw [show (⟨x.w 68, held, x.zero, x.zero⟩ : DW).v V = ⟨V (x.w 68).id, V held.id, 0#64, 0#64⟩ from Dg.ext rfl rfl hx.is0 hx.is0]
  rw [eq] at em qm
  rw [em] at ed qd
  have f : (⟨d.v V, (x.b 9).v V, (x.b 10).v V, config.v V⟩ : Frame) = a.frame H := by rw [ed]; rfl
  rw [f] at eo qo
  exact ⟨by omega, ho, eo, ⟨qo, qd, qm⟩⟩

/-- What `openM` establishes, in terms of the words. -/
structure Opened (H : Comp) (Q : Asked) (x : Laid) (V : Nat → Word) (config pre : Dg) : Prop where
  terms : config = chain H [(x.b 3).v V, (x.b 4).v V, (x.b 5).v V, (x.b 6).v V]
  termsIn : ChainIn H Q Dg.zero [(x.b 3).v V, (x.b 4).v V, (x.b 5).v V, (x.b 6).v V]
  pre : pre = (x.account V config).commit H
  asked : (x.account V config).AskedIn H Q

theorem openM_bwp (hs : IsComp H Q sponge) (hx : x.Ok V n) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (openM x) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      (o.v V = (dwAt 6).v V ∧ Opened H Q x V ((dwAt 6).v V) ((dwAt 2).v V))) := by
  unfold openM
  refine (chain0_bwp hs hx _ ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> exact hx.b _
  intro c n₁ _ _ ⟨l₁, hc, ec, qc⟩
  refine (sameD_bwp hc (by dlt)).step ?_
  intro _ n₂ _ _ ⟨l₂, s⟩
  have s := s rfl
  refine (accountM_bwp hs (hx.mono (by omega)) (hc.mono l₂) ((hx.b 18).mono (by omega)) (Nat.lt_of_lt_of_le (hx.w 69) (by omega))).step ?_
  intro p n₃ _ _ ⟨l₃, hp, ep, qp⟩
  refine (sameD_bwp hp (by dlt)).step ?_
  intro _ n₄ _ _ ⟨l₄, t⟩
  have t := t rfl
  rw [s] at ep qp ec
  exact .pure fun _ _ _ => ⟨by omega, hc.mono (by omega), s, ⟨ec, qc, t.symm.trans ep, qp⟩⟩

theorem twoLegsM_bwp (hs : IsComp H Q sponge) (hx : x.Ok V n) {salt one two : DW} (h₀ : salt.Lt n) (h₁ : one.Lt n) (h₂ : two.Lt n) :
    SemBWP mem sponge C V g true n es (twoLegsM x.z salt one two) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      (o.v V = twoLegs H (salt.v V) (one.v V) (two.v V) ∧ TwoLegsIn H Q (salt.v V) (one.v V) (two.v V))) := by
  unfold twoLegsM
  refine (hashD_bwp hs h₀ hx.z).step ?_
  intro a n₁ _ _ ⟨l₁, ha, ea⟩
  refine (hashD_bwp hs (hx.z.mono l₁) ha).step ?_
  intro b n₂ _ _ ⟨l₂, hb, eb⟩
  refine (hashD_bwp hs hb (h₁.mono (by omega))).step ?_
  intro c n₃ _ _ ⟨l₃, hc, ec⟩
  refine (hashD_bwp hs hc (h₂.mono (by omega))).weaken ?_
  intro o m _ _ ⟨l₄, ho, eo⟩
  obtain ⟨ea, qa⟩ := ea rfl
  obtain ⟨eb, qb⟩ := eb rfl
  obtain ⟨ec, qc⟩ := ec rfl
  obtain ⟨eo, qo⟩ := eo rfl
  rw [hx.zv] at ea qa eb qb
  rw [ea] at eb qb
  rw [eb] at ec qc
  rw [ec] at eo qo
  exact ⟨by omega, ho, eo, qa, qb, qc, qo⟩

theorem shieldSaltM_bwp {P : Permutation} (hp : Book.IsPerm P sponge) (len : ∀ l, l.length = 25 → (P l).length = 25)
    {note : DW} {nonce zero : Wire} (hw : note.Lt n) (hn : nonce.id < n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (shieldSaltM note nonce zero) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      o.v V = shieldSalt P (note.v V) (V nonce.id)) := by
  unfold shieldSaltM shieldSalt
  refine (ts12Hash32M_bwp hp len _ (fun s hs => by
    simp only [framedSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · exact hw
    · trivial
    · exact hn) hz z (by simp [framedSegs, SegW.bytesOf, strBytes, dgBytes_length, leBytesN_length]; decide)).weaken ?_
  intro o m _ _ ⟨l, ho, eo⟩
  refine ⟨l, ho, ?_⟩
  simpa [framedSegs, framedBytes, SegW.bytesOf, strBytes, dgBytes_length, leBytesN_length, List.append_assoc] using eo

theorem joinsM_bwp : ∀ (l : List Wire) {p : Wire} {n : Nat} {es : ESt}, p.id < n → (∀ y ∈ l, y.id < n) →
    SemBWP mem sponge C V g true n es (joinsM p l) (fun o m _ => n ≤ m ∧ (∀ w ∈ o, w.id < m) ∧ o.length = l.length ∧
      o.map (fun w => V w.id) = joins (V p.id) (l.map fun w => V w.id))
  | [], p, n, es, _, _ => by
    unfold joinsM
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩
  | y :: l, p, n, es, hp, hl => by
    unfold joinsM
    refine (SemBWP.of_semWP (wp_shrW hp)).step ?_
    intro a n₁ _ _ ⟨l₁, ha, _, ea⟩
    refine (SemBWP.of_semWP (wp_shlW (Nat.lt_trans (hl y List.mem_cons_self) l₁))).step ?_
    intro b n₂ _ _ ⟨l₂, hb, _, eb⟩
    refine (SemBWP.of_semWP (wp_orW (Nat.lt_trans ha l₂) hb)).step ?_
    intro c n₃ _ _ ⟨l₃, hc, _, ec⟩
    refine (joinsM_bwp l (Nat.lt_of_lt_of_le (hl y List.mem_cons_self) (by omega))
      fun z hz => Nat.lt_of_lt_of_le (hl z (List.mem_cons_of_mem _ hz)) (by omega)).step ?_
    intro r n₄ _ _ ⟨l₄, hr, len, er⟩
    refine .pure fun _ _ _ => ⟨by omega, fun w hw => ?_, by simp [len], ?_⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact Nat.lt_of_lt_of_le hc l₄
      · exact hr w hw
    · rw [List.map_cons, List.map_cons, joins, er, ec, ea, eb]; rfl

private theorem getD_wire {o : List Wire} {zero : Wire} (z : V zero.id = 0#64) (i : Nat) :
    V (o.getD i zero).id = (o.map fun w => V w.id).getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases o[i]? with
  | none => exact z
  | some _ => rfl

theorem noteM_bwp {P : Permutation} (hp : Book.IsPerm P sponge) {value s0 s1 s2 zero : Wire} {owner : DW} (hv : value.id < n) (ho : owner.Lt n)
    (h0 : s0.id < n) (h1 : s1.id < n) (h2 : s2.id < n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (noteM value owner s0 s1 s2 zero) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      o.v V = noteOf P (V value.id) (owner.v V) (V s0.id) (V s1.id) (V s2.id)) := by
  unfold noteM
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro tag n₁ _ _ ⟨l₁, htag, _, etag⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro pad n₂ _ _ ⟨l₂, hpad, _, epad⟩
  obtain ⟨_, _, _, _⟩ := ho
  refine (joinsM_bwp _ (Nat.lt_of_lt_of_le hz (by omega)) ?_).step ?_
  · intro y hy
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro l n₃ _ _ ⟨l₃, hl, len, el⟩
  refine (Book.permW_bwp hp ?_ ?_).step ?_
  · simp [len, DW.wires]
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · exact hl w hw
    · rw [List.eq_of_mem_replicate hw]; omega
  intro o n₄ _ _ ⟨l₄, ⟨_, hw⟩, eo⟩
  have lt : ∀ i, (o.getD i zero).id < n₄ := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases h : o[i]? with
    | none => exact Nat.lt_of_lt_of_le hz (by omega)
    | some u => exact hw u (List.mem_of_getElem? h)
  refine .pure fun _ _ _ => ⟨by omega, ⟨lt 0, lt 1, lt 2, lt 3⟩, ?_⟩
  have block : (tag :: l ++ List.replicate 8 zero).map (fun w => V w.id) =
      0x01354e50475244#64 :: joins 0#64 ([0#64, 0#64, 0#64, V value.id] ++ (owner.v V).words ++
        [0#64, 0#64, 0#64, 0#64, V s0.id, V s1.id, V s2.id, 0x9f#64]) ++ List.replicate 8 0#64 := by
    rw [List.map_append, List.map_cons, etag, el, List.map_replicate, z]
    simp only [DW.wires, DW.v, Dg.words, List.cons_append, List.nil_append, List.map_cons, List.map_nil, z, epad]
  rw [block] at eo
  exact Dg.ext ((getD_wire z 0).trans (by rw [eo]; rfl)) ((getD_wire z 1).trans (by rw [eo]; rfl)) ((getD_wire z 2).trans (by rw [eo]; rfl))
    ((getD_wire z 3).trans (by rw [eo]; rfl))

theorem ofValueM_bwp {P : Permutation} (hp : Book.IsPerm P sponge) (hx : x.Ok V n) (read : x.Read mem V) {note : DW} (hn : note.Lt n) :
    SemBWP mem sponge C V g true n es (ofValueM x note) (fun _ m _ => n ≤ m ∧ IsOf P (note.v V) (V x.value.id) ∧
      note.v V = noteAt P mem) := by
  unfold ofValueM
  refine (noteM_bwp hp (hx.w 108) (hx.b 54) (hx.w 220) (hx.w 221) (hx.w 222) hx.zero hx.is0).step ?_
  intro o n₁ _ _ ⟨l₁, ho, eo⟩
  refine (sameD_bwp ho (hn.mono l₁)).weaken ?_
  intro _ m _ _ ⟨l₂, s⟩
  have eq := (s rfl).symm.trans eo
  refine ⟨by omega, ⟨_, _, _, _, eq⟩, ?_⟩
  unfold Laid.value at eq
  rw [read 108 (by decide), read.block 54 (by decide), read 220 (by decide),
    read 221 (by decide), read 222 (by decide)] at eq
  exact eq

theorem termsM_bwp (hs : IsComp H Q sponge) (hx : x.Ok V n) :
    SemBWP mem sponge C V g true n es (termsM x) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      (o.v V = (x.terms V).commit H ∧ ChainIn H Q Dg.zero (x.terms V).blocks)) := by
  unfold termsM
  refine (chain0_bwp hs hx _ ?_).weaken ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hx.b _ | exact ⟨hx.w _, hx.w _, hx.zero, hx.zero⟩
  intro o m _ _ ⟨l, ho, eo, qo⟩
  have eq : [(x.b 20), x.b 21, x.b 22, x.b 23, x.b 24, x.b 25, x.b 26, ⟨x.value, x.expires, x.zero, x.zero⟩].map (DW.v V) =
      (x.terms V).blocks := by
    simp only [List.map_cons, List.map_nil, Laid.terms, Terms.blocks]
    rw [show (⟨x.value, x.expires, x.zero, x.zero⟩ : DW).v V = ⟨V x.value.id, V x.expires.id, 0#64, 0#64⟩ from Dg.ext rfl rfl hx.is0 hx.is0]
  rw [eq] at eo qo
  exact ⟨l, ho, eo, qo⟩

theorem climbM_bwp (hs : IsComp H Q sponge) (hx : x.Ok V n) {prior next : DW} (h₀ : prior.Lt n) (h₁ : next.Lt n) :
    SemBWP mem sponge C V g true n es (climbM x prior next) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      ∃ l : List Dg, l.length = 64 ∧ Path H Q l (slotOf H ((x.b 20).v V)) (prior.v V) ((x.b 18).v V) ∧
        Path H Q l (slotOf H ((x.b 20).v V)) (next.v V) (o.v V)) := by
  unfold climbM
  refine (hashD_bwp hs hx.z (hx.b 20)).step ?_
  intro i n₁ _ _ ⟨l₁, hi, ei⟩
  have ei := (ei rfl).1
  have len : (siblings (fun i => x.b (64 + i)) 0).length = 64 := by simp [siblings]
  refine (limbM_bwp hs _ (h₀.mono l₁) (h₁.mono l₁) hi.a (fun u hu => ?_) (by rw [len]; exact BitVec.isLt _)).step ?_
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hu
    exact (hx.b _).mono l₁
  intro r n₂ _ _ ⟨l₂, h₂, h₃, p, q⟩
  refine (sameD_bwp h₂ ((hx.b 18).mono (by omega))).step ?_
  intro _ n₃ _ _ ⟨l₃, s⟩
  have s := s rfl
  have at_ : (V i.a.id).toNat = slotOf H ((x.b 20).v V) := by
    have := congrArg Dg.a ei
    rw [hx.zv] at this
    exact congrArg BitVec.toNat this
  rw [at_, s] at p
  rw [at_] at q
  have p := p [] 0 _ ⟨rfl, rfl⟩
  have q := q [] 0 _ ⟨rfl, rfl⟩
  rw [List.append_nil, Nat.mul_zero, Nat.add_zero] at p q
  exact .pure fun _ _ _ => ⟨by omega, h₃.mono l₃, _, by rw [List.length_map, len], p, q⟩

theorem spineM_bwp : ∀ (l : List Wire) {t : Wire} {n : Nat} {es : ESt}, t.id < n → (∀ y ∈ l, y.id < n) →
    SemBWP mem sponge C V g true n es (spineM l t) (fun o m _ => n ≤ m ∧ o.id < m ∧
      (List.range l.length).map (spineWord mem (V o.id)) = l.map fun y => V y.id)
  | [], t, n, es, ht, _ => by
    unfold spineM
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, ht, rfl⟩
  | y :: l, t, n, es, ht, hl => by
    unfold spineM
    refine (spineM_bwp l ht fun z hz => hl z (List.mem_cons_of_mem _ hz)).step ?_
    intro r n₁ _ _ ⟨l₁, hr, er⟩
    refine (bwp_consAllocW (Nat.lt_of_lt_of_le (hl y List.mem_cons_self) l₁) hr).step ?_
    intro c n₂ _ _ ⟨l₂, hc, ec, _⟩
    have ec : mem (V c.fromConsPtr.id) = (V y.id, V r.id) := ec rfl
    refine .pure fun _ _ _ => ⟨by omega, hc, ?_⟩
    have ptr : ∀ j, spinePtr mem (V c.fromConsPtr.id) (j + 1) = spinePtr mem (V r.id) j := fun j => by
      induction j with
      | zero => simp [spinePtr, ec]
      | succ j ih =>
        show (mem (spinePtr mem (V c.fromConsPtr.id) (j + 1))).2 = (mem (spinePtr mem (V r.id) j)).2
        rw [ih]
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, ← er]
    congr 1
    · simp [spineWord, spinePtr, ec]
    · exact List.map_congr_left fun j _ => by simp only [Function.comp_apply, spineWord, ptr]

theorem tellM_bwp (hx : x.Ok V n) {post : DW} {gain : Wire} (hp : post.Lt n) (hg : gain.id < n) :
    SemBWP mem sponge C V g true n es (tellM x post gain) (fun o m _ => n ≤ m ∧ o.id < m ∧
      (recAt mem (mem (V o.id)).1 = post.v V ∧
       (List.range 17).map (spineWord mem (mem (V o.id)).2) = [0#64, V gain.id, 0#64] ++ (x.place V).tx.words ++
        [(x.place V).nonce, (x.place V).slot] ++ (x.place V).key.words ++ (x.place V).inst.words)) := by
  unfold tellM
  refine (allocD_bwp hp).step ?_
  intro root n₁ _ _ ⟨l₁, hr, er⟩
  have hx₁ := hx.mono l₁
  refine (spineM_bwp _ hx₁.zero ?_).step ?_
  · intro y hy
    simp only [DW.wires, Laid.b, Laid.slot, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hx₁.zero | exact hx₁.w _ | exact Nat.lt_of_lt_of_le hg l₁
  intro t n₂ _ _ ⟨l₂, ht, et⟩
  refine (bwp_consAllocW (Nat.lt_of_lt_of_le hr l₂ : root.fromHashPtr.id < n₂) ht).step ?_
  intro c n₃ _ _ ⟨l₃, hc, ec, _⟩
  have ec : mem (V c.fromConsPtr.id) = (V root.fromHashPtr.id, V t.id) := ec rfl
  refine .pure fun _ _ _ => ⟨by omega, hc, ?_, ?_⟩
  · rw [ec]; exact er rfl
  · rw [ec]
    refine Eq.trans et ?_
    simp only [DW.wires, Laid.place, Laid.b, DW.v, Dg.words, List.cons_append, List.nil_append, List.map_cons, List.map_nil, hx.is0]

end

/-! ## The acts -/

section
variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {x : Laid} {P : Permutation}

/-- What an act's program returns. -/
def Ends (H : Comp) (Q : Asked) (P : Permutation) (C : SRec → Prop) (mem : Heap) (k : Kind) (pre config : Dg) (ret : Word) : Prop :=
  targetAt mem k = noteAt P mem ∧ ∃ root held,
    Run H Q P C mem k pre config ret (accountAt mem config) (placeAt mem)
      (actAt mem k) (headerBlock mem 0#64 3) root held

private theorem payM_bwp (hs : IsComp H Q sponge) (hp : Book.IsPerm P sponge) (len : ∀ l, l.length = 25 → (P l).length = 25)
    (hx : x.Ok V n) {config terms prior note : DW} (hc : config.Lt n) (ht : terms.Lt n) (h₀ : prior.Lt n) (hw : note.Lt n)
    (read : x.Read mem V) (act : Act) (k : Kind) (atAct : act = actAt mem k)
    (atNote : note.v V = targetAt mem k) (kind : Kind.of act = k) (is : act.terms = x.terms V)
    (out : act.after H = closedBlocks H (x.terms V)) (gain : act.gain = 0#64 - (x.terms V).value)
    (moves : ∀ held held' : Word, (x.terms V).value.toNat ≤ held.toNat → held' = held - (x.terms V).value → act.Moves held held')
    (ec : config.v V = (dwAt 6).v V) (op : Opened H Q x V ((dwAt 6).v V) ((dwAt 2).v V))
    (et : terms.v V = (x.terms V).commit H) (qt : ChainIn H Q Dg.zero (x.terms V).blocks)
    (e₀ : prior.v V = chain H (act.before H)) (q₀ : ChainIn H Q Dg.zero (act.before H))
    (shows : Pays H Q P (x.place V) (x.terms V) (note.v V) →
      Shows H Q P C mem (x.place V) ((x.b 3).v V) ((dwAt 6).v V) act) :
    SemBWP mem sponge C V g true n es (payM x config terms prior note) (fun r m _ =>
      Ends H Q P C mem k ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold payM
  refine (SemBWP.of_semWP (wp_requireLeW (hx.w 108) (hx.w 69))).step ?_
  intro _ n₁ _ _ ⟨l₁, _, le⟩
  refine (ofValueM_bwp hp (hx.mono (Nat.le_of_lt l₁)) read (hw.mono (Nat.le_of_lt l₁))).step ?_
  intro _ n₁' _ _ ⟨l₁', is_of, originalNote⟩
  have hx₁ := hx.mono (show n ≤ n₁' by omega)
  refine (shieldSaltM_bwp hp len (hw.mono (show n ≤ n₁' by omega)) (hx₁.w 8) hx₁.zero hx.is0).step ?_
  intro salt n₂ _ _ ⟨l₂, hsalt, esalt⟩
  refine (twoLegsM_bwp hs (hx₁.mono l₂) hsalt ((hx₁.b 1).mono l₂) ((hx₁.b 24).mono l₂)).step ?_
  intro tx n₃ _ _ ⟨l₃, htx, etx, qtx⟩
  refine (sameD_bwp htx ((hx₁.b 0).mono (by omega))).step ?_
  intro _ n₄ _ _ ⟨l₄, stx⟩
  have hx₄ := hx.mono (show n ≤ n₄ by omega)
  refine (chain0_bwp hs hx₄ [terms, terms] ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hy
    exact hy ▸ ht.mono (by omega)
  intro next n₅ _ _ ⟨l₅, hnext, enext, qnext⟩
  have two : [terms, terms].map (DW.v V) = closedBlocks H (x.terms V) := by simp [closedBlocks, et]
  rw [two, ← out] at enext qnext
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
  refine (accountM_bwp hs hx₈ (hc.mono (by omega)) (hroot.mono (by omega)) (Nat.lt_of_lt_of_le hheld (Nat.le_of_lt l₈))).step ?_
  intro post n₉ _ _ ⟨l₉, hpost, epost, qpost⟩
  refine (tellM_bwp (hx₈.mono l₉) hpost (Nat.lt_of_lt_of_le hgn l₉)).weaken ?_
  intro r m _ _ ⟨_, _, after, outs⟩
  rw [ec] at epost qpost
  rw [hx.is0] at egn
  have there : (x.b 20).v V = act.terms.id := by rw [is]; rfl
  rw [e₀, there] at p
  rw [enext, there] at q
  refine ⟨(atNote).symm.trans originalNote, root.v V, V held.id, ?_⟩
  rw [← read.account, ← read.place, ← atAct, ← read.block 3 (by decide)]
  refine
    { kind := kind, opened := rfl, terms := ⟨_, _, _, op.terms, op.termsIn⟩, names := rfl, before := op.pre, after := after.trans epost,
      asked := op.asked, asked' := qpost, outs := ?_, path := ⟨path, plen, p, q⟩, blocks := is ▸ qt, found := q₀, left := qnext,
      moves := moves _ _ (le rfl) eheld, shows := shows ?_ }
  · rw [outs, egn, gain]; rfl
  · rw [esalt] at etx qtx
    exact ⟨is_of, (stx rfl).symm.trans etx, qtx⟩

theorem graduateM_bwp (hs : IsComp H Q sponge) (hp : Book.IsPerm P sponge) (len : ∀ l, l.length = 25 → (P l).length = 25)
    (hx : x.Ok V n) (read : x.Read mem V) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (graduateM x) (fun r _ _ => Ends H Q P C mem .graduate ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold graduateM
  refine (openM_bwp hs hx hn).step ?_
  intro config n₁ _ _ ⟨l₁, hc, ec, op⟩
  refine (termsM_bwp hs (hx.mono l₁)).step ?_
  intro terms n₂ _ _ ⟨l₂, ht, et, qt⟩
  have hx₂ := hx.mono (show n ≤ n₂ by omega)
  refine (hashD_bwp hs (hx₂.b 31) (hx₂.b 20)).step ?_
  intro key n₃ _ _ ⟨l₃, hk, ek⟩
  obtain ⟨ek, qk⟩ := ek rfl
  refine (eqD_bwp hk ((hx₂.b 23).mono l₃)).step ?_
  intro opens m₁ _ _ ⟨k₁, hopens, eopens⟩
  refine (SemBWP.of_semWP (wp_leW (Nat.lt_of_lt_of_le (hx₂.w 109) (by omega)) (Nat.lt_of_lt_of_le (hx₂.w 9) (by omega)))).step ?_
  intro late m₂ _ _ ⟨k₂, hlate, _, elate⟩
  refine (SemBWP.of_semWP (wp_orW (Nat.lt_trans hopens k₂) hlate)).step ?_
  intro either m₃ _ _ ⟨k₃, heither, _, eeither⟩
  refine (SemBWP.of_semWP (wp_requireW heither)).step ?_
  intro _ n₄ _ _ ⟨k₄, _, need⟩
  have leave : (∃ seed, (x.terms V).lock = H seed (x.terms V).id ∧ Q seed (x.terms V).id) ∨ (x.terms V).expires.toNat ≤ (x.place V).slot.toNat := by
    have need := need rfl
    rw [eeither, BitVec.getLsbD_or, eopens, elate, maskOf_getLsbD_zero, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at need
    exact need.imp (fun e => ⟨(x.b 31).v V, e.symm.trans ek, qk⟩) id
  have hx₄ := hx₂.mono (show n₂ ≤ n₄ by omega)
  refine (chain0_bwp hs hx₄ [terms, x.b 28, x.b 29, x.b 30] ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ht.mono (by omega)
    all_goals exact hx₄.b _
  intro prior n₅ _ _ ⟨l₅, hprior, eprior, qprior⟩
  have eq : [terms, x.b 28, x.b 29, x.b 30].map (DW.v V) = approvedBlocks H (x.terms V) (x.payee V) := by
    simp [approvedBlocks, Laid.payee, et]
  rw [eq] at eprior qprior
  refine payM_bwp hs hp len (hx₄.mono l₅) (hc.mono (by omega)) (ht.mono (by omega)) hprior ((hx₄.b 28).mono l₅)
    read (.graduate (x.terms V) (x.payee V)) .graduate (by rw [read.terms, read.payee]; rfl)
    (read.block 28 (by decide)) rfl rfl rfl rfl (fun _ _ a b => ⟨a, b⟩) ec op et qt eprior qprior fun tx => ?_
  exact ⟨leave, tx⟩

theorem refundM_bwp (hs : IsComp H Q sponge) (hp : Book.IsPerm P sponge) (len : ∀ l, l.length = 25 → (P l).length = 25)
    (hx : x.Ok V n) (read : x.Read mem V) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (refundM x) (fun r _ _ => Ends H Q P C mem .refund ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold refundM
  refine (openM_bwp hs hx hn).step ?_
  intro config n₁ _ _ ⟨l₁, hc, ec, op⟩
  refine (termsM_bwp hs (hx.mono l₁)).step ?_
  intro terms n₂ _ _ ⟨l₂, ht, et, qt⟩
  have hx₂ := hx.mono (show n ≤ n₂ by omega)
  refine (SemBWP.of_semWP (wp_requireLeW (hx₂.w 109) (hx₂.w 9))).step ?_
  intro _ n₃ _ _ ⟨l₃, _, due⟩
  have hx₃ := hx₂.mono (Nat.le_of_lt l₃)
  refine (chain0_bwp hs hx₃ [terms] ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    exact hy ▸ ht.mono (Nat.le_of_lt l₃)
  intro prior n₄ _ _ ⟨l₄, hprior, eprior, qprior⟩
  have eq : [terms].map (DW.v V) = openBlocks H (x.terms V) := by simp [openBlocks, et]
  rw [eq] at eprior qprior
  exact payM_bwp hs hp len (hx₃.mono l₄) (hc.mono (by omega)) (ht.mono (by omega)) hprior ((hx₃.b 25).mono l₄)
    read (.refund (x.terms V)) .refund (by rw [read.terms]; rfl)
    (read.block 25 (by decide)) rfl rfl rfl rfl (fun _ _ a b => ⟨a, b⟩) ec op et qt eprior qprior fun tx => ⟨due rfl, tx⟩

theorem lockM_bwp (hs : IsComp H Q sponge) (hp : Book.IsPerm P sponge) (hx : x.Ok V n) (read : x.Read mem V) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (lockM x) (fun r _ _ => Ends H Q P C mem .lock ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold lockM
  refine (openM_bwp hs hx hn).step ?_
  intro config n₁ _ _ ⟨l₁, hc, ec, op⟩
  refine (termsM_bwp hs (hx.mono l₁)).step ?_
  intro terms n₂ _ _ ⟨l₂, ht, et, qt⟩
  have hx₂ := hx.mono (show n ≤ n₂ by omega)
  refine (ofValueM_bwp hp hx₂ read (hx₂.b 25)).step ?_
  intro _ n₂' _ _ ⟨l₂', refund, originalNote⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro limit n₃ _ _ ⟨l₃, hl, _, el⟩
  have hx₃ := hx₂.mono (Nat.le_trans l₂' (Nat.le_of_lt l₃))
  refine (SemBWP.of_semWP (wp_requireLtW hx₃.zero (hx₃.w 108))).step ?_
  intro _ n₄ _ _ ⟨l₄, _, pos⟩
  have hx₄ := hx₃.mono (Nat.le_of_lt l₄)
  refine (SemBWP.of_semWP (wp_requireLtW (hx₄.w 108) (Nat.lt_trans hl l₄))).step ?_
  intro _ n₅ _ _ ⟨l₅, _, small⟩
  have hx₅ := hx₄.mono (Nat.le_of_lt l₅)
  refine (SemBWP.of_semWP (wp_requireLtW (hx₅.w 69) (Nat.lt_trans hl (Nat.lt_trans l₄ l₅)))).step ?_
  intro _ n₆ _ _ ⟨l₆, _, room⟩
  have hx₆ := hx₅.mono (Nat.le_of_lt l₆)
  refine (SemBWP.of_semWP (wp_requireLtW (hx₆.w 9) (hx₆.w 109))).step ?_
  intro _ n₇ _ _ ⟨l₇, _, early⟩
  have hx₇ := hx₆.mono (Nat.le_of_lt l₇)
  refine (chain0_bwp hs hx₇ [terms] ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    exact hy ▸ ht.mono (by omega)
  intro leaf n₈ _ _ ⟨l₈, hleaf, eleaf, qleaf⟩
  have eq : [terms].map (DW.v V) = openBlocks H (x.terms V) := by simp [openBlocks, et]
  rw [eq] at eleaf qleaf
  have hx₈ := hx₇.mono l₈
  refine (twoLegsM_bwp hs hx₈ hleaf (hx₈.b 31) (hx₈.b 1)).step ?_
  intro tx n₉ _ _ ⟨l₉, htx, etx, qtx⟩
  rw [eleaf] at etx qtx
  refine (sameD_bwp htx ((hx₈.b 0).mono l₉)).step ?_
  intro _ n₁₀ _ _ ⟨l₁₀, stx⟩
  have hx₁₀ := hx₈.mono (show n₈ ≤ n₁₀ by omega)
  refine (climbM_bwp hs hx₁₀ hx₁₀.z (hleaf.mono (by omega))).step ?_
  intro root n₁₁ _ _ ⟨l₁₁, hroot, path, plen, p, q⟩
  have hx₁₁ := hx₁₀.mono l₁₁
  refine (SemBWP.of_semWP (wp_addW (hx₁₁.w 69) (hx₁₁.w 108))).step ?_
  intro held n₁₂ _ _ ⟨l₁₂, hheld, _, eheld⟩
  have hx₁₂ := hx₁₁.mono (Nat.le_of_lt l₁₂)
  refine (accountM_bwp hs hx₁₂ (hc.mono (by omega)) (hroot.mono (by omega)) hheld).step ?_
  intro post n₁₃ _ _ ⟨l₁₃, hpost, epost, qpost⟩
  refine (tellM_bwp (hx₁₂.mono l₁₃) hpost ((hx₁₂.mono l₁₃).w 108)).weaken ?_
  intro r m _ _ ⟨_, _, after, outs⟩
  rw [ec] at epost qpost
  rw [hx.zv] at p
  rw [eleaf] at q
  have lim : (V limit.id).toNat = 2 ^ 62 := by rw [el]; rfl
  refine ⟨(read.block 25 (by decide)).symm.trans originalNote, root.v V, V held.id, ?_⟩
  rw [← read.account, ← read.place, actAt, ← read.terms, ← read.block 3 (by decide)]
  refine
    { kind := rfl, opened := rfl, terms := ⟨_, _, _, op.terms, op.termsIn⟩, names := rfl, before := op.pre, after := after.trans epost,
      asked := op.asked, asked' := qpost, outs := outs, path := ⟨path, plen, p, q⟩, blocks := qt, found := trivial, left := qleaf,
      moves := ⟨?_, lim ▸ small rfl, lim ▸ room rfl, eheld⟩, shows := ⟨early rfl, refund, (x.b 31).v V, (stx rfl).symm.trans etx, qtx⟩ }
  have := pos rfl
  rw [hx.is0] at this
  exact this

def Laid.authority (x : Laid) (V : Nat → Word) : Authority where
  credentials := (x.b 44).v V
  treasury := (x.b 45).v V
  lease := (x.b 46).v V
  roster := (x.b 47).v V
  policy := ((x.b 48).v V, (x.b 49).v V, (x.b 50).v V, (x.b 51).v V, (x.b 52).v V)
  web := (x.b 53).v V

theorem authorityM_bwp (hs : IsComp H Q sponge) (hx : x.Ok V n) :
    SemBWP mem sponge C V g true n es (authorityM x) (fun _ m _ => n ≤ m ∧
      ((x.b 3).v V = chain H ((x.authority V).blocks H ((x.node 38).val V) ((x.node 36).val V)) ∧
        (x.authority V).AskedIn H Q ((x.node 38).val V) ((x.node 36).val V))) := by
  unfold authorityM
  refine (commitD50M_bwp hs (hx.node 38) hx.zero hx.is0).step ?_
  intro t n₁ _ _ ⟨l₁, ht, et, _⟩
  refine (commitD50M_bwp hs ((hx.node 36).mono l₁) (Nat.lt_of_lt_of_le hx.zero l₁) hx.is0).step ?_
  intro h n₂ _ _ ⟨l₂, hh, eh, _⟩
  have hx₂ := hx.mono (show n ≤ n₂ by omega)
  refine (chain0_bwp hs hx₂ _ ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hx₂.b _
  intro w n₃ _ _ ⟨l₃, hw, ew, qw⟩
  have hx₃ := hx₂.mono l₃
  refine (chain0_bwp hs hx₃ [t, h, x.b 45, x.b 46, x.b 47, w] ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ht.mono (by omega)
    · exact hh.mono l₃
    · exact hx₃.b _
    · exact hx₃.b _
    · exact hx₃.b _
    · exact hw
  intro d n₄ _ _ ⟨l₄, hd, ed, qd⟩
  have hx₄ := hx₃.mono l₄
  refine (chain0_bwp hs hx₄ [d, x.b 44] ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hd
    · exact hx₄.b _
  intro a n₅ _ _ ⟨l₅, ha, ea, qa⟩
  refine (sameD_bwp ha ((hx₄.b 3).mono l₅)).weaken ?_
  intro _ m _ _ ⟨l₆, s⟩
  have bw : [x.b 48, x.b 49, x.b 50, x.b 51, x.b 52, x.b 53].map (DW.v V) = (x.authority V).webBlocks := rfl
  rw [bw] at ew qw
  have bd : [t, h, x.b 45, x.b 46, x.b 47, w].map (DW.v V) =
      (x.authority V).directoryBlocks H ((x.node 38).val V) ((x.node 36).val V) := by
    simp only [List.map_cons, List.map_nil, et, eh, ew]; rfl
  rw [bd] at ed qd
  have ba : [d, x.b 44].map (DW.v V) = (x.authority V).blocks H ((x.node 38).val V) ((x.node 36).val V) := by
    simp only [List.map_cons, List.map_nil, ed]; rfl
  rw [ba] at ea qa
  exact ⟨by omega, (s rfl).symm.trans ea, ⟨qa, qd, qw⟩⟩

theorem approveM_bwp (hs : IsComp H Q sponge) (hp : Book.IsPerm P sponge) (len : ∀ l, l.length = 25 → (P l).length = 25)
    (hx : x.Ok V n) (read : x.Read mem V) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (approveM x) (fun r _ _ => Ends H Q P C mem .approve ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold approveM
  refine (openM_bwp hs hx hn).step ?_
  intro config n₁ _ _ ⟨l₁, hc, ec, op⟩
  refine (authorityM_bwp hs (hx.mono l₁)).step ?_
  intro _ n₁' _ _ ⟨l₁', eauth, qauth⟩
  refine (termsM_bwp hs (hx.mono (Nat.le_trans l₁ l₁'))).step ?_
  intro terms n₂ _ _ ⟨l₂, ht, et, qt⟩
  have hx₂ := hx.mono (show n ≤ n₂ by omega)
  refine (SemBWP.of_semWP (wp_requireLtW (hx₂.w 9) (hx₂.w 109))).step ?_
  intro _ n₃ _ _ ⟨l₃, _, early⟩
  refine (ofValueM_bwp hp (hx₂.mono (Nat.le_of_lt l₃)) read ((hx₂.b 28).mono (Nat.le_of_lt l₃))).step ?_
  intro _ n₃' _ _ ⟨l₃', is_of, originalNote⟩
  have hx₃ := hx₂.mono (show n₂ ≤ n₃' by omega)
  refine (hashD_bwp hs (hx₃.b 32) (hx₃.b 33)).step ?_
  intro pol n₄ _ _ ⟨l₄, hpol, epol⟩
  refine (sameD_bwp hpol ((hx₃.b 21).mono l₄)).step ?_
  intro _ n₅ _ _ ⟨l₅, spol⟩
  have hx₅ := hx₃.mono (show n₃' ≤ n₅ by omega)
  refine (chain0_bwp hs hx₅ [terms, x.b 28, x.b 29, x.b 30] ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ht.mono (by omega)
    all_goals exact hx₅.b _
  intro next n₆ _ _ ⟨l₆, hnext, enext, qnext⟩
  have eq : [terms, x.b 28, x.b 29, x.b 30].map (DW.v V) = approvedBlocks H (x.terms V) (x.payee V) := by
    simp [approvedBlocks, Laid.payee, et]
  rw [eq] at enext qnext
  have hx₆ := hx₅.mono l₆
  refine (chain0_bwp hs hx₆ [terms] ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    exact hy ▸ ht.mono (by omega)
  intro prior n₇ _ _ ⟨l₇, hprior, eprior, qprior⟩
  have eq : [terms].map (DW.v V) = openBlocks H (x.terms V) := by simp [openBlocks, et]
  rw [eq] at eprior qprior
  have hx₇ := hx₆.mono l₇
  refine (climbM_bwp hs hx₇ hprior (hnext.mono l₇)).step ?_
  intro root n₈ _ _ ⟨l₈, hroot, path, plen, p, q⟩
  have hx₈ := hx₇.mono l₈
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro three n₉ _ _ ⟨l₉, h3, _, e3⟩
  have hx₉ := hx₈.mono (Nat.le_of_lt l₉)
  refine (hashRegisterM_bwp hp len (hx₉.node 36) (hx₉.node 38) (hx₉.node 34) h3 (hx₉.b 40) (hx₉.b 41) (hx₉.b 42) (hx₉.w 172)
    (hnext.mono (by omega)) hx₉.zero hx.is0).step ?_
  intro stmt n₁₀ _ _ ⟨l₁₀, hstmt, estmt, _⟩
  have hx₁₀ := hx₉.mono l₁₀
  refine (commitD50M_bwp hs (hx₁₀.node 34) hx₁₀.zero hx.is0).step ?_
  intro cn n₁₁ _ _ ⟨l₁₁, hcn, ecn, qname⟩
  refine (commitD50M_bwp hs (hstmt.mono l₁₁) (Nat.lt_of_lt_of_le hx₁₀.zero l₁₁) hx.is0).step ?_
  intro cs n₁₂ _ _ ⟨l₁₂, hcs, ecs, qstmt⟩
  have hx₁₂ := hx₁₀.mono (show n₁₀ ≤ n₁₂ by omega)
  refine (chain0_bwp hs hx₁₂ [cn, cs, x.b 32] ?_).step ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact hcn.mono l₁₂
    · exact hcs
    · exact hx₁₂.b _
  intro fact n₁₃ _ _ ⟨l₁₃, hfact, efact, qfact⟩
  have hx₁₃ := hx₁₂.mono l₁₃
  refine (requireChildM_bwp (hx₁₃.w 10) (hx₁₃.b 53) (hc.mono (by omega)) hx₁₃.z hfact).step ?_
  intro _ n₁₄ _ _ ⟨l₁₄, ans⟩
  have hx₁₄ := hx₁₃.mono l₁₄
  refine (accountM_bwp hs hx₁₄ (hc.mono (by omega)) (hroot.mono (by omega)) (hx₁₄.w 69)).step ?_
  intro post n₁₅ _ _ ⟨l₁₅, hpost, epost, qpost⟩
  refine (tellM_bwp (hx₁₄.mono l₁₅) hpost (hx₁₄.mono l₁₅).zero).weaken ?_
  intro r m _ _ ⟨_, _, after, outs⟩
  rw [ec] at epost qpost ans
  rw [hx.zv] at ans
  rw [eprior] at p
  rw [enext] at q
  let c : Claim := ⟨(x.b 32).v V, (x.b 33).v V, (x.node 34).val V, (x.node 36).val V, (x.node 38).val V, (x.b 40).v V, (x.b 41).v V,
    (x.b 42).v V, V (x.w 172).id⟩
  have blocks : [cn, cs, x.b 32].map (DW.v V) = c.factBlocks H P (x.terms V) (x.payee V) := by
    simp only [List.map_cons, List.map_nil, ecn, ecs, estmt, e3, enext]
    rfl
  change commitAsked Q (stmt.val V) at qstmt
  rw [estmt, e3, enext] at qstmt
  rw [blocks] at efact qfact
  have queries : c.AskedIn H Q P (x.terms V) (x.payee V) :=
    ⟨qname, qstmt, qfact⟩
  have addr : V (x.w 10).id = (mem 5#64).1 := read 10 (by decide)
  have fixed : c = claimAt mem := by
    unfold c claimAt
    dsimp only
    rw [read.block 32 (by decide), read.block 33 (by decide), read.node 34 (by decide),
      read.node 36 (by decide), read.node 38 (by decide), read.block 40 (by decide),
      read.block 41 (by decide), read.block 42 (by decide), read 172 (by decide)]
    rfl
  have original : x.authority V = authorityAt mem := by
    unfold Laid.authority authorityAt
    dsimp only
    rw [read.block 44 (by decide), read.block 45 (by decide), read.block 46 (by decide),
      read.block 47 (by decide), read.block 48 (by decide), read.block 49 (by decide),
      read.block 50 (by decide), read.block 51 (by decide), read.block 52 (by decide),
      read.block 53 (by decide)]
  rw [efact, addr] at ans
  refine ⟨(read.block 28 (by decide)).symm.trans originalNote, root.v V, V x.held.id, ?_⟩
  rw [← read.account, ← read.place, actAt, ← read.terms, ← read.payee, ← read.block 3 (by decide)]
  refine
    { kind := rfl, opened := rfl, terms := ⟨_, _, _, op.terms, op.termsIn⟩, names := rfl, before := op.pre, after := after.trans epost,
      asked := op.asked, asked' := qpost, outs := ?_, path := ⟨path, plen, p, q⟩, blocks := qt, found := qprior, left := qnext,
      moves := rfl, shows := ?_ }
  · rw [outs, hx.is0]; rfl
  · simp only [Shows, ← fixed, ← original]
    exact ⟨early rfl, is_of, ⟨((epol rfl).1.symm.trans (spol rfl)).symm, (epol rfl).2⟩,
      eauth, qauth, queries, ans⟩

theorem entryM_bwp (hs : IsComp H Q sponge) (hp : Book.IsPerm P sponge) (len : ∀ l, l.length = 25 → (P l).length = 25) (k : Kind)
    (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es (entryM k) (fun r _ _ => Ends H Q P C mem k ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold entryM
  refine layM_bwp.step ?_
  intro x m _ _ ⟨l, hx, reads⟩
  cases k with
  | lock => exact lockM_bwp hs hp hx reads (by omega)
  | approve => exact approveM_bwp hs hp len hx reads (by omega)
  | graduate => exact graduateM_bwp hs hp len hx reads (by omega)
  | refund => exact refundM_bwp hs hp len hx reads (by omega)

end

/-! ## The books -/

private theorem machine_len : machineBook.srcs.length = 9 := by simpa using congrArg List.length ids

theorem approve_ids : (book .approve).srcs.map (·.regionId) = List.range 10 := by
  change (machineBook.srcs ++ [SemM.regionC 9 Kind.approve.name 1 8 (entryM .approve)]).map SemSrc.regionId = List.range 10
  rw [List.map_append, ids]
  simp only [List.map_cons, List.map_nil, regionC_id]
  rfl

/-- An approval's book holds the verifier of the child as it is. -/
theorem approve_is_machine : IsMachine (book .approve) := by
  have key := has_of (book .approve) 10 (by decide) approve_ids
  have at_ : ∀ i < 9, (book .approve).srcs[i]? = machineBook.srcs[i]? := fun i h => by
    change (machineBook.srcs ++ [SemM.regionC 9 Kind.approve.name 1 8 (entryM .approve)])[i]? = machineBook.srcs[i]?
    rw [List.getElem?_append_left (by rw [machine_len]; exact h)]
  exact ⟨key 0 _ (at_ 0 (by decide)), key 1 _ (at_ 1 (by decide)), key 2 _ (at_ 2 (by decide)), key 3 _ (at_ 3 (by decide)),
    key 4 _ (at_ 4 (by decide)), key 5 _ (at_ 5 (by decide)), key 6 _ (at_ 6 (by decide)), key 7 _ (at_ 7 (by decide)),
    key 8 _ (at_ 8 (by decide))⟩

private theorem entry_src (k : Kind) {src : SemSrc} (m : src ∈ (book k).srcs)
    (id : BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (entryId k)) : src = SemM.regionC (entryId k) k.name 1 8 (entryM k) := by
  have single : ∀ k : Kind, (book k).srcs = [SemM.regionC (entryId k) k.name 1 8 (entryM k)] → src ∈ (book k).srcs →
      src = SemM.regionC (entryId k) k.name 1 8 (entryM k) := fun k e m => by rw [e] at m; exact List.mem_singleton.1 m
  cases k with
  | lock => exact single .lock rfl m
  | graduate => exact single .graduate rfl m
  | refund => exact single .refund rfl m
  | approve =>
    have small : src.regionId < 10 := by
      have := List.mem_map_of_mem (f := (·.regionId)) m
      rwa [approve_ids, List.mem_range] at this
    have nine : src.regionId = 9 := by
      have e := congrArg BitVec.toNat id
      rwa [show entryId .approve = 9 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by decide)] at e
    have last : (book .approve).srcs[9]? = some (SemM.regionC (entryId .approve) Kind.approve.name 1 8 (entryM .approve)) := by
      change (machineBook.srcs ++ [SemM.regionC 9 Kind.approve.name 1 8 (entryM .approve)])[9]? = _
      rw [List.getElem?_append_right (by rw [machine_len]; exact Nat.le_refl 9), machine_len]; rfl
    exact has_of (book .approve) 10 (by decide) approve_ids 9 _ last src m (by rw [nine])

seal entryM in
/-- **Every accepted run of the four books** is a `Run`, whose child, for an approval, was verified in the same book. -/
theorem book_run {sponge : SpongeRel} {P : Permutation} (hs : IsComp H Q sponge) (hp : Book.IsPerm P sponge)
    (len : ∀ l, l.length = 25 → (P l).length = 25) (k : Kind) (mem : Heap) (r : SRec) (d : BookSem (book k) mem sponge r)
    (reg : r.region = BitVec.ofNat 64 (entryId k)) (st : r.status = 0#64) :
    targetAt mem k = noteAt P mem ∧ ∃ root held,
      Run H Q P (BookSem (book k) mem sponge) mem k (dgAt r.carry 0) (dgAt r.carry 4) r.ret
        (accountAt mem (dgAt r.carry 4)) (placeAt mem) (actAt mem k) (headerBlock mem 0#64 3) root held := by
  cases d with
  | mk _ calls runs called =>
    obtain ⟨src, m, id, clen, rs, ret, _, status, filt, logOk⟩ := runs
    have e : src = SemM.regionC (entryId k) k.name 1 8 (entryM k) := entry_src k m (id.trans reg)
    subst e
    have log : ∀ qr ∈ (evalSrc (SemM.regionC (entryId k) k.name 1 8 (entryM k)) r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge (fun c => BookSem (book k) mem sponge c) qr := fun qr h =>
      ⟨logOk qr h, fun c hc => called c (by rw [← filt]; exact List.mem_filterMap.mpr ⟨qr, h, hc⟩)⟩
    have res := meets_of_bwp (sponge := sponge) (K := fun c => BookSem (book k) mem sponge c) (mem := mem)
      (P := fun _ _ cs ret => Ends H Q P (fun c => BookSem (book k) mem sponge c) mem k (dgAt cs 0) (dgAt cs 4) ret)
      (entryId k) k.name 1 8 (entryM k)
      (fun _ _ cs _ V es₁ _ _ hvc => by
        have pre : (dwAt 2).v V = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have cfg : (dwAt 6).v V = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        rw [← pre, ← cfg]
        exact entryM_bwp hs hp len k (Nat.le_refl 11))
      r.arg0 r.arg1 r.fuelIn r.carry rs clen (status.trans st) log
    rwa [ret] at res

/-! ## What a run does to the board -/

/-- **A run is one act on the board.** Over leaves whose books are kept, the act was found at its place, the root after is of the
leaves with that one changed, and the books are kept: the account holds the sum of the gifts in it. -/
theorem Run.step {P : Permutation} {C : SRec → Prop} {mem : Heap} {k : Kind} {pre config : Dg} {ret : Word} {a : Account} {at_ : Place} {act : Act}
    {auth root : Dg} {held : Word} (nb : ¬ Book.Broken H Q) (r : Run H Q P C mem k pre config ret a at_ act auth root held)
    {f : Nat → Dg} (tree : TreeIn H Q 64 f) (is : a.root = treeRoot H 64 f) {l : List Held} (b : Books H Q f a.held l) :
    let f' := Book.set f (slotOf H act.terms.id) (chain H (act.after H))
    root = treeRoot H 64 f' ∧ TreeIn H Q 64 f' ∧ Books H Q f' held (act.next H l) := by
  obtain ⟨p, len, one, two⟩ := r.path
  obtain ⟨_, found, r', t'⟩ := path_opens nb (f := f) (by rw [len]; exact tree) one two (by rw [len]; exact is)
  rw [len] at r' t'
  exact ⟨r', t', b.step nb ⟨found.symm, r.found, r.left, r.blocks, r.moves⟩⟩

/-- **After a gift was paid, no run finds it.** The place that a graduation or a refund leaves is closed, and stays: whatever
the next run is, it is of another place. -/
theorem Run.once {P : Permutation} {C C' : SRec → Prop} {mem mem' : Heap} {k k' : Kind} {pre config pre' config' : Dg} {ret ret' : Word}
    {a a' : Account} {at_ at' : Place} {act act' : Act} {auth auth' root root' : Dg} {held held' : Word} (nb : ¬ Book.Broken H Q)
    (r : Run H Q P C mem k pre config ret a at_ act auth root held) (paid : act.after H = closedBlocks H act.terms)
    {f : Nat → Dg} (tree : TreeIn H Q 64 f) (is : a.root = treeRoot H 64 f)
    (r' : Run H Q P C' mem' k' pre' config' ret' a' at' act' auth' root' held') (next : a'.root = root) :
    slotOf H act'.terms.id ≠ slotOf H act.terms.id := by
  obtain ⟨p, len, one, two⟩ := r.path
  obtain ⟨_, _, e, t⟩ := path_opens nb (f := f) (by rw [len]; exact tree) one two (by rw [len]; exact is)
  rw [len] at e t
  obtain ⟨p', len', one', two'⟩ := r'.path
  obtain ⟨_, found, _⟩ := path_opens nb (f := Book.set f _ _) (by rw [len']; exact t) one' two' (by rw [len', next]; exact e)
  intro same
  rw [same, Book.set, ite_eq_left rfl, paid] at found
  exact closed_admits_nothing nb (paid ▸ r.left) act' r'.found found

/-- **An approval rests on a proof** of the program whose name the directory's authority holds last in its web policy: its statement is
`Claim.fact`, with no place in it, of the naming key and the home that the authority has. Or the descriptor that was read has the
pinned name and is another one. `v` is the authority as the network was opened with. -/
theorem Run.approval {dom : UInt8} {sp : SpongeRel} (real : ∀ io, sp io → realSponge 12 dom io)
    {P : Permutation} {mem : Heap} {pre config : Dg} {ret : Word} {a : Account} {at_ : Place}
    {t : Terms} {p : Payee} {auth root : Dg} {held : Word} (nb : ¬ Book.Broken H Q)
    (r : Run H Q P (BookSem (book .approve) mem sp) mem .approve pre config ret a at_ (.approve t p) auth root held)
    {v : Authority} {toprf home : D50} (opened : auth = chain H (v.blocks H toprf home)) (asked : v.AskedIn H Q toprf home)
    (D : List Word) (c : Child) (desc : describes D c = true) (pin : v.web = dgS (fun j => (nameOf 12 D).getD j 0#64) 0) :
    let claim := claimAt mem
    claim.AskedIn H Q P t p ∧ (t.policy = H claim.identity claim.salt ∧ Q claim.identity claim.salt) ∧
      commitD50 H claim.toprf = commitD50 H toprf ∧ commitD50 H claim.home = commitD50 H home ∧
      ((readBy mem (mem 5#64).1.toNat ≠ D ∧ nameOf 12 (readBy mem (mem 5#64).1.toNat) = nameOf 12 D) ∨
        ∃ S : Streams, IsProof c S ∧
          (∀ j w, c.stated[j]? = some w → Closing.outOf mem (mem 5#64).1 (nameWords + j) = S 0 w) ∧
          dgS (Closing.outOf mem (mem 5#64).1) (nameWords + instAt) = config ∧
          dgS (Closing.outOf mem (mem 5#64).1) (nameWords + preAt) = Dg.zero ∧
          dgS (Closing.outOf mem (mem 5#64).1) (nameWords + settledAt) = claim.fact H P t p) := by
  obtain ⟨_, _, policy, e, a, queries, ans⟩ := r.shows
  obtain ⟨w, t, h⟩ := Authority.pins nb a asked (e.symm.trans opened)
  exact ⟨queries, policy, t, h, receiver_proof approve_is_machine (ans.on_machine real) D c desc (w.trans pin)⟩

/-- **The approved claim is of the web account that the sender meant**: whoever opened the policy, as the sender did, opened it to the identity
that the receiver's proof is of. -/
theorem Run.for_whom {P : Permutation} {C : SRec → Prop} {mem : Heap} {pre config : Dg} {ret : Word} {a : Account} {at_ : Place}
    {t : Terms} {p : Payee} {auth root : Dg} {held : Word} (nb : ¬ Book.Broken H Q)
    (r : Run H Q P C mem .approve pre config ret a at_ (.approve t p) auth root held) {identity salt : Dg}
    (meant : t.policy = H identity salt) (asked : Q identity salt) :
    let c := claimAt mem
    c.identity = identity ∧ c.AskedIn H Q P t p ∧ Answers C mem (mem 5#64).1 (authorityAt mem).web config Dg.zero (c.fact H P t p) := by
  obtain ⟨_, _, ⟨e, q⟩, _, _, queries, ans⟩ := r.shows
  exact ⟨(block_inj nb q asked (e.symm.trans meant)).1, queries, ans⟩

/-- A run is one `GiftBoard.Taken`, so that `Acts.pays_once` and `Acts.books` are of any batches of them. -/
theorem Run.taken {P : Permutation} {C : SRec → Prop} {mem : Heap} {k : Kind} {pre config : Dg} {ret : Word} {a : Account} {at_ : Place} {act : Act}
    {auth root : Dg} {held : Word} (nb : ¬ Book.Broken H Q) (r : Run H Q P C mem k pre config ret a at_ act auth root held)
    {f : Nat → Dg} (tree : TreeIn H Q 64 f) (is : a.root = treeRoot H 64 f) : Taken H Q f a.held held act := by
  obtain ⟨p, len, one, two⟩ := r.path
  obtain ⟨_, found, _, _⟩ := path_opens nb (f := f) (by rw [len]; exact tree) one two (by rw [len]; exact is)
  exact ⟨found.symm, r.found, r.left, r.blocks, r.moves⟩

/-! ## The board at the start -/

/-- The digests of the empty trees of up to `n` levels. -/
def emptyAsked (H : Comp) (n : Nat) : Asked := fun x y => x = y ∧ ∃ d < n, x = treeRoot H d (fun _ => Dg.zero)

theorem empty_tree (H : Comp) {Q : Asked} : ∀ (n : Nat) (v : Dg) (_ : ∀ d < n, Q (treeRoot H d fun _ => v) (treeRoot H d fun _ => v)),
    TreeIn H Q n (fun _ => v)
  | 0, _, _ => trivial
  | n + 1, v, h => by
    refine ⟨fun _ _ => h 0 (Nat.zero_lt_succ n), ?_⟩
    have := empty_tree H (Q := Q) n (H v v) fun d hd => h (d + 1) (Nat.succ_lt_succ hd)
    exact this

/-- A network begins with a board without gifts, whose books are kept. -/
theorem begins (H : Comp) (Q : Asked) (h : ∀ x y, emptyAsked H 64 x y → Q x y) :
    TreeIn H Q 64 (fun _ => Dg.zero) ∧ Books H Q (fun _ => Dg.zero) 0#64 [] :=
  ⟨empty_tree H 64 Dg.zero fun d hd => h _ _ ⟨rfl, d, hd, rfl⟩, .empty⟩

#assert_std_axioms Laid.Read.account Laid.Read.place Laid.Read.payee Laid.Read.terms layM_bwp
#assert_std_axioms joinsM_bwp noteM_bwp ofValueM_bwp Authority.pins authorityM_bwp shieldSaltM_bwp climbM_bwp tellM_bwp lockM_bwp approveM_bwp graduateM_bwp refundM_bwp entryM_bwp
  approve_is_machine book_run Run.step Run.once Run.taken Run.approval Run.for_whom begins

end PanZk.Zkvm.SolanaSquared.GiftLeg
