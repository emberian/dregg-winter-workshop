# Building this tree

One Isabelle (Isabelle2026, `~/tools/isabelle/Isabelle2026.app`), one AFP (`~/tools/isabelle/afp-2026-12-20`),
one heap store, shared by every lane on this machine:

    USER_HOME=$HOME/tools/isabelle/home   # the store is $USER_HOME/.isabelle/Isabelle2026/heaps/
    ISA=~/tools/isabelle/Isabelle2026.app/bin/isabelle

`bin/isabelle` is a wrapper: `build` waits for a slot of `~/tools/pqtr/mac-slot`, runs at 4 threads and one
job, and passes everything else through; `jedit`, `server`, `dump` and `mirabelle` are refused.

## The base heap

`Consensus_Release_Libs` (directory `libs/`, first session of `ROOT`) holds everything the tree imports from
the distribution and the AFP: HOL-Analysis and HOL-Probability below it as its parent heaps, and in it CryptHOL
with Monad_Normalisation, Polynomial_Interpolation (Lagrange), Pratt_Certificate, HOL-Number_Theory (Residues),
HOL-Computational_Algebra (Polynomial, Polynomial_Factorial, Field_as_Ring), HOL-Eisbach and the HOL-Library
theories the tree names. `libs/Libs.thy` imports them, except `HOL-Library.Product_Lexorder`, which is in
`libs/Libs_Lexorder.thy` because its order on pairs conflicts with `Product_Order` from HOL-Analysis in one
theory. Every session of `ROOT` has `Consensus_Release_Libs`, or a session built on it, as its parent; no
session of the tree starts from `Game_Based_Crypto` or `CryptHOL` any more.

If a theory of the tree starts to import a library theory that is not in the base, add it to `libs/Libs.thy`
(or to a theory of its own there, if it conflicts) in the same change; otherwise every session that needs it
loads it from source.

Cost, measured when it was built (2026-12-22, load average about 90 from other lanes): HOL-Analysis 18 min and
HOL-Probability 3 min of wall time (both had been left stale by a collision in the store, see below), then the
base itself 2 min 47 s of wall time (4 min 52 s CPU) and a 146 MB heap. This is paid once for the whole machine, not once per lane.

## Checking one theory in seconds

Develop a theory in a session of its own, outside the tree, whose parent is the real session it builds on,
and do not ask for its heap. In a scratch directory of your own:

    # $SCRATCH/ROOT
    session Dev_Mine in "mine" = Consensus_Release_A +
      options [timeout = 600]
      theories
        My_Theory

    # $SCRATCH/mine/My_Theory.thy imports the parent's theories by qualified name:
    #   imports Consensus_Release_A.Tickets_Late_Named

    cd docs/papers/consensus-release/isabelle
    USER_HOME=$HOME/tools/isabelle/home $ISA build -v -d . -d $SCRATCH Dev_Mine

Without `-b` the heap of `Dev_Mine` is not written to the store; its parents are built once if they are
missing and kept. A check then costs loading the parent heap and your own theory. Measured for a one-lemma theory
importing CryptHOL, HOL-Analysis and Lagrange interpolation over the base heap: the session took 3 s (the
theory 1 s); the whole command took 23 s, nearly all of it the build tool reading the 1,100 session ROOTs of
the AFP before it starts, plus any wait for a free slot (`~/tools/pqtr/mac-slot status`). So put the theories
you are working on into one dev session and check them together. When the theory is done, move it into the session it belongs to (drop the
session qualifier from its imports), add it to `ROOT`, and build that session once.

## Building a real session

    USER_HOME=$HOME/tools/isabelle/home $ISA build -v -d . Consensus_Release_A

Add `-b` only if the session is a parent that others will build on and is not yet in the store (parents are
stored anyway when something below them is built). The conformance exports are built with
`-d . -d export -e <Session>` (see `export/README.md`). Sessions are rebuilt by themselves when a source changes;
there is no need to force anything.

## What never to do

- **No private settings.** Do not set your own `USER_HOME`, `ISABELLE_HOME_USER`, `ISABELLE_HEAPS` or an
  `etc/settings` of your own, and do not copy the tree under renamed sessions (`CF_*`, `G4_*`, `O55_*` and
  dozens more sit in the store from such copies). A private store has no heaps, so it rebuilds Pure, HOL,
  HOL-Analysis, HOL-Probability and CryptHOL from scratch: 45 to 60 CPU-minutes per lane, every time.
- **No `-f`.** `isabelle build -f` "forces a fresh build of all selected sessions and their requirements"
  (system manual, section on `isabelle build`): it
  rebuilds Pure and HOL, which makes every heap above them stale for every lane. On 2026-12-22 it happened
  twice: a `-b -f` at 18:04 (fresh Pure and HOL, every heap above stale), and again at 21:45, which killed a
  whole-tree build in the middle and cost the base heap a second build. The launcher now refuses `-f`
  (exit 97). The store's own Pure and HOL shadow the read-only ones the distribution ships in
  `Isabelle2026.app/Contents/Resources/heaps`; it is those copies that a forced build rewrites.
- **No concurrent builds of one missing heap.** The store keeps one database per session
  (`heaps/.../log/<Session>.db`). Two builds that both need a heap that is missing or stale both rebuild it
  and collide in that database (`SQLITE_CONSTRAINT_PRIMARYKEY`, or `cannot commit - no transaction is
  active`); the loser's heap is then missing and the next build starts again. This happened on 2026-12-22 to
  HOL-Analysis and HOL-Probability. If your build would rebuild a shared heap (the base, or a big session such
  as `Consensus_Release_A`, `MPC_Active`, `Release_E2E`), say so on the bus first and let one lane build it.
  Check with `$ISA build -n -v -d . <Session>`: it lists what would be built and builds nothing.
- **No `isabelle process_theories`, `isabelle process` or `isabelle.real`.** They do not go through the slot
  queue, and `process_theories` builds missing heaps by itself.
- **No sorry, no new axioms, no vacuous premises; an instance for every locale.** A proof step that runs for
  minutes is stopped by the exact PID you started (never by pattern) and rewritten.
