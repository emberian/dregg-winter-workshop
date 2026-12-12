# Target 1a review: unlabeled transcript schedule and omitted rebinding

Reviewed repository `emberian/dregg-winter-workshop` at `117398aa20a95728dc7ba250b05658f32dfe07ca`.

## Scope and method

This report covers only the first two bullets of Target 1 in `brief-review.md`: (1) whether the proposed word transcript without labels or message lengths has a well-defined schedule for every named prover/verifier path, including rejection-sampled challenges, and (2) whether removing claim-point and opening-statement rebinding leaves any prover-chosen point, weight, index, coefficient, or shape unbound. I read `notes/wire.md` in full before starting. Per the review constraints, I did not build or run Rust or Lean and did not read the other reviewers' reports.

The switch has not happened at this commit. I therefore treat the typed `WordChannel`/`BinTranscript` calls now being staged as the best executable specification of what the flip will absorb, while separately checking the current prover/verifier control flow and the proposed `Duplex`/Lean model.

## Findings

_In progress._

## Paths checked and found sound

_In progress._

## Not reached / residual uncertainty

_In progress._
