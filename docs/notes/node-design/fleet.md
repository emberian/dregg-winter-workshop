# Rent the right to interrupt a machine

A school wants its private simulation to finish before class. A nearby lab
can spare RAM all night but needs its GPU back unpredictably. A laptop
can cover a missing strip on CPU. Let the school buy a deadline with one
permitted interruption. The lab gets a cheaper way to commit, and someone
earns money for being available even on nights when nothing breaks.

## A spare that can move exactly once

Try a public 576 × 1,536 matrix with four source strips. Each
[coded strip](../../../dragons-breath/crates/dragons-breath-core/src/engine.rs#L205)
occupies 884,736 bytes. Four correct, distinct task points suffice to
[recover one masked row](../../../dragons-breath/crates/dragons-breath-core/src/column_fountain.rs).
For this proposed experiment assume erasures only.

Use two disjoint groups of four for two independent coded rows of the same
one-row call. Explicitly select `weightless_ramp`, threshold one, two
droplets and an 884,736-byte strip cap. This raises the default 180,000-byte
cap and relies on observer separation for privacy. Compare two dedicated spares against
**one ninth machine holding a fresh evaluation point usable by either
group**. One independent outage leaves enough capacity. Two simultaneous
outages across groups defeat the shared spare. A single site hosting a
worker from each group could cause both outages and observe both droplets.
Price the contingency against declared outage and observation domains.
Both declarations need independent grounds for trust.

The [current engine](../../../dragons-breath/crates/dragons-breath-core/src/engine.rs#L315)
plans fixed clusters. A new dispatcher should persist the spare's assignment
before sending any bytes. Charge exposure even on timeout. After a crash,
retry only the same droplet under that reservation. Checking each replacement
roster independently could let one observer accumulate both views.

## Who gets paid

Pre-fund a standby premium conditional on answering a timed, independently
witnessed readiness challenge, plus a fee per authorized, checked strip.
Replay collection against a unique assignment. Reserve the maximum spend
before dispatch. A readiness sample leaves outages between checks possible.
Compare with buying redundant answers outright.

Offer a separate premium for meeting an epoch power envelope.
[Aikwua](../../../aikwua/README.md) checks 128 private samples in one
transition. [Meter defense](../meter-defense.md) already binds one receipt
to a host challenge and archives roughly 230 kB per Everyday80 proof.
Propose committing a batch of signed assignments instead, with inclusion
and duplicate checks. Even perfect inclusion leaves physical meter coverage
and per-job energy attribution unresolved.

## Deciding experiment

Kill one primary, lose the spare's acknowledgment and restart the dispatcher.
Predict exact recovery. Repeat with a primary in the other group also
lost before it responds. Predict an explicit shortfall. In both runs require
one spare execution fee, one exposed droplet at the spare and zero second
assignments to it. Measure cold
loading, warmed deadlines, bandwidth, premiums and missed deadlines against
dedicated spares under the same outage schedule.
