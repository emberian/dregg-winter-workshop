"""Host timing control for the two scalar Catgrad proof experiments."""

import json
from statistics import median
from time import perf_counter as now

import catgrad_cut as cut
import catgrad_hidden as hidden


def bench():
    graph = hidden.Graph.load(json.loads(hidden.CHAIN.read_text()))
    w = hidden.example_release(graph, [37, 173])
    blind, table_blind = hidden.fresh(), hidden.fresh()
    z = graph.witness(w)
    model = hidden.group.commit(w, blind)
    samples = []
    for _ in range(6):
        start = now()
        y, trace = graph.execute(1, w)
        t1 = now()
        proof = cut.prove(graph, 1, w, y, trace)
        t2 = now()
        assert cut.verify(graph, 1, w, y, proof)
        t3 = now()
        tc, cert = hidden.prove(graph, w, blind, z, table_blind)
        t4 = now()
        assert hidden.verify(graph, model, tc, cert)
        end = now()
        samples.append(
            [
                1000 * (e - s)
                for s, e in [(start, t1), (t1, t2), (t2, t3), (t3, t4), (t4, end)]
            ]
        )
    names = ["clear", "prove", "verify", "register", "check_registration"]
    print(
        json.dumps(
            {
                "median_ms": dict(
                    zip(names, map(median, zip(*samples[1:], strict=True)), strict=True)
                ),
                "raw_ms_including_warmup": samples,
            }
        )
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    bench()
