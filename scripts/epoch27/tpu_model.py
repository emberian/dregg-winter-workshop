"""Whole-model Ternary Bonsai 2.5 27B benchmark on one TPU.

Use PYTHONPATH pointing at GwenTsang/bonsai-tpu @ 8345ca30e4d4664c35d2f27805b7932b04dd1cac
and the GGUF pinned below. This is the upstream engine's arithmetic contract.
The digest binds a record, but proves no execution. Each test starts from
empty state. The prompt is consumed one token at a time in all matched arms
so the trace covers every position, including the first five.
"""

import hashlib
import json
import struct
import sys
import time
from collections import deque
from concurrent.futures import ThreadPoolExecutor

import jax
import jax.numpy as jnp
import numpy as np
from bonsai_tpu import model as M
from bonsai_tpu.gguf import GGUF

MODEL = "e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431"
ENGINE = "8345ca30e4d4664c35d2f27805b7932b04dd1cac"
PROMPT = (760, 6511, 314, 9338, 369)
REFERENCE = [
    11751,
    13,
    248046,
    198,
    248045,
    248068,
    198,
    760,
    1156,
    682,
    10661,
    264,
    2029,
    25,
    328,
    760,
]
clock = time.perf_counter


def emit(**fields):
    print(json.dumps(fields), flush=True)


def load(path):
    start = clock()
    with open(path, "rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    if digest != MODEL:
        raise ValueError("unexpected GGUF")
    verified = clock()
    gguf = GGUF(path)
    md = gguf.metadata
    assert (md["qwen35.block_count"], md["qwen35.nextn_predict_layers"]) == (65, 1)
    md["qwen35.block_count"] -= md["qwen35.nextn_predict_layers"]
    cfg, params = M.load_params(gguf, log=None)
    assert (len(params["layers"]), cfg.n_embd, cfg.vocab) == (64, 5120, 248320)
    jax.block_until_ready(params)
    emit(
        stage="loaded",
        model=MODEL,
        engine=ENGINE,
        hash_s=verified - start,
        load_s=clock() - verified,
        layers=cfg.n_layer,
        resident_parameter_bytes=sum(
            x.size * x.dtype.itemsize for x in jax.tree.leaves(params)
        ),
    )
    return cfg, params


def tracing(cfg, record):
    def step(params, state, token):
        trace = [] if record else None
        logits, new = M.decode_step(cfg, params, state, token, trace=trace)
        result = (new, jnp.argmax(logits))
        return result + (logits, jnp.stack(trace)) if record else result

    return jax.jit(step, donate_argnums=(1,))


def absorb(h, pos, token, next_token, logits, trace):
    y = np.asarray(logits, dtype="<f4")
    a = np.asarray(trace, dtype="<f4")
    assert a.shape == (64, 5120) and y.shape == (248320,)
    if not (np.isfinite(y).all() and np.isfinite(a).all() and y.argmax() == next_token):
        raise ValueError("bad trace or wrong draw")
    h.update(struct.pack("<III", pos, token, next_token))
    h.update(a.tobytes())
    h.update(y.tobytes())


def initial(cfg):
    return jax.block_until_ready(M.init_state(cfg, 4096, jnp.bfloat16))


def trial(cfg, params, code, mode, draws, worker):
    state = initial(cfg)
    pending = deque()
    answer = []
    start = clock()
    receipt = mode != "clear"
    h = (
        hashlib.sha256(
            b"epoch27/tpu-native/v1"
            + bytes.fromhex(MODEL)
            + ENGINE.encode()
            + struct.pack("<6I", draws, *PROMPT)
        )
        if receipt
        else None
    )
    for pos in range(len(PROMPT) + draws - 1):
        token = PROMPT[pos] if pos < len(PROMPT) else answer[-1]
        state, nxt, *data = code(params, state, jnp.int32(token))
        if receipt:
            for a in data:
                a.copy_to_host_async()
        next_token = int(nxt)
        if pos >= len(PROMPT) - 1:
            answer.append(next_token)
        if pos == len(PROMPT) - 1:
            ttft = clock() - start
        if mode == "serial":
            absorb(h, pos, token, next_token, *data)
        elif mode == "pipeline":
            if len(pending) == 2:
                pending.popleft().result()
            pending.append(worker.submit(absorb, h, pos, token, next_token, *data))
    token_end = clock()
    while pending:
        pending.popleft().result()
    jax.block_until_ready(state)
    root = h.hexdigest() if receipt else None
    elapsed = clock() - start
    assert int(state["pos"]) == len(PROMPT) + draws - 1
    return {
        "mode": mode,
        "draws": draws,
        "ttft_ms": ttft * 1e3,
        "decode_ms": (token_end - start - ttft) * 1e3 / (draws - 1),
        "wall_ms": elapsed * 1e3,
        "tokens": answer,
        "receipt": root,
        "reference_prefix_length": min(len(REFERENCE), draws),
        "reference_prefix_match": answer[:16] == REFERENCE[:draws],
    }


def chunk(cfg, replay):
    def run(params, state, tokens, n):
        if replay:
            logits, st = M.verify_chunk(cfg, params, state, tokens, n)
            # Invalid rows may be padding. Check each live row below.
            return st, jnp.argmax(logits, axis=1), jnp.isfinite(logits).all(axis=1)
        logits, st = M.prefill_chunk(cfg, params, state, tokens, n)
        return st, jnp.argmax(logits)

    return jax.jit(run, donate_argnums=(1,))


def replay_inputs(claim):
    # Predict the first draw from the last prompt row. The last claimed
    # token must be checked even though it never appears in the input.
    ids = [*PROMPT, *claim[:-1]]
    if not claim or len(ids) > 32:
        raise ValueError("bad replay length")
    return jnp.asarray(ids + [0] * (32 - len(ids)), jnp.int32), jnp.int32(len(ids))


def compare_batched(cfg, params, code, claim):
    """Numerical diagnostic only. A batch is not a canonical token verifier."""
    st = initial(cfg)
    t = clock()
    batch, n = replay_inputs(claim)
    st, predictions, finite = code(params, st, batch, n)
    live = slice(len(PROMPT) - 1, int(n))
    out = np.asarray(predictions)[live].tolist()
    if not np.asarray(finite)[live].all():
        raise ValueError("nonfinite replay logits")
    jax.block_until_ready(st)
    assert int(st["pos"]) == int(n)
    bad = [i for i, (a, b) in enumerate(zip(out, claim, strict=True)) if a != b]
    return {"draws": len(claim), "wall_ms": (clock() - t) * 1e3, "mismatches": bad}


def device_loop(cfg, draws):
    """Run every prompt and generated step in one executable, including argmax."""

    def run(p, state, prompt):
        def advance(carry, pos):
            st, prev = carry
            token = jnp.where(
                pos < prompt.size, prompt[jnp.minimum(pos, prompt.size - 1)], prev
            )
            logits, st = M.decode_step(cfg, p, st, token)
            nxt = jnp.argmax(logits)
            return (st, nxt), nxt

        (st, _), ids = jax.lax.scan(
            advance, (state, prompt[0]), jnp.arange(prompt.size + draws - 1)
        )
        return st, ids[prompt.size - 1 :]

    return jax.jit(run, donate_argnums=(1,))


def ablate(cfg, params, clear, claim):
    from tpu_tiles import wide_5120

    ids = jnp.asarray(PROMPT, jnp.int32)
    code = device_loop(cfg, len(claim)).lower(params, initial(cfg), ids).compile()
    with wide_5120():
        wide = (
            tracing(cfg, False)
            .lower(params, initial(cfg), jnp.int32(PROMPT[0]))
            .compile()
        )
    # Warm all three once. Alternate order to expose drift.
    for rep in range(7):
        for off in range(3):
            mode = ("loop", "host", "wide")[(rep + off) % 3]
            if mode == "loop":
                state = initial(cfg)
                t = clock()
                state, answer = jax.block_until_ready(code(params, state, ids))
                out = np.asarray(answer).tolist()
                elapsed = (clock() - t) * 1e3
                assert int(state["pos"]) == len(PROMPT) + len(claim) - 1
            else:
                row = trial(
                    cfg,
                    params,
                    wide if mode == "wide" else clear,
                    "clear",
                    len(claim),
                    None,
                )
                out, elapsed = row["tokens"], row["wall_ms"]
            mismatch = next(
                (i for i, (a, b) in enumerate(zip(out, claim, strict=True)) if a != b),
                None,
            )
            emit(
                stage="ablation",
                mode=mode,
                rep=rep,
                draws=len(claim),
                wall_ms=elapsed,
                first_disagreement=mismatch,
            )
    # Compare every captured layer and every logit, not only greedy IDs.
    with wide_5120():
        trace = (
            tracing(cfg, True)
            .lower(params, initial(cfg), jnp.int32(PROMPT[0]))
            .compile()
        )
    emit(stage="wide_trace", **trial(cfg, params, trace, "serial", 16, None))


def main(path):
    d = jax.devices("tpu")[0]
    emit(stage="init", device=d.device_kind, jax=jax.__version__)
    cfg, p = load(path)
    programs, claims = {}, {}
    with ThreadPoolExecutor(max_workers=1) as worker:
        for record in (False, True):
            t = clock()
            code = (
                tracing(cfg, record)
                .lower(p, initial(cfg), jnp.int32(PROMPT[0]))
                .compile()
            )
            programs[record] = code
            emit(
                stage="compiled",
                record=record,
                seconds=clock() - t,
                temp_bytes=code.memory_analysis().temp_size_in_bytes,
            )
            emit(
                stage="warmup",
                **trial(cfg, p, code, "serial" if record else "clear", 5, worker),
            )
        for draws in (5, 16, 64):
            answers = set()
            digests = set()
            for rep, order in enumerate(
                (
                    ("clear", "serial", "pipeline"),
                    ("serial", "pipeline", "clear"),
                    ("pipeline", "clear", "serial"),
                )
            ):
                for mode in order:
                    row = trial(cfg, p, programs[mode != "clear"], mode, draws, worker)
                    answers.add(tuple(row["tokens"]))
                    if row["receipt"]:
                        digests.add(row["receipt"])
                    emit(stage="timed", rep=rep, **row)
            emit(
                stage="comparison",
                draws=draws,
                token_agreement=len(answers) == 1,
                digest_agreement=len(digests) == 1,
            )
            if len(answers) != 1 or len(digests) != 1:
                raise ValueError("unmatched traces")
            claims[draws] = list(answers.pop())
    # Separate, batched prompt path, followed by the identical single-step decoder.
    # The upstream batched engine uses different arithmetic.
    padded = jnp.asarray(list(PROMPT) + [0] * 27, jnp.int32)

    prefill = chunk(cfg, False).lower(p, initial(cfg), padded, jnp.int32(5)).compile()
    for rep in range(4):
        st = initial(cfg)
        t = clock()
        st, nxt = prefill(p, st, padded, jnp.int32(5))
        out = [int(nxt)]
        ttft = clock() - t
        for _ in range(15):
            st, nxt = programs[False](p, st, jnp.int32(out[-1]))
            out.append(int(nxt))
        jax.block_until_ready(st)
        emit(
            stage="batched_prefill",
            rep=rep,
            draws=16,
            ttft_ms=ttft * 1e3,
            wall_ms=(clock() - t) * 1e3,
            tokens=out,
            reference_match=out == REFERENCE,
        )
    verify = chunk(cfg, True).lower(p, initial(cfg), padded, jnp.int32(5)).compile()
    for draws in (5, 16):
        claim = claims[draws]
        for rep in range(4):
            emit(
                stage="teacher_forced",
                rep=rep,
                **compare_batched(cfg, p, verify, claim),
            )
        for index in (0, draws - 1):
            changed = claim.copy()
            changed[index] = (changed[index] + 1) % cfg.vocab
            result = compare_batched(cfg, p, verify, changed)
            emit(stage="changed_token", index=index, **result)
            # The batched path can disagree with the sequential engine. Never
            # report a numerical disagreement as a successful integrity test.
            if not result["mismatches"]:
                raise ValueError("diagnostic could not distinguish edited claim")
    ablate(cfg, p, programs[False], claims[64])
    emit(stage="done", complete=True)


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("usage: python3 tpu_model.py PINNED_GGUF")
    main(sys.argv[1])
