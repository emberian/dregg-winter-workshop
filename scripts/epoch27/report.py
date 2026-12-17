"""Summarize only completed, audited 27B benchmark logs. No key files needed."""

import argparse
import json
import math
import re
from pathlib import Path
from statistics import median


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def match(pattern, text):
    found = re.search(pattern, text, re.M)
    require(found, f"missing {pattern}")
    return found


def summary(path):
    text = path.read_text()
    digest = match(r"^transcript ([a-f0-9]{64})$", text)[1]
    times = json.loads(match(r"^steps_ms (\[.*\])$", text)[1])
    run = match(r"^generation=([.0-9]+) audit=([.0-9]+) calls=(\d+) tokens=(\[.*?\])", text)
    require(len(times) == 5 and int(run[3]) == 1280, "expected 5 whole forward passes")
    elapsed = re.search(r"Elapsed .*: (?:([0-9]+):)?([0-9]+):([.0-9]+)$", text, re.M)
    result = dict(
        process_wall_s=(3600 * int(elapsed[1] or 0) + 60 * int(elapsed[2]) +
                        float(elapsed[3])) if elapsed else None,
        transcript=digest, tokens=json.loads(run[4]),
        step_ms_including_audit=times,
        generation_s=float(run[1]), audit_s=float(run[2]),
    )
    if path.name == "ref.log":
        return result
    require("completed calls=1280 rows=9" in text, "incomplete buyer")
    require(float(run[2]) > 0, "comparison ran without audit")
    require("Exit status: 0" in text, "process failed")
    result["max_rss_kib"] = int(match(r"Maximum resident set size \(kbytes\): (\d+)", text)[1])
    solo = path.name in ("buyer.log","mixer.log")
    passes = re.findall(r"^pass t=(\d+) (.*)$", text, re.M)
    window = path.name == "window.log"
    if window:
        ticks = re.findall(r"^cursor=(\d+) (.*)$", text, re.M)
        require([int(t) for t, _ in ticks] == [5,6,7,8,9], "bad window traversal")
        passes = [(t, line.replace("control_s=", "control=")) for t, line in ticks]
    elif not solo:
        require([int(t) for t, _ in passes] == [0, 5, 6, 7, 8], "wrong prefill or decode positions")
    driver = re.findall(r"^driver projections=(\d+) rows=(\d+) rpc=([.0-9]+) audit=([.0-9]+)", text, re.M)
    require([(int(n), int(r)) for n, r, _, _ in driver] ==
            [(256 * (j + 1), r) for j, r in enumerate([5, 1, 1, 1, 1])], "wrong matrix count")
    control = [float(m[1]) if (m := re.search(r"control=([.0-9]+)", line)) else 0 for _, line in passes]
    if solo:
        control = [0.] * 5
    inc = []
    rpc = []
    prior = (0, 0)
    for wall, (_, _, trip, audit), extra in zip(times, driver, control):
        c = (float(audit) + extra, float(trip) - extra)
        inc.append(round(wall / 1000 - (c[0] - prior[0]), 5))
        rpc.append(round(c[1] - prior[1], 5))
        prior = c
    require(all(math.isfinite(v) and v > 0 for v in rpc + inc), "invalid timing")
    result.update(
        step_s_net=inc, projection_pipe_s_net=rpc, median_decode_s_net=median(inc[1:]),
        generation_s_net=round(float(run[1]) - float(run[2]) - control[-1], 5),
    )
    if window:
        require("worker namespace denied 258 private paths" in text, "missing separation check")
        require("PASS calls=1537 tx=173160452 rx=311992320 no_online_phase_reads=true retired=true" in text,
                "failed window controls")
        ready = match(r"^ready_s=([.0-9]+) .* live=(\d+) incl_controls=(\d+)", text)
        payloads = [int(match(r"payload=(\d+)", line)[1]) for _, line in ticks]
        compact = "phase32=true" in text
        k,n = 2162688,3899392
        def packed(d):
            return (58*d + 7)//8
        reusable = 3*packed(k)+256*32 if compact else 24*(k+n)
        row = packed(k)+4*n+256*packed(3) if compact else 8*(k+n+3*256)
        extra = packed(17408)+4*5120+packed(3) if compact else 8*(17408+5120+3)
        live = [reusable + (9-t)*row for t in [0,5,6,7,8,9]]
        expected = [v + extra + (row if j < 5 else 0) for j,v in enumerate(live)]
        require(int(ready[2])==live[0] and [int(ready[3])]+payloads==expected, "wrong window payload")
        require([int(match(r"checked=(\d+)",line)[1]) for _,line in ticks] == [0,0,0,0,256],
                "missing alternate key checks")
        if compact:
            require([int(match(r"primary_live=(\d+)",line)[1]) for _,line in ticks] == live[1:],
                    "wrong primary window bytes")
        result.update(helper_highwater_kib=max(int(v) for v in re.findall(r"VmHWM:\s+(\d+)",text)),
                      helper_after_prefill_rss_kib=int(match(r"VmRSS:\s+(\d+)",ticks[0][1])[1]),
                      phase32=compact, ready_s=float(ready[1]), primary_bytes=live,
                      with_controls_bytes=expected, control_s=control[-1],
                      query_worker_verify_s=json.loads(match(r"query_scan_verify=(\[.*?\])",ticks[-1][1])[1]))
        return result
    if solo:
        setup = match(r"buyer prep=(\[.*?\]) ready=([.0-9]+)", text)
        count, sent, received, local = match(
            r"verified scan calls=(\d+) sent=(\d+) received=(\d+) mixer_local=(true|false)",
            text).groups()
        mixer = path.name == "mixer.log"
        require((int(count), local == "true") == ((960 if mixer else 1280), mixer),
                "unexpected placement")
        require("worker namespace denied 258 private paths" in text, "no sandbox")
        result.update(setup_s=json.loads(setup[1]), ready_s=float(setup[2]),
                      remote_calls=int(count), sent_B=int(sent), received_B=int(received))
        return result
    last = passes[-1][1]
    if path.name == "stock.log":
        require("stock depleted" in text, "unconsumed masks")
        result["fill_s"] = json.loads(match(r"^offline 256 .*fill=(\[.*\])", text)[1])
        result["stock_bytes"] = int(match(r"packet_bytes=(\d+)", text)[1])
        result["online_bytes"] = int(match(r"online_bytes=(\d+)", last)[1])
        result["verifier_and_redeem_s"] = list(map(float, match(
            r"^buyer 256 setup=([.0-9]+) redeem=([.0-9]+)", text).groups()))
    else:
        result["crypto_s"] = json.loads(match(r"cumulative=(\[.*?\])", last)[1])
        result["logical_tx_rx"] = list(map(int, match(r"tx=(\d+) rx=(\d+)", last).groups()))
        if path.name == "epoch.log":
            require("compared=256" in last and "phase_reads=[256, 256]" in last, "missing slot 63 comparison")
            require("PASS rejected slot reuse and wrong epoch" in text, "missing rejection controls")
            result["uncached_last_row_s"] = control[-1]
            result["client_products_bytes"] = int(match(r"products=(\d+)", last)[1])
            result["model_load_and_records_s"] = list(map(float, match(
                r"load 256 model=([.0-9]+) records=([.0-9]+)", text).groups()))
            result["worker_tables_bytes"] = int(match(r"worker weights\+masks=(\d+)", text)[1])
            if "buyer completed worker calls=1537" not in text:
                # Old fixture only. New workers cannot write into buyer logs.
                result["worker_scan_incl_controls_s"] = float(match(r"worker calls=1537 scan\+add=([.0-9]+)", text)[1])
            result["client_init_s"] = float(match(r"buyer_sessions=([.0-9]+)", text)[1])
            result["setup_mask_bytes"] = int(match(r"worker_mask_bytes=(\d+)", text)[1])
            result["ciphertext_pipe_incl_controls"] = list(map(int, match(
                r"actual ciphertext pipe incl control and fault tx=(\d+) rx=(\d+)", text).groups()))
        else:
            gpu = match(r"^R1 256 load=([.0-9]+) adjoint=([.0-9]+) pack=(\[.*\])", text)
            result.update(load_s=float(gpu[1]), adjoint_s=float(gpu[2]), packs_s=json.loads(gpu[3]))
            require(len(result["packs_s"]) == 9, "expected nine R1 packs")
    return result


def preparation(text):
    batch = any(line.startswith("batch ") for line in text.splitlines())
    tag = "batch " if batch else "matrix "
    rows = [line.split()[1:] for line in text.splitlines() if line.startswith(tag)]
    keys = ["batch"] if batch else ["key0", "key1"]
    require([int(r[0]) for r in rows] == list(range(256)), "missing or repeated preparation")
    for i, row in enumerate(rows):
        shape = [(5120, 14336 if i // 4 % 4 == 3 else 16384), (6144, 5120),
                 (5120, 34816), (17408, 5120)][i % 4]
        require(tuple(map(int, row[1:3])) == shape, f"wrong shape at {i}")
    require("Exit status: 0" in text, "incomplete preparation")
    return dict(
        matrix_count=len(rows),
        digit_bytes=sum(int(r[3]) for r in rows),
        private_record_bytes=sum(int(r[4]) for r in rows),
        total_wall_s=float(rows[-1][-1]),
        keygen_s=sum(float(t) for t in re.findall(r"^key [01] ([.0-9]+)", text, re.M)),
        stage_s={name: round(sum(float(r[j]) for r in rows), 4) for j, name in
                 enumerate(["weights", "compile", "sketch"] + keys, 5)},
        separate_live_mask_s=None if batch else round(sum(float(r[8 + (i // 128)]) for i, r in enumerate(rows)), 4),
        peak_kib=int(match(r"Maximum resident set size \(kbytes\): (\d+)", text)[1]),
    )


def rebuild(d):
    text = (d / "gpu-full.log").read_text()
    rows = [line.split()[1:] for line in text.splitlines() if line.startswith("rebuild ")]
    require([int(r[0]) for r in rows] == list(range(256)), "incomplete GPU rebuild")
    require(sum(int(r[1]) for r in rows) == 3899392, "wrong public width")
    m = match(r"^matched 256 499122176 65135443968 saved=(\d+) times=(\[.*?\]) wall=([.0-9]+)", text)
    require("Exit status: 0" in text, "GPU comparison failed")
    fields = ["gpu_kernel", "gpu_pipeline", "cpu_fold", "encode", "decode", "personalize"]
    times = json.loads(m[2])
    require(len(times) == len(fields), "missing stage")
    require(all(abs(sum(float(r[i+2]) for r in rows) - t) < 0.002
                for i, t in enumerate(times)), "GPU accounting")
    result = dict(matrix_count=len(rows), public_coefficients=249561088,
                  key_mask_coefficients=499122176, packed_bytes=65135443968,
                  stored_bytes=int(m[1]), stage_s=dict(zip(fields, times)),
                  wall_s=float(m[3]), peak_rss_kib=int(match(
                      r"Maximum resident set size \(kbytes\): (\d+)", text)[1]))
    if result["stored_bytes"]:
        r = match(r"^replay 64 cells=41943040 bytes=5473566720 times=(\[.*?\]) wall=([.0-9]+)",
                  (d / "replay-down.log").read_text())
        result["down_replay"] = dict(matrix_count=64, key_mask_coefficients=41943040,
            stage_s=dict(zip(["read", "decode", "personalize"], json.loads(r[1]))),
            wall_s=float(r[2]))
    return result


def collect(dirs):
    results = {}
    for d in dirs:
        ref = summary(d / "ref.log")
        if "reference" in results:
            require(results["reference"]["transcript"] == ref["transcript"], "different reference")
        else:
            results["reference"] = ref
        found = False
        for arm in ["epoch", "r1", "stock","buyer","mixer","window"]:
            path = d / f"{arm}.log"
            if not path.exists():
                continue
            name = arm
            if arm == "epoch" and "check_setup_s=" not in path.read_text():
                name = "epoch_initial"
            require(name not in results, f"duplicate {name} run")
            found = True
            res = summary(path)
            require(res["transcript"] == ref["transcript"] and res["tokens"] == ref["tokens"],
                    f"{arm} diverged from the reference")
            if arm == "window":
                prep = (d / "prepare.log").read_text()
                if "batch " in prep or "matrix " in prep:
                    res["preparation"] = preparation(prep)
                else:
                    rows = re.findall(r"^(\d+) ([.0-9]+) (\[.*?\])$", prep, re.M)
                    require([int(i) for i,_,_ in rows] == list(range(256)), "incomplete window refresh")
                    require("Exit status: 0" in prep, "refresh failed")
                    res["preparation"] = dict(total_wall_s=float(rows[-1][1]),
                                               overlapping_stage_s=json.loads(rows[-1][2]))
            if arm == "epoch":
                res["preparation"] = preparation((d / "prepare.log").read_text())
                if "batch" in res["preparation"]["stage_s"]:
                    log = path.read_text()
                    res["tag_setup_s"] = float(match(r"^check_setup_s=([.0-9]+)", log)[1])
                    res["noise_setup_s"] = float(match(r"^input_noise_setup_s=([.0-9]+)", log)[1])
                    require("worker namespace denied 258 private paths" in log, "missing sandbox check")
                    require(res["setup_mask_bytes"] == 311_992_320, "unexpected slot window")
                    if (d / "same.log").exists():
                        res["public_coefficients_matched"] = int(match(
                            r"Matched (\d+) public coefficients and 256 layer descriptors",
                            (d / "same.log").read_text())[1])
            results[name] = res
        if (d / "inventory-check.log").exists():
            t = match(r"PASS offline inventory matrices=256 slots=2304 bytes=280756224 honest_check_s=([.0-9]+) rejects=256 wall_with_load_and_negatives_s=([.0-9]+)", (d / "inventory-check.log").read_text())
            results["inventory"] = dict(check_s=float(t[1]), total_s=float(t[2]), reject_count=256)
        if (d / "gpu-full.log").exists():
            require("gpu_rebuild" not in results, "duplicate GPU control")
            results["gpu_rebuild"] = rebuild(d)
        require(found, f"no experiment in {d}")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dirs", nargs="+", type=Path)
    print(json.dumps(collect(parser.parse_args().dirs), indent=2))
