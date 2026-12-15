#!/usr/bin/env python3
"""Run two local Res sessions. Requires an existing live-image-ml/res/build/ressim."""
import argparse
from pathlib import Path
import re
import subprocess


RECEIVER = Path(__file__).resolve().with_suffix(".res")
SNAPSHOT = "decoded images equal the originals; continuing from the decoded images"
DELIVERY = "delivered pad  n = 3  by 2"


def session(revoke):
    steps = []

    def send(command, expected):
        steps.append((command, expected))

    send(":load programs/residents.res", "declarations")
    send("let k = spawn (ok (check (src :> ast list) as keeper)) ()", "k = ")
    send('let c = spawn (ok (check (src :> ast list) as counter)) ("pad", k.it)', "c = ")
    send(":load programs/store.res", "declarations")
    send("let box = (spawn (ok (check (src :> ast list) as outbox)) (console)).it", "box = ")
    send(f":load {RECEIVER}", "loaded 2 declarations")
    send("let v = restrict c.it to View tag 41", "v = ")
    send("let grant = List.hd (List.filter (fn f => f.tag = 41) (ask c.ctl.facets()))",
         'iface = "View", kind = "object", live = True')
    send("let b = (new receiver (c.ctl, grant.id, grant.epoch, box)).it", "b = ")
    send("tell c.it.attach((restrict b to Surface tag 3).it)", "it = ()")
    send("tell c.it.event(Press {x = 1, y = 0})", "it = ()")
    send("ask k.meta.install([<| datatype verdict += By of int |>, "
         "<| on may a = case a of Add => By 2 | Reset => Yes |>])", "it = Ok ()")
    send("tell v.it.event(Press {x = 1, y = 0})", "it = ()")
    send('let before = (ask c.it.get("n")) :> int', "before = 1  : int")
    send("let w = List.hd (ask c.meta.pending())", 'detail = "By 2", handler = "event"')
    send('w.kind = "parked" andalso w.label = 1', "it = True")
    send("let cut = ask c.ctl.history()", "cut = ")
    send("let strand = ask c.meta.strand(w.id)", '("a", Add)')
    send('ask b.bind(w.id, "pad  n = " ^ Int.toString (before + 2) ^ "  by 2")', "it = ()")
    send(":snap", SNAPSHOT)

    # Keep both the receiver and its outbox outside the fork.
    arms = ["n + m", "n + m"] if revoke else ["n + 1", "n + m", "m + n"]
    for i, arm in enumerate(arms):
        send(f"let f{i} = ask c.ctl.fork_at(cut)", f"f{i} = <Ctl ")
        send(f"let pc = List.hd (ask f{i}.objects())", 'class = "counter"')
        if revoke and i == 1:
            send(f"let pv = (ask f{i}.same(v.it)) :> ref View", "pv = <View ")
            send("tell pv.event(Key 0)", "it = ()")
        send("(ask pc.meta.pending()) = [w]", "it = True")
        send("ask pc.meta.install([<| datatype verdict += By of int |>])",
             'it = Err ["event#1 is waiting and has no case for By"]')
        send("(ask pc.meta.pending()) = [w]", "it = True")
        send("(ask pc.meta.strand(w.id)) = strand", "it = True")
        send("ask pc.meta.install([<| datatype verdict += By of int |>, "
             f'<| arm event#1 By m = (n := {arm}; note := "  by " ^ Int.toString m) |>])',
             "it = Ok ()")
        send("ask pc.meta.pending()", "it = []")
        send("ask pc.meta.state()", '("n", 2)' if arm == "n + 1" else '("n", 3)')
        send(f"let held{i} = ask f{i}.held()", ' = [("0",')
        send(f"List.length held{i}", "it = 1  : int")
        send(f"List.exists (fn u => u = (grant.id, grant.epoch)) (ask f{i}.used())",
             f"it = {revoke and i == 1}")
    if revoke:
        send("held0 = held1", "it = True")
        send("ask v.revoke.revoke()", "it = ()")
    else:
        send("held0 <> held1 andalso held1 = held2", "it = True")
    send(":snap", SNAPSHOT)
    send("ask box.done()", "it = []")
    send("ask f0.enact()", "it = 1  : int")
    send("ask box.done()", "it = []")
    if revoke:
        send("ask b.log()", 'it = ["revoked"]')
        send("ask f1.enact()", 'refused: Raised "enact refused: the branch used '
             'authority that has since been revoked"')
        send("ask f1.held()", "it = []")
        send("ask b.log()", 'it = ["revoked"]')
        send("ask box.done()", "it = []")
    else:
        send("ask b.log()", 'it = ["mismatch"]')
        send("ask f1.enact()", DELIVERY)
        send("(ask box.done()) = [w.id]", "it = True")
        send(":snap", SNAPSHOT)
        send("ask f2.enact()", "it = 1  : int")
        send("ask b.log()", 'it = ["mismatch", "deliver", "duplicate"]')
        send("(ask box.done()) = [w.id]", "it = True")
    send("(ask c.meta.pending()) = [w]", "it = True")
    send("(ask c.meta.strand(w.id)) = strand", "it = True")
    send('(ask c.it.get("n")) :> int', "it = 1  : int")
    send(":sound", "vat 0: typed")
    return steps


# The result line and the declared type must agree. Only simulator-assigned
# handles, IDs, history lengths and encoded buffers are dynamic.
REF = r"[0-9]+(?:\.[0-9]+)*/[0-9]+"
TYPED = {
    "it = ()": "unit",
    "it = True": "bool",
    "it = False": "bool",
    "it = Ok ()": "(unit, str list) result",
    'it = Err ["event#1 is waiting and has no case for By"]': "(unit, str list) result",
    'it = ["revoked"]': "str list",
    'it = ["mismatch"]': "str list",
    'it = ["mismatch", "deliver", "duplicate"]': "str list",
}


def accepts(cmd, expected, answer):
    text = answer.rstrip("\n")
    if cmd == ":sound":
        lines = text.splitlines()
        return (bool(lines) and lines[0].strip() == "vat 0: typed"
                and all(re.fullmatch(r" *vat [0-9]+(?:\.[0-9]+)*: typed", s) for s in lines))
    if expected == DELIVERY:
        return text == "it = 1  : int\n" + DELIVERY
    if expected == SNAPSHOT:
        return bool(re.fullmatch(r"snapshot: [1-9]\d* vats, [1-9]\d* bytes; " + re.escape(expected), text))
    if expected == "declarations":
        return bool(re.fullmatch(r"loaded [1-9]\d* declarations", text))
    if expected == "it = []":
        if cmd == "ask box.done()":
            typ = "int list"
        elif cmd == "ask pc.meta.pending()":
            typ = "{detail : str, handler : str, id : int, kind : str, label : int} list"
        else:
            typ = "(str * str) list"
        return text == f"it = []  : {typ}"
    if expected in TYPED:
        return text == f"{expected}  : {TYPED[expected]}"
    patterns = {
        "k = ": r"k = \{ctl = <Ctl @>, it = <Keeper @>, meta = <Meta @>\}  : \{ctl : ref Ctl, it : ref Keeper, meta : ref Meta\}",
        "c = ": r"c = \{ctl = <Ctl @>, it = <View\+Sink @>, meta = <Meta @>\}  : \{ctl : ref Ctl, it : ref View\+Sink, meta : ref Meta\}",
        "box = ": r"box = <Outbox @>  : ref Outbox",
        "b = ": r"b = <Surface\+Bind @>  : ref Surface\+Bind",
        "v = ": r"v = \{it = <View @>, revoke = <Revoker @>\}  : \{it : ref View, revoke : ref Revoker\}",
        'iface = "View", kind = "object", live = True':
            r'grant = \{epoch = \d+, id = \d+, iface = "View", kind = "object", live = True, obj = \d+, tag = 41\}  : \{epoch : int, id : int, iface : str, kind : str, live : bool, obj : int, tag : int\}',
        'detail = "By 2", handler = "event"':
            r'w = \{detail = "By 2", handler = "event", id = \d+, kind = "parked", label = 1\}  : \{detail : str, handler : str, id : int, kind : str, label : int\}',
        "cut = ": r"cut = \d+  : int",
        '("a", Add)': r'strand = \{frames = \[.+\], handler = "event", vars = \[\("a", Add\), .+\]\}  : \{frames : str list, handler : str, vars : \(str \* value\) list\}',
        'class = "counter"': r'pc = \{class = "counter", id = \d+, it = <View\+Sink @>, live = True, meta = <Meta @>\}  : \{class : str, id : int, it : ref Any, live : bool, meta : ref Meta\}',
        "pv = <View ": r"pv = <View @>  : ref View",
    }
    if cmd.startswith("let f"):
        pattern = re.escape(expected) + r"@>  : ref Ctl"
    elif cmd == "ask pc.meta.state()":
        pattern = (r'it = \[\("label", "pad"\), \("keeper", <Keeper @>\), ' + re.escape(expected)
                   + r', \("note", "  by 2"\), \("surf", Some <Surface @>\)\]  : \(str \* value\) list')
    elif cmd.startswith("let held"):
        pattern = re.escape(cmd.split()[1]) + r' = \[\("0", "[^"\n]+"\)\]  : \(str \* str\) list'
    elif expected in patterns:
        pattern = patterns[expected]
    else:
        # Includes the one precisely specified refusal.
        return text == expected
    return bool(re.fullmatch(pattern.replace("@", REF), text))


def run(root, revoke, trace):
    steps = session(revoke)
    output = subprocess.run(
        ["build/ressim", "programs/system.res", "listener"], cwd=root / "res",
        input="".join(cmd + "\n" for cmd, _ in steps), text=True,
        check=True, stdout=subprocess.PIPE, timeout=30,
    ).stdout
    if trace:
        print(output, end="")
    blocks = re.split(r"(?m)^> ", output)
    if blocks[0] or len(blocks) != len(steps) + 1:
        raise SystemExit(f"Unexpected simulator transcript\n{output}")
    answers = {}
    for (cmd, expected), block in zip(steps, blocks[1:]):
        echo, _, answer = block.partition("\n")
        if echo != cmd or not accepts(cmd, expected, answer):
            raise SystemExit(f"Expected {expected!r} from {cmd}\nGot {block}")
        answers[cmd] = answer
    count = output.splitlines().count(DELIVERY)
    if count != int(not revoke) or "NOT TYPED" in output:
        raise SystemExit(f"Unexpected deliveries or typing errors\n{output}")
    cut = answers["let cut = ask c.ctl.history()"].split("  :")[0]
    verdicts = answers["ask b.log()"].split("  :")[0].partition(" = ")[2]
    print("revoked" if revoke else "live", "|", cut, "|", verdicts, "| deliveries", count)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?", default=Path.home() / "dev/live-image-ml")
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    if not (args.root / "res/build/ressim").is_file():
        parser.error(f"expected a locally built simulator at {args.root}/res/build/ressim")
    for revoked in (False, True):
        run(args.root, revoked, args.trace)
