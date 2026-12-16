"""Reify only the deployed literals for a separate Lean kernel check.

This checks the actual opcode strings and numeric edges against the symbolic
compiler. No adapter or Python code is executed by the translator.
"""
import ast
from pathlib import Path
import re
import sys

path = Path(sys.argv[1])
tables = {
    "WORKER": ("Lease", "Lease.worker"),
    "RELAY": ("Lease", "Lease.relay"),
    "OBSERVER": ("Lease", "Activity.Projection.observer"),
    "DELIVER": ("Delivery", "Delivery.deliver"),
}
costs = {
    "BUDGET": "budget", "MAX_GAS": "maxGas", "MAX_FEE": "maxFee",
    "WORKER_WEI": "workerWei", "RETRY_WEI": "existingWei",
    "RELAY_WEI": "relayWei", "SUBMIT_MARGIN": "margin",
}
values = {}


def require(cond):
    if not cond:
        sys.exit("bad activity artifact")


def natural(n):
    require(type(n) is int and 0 <= n <= 2**64 - 1)
    return str(n)


def op(name):
    require(type(name) is str and re.fullmatch("[a-z][a-zA-Z0-9]*", name))
    return name


for node in ast.parse(path.read_text()).body:
    require(isinstance(node, ast.Assign) and len(node.targets) == 1)
    target, = node.targets
    require(isinstance(target, ast.Name) and target.id not in values)
    values[target.id] = ast.literal_eval(node.value)
require(set(values) == tables.keys() | costs.keys() | {"OBSERVER_MAP"})

print("import Main\nopen Activity\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000")
for key, const in costs.items():
    print(f"example : Resources.{const} = {natural(values[key])} := by decide +kernel")
seen = set()
for key, (ns, source) in tables.items():
    entry, rows = values[key]
    require(type(rows) is tuple and 2 <= len(rows) < 1024)
    lines = []
    for pc, row in enumerate(rows):
        if type(row) is bool:
            lines.append(".done" if row else ".refuse")
            continue
        require(type(row) is tuple)
        name, yes, no = row
        seen.add((ns, op(name)))
        lines.append(f".step .{name} {natural(yes)} {natural(no)}")
    print(f"example : (⟨{natural(entry)}, [{', '.join(lines)}]⟩ : Code {ns}.Op) = "
          f"compile {source} := by decide +kernel")
view = values["OBSERVER_MAP"]
require(type(view) is dict and all(("Lease", k) in seen for k in view))
for ns, name in sorted(seen):
    print(f'example : {ns}.Op.{name}.name = "{name}" := by decide +kernel')
    if ns == "Lease":
        translated = view.get(name, name)
        rhs = f"some .{op(translated)}" if translated is not None else "none"
        print(f"example : Projection.wireBoundary .{name} = {rhs} := by decide +kernel")
