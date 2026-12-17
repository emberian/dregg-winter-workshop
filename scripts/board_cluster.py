"""One-shot workshop capacity and demo checks. No board database or background jobs."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

TARGETS = {'hbox': 'lanes/dww-shared-gate/target', 'persvati': 'mdpool/dww-shared-target'}
TOOLS = ('cargo', 'rustc', 'lake', 'lean', 'panzk-fp-pcs-emit', 'forge', 'anvil', 'dreggfi-devnetd',
         'panzk-spined', 'pqtlsn-sol', 'minidregg-host-', 'dreggcloud-hous', 'dreggcloud-nota')


def machine(target):
    # Never request command lines, user names, process environments or logs.
    comm = subprocess.check_output(['ps', '-A', '-o', 'comm='], text=True, timeout=3)
    counts = Counter(Path(s.strip()).name for s in comm.splitlines())
    base = target if target.is_dir() else target.parent
    gpu = []
    for file in Path('/sys/class/drm').glob('card*/device/gpu_busy_percent'):
        try:
            gpu.append(int(file.read_text()))
        except (OSError, ValueError):
            pass
    libs = [name for name in ('dreggference_node', 'panzk_zkvm', 'dsig_slab')
            if next((target / 'debug/deps').glob('lib' + name + '-*.rlib'), None)]
    return dict(cpu=os.cpu_count(), load=round(os.getloadavg()[0], 2),
                free=shutil.disk_usage(base if base.is_dir() else Path.home()).free >> 30,
                processes={k: counts[k] for k in TOOLS if counts[k]}, gpu=gpu, libs=libs)


def sample(name):
    if name == 'local':
        return machine(Path(__file__).resolve().parents[1] / 'target')
    if name in TARGETS:
        # Send only this fixed probe to the two existing build hosts. No remote install.
        import inspect
        probe = ('from collections import Counter\nfrom pathlib import Path\n'
                 'import subprocess, shutil, json, os\n'
                 f'TOOLS = {TOOLS!r}\n' + inspect.getsource(machine) +
                 f'\nprint(json.dumps(machine(Path.home() / {TARGETS[name]!r})))\n')
        cmd = ['ssh', '-oBatchMode=yes', '-oConnectTimeout=4', name, 'python3 -I -']
        return json.loads(subprocess.check_output(cmd, input=probe, text=True,
                                                  stderr=subprocess.DEVNULL, timeout=9))
    route = {'pool': 'status', 'model': 'inference/status'}[name]
    data = subprocess.check_output(['curl', '-qfsS', '--max-time', '6',
                                    'https://fi-demo.dregg.pro/v1/' + route],
                                   stderr=subprocess.DEVNULL, timeout=8)
    return json.loads(data)


def describe(name, s):
    if name == 'pool':
        return (f"{s['network']}   {s['min_security_tier']}   {int(s['leaf_count'])} leaves   "
                f"Spine {int(s['spine_tip_height'])}   {int(s['dark_cow_resting_orders'])} resting orders")
    if name == 'model':
        present = 'digest reported' if s.get('gguf_sha256') else 'no digest'
        age = int(time.time()) - int(s['checked_unix_s'])
        state = s['phase']
        if abs(age) > 60:
            state = 'stale'
        elif state == 'ready' and (s.get('ready') is not True or not s.get('gguf_sha256')):
            state = 'inconsistent'
        return f"Bonsai   {present}   public session {state}   checked {age}s ago"
    gpu = ','.join(f'{int(n)}%' for n in s['gpu']) or 'n/a'
    live = ', '.join(f"{k} ×{s['processes'][k]}" for k in TOOLS if k in s['processes'])
    return (f"{name:<9} {s['cpu']} CPUs   1m load {s['load']:.2f}   disk free {s['free']} GiB   GPU {gpu}\n"
            f"  {live or 'no tracked process'}\n  debug libs   {', '.join(s['libs']) or 'none seen'}")


def row(name):
    try:
        return describe(name, sample(name))
    except (OSError, subprocess.SubprocessError, ValueError, TypeError, KeyError, AttributeError) as exc:
        return f"{name}   unknown ({type(exc).__name__})"


def report():
    with ThreadPoolExecutor(max_workers=5) as workers:
        return 'WORKSHOP   /   ' + time.strftime('%F %T %Z') + '\n' + '\n'.join(
            workers.map(row, ['local', *TARGETS, 'pool', 'model']))
