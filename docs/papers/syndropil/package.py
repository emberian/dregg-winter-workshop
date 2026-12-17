"""Assemble a public, explicitly allowlisted local artifact. Does not upload."""
import csv, json, hashlib, re, subprocess, tempfile
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
from inventory import build

here=Path(__file__).resolve().parent
root=here.parents[2]
out=root/'output/pdf/syndropil-v0.1.1'
name='syndropil-v0.1.1'
contents={}

def put(dst,data):
    assert '..' not in Path(dst).parts and not Path(dst).is_absolute()
    if dst in contents: assert contents[dst]==data
    if not dst.endswith('.pdf'):
        s=data.decode()
        if re.search(r'/Users/|/home/|@gmail|BEGIN [A-Z ]*PRIVATE KEY|[A-Za-z]+://[^/ ]*:[^/ ]*@',s):
            raise SystemExit('Check for nonpublic path or identity in '+dst)
    contents[dst]=data

def add(rel,dst=None):
    put(dst or rel,(root/rel).read_bytes())

def sha(data):
    return hashlib.sha256(data).hexdigest()

def graph():
    ordered=[]
    def visit(module):
        if module in ordered or module.split('.')[0] in ('Std','Lean','Init'):return
        rel=module.replace('.','/')+'.lean'
        prefix='dsig-v2/lean/' if module.startswith('Dsig.') else 'hfhss/lean/'
        if '.' not in module:prefix='docs/notes/'
        src=(root/prefix/rel).read_text()
        for dep in re.findall(r'^(?:public )?import ([A-Za-z0-9._]+)',src,re.M):
            visit(dep)
        add(prefix+rel,'lean/'+rel)
        ordered.append(module)
    for m in 'BonsaiContinuation BonsaiEvidence BonsaiBand TrajectoryMargin ProbeLifetime RepeatedView LosslessTrace EquilibriumWinner ChunkInverse RadioLock BonsaiSyndrome TrajectoryProbe'.split():
        visit('Hfhss.'+m)
    visit('ProximalBudget')
    add('hfhss/lean/lean-toolchain','lean/lean-toolchain')
    put('lean/order.txt',(''.join(m+'\n' for m in ordered)).encode())

def main():
    build()
    out.mkdir(exist_ok=True, parents=True)
    put('README.md',(here/'README.md').read_bytes())
    for ext in ('*.tex','catalog/*.tsv','figures/*.pdf','check*.py','charts.py','inventory.py','experiments.csv','requirements.txt'):
        for p in sorted(here.glob(ext)):add(str(p.relative_to(root)))
    for f in ('syndropil/frequency-live.json trajectory-precision.csv trajectory-precision.json trajectory-replay.json trajectory-seam.json trajectory-frequency.json '
              'epoch27-vulkan-replay.json epoch27-vulkan-receipt.json epoch27-head-anchor.json walsh-quality.json rms-bracket.json '
              'sort-energy.json band-head.json syndropil/adapter-proof.json syndropil/directional.json syndropil/window-run.txt').split():
        add('docs/notes/'+f)
    for f in ('trajectory_frequency.rs trajectory_precision.rs locator_live.py locator_live.rs geometry.py product_code.py encoded_gate.py ring_check.py pilot_extension.py sort_energy.py equilibrium_gap.py kl_flow.py kl_coupling.py lossless_signal.py causal_convolution.py trajectory_locator.py '
              'catgrad_cut.py catgrad_hidden.py hidden_linear.py oblivious_lookup.py weight_opening.py log_opening.py private_scales.py '
              'consumer_bridge.py consumer_bridge.rs private_block.py syndropil/private_readout_fold.py syndropil/trit_registration.py '
              'syndropil/directional.py syndropil/semisymbolic.py syndropil/nonlinear_closure.py syndropil/rounded_cells.py '
              'trajectory_adapter.rs trajectory_head.rs trajectory_replay.rs trajectory_replay.packed.rs trajectory_seam.rs '
              'window.rs first_use.rs tiled.rs mask_window.rs scan_fast.rs kernel.rs weights.rs io.rs epoch_worker.rs '
              'syndropil/verify.py syndropil/adapter_check.py').split():
        add('scripts/epoch27/'+f)
    for p in [root/'panzk/crates/panzk-voleith/examples/sealed_decision.rs',
              *sorted((root/'panzk/crates/panzk-voleith/examples/sealed_decision').glob('*.rs')),
              root/'hfhss/crates/dark-pouw/src/stream_reinspire/window_client.rs']:
        add(str(p.relative_to(root)))
    for p in 'frequency-live private-scales log-opening consumer-bridge private-readout-fold trit-registration scale-absorption probe-lifetime repeated-view'.split():
        add('docs/notes/syndropil/'+p+'.md')
    graph()
    paths={}
    for r in csv.DictReader((here/'experiments.csv').open()):
        path=r['source']
        source=(Path.home()/'dev'/path if path.startswith('zkml-research/') else root/path)
        paths[path]=sha(source.read_bytes())
    put('record-sha256.txt',''.join(f'{v}  {k}\n' for k,v in sorted(paths.items())).encode())
    put('SHA256SUMS',''.join(f'{sha(v)}  {k}\n' for k,v in sorted(contents.items())).encode())
    with ZipFile(out/(name+'-source.zip'),'w') as archive:
        for k,v in sorted(contents.items()):
            info=ZipInfo(name+'/'+k,(2026,12,17,12,0,0))
            info.external_attr=0o100644<<16
            archive.writestr(info,v,compress_type=ZIP_DEFLATED)
    print(len(contents),'files;',len(paths),'distinct source paths')
if __name__=='__main__':main()
