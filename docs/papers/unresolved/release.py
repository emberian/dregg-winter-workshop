"""Build the reviewed paper and a local release. No upload or credential access."""
import hashlib
import html
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from compile import DOI, HERE, STEM, TITLE, TRAIL, VERSION, build
from figures import fontdir


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def release():
    repo = HERE.parents[2]
    out = repo / 'output/pdf' / STEM
    out.mkdir(parents=True, exist_ok=True)
    data = {}

    def put(name, content):
        if name in data or Path(name).is_absolute() or '..' in Path(name).parts:
            raise ValueError(name)
        raw = content if isinstance(content, bytes) else content.read_bytes()
        if not name.endswith(('.ttf','.pdf')):
            text = raw.decode()
            if any(item in text for item in ('/Users/', '/home/', 'BEGIN PRIVATE KEY')):
                raise ValueError('Check for identifying paths or private material in '+name)
        data[name] = raw

    with TemporaryDirectory() as temp:
        folder = Path(temp)
        build(folder)
        for name in [STEM+'.pdf', TRAIL+'.pdf']:
            (out/name).write_bytes((folder/name).read_bytes())
        for name in ['portfolios.pdf','traffic.pdf',TRAIL+'.pdf']:
            put(name, folder/name)
    for name in ('paper.tex','abstract.tex','supplement.tex','dispatch.tex','underwriting.tex',
                 'hazards.tex','intervention.tex','recovery.tex','additional.tex','README.md','compile.py',
                 'figures.py','artifacts/README.md','artifacts/check.py','artifacts/depot_control.py',
                 'artifacts/eager_control.py','artifacts/measurements.csv',
                 'artifacts/expected.txt','artifacts/sources.txt',
                 'artifacts/protocol/PermissionCircuit.lean',
                 'artifacts/protocol/README.md','artifacts/protocol/prefix-market.patch',
                 'artifacts/protocol/run-1.txt','artifacts/protocol/run-2.txt'):
        put(name, HERE/name)
    sources = (HERE/'artifacts/sources.txt').read_text().splitlines()
    extra = ['soft_support.py','shared_cut.py','cycle_probe.py','gauge_limits.py',
             'lazy_rank.py','resource_plan.py','refine_plan.py','participant_flow.py',
             'ingress.py','ingress_check.py','ingress.md','ingress.jsonl',
             'hidden_elimination.py','market_tube.py','fork.py','composition_check.py']
    sources.extend('docs/notes/epoch-mpc/'+f for f in extra)
    sources.extend(['docs/notes/epoch-mpc/check_positions.py','docs/notes/epoch-mpc/decision.py'])
    sources.append('docs/notes/epoch-privacy.py')
    sources.extend('scripts/epoch27/'+f for f in
                   ('decision_menu.json','ports.py','one_seam.py','sort_energy.py',
                    'kl_flow.py','kl_coupling.py'))
    for name in sources:
        if not name.startswith(('docs/notes/','activities/','hfhss/lean/','scripts/epoch27/')):
            raise ValueError(name)
        put('evidence/'+name, repo/name)
    for font in ('DejaVuSans.ttf','DejaVuSans-Bold.ttf','LICENSE_DEJAVU'):
        put('fonts/'+font,fontdir()/font)
    for package in ['dsig-v2','hfhss']:
        for license_name in ('LICENSE-MIT','LICENSE-APACHE'):
            put('licenses/'+package+'/'+license_name,repo/package/license_name)
    put('SHA256SUMS', ''.join(digest(v)+'  '+k+chr(10) for k,v in sorted(data.items())).encode())
    bundle = STEM+'-source.zip'
    with ZipFile(out/bundle,'w') as z:
        for name,blob in sorted(data.items()):
            info=ZipInfo(STEM+'/'+name,(2026,12,17,0,0,0))
            info.create_system=3
            info.external_attr=0o100644 << 16
            z.writestr(info,blob,compress_type=ZIP_DEFLATED,compresslevel=9)
    abstract = html.escape((HERE/'abstract.tex').read_text().strip()).replace(r'\%', '%')
    meta = dict(title=TITLE,creators=[dict(name='Arlynx, Ember')],
                upload_type='publication',publication_type='preprint',
                language='eng',access_right='open',license='cc-by-4.0',
                version=VERSION,publication_date='2026-12-17',
                description='<p>'+abstract+'</p><p>The accompanying archive contains the '
                'editable LaTeX manuscript, a 17-entry research trail, Lean results, '
                'finite checks, experimental records and a local settlement replay. '
                'The preprint has not been peer reviewed. Software and font notices '
                'are included in the archive.</p>',
                keywords=['private computation','market design','distributed systems',
                          'mechanism design','formal verification','Lean',
                          'multiparty computation','negative results'],
                notes='Version '+VERSION+' replaces a Lean statement cited for settlement conservation, '
                'which only counted executed and refused legs, with conservation of each asset over all '
                'parties and the three-wallet reference calculation. It derives the reserve band, extends '
                'the common-settlement theorem to a separate type set for each action and adds Lean proofs '
                'of the greatest permitted plan and the shared-randomness bound. The review of the cited Lean statements '
                'and the new proofs were carried out with Anthropic Claude. No experimental result changed. '
                'Ember Arlynx directed the research. AI assistance is described in the paper.')
    (out/'zenodo-metadata.json').write_text(json.dumps({'metadata': meta},ensure_ascii=False,indent=2)+chr(10))
    (out/'SHA256SUMS').write_text(''.join(digest((out/name).read_bytes())+'  '+name+chr(10)
                              for name in [STEM+'.pdf',bundle,TRAIL+'.pdf','zenodo-metadata.json']))
    print(DOI, out, len(data), 'archive members')


if __name__=='__main__':
    release()
