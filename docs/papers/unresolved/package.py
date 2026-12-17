"""Collect preprint artifacts locally. Does not contact Zenodo."""
import csv
import hashlib
import io
import json
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

import build
import trail

here = build.HERE
repo = here.parents[2]
name = 'dark-coordination-v' + build.VERSION
out = repo / 'output' / 'pdf' / name
out.mkdir(parents=True, exist_ok=True)
main = out / (name + '.pdf')
record = out / ('research-trail-v' + build.VERSION + '.pdf')
bundle = out / (name + '-source.zip')
build.build(main)
trail.render(record)
files = {}


def checksum(payload):
    return hashlib.sha256(payload).hexdigest()


def add(dst, src):
    if dst in files or dst.startswith('/') or '..' in Path(dst).parts:
        raise ValueError(dst)
    payload = src if isinstance(src, bytes) else src.read_bytes()
    if not dst.endswith(('.ttf', '.pdf')):
        text = payload.decode('utf-8')
        if re.search(r'/(?:Users|home)/|@gmail\.com|BEGIN [A-Z ]*PRIVATE KEY|https?://[^/ ]+:[^/ ]+@', text):
            raise ValueError('Review locally identifying data in ' + dst)
    files[dst] = payload


for rel in [
    'README.md', 'requirements.txt', 'build.py', 'trail.py', 'package.py',
    'trajectory.md', 'references.tsv',
    'artifacts/README.md', 'artifacts/check.py', 'artifacts/eager_control.py',
    'artifacts/measurements.csv', 'artifacts/expected.txt', 'artifacts/sources.txt',
    'artifacts/protocol/PermissionCircuit.lean', 'artifacts/protocol/README.md',
    'artifacts/protocol/prefix-market.patch', 'artifacts/protocol/run-1.txt',
    'artifacts/protocol/run-2.txt',
]:
    add(rel, here / rel)
for key in ['abstract'] + [p[0] for p in build.PAGES[:-1]]:
    add('parts/' + key + '.md', here / 'parts' / (key + '.md'))
for rel in (here/'artifacts/sources.txt').read_text().splitlines():
    if not rel.startswith(('activities/', 'hfhss/lean/', 'docs/notes/')):
        raise ValueError(rel)
    add('evidence/' + rel, repo / rel)
for fn in list(build.FONTFILES.values()) + ['LICENSE_STIX', 'LICENSE_DEJAVU']:
    add('fonts/' + fn, build.fonts() / fn)
for lic in ['LICENSE-MIT', 'LICENSE-APACHE']:
    for folder in ['dsig-v2', 'hfhss']:
        add('licenses/' + folder + '/' + lic, repo / folder / lic)
add('research-trail.pdf', record)
sums=''.join(checksum(b)+'  '+path+'\n' for path,b in sorted(files.items()))
add('SHA256SUMS', sums.encode())
with ZipFile(bundle,'w') as z:
    for path, payload in sorted(files.items()):
        info = ZipInfo(name+'/'+path,(2026,12,16,0,0,0))
        info.create_system=3
        info.external_attr=0o100644 << 16
        z.writestr(info,payload,compress_type=ZIP_DEFLATED,compresslevel=9)
# Proposed metadata only. Review before any release. Leave publication date
# and DOI unset so this file makes no claim that a record already exists.
metadata = dict(
    title=build.TITLE + ' ' + build.SUB,
    creators=[dict(name='Arlynx, Ember')],
    upload_type='publication', publication_type='preprint', language='eng',
    version=build.VERSION, access_right='open', license='cc-by-4.0',
    description='<p>'+build.part('abstract')+'</p>'
        '<p>The companion archive includes a research trail documenting 17 experiments, '
        'counterexamples and open designs, editable publication sources, Lean models, '
        'finite checks, synthetic measurements and an optional local settlement experiment. '
        'This working paper is not peer reviewed. Software and font notices accompany the source.</p>',
    keywords=['private computation','market design','distributed systems','mechanism design',
              'formal verification','Lean','multiparty computation','negative results'],
    notes='Ember Arlynx directed the investigation. AI assistance with derivations, software, experiments, analysis and drafting is described in the preprint.'
)
(out/'zenodo-metadata.json').write_text(json.dumps({'metadata':metadata},indent=2,ensure_ascii=False)+'\n')
(out/'SHA256SUMS').write_text(''.join(checksum(f.read_bytes())+'  '+f.name+'\n'
                            for f in [main,bundle,record,out/'zenodo-metadata.json']))
print('Wrote',main.name,record.name,bundle.name,len(files),'entries')
