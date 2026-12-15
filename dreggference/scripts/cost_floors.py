"""Reprice the workshop catalog and attach scoped comparisons to every row.

Default output is plain Markdown. --csv writes numeric columns suitable for a
spreadsheet. An EVM multiple is conditional on exact transaction bytes and
partition. A packet multiple freezes the measured Solana workload. A host
read reference is a hardware scenario only.
"""
import argparse
import csv
from decimal import Decimal as D
import json
from math import ceil, lgamma, log
from pathlib import Path

from workshop_costs import costs, DEFAULTS, NOTES

GAS_USD = D(DEFAULTS['eth'])*D(DEFAULTS['gwei'])/10**9
LAMPORT = D(DEFAULTS['sol'])/10**9
PACKET = 5000*LAMPORT
LINK = 10**9           # bits per second
READ = 50*10**9        # bytes per second, illustrative
CU = 1400000
CAP = 1<<24

LEGS = ('leg0','leg1','pair')
EXITS = (*LEGS,'exit0','exit1')
BROWSER = {
    ('Private transfer','Accepted · Everyday80'): ('transfer',),
    ('Transfer through recipient exit','Accepted · Everyday80'): ('transfer','publish','withdraw'),
    ('Private transfer','Accepted · Standard128'): ('standard',),
    ('Bilateral quote','Accepted · both legs'): LEGS,
    ('Quote through both payouts','Accepted · both exits'): EXITS,
    ('Quote through all four exits','Accepted · includes change'): (*EXITS,'change0','change1'),
    ('Final pair call only','Requires two prior proofs'): ('pair',),
}
EXPERIMENT = {'GF128 rehearsal':'gf128','GF192 rehearsal':'gf192','GF256 rehearsal':'gf256',
              'GF192 initial port layout':'static192','GF192 aligned ports':'aligned192'}
# Bytes which actually have to cross in the indicated local implementation.
# Omit estimates for workloads where only packet and CU totals are pinned.
PAYLOAD = {
    'Flat JoinSplit and payout':265370, 'Banked JoinSplit and payout':268890,
    'PayWord collection':263818, 'PayWord refund':258130, 'PayWord registration':2810064,
    'zkLean × 1':103860,'zkLean × 4':131980,'zkLean × 8':161996,
    'PikkuFold TTRP':11384, 'PikkuFold LRP':12954, 'OuterLab 16':7598, 'OuterLab 32':25350,
}
TITLES = [
    'Wallets and trades','Funding and yield','Anchorcalls and Powercalls',
    'Deposits per group','Powercall ports per root','Proof checks','Experimental costs',
    'Wallets and escrow','CoReceipt fills','Verification and setup',
    'Inference checks','Upgrade certificates','Funded verification experiments','DirectP3Lab experiments',
]
LINKS = [
    'joined-row.md, settlement-rfq.md, workshop-wire.json','verification-costs.json',
    'verification-costs.json, fill-finality.md','verification-costs.json',
    'verification-costs.json, verification-costs.md','verification-costs.json, verification-costs.md',
    'settlement-wide.md, workshop-wire.json','solana-rows.md, solana-workloads.md, solana-payword-rpc.md',
    'solana-workloads.md, coreceipt-cost.json','solana-mldsa.md, solana-workloads.md',
    'public-inference-equations.md','native-witness-folds.md, live-agent-upgrade.md',
    'settlement-spends.json','direct-p3-payment.json',
]
CONCLUSIONS = [
    ('Optimize the witness and its transport together.',
     'On the same nine calls, free execution still misses $15. The trade includes two approvals. Its last call consumes both. Earlier deposits, deployment and failed branches are outside these totals.'),
    ('Publish once when one payer funds several notes.',
     'Yield uses a mock lending pool and a registered exit. A real private exit needs its own proof. Principal, sweep rewards, deployment and initialization are separate from transaction fees.'),
    ('Price the authorization before advertising the host fee.',
     'The portal trusts a registrar for these roots. The fixed bridge fold uses independent test weights. A claim about remote finality needs additional evidence. Timeout assumes an era rotation.'),
    ('Use the direct call for one note. Bundle known groups.',
     'Both branches pay for the same public funding and end at the same published root. Separate publication makes earlier notes usable sooner. Group totals include every deposit call.'),
    ('The replay markers now cost more than the payload.',
     'These rows add one fresh registration slot and one fresh consumed slot per result. All include one registration. The helper skips already used independent ports. An atomic trade cannot use this rule.'),
    ('The cheapest opening cannot establish an unrelated statement.',
     'WHIR verifies a polynomial opening. PikkuFold checks a fold. The AND fixture is a four-word program with one AND row. Profiles change assumptions. The oversized AND Unique80 case is excluded.'),
    ('A low price still needs a valid payment.',
     'The opening is valid on random data. Synthetic payment messages fail the bank equality and the meter rolls back all effects. The last two rows time only the compiled arithmetic graph.'),
    ('Track refundable capital separately from sunk fees.',
     'One signature per packet. The ordered pair uses a trusted joint prover. The origin credit uses an injected root. Rows through exit or funding include earlier calls. The key is reusable.'),
    ('If a choice is already public, prove less.',
     'The saved devnet transaction has no dollar value. Its fee equivalent reprices the trace. Upload, verify and settle are parts of that fill. The bottom three cases use different LiteSVM inputs.'),
    ('Count signed packets as well as compute.',
     'A prepared signature uses fewer compute units but still takes one packet. Registration and closure have their own costs. The lattice tests include specific append steps, not an entire payment.'),
    ('Measure compute and delivery separately.',
     'These are selected matrix checks. They do not establish complete token generation. The committed case moves far fewer bytes. A holder with weights has a different verification task.'),
    ('Fix a public capacity class before optimizing the prover.',
     'Automatic and fixed pairs use the same Everyday80 statement per role. The fixed class is narrower. The last row is a separate Standard128 exercise. The timings are individual runs.'),
    ('Charge every call through independent exit.',
     'Reduction experiments change verifier assumptions. Solo exit totals include publication gas. Only its 21,000 base gas enters the lower bound because publication bytes were unrecorded.'),
    ('Compare gas savings with browser proving time.',
     'Local Osaka payments with experimental proofs. Selected folded proofs have fixed-challenge rank checks. Hiding and end-to-end soundness remain open. Each total includes root publication once. Setup is separate.'),
]


def nullifier_bits(n):
    # log2 binomial(2^256, n), per key. For n up to one million
    # approximating the numerator by (2^256)^n loses < 10^-69 bits/key.
    assert 1<=n<=10**6
    return 256-lgamma(n+1)/(log(2)*n)


def storage_minimum(row):
    # No refunds on these particular calls. The first rotation persists
    # three previously empty roots. A request stores nine fields and the
    # wheel counter. The first one also initializes the identifier.
    key = row['name']
    if row['scope']=='registrar':
        return 1
    if key.startswith(('packed ','separate ','early port ','remaining ')):
        return row['items']
    return {'portal reserve':1,'rotate 12':3,'anchor burn + emit + ETH':3,
            'request settled':11,'request expired':10}.get(key,0)


def funded_experiment(r,entries):
    # Publication has a receipt total only. Charge the base transaction
    # cost without guessing a payload or borrowing a different run's wire.
    missing = 'floor' not in r
    if missing and r['name'] != 'Transfer through recipient exit':
        raise ValueError('Unexpected incomplete receipt')
    if missing:
        parts = {x['name']:x for x in entries if x['evidence']==r['evidence'] and x is not r}
        assert set(parts) == {'Private transfer','Independent withdrawal'}
        assert sum(x['tx'] for x in parts.values())+1 == r['tx']
        assert 21000 <= r['gas']-sum(x['gas'] for x in parts.values()) <= CAP
        floor = 21000 + sum(x['floor'] for x in parts.values())
        wire = dict(known_bytes=sum(x['data'] for x in parts.values()), basis='known calldata + base')
    else:
        floor = r['floor']
        wire = dict(bytes=r['data'],wire_floor_gas=floor,intrinsic_gas=r['intrinsic'],basis='same calldata')
    if 'proof_bytes' in r:
        wire.update(proof_bytes=r['proof_bytes'],browser_prove_ms=r['browser_prove_ms'])
    assert floor <= r['gas']
    return dict(gas=r['gas'],catalog_gas=r['gas'],bound_gas=floor,fee_usd=GAS_USD*r['gas'],
                bound_usd=GAS_USD*floor,multiple=r['gas']/floor,**wire)


def ethereum(group,r,wire,raw):
    keys = BROWSER.get((r['name'],r['evidence']))
    if group==7:
        keys = [EXPERIMENT[r['name']]]
    out = dict(catalog_gas=r['gas'])
    if keys:
        tx = [v for k in keys for v in wire[k]]
        assert len(tx)==r['tx']
        for v in tx:
            assert 0<=v['zeros']<=v['bytes']
            assert v['floor']==21000+10*(4*v['bytes']-3*v['zeros'])
            assert v['floor']<=v['gas']<=CAP
        gas = sum(v['gas'] for v in tx)
        data = sum(v['bytes'] for v in tx)
        floor = sum(v['floor'] for v in tx)
        intrinsic = sum(21000+4*(4*v['bytes']-3*v['zeros']) for v in tx)
    else:
        assert group not in (1,7)
        gas,data,floor,intrinsic = (r[k] for k in ['gas','data','floor','intrinsic'])
    assert (floor-r['tx']*21000)*4 == (intrinsic-r['tx']*21000)*10
    slots,bound = 0,0
    if keys:
        bound = floor
    else:
        for key in r['components']:
            part = raw[key]
            n = storage_minimum(part)
            slots += n
            # The separate-port rows all have < 900 calldata bytes per
            # call. Even all-nonzero data cannot dominate one fresh write.
            if n and part['transactions']>1:
                assert part['calldata']<=900*part['transactions']
            term = max(part['floor'],part['intrinsic']+22100*n)
            assert term<=part['gas'],key
            bound += term
    assert bound<=gas
    out.update(bytes=data,gas=gas,wire_floor_gas=floor,intrinsic_gas=intrinsic,
               fresh_slots_counted=slots,bound_gas=bound,fee_usd=GAS_USD*gas,
               bound_usd=GAS_USD*bound,multiple=gas/bound,
               basis='bytes + slots' if slots else 'same calldata')
    return out


def solana(group,r):
    from runpy import run_path
    name = r['name']
    parts = []
    width = 4096
    if name.startswith(('Everyday80 ','Standard128 ')):
        tier = name.split()[0]
        rows = run_path(str(NOTES.parents[1]/'scripts/solana-terminal-costs'))['RUNS'][tier][1:]
        count = 1 if name.endswith('transfer') else 2 if name.endswith('through exit') else 3
        parts = [v[0]+509 for v in rows[:count]]
    elif name in PAYLOAD:
        b = PAYLOAD[name]
        if 'Standard128' in r['evidence']:
            b = {'PikkuFold TTRP':12954,'OuterLab 32':33313}.get(name,b)
        parts = [b]
    elif group==9 and name in ('Archived fill','↳ Upload'):
        # Price the archived upload as legacy traffic (the recorded
        # settlement is v0). Full-packet capacity is optimistic.
        width = 1232
        parts = [(NOTES.parents[1]/'dreggference/web/public/coreceipt-proof.bin').stat().st_size]
    work = ceil(r['cu']/CU)
    data = sum(ceil(x/width) for x in parts)
    # Reservation precedes a claim or refund. The latter has two
    # ordered steps separated by the challenge interval. The deposit
    # exercises retain their two separate system transfers as well.
    causal = {'Origin reserve and credit':2,'Reserve through refund':3}.get(name,1)
    funding = 2 if name.endswith('funding and exits') else 0
    lower = max(work,data+funding,causal)
    assert 1<=lower<=r['tx']
    out = dict(cu=r['cu'],cu_min_packets=work,bytes_min_packets=data or None,
               extra_funding_packets=funding,causal_min_packets=causal,packet_capacity=width if parts else None,
               payload_bytes=sum(parts) or None,bound_packets=lower,fee_usd=r['tx']*PACKET,
               bound_usd=lower*PACKET,multiple=r['tx']/lower,
               basis='ordered steps' if causal>1 else 'fixed CU + payload' if parts else 'fixed CU only')
    for k in ['durable','stage']:
        if k in r:
            out[k+'_usd'] = r[k]*LAMPORT
    return out


def host(r):
    one_read = r['data']*1e3/READ
    return dict(bytes=r['data'],prove_ms=r['prove'],verify_ms=r['verify'],read_ms=one_read,
                link_ms=r['data']*8000/LINK,multiple=r['verify']/one_read,basis='50 GB/s reference only')


def catalog():
    snapshot=NOTES/'verification-costs.json'
    groups=costs(snapshot)
    raw={r['name']:r for r in json.loads(snapshot.read_text())['rows']}
    wire=json.loads((NOTES/'workshop-wire.json').read_text())
    rows=[]
    # Printed IDs and references follow this atlas, independent of calculator order.
    sections = {title.split(' · ')[1]: (title.split(' · ')[0],entries) for title,entries in groups.items()}
    assert len(groups)==len(sections)==len(TITLES)==len(LINKS)==len(CONCLUSIONS)
    assert sections.keys()==set(TITLES)
    for g,detail in enumerate(TITLES,1):
        family,entries = sections[detail]
        for r in entries:
            if detail in ('Funded verification experiments','DirectP3Lab experiments'):
                values = funded_experiment(r, entries)
            else:
                values = ethereum(g,r,wire,raw) if family=='EVM' else solana(g,r) if family=='Solana' else host(r)
            if 'fee_usd' in values:
                values['per_item_usd']=values['fee_usd']/r['units']
            rows.append(dict(id=f'{len(rows)+1:03}',group=g,family=family,category=detail,
                             name=r['name'].replace('↳ ','Part · '),evidence=r['evidence'],
                             transactions=r.get('tx'),items=r['units'],**values))
    assert len(rows)==135
    return rows


def save_csv(rows,path):
    fields=list(dict.fromkeys(k for r in rows for k in r))
    with path.open('w',newline='',encoding='utf-8-sig') as stream:
        writer=csv.DictWriter(stream,fieldnames=fields)
        writer.writeheader()
        for r in rows:
            writer.writerow({k:(round(x,10) if isinstance(x,(D,float)) else x) for k,x in r.items()})


def usd(x):
    return f'${float(x):,.{2 if x>=1 else 4 if x>=D(".01") else 5}f}'


def markdown(rows):
    lines = [f'# The cost of {len(rows)} workshop operations','',
        '15 December 2026. Fixed scenario of $1,399.855/ETH, 0.758122594 gwei and $56/SOL. Fees exclude principal, deployment, refundable balances and durable reserves. Lines may overlap. Do not sum them.','',
        'A multiple compares current work with one named constraint. It is an upper limit on the speedup from changing only what the constraint leaves free. It is not a prediction of attainable savings. Host read times are illustrative. The methods and sources follow the tables.','']
    for i,title in enumerate(TITLES,1):
        selected=[r for r in rows if r['group']==i]
        network=selected[0]['family']
        lines.extend([f'## {i:02} · {network} · {title}','',*CONCLUSIONS[i-1],''])
        if network=='Host':
            lines.extend(['| ID | Check | Scope | Bytes | Prove ms | Check ms | 1 Gbit/s ms | Read ms | Check / read |',
                          '|---|---|---|---:|---:|---:|---:|---:|---:|---:|'])
            for r in selected:
                lines.append('| {id} | {name} | {evidence} | {bytes:,} | {prove_ms:,} | {verify_ms:,.2f} | {link_ms:.3f} | {read_ms:.4f} | {multiple:,.1f}x |'.format(**r))
        else:
            units = 'gas' if network=='EVM' else 'CU'
            bound = 'gas' if network=='EVM' else 'packets'
            lines.extend([f'| ID | Scenario | Evidence | Tx | {units} | Fee | Each | Basis | Min {bound} | Min fee | Multiple |',
                          '|---|---|---|---:|---:|---:|---:|---|---:|---:|---:|'])
            for r in selected:
                lines.append('| {id} | {name} | {evidence} | {transactions} | {amount:,} | {fee} | {each} | {basis} | {low:,} | {price} | {multiple:.2f}x |'.format(
                    **r,amount=r.get('gas',r.get('cu')),low=r.get('bound_gas',r.get('bound_packets')),
                    fee=usd(r['fee_usd']),each=usd(r['per_item_usd']),price=usd(r['bound_usd'])))
        lines.extend(['','Evidence in '+LINKS[i-1]+'.',''])
    method=(NOTES/'workshop-floors.md').read_text()
    # All tables travel with their interpretation. Resolve the report's
    # internal source links relative to output/pdf in the workshop.
    import re
    method = re.sub(r'\]\((?!https?://|\.\./)([^)]+)\)',r'](../../docs/notes/\1)',method)
    return '\n'.join(lines)+'\n'+method


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--csv',type=Path)
    parser.add_argument('--markdown',type=Path)
    args=parser.parse_args()
    if not __debug__:
        parser.error('enable assertions')
    rows=catalog()
    if args.csv:
        save_csv(rows,args.csv)
    if args.markdown:
        args.markdown.write_text(markdown(rows))
    elif not args.csv:
        print(markdown(rows))
