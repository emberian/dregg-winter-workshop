"""Account from the browser's funded Osaka receipt log. No on-chain queries."""
import argparse
import json
from pathlib import Path


def records(path):
    for line in path.read_text().splitlines():
        if line.startswith('{"'):
            yield json.loads(line)


def bill(steps):
    gas = 0
    floor = 0
    intrinsic = 0
    for r in steps:
        tokens = 4*r['bytes'] - 3*r['zeros']
        assert 0 <= r['zeros'] <= r['bytes']
        assert r['floor'] == 21000 + 10*tokens <= r['gas'] <= 2**24
        gas += r['gas']
        floor += r['floor']
        intrinsic += 21000 + 4*tokens
    return dict(gas=gas, tx=len(steps), data=sum(r['bytes'] for r in steps),
                peak=max(r['gas'] for r in steps), floor=floor, intrinsic=intrinsic)


def solo(path):
    d, = (r for r in records(path) if r.get('settled'))
    if d.get('conditional') is not False or d['paidWei'] != 150:
        raise ValueError('Expected the fully executed local payment and withdrawal.')
    result = dict(tier=d['tier'], proofBytes=d['proofBytes'], publication=d['publication'])
    for k in ('transfer','withdrawal'):
        r = d[k]
        summary = bill(r['wire'])
        assert (summary['gas'],summary['tx'],summary['data'],summary['peak']) == (
            r['gas'],r['transactions'],r['bytes'],r['peak'])
        result[k] = r['wire']
    assert d['gas'] == sum(bill(result[k])['gas'] for k in ('transfer','withdrawal')) + result['publication']
    return result


def trade(path):
    rows = list(records(path))
    start, = (r for r in rows if 'stages' in r and r.get('atomicQuote'))
    paid, = (r for r in rows if r.get('reopened') and r.get('atomicQuote'))
    end, = (r for r in rows if r.get('emptyReserves'))
    assert paid['paidWei'] == 100 and paid['paidTokenUnits'] == 250
    assert start['trade'] == paid['trade']
    parts = [*start['stages'],start['settlement']]
    result = dict(tier=paid['tier'])
    wire = []
    for k,items,expected in [('trade',parts,start['trade']),
                             ('payouts',paid['exits'],paid['throughBothExits']),
                             ('change',end['changeExits'],end['throughAllExits'])]:
        result[k] = [r for part in items for r in part['wire']]
        wire.extend(result[k])
        b = bill(wire)
        assert (b['gas'],b['data'],b['tx']) == (expected['gas'],expected['bytes'],expected['transactions'])
    return result


def direct_catalog(data):
    """Replay DirectP3Lab's actual browser bills including root publication."""
    from runpy import run_path
    checker = Path(__file__).resolve().parents[2] / 'scripts/check-direct-p3-payment'
    check = run_path(str(checker))['check']
    profiles = {
        'browser': (5, True, 'Folded'),
        'higher-redundancy': (8, True, 'Folded'),
        'unfolded': (5, False, 'Unfolded'),
        'browser-recompiled': (5, True, 'Folded rebuild'),
    }
    if (data['chain'] != 'local Osaka Anvil (31337)' or data['scheme'] != 'DWWP3N01'
            or data['runs'].keys() != profiles.keys()):
        raise ValueError('Unexpected local DirectP3Lab capture')
    publication = None
    for key,(rate,folded,label) in profiles.items():
        run = data['runs'][key]
        receipt = run['receipt']
        if run['rate'] != rate or run['folded'] is not folded:
            raise ValueError(f'Unexpected DirectP3Lab terms for {key}')
        check(receipt,rate,folded,archive=True,emit=lambda message: None)
        root = receipt['publicationWire']
        if publication is None:
            publication = root
            yield 'Publish root', 'Shared call shape · included in totals', bill([root])
        elif root != publication:
            raise ValueError('Split the publication row when recorded root costs differ')
        evidence = f'{label} · log inverse rate {rate}'
        legs = (receipt['transfer'],receipt['withdrawal'])
        for name,leg,proof_size in zip(('Transfer','Independent withdrawal'),legs,receipt['proofBytes'],strict=True):
            part = bill(leg['wire'])
            if not 0 < proof_size <= part['data'] or leg['proofMs'] <= 0:
                raise ValueError(f'Inconsistent {key} {name} receipt')
            yield name,evidence,dict(part,proof_bytes=proof_size,browser_prove_ms=leg['proofMs'])
        total = bill([*legs[0]['wire'],root,*legs[1]['wire']])
        yield 'Transfer through recipient exit',evidence,dict(
            total,proof_bytes=sum(receipt['proofBytes']),browser_prove_ms=sum(r['proofMs'] for r in legs))


def catalog(data):
    exact = data['exact']
    yield 'Exact arithmetic transfer', 'Original equations · '+exact['tier'], bill(exact['transfer'])
    for k in ('everyday','standard'):
        spend = data[k]
        label = 'Extra reductions · '+spend['tier']+' input'
        yield 'Private transfer', label, bill(spend['transfer'])
        yield 'Independent withdrawal', label, bill(spend['withdrawal'])
        total = bill(spend['transfer']+spend['withdrawal'])
        # Publication is one separately measured receipt with no wire census.
        yield 'Transfer through recipient exit', label, dict(gas=total['gas']+spend['publication'],tx=total['tx']+1)
    pair = data['pair']
    sequence = pair['trade']
    label = 'Shared maps · '+pair['tier']+' inputs'
    yield 'Bilateral quote',label,bill(sequence)
    sequence = sequence+pair['payouts']
    yield 'Quote through both payouts',label,bill(sequence)
    yield 'Quote through all four exits',label,bill(sequence+pair['change'])


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('log', type=Path, help='stdout of check_row_sharing.py')
    ap.add_argument('--target', type=int, help='require each solo spend to fit this aggregate gas target')
    args = ap.parse_args()
    spend = solo(args.log)
    fit = True
    for key in ('transfer','withdrawal'):
        b = bill(spend[key])
        print(key, json.dumps(b))
        for target in dict.fromkeys([25_000_000,8_000_000,2_000_000]+([] if args.target is None else [args.target])):
            status = 'within' if b['gas'] <= target else 'over'
            print(f"  {status} {target:,} by {abs(b['gas']-target):,} gas, "
                  f"remaining after intrinsic {target-b['intrinsic']:,}, floor fits {b['floor']<=target}")
        fit &= args.target is None or b['gas'] <= args.target
    raise SystemExit(0 if fit else 1)
