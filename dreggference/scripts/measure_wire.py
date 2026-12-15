"""Collect byte counts for the cost atlas, retaining no private inputs or calldata."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from row_effects import local_osaka, sig
from row_direct import WIDE, FULL, build_host, run as narrow
from row_wide import run as wide
from row_binary import CONSTANTS, interleave, transport
from random import Random


def entry(data,gas):
    n,z = len(data),data.count(0)
    return dict(bytes=n,zeros=z,floor=21000+10*(4*n-3*z),gas=gas)


def browser(logs):
    def success(name,key):
        rows = [json.loads(x) for x in Path(logs[name]).read_text().splitlines() if x.startswith('{')]
        return next(x for x in rows if key in x)
    def measured(part):
        wire = part['wire']
        assert sum(r['gas'] for r in wire)==part['gas']
        assert sum(r['bytes'] for r in wire)==part['bytes']
        return wire
    direct = success(0,'settled')
    stronger = success(1,'settled')
    assert direct['settled'] and stronger['settled'] and stronger['tier']=='Standard128'
    assert direct['tier']=='Everyday80' and direct['paidWei']==stronger['paidWei']==150
    quotes = success(2,'stages')
    exits = success(2,'throughBothExits')
    change = success(2,'throughAllExits')
    assert quotes['atomicQuote'] and exits['reopened'] and change['emptyReserves']
    out = {'transfer':measured(direct['transfer']),'withdraw':measured(direct['withdrawal']),
           'publish':[entry(sig('commitRoot()'),direct['publication'])],
           'standard':measured(stronger['transfer']),'pair':measured(quotes['settlement'])}
    for name,parts in [('leg',quotes['stages']),('exit',exits['exits']),('change',change['changeExits'])]:
        for i,part in enumerate(parts):
            out[name+str(i)] = measured(part)
    total = sum(r['gas'] for part in ('transfer','withdraw','publish') for r in out[part])
    assert total==direct['gas']
    total = sum(r['gas'] for part in ('leg0','leg1','pair','exit0','exit1','change0','change1') for r in out[part])
    assert total==change['throughAllExits']['gas']
    return out


def observe(rpc):
    pending,finished = {},defaultdict(list)
    def wrapped(method,*params):
        result=rpc(method,*params)
        if method=='eth_sendTransaction' and params[0].get('to'):
            tx=params[0]
            pending[result] = tx['to'],bytes.fromhex(tx['data'][2:])
        if method=='eth_getTransactionReceipt' and result and params[0] in pending:
            target,data=pending.pop(params[0])
            if int(result['status'],16):
                finished[target].append(entry(data,int(result['gasUsed'],16)))
        return result
    return wrapped,finished


def controls():
    out={}
    with TemporaryDirectory() as directory:
        path=Path(directory)
        exe=path/'host'
        build_host(exe)
        for bits,field in [(192,WIDE),(256,FULL),(128,None)]:
            target=path/str(bits)
            target.mkdir()
            with local_osaka() as rpc:
                watched,log=observe(rpc)
                if field:
                    wide(watched,target,exe,[1215],field)
                else:
                    narrow(watched,target,exe,True,[1215])
                # Only the final measurement target takes a sequence of
                # successful calls all carrying at least 10 KiB.
                rows, = [v for v in log.values() if all(r['bytes']>=10240 for r in v)]
                assert len(rows)=={128:1,192:2,256:3}[bits]
                out[f'gf{bits}']=rows
    # Both arithmetic-only tests use precisely the first tape of
    # row_binary.measure. Generate the inputs with the identical RNG calls.
    rng=Random(20261215)
    for _ in range(32):
        rng.getrandbits(192)
    values=[transport(x) for x in [0]+CONSTANTS]
    values.extend(rng.getrandbits(192) for _ in range(371-len(values)))
    data=b''.join(map(interleave,values))
    out['static192']=[entry(data,8416447)]
    out['aligned192']=[entry(data,8348559)]
    return out


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['browser','controls'])
    parser.add_argument('output',type=Path)
    parser.add_argument('logs',nargs='*',type=Path)
    a=parser.parse_args()
    if not __debug__:
        parser.error('enable assertions')
    rows=controls() if a.mode=='controls' else browser(a.logs)
    a.output.write_text(json.dumps(rows,indent=2)+'\n')
