"""Price isolated disputes over each existing native JSP2 stage.

This one-job market pays for a trace. No vault or settlement authority.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import subprocess

from row_effects import transaction_sender,sig,word
from row_osaka import local_verifier,Relay,calldata,continuation
from row_relay import stage_sources
from row_quotient import EVM,make_hint

HERE=Path(__file__).resolve().parent
UNIT=10**15


def write_judge(root):
    s=(root/'test/RowStages.sol').read_text()
    # Keep the original checks and substitutes for just the predecessor
    # lookup and successor write. The nested call checks ONE adjacent edge.
    start=s.index('    // Untrusted callers')
    end=s.index('    function cut(',start)
    judge=s[:start]+(HERE/'RowJudge.sol.in').read_text()+s[end:]
    judge=judge.replace('contract RowStages {','contract RowJudge {')
    judge=judge.replace('runPage(header,program,registers,first);',
                        'checkInput(keccak256(prefix)); runPage(header,program,registers,first);')
    judge=judge.replace('consume(11,state);',
        'consume(11,state); require(keccak256(proof)==startInput,"different start input");')
    assert judge.count('different start input')==1
    judge=judge.replace('partialChecks[bytes32(state[:32])] = true;', 'checkedOutput(bytes32(state[:32]));')
    judge=judge.replace('require(partialChecks[key], "missing stage");','checkInput(key);')
    judge=judge.replace('delete partialChecks[key];','')
    cutoff=judge.index('        // A replay-only deployment')
    opening=judge.index('contract RowOpening is ')
    judge=judge[:cutoff]+'''        require(vault==address(0) && spend.length==0);
        checkOpening(digest,tree,fs,y,hint);
        checkedOutput(digest);
    }
}

'''+judge[opening:].replace('RowOpening is','RowJudgeOpening is')
    judge=judge.replace('RowOpening immutable','RowJudgeOpening immutable').replace(
        'RowOpening o,','RowJudgeOpening o,')
    assert judge.count('checkInput(')==4 and judge.count('checkedOutput(')==4
    (root/'test/RowJudge.sol').write_text(judge)


def build(root,tier):
    blocks=stage_sources(root,tier)
    assert len(blocks)==5
    write_judge(root)
    subprocess.run(['forge','build','--offline','-j2','--silent','--use','0.8.30'],cwd=root,check=True)
    code = json.loads((root/'out/RowJudge.sol/RowJudge.json').read_text())['bytecode']['object']
    return blocks,bytes.fromhex(code[2:])


def payout_vectors(root):
    lean = HERE.parent/'lean'
    src = (lean/'Dreggference/Evm/RowDispute.lean').read_text()
    path = root/'TracePayouts.lean'
    path.write_text(src+"""
open Dreggference.Evm.RowDispute
def main : IO Unit := do
  for n in [:10] do
    for k in [:n+1] do
      let (client,operator,challengers) := payouts fixture (scenario n k)
      IO.println s!"CASH {n} {k} {client} {operator} {challengers}"
""")
    output = subprocess.check_output(['lean','-j1','--run',path],cwd=lean,text=True)
    assert 'sorryAx' not in output
    rows = {}
    for line in output.splitlines():
        if line.startswith('CASH '):
            n,k,*payments = map(int,line.split()[1:])
            rows[n,k] = payments
    assert len(rows)==55
    return rows


def record(verifier,blocks,fixture):
    rpc,send,target,arithmetic,_=verifier
    actions,receipts=[],[]
    def capture(data,to):
        r=send(data,to)
        actions.append(data)
        receipts.append(r)
        return r
    def load(name):
        return (fixture/f'row-{name}.bin').read_bytes()
    proof=load('proof')
    packet=load('statement')[89:441]+proof
    relay=Relay(rpc,capture,target)
    first=calldata('prepare(bytes,bytes)',packet[:352+23392],blocks[0])
    state=continuation(relay.advance(first))
    for block in blocks[1:]:
        state=continuation(relay.advance(calldata('step(bytes,bytes)',state,block)))
    pending=load('bind')
    slots=b''.join(pending[i+8:i+48] for i in range(1032,len(pending)-2560,240))
    tree=load('tree')
    hint=make_hint(tree,load('y'),load('claims'))
    relay.finish(arithmetic,state,proof,tree,load,pending[:1032]+slots+pending[-2560:],hint)
    assert len(actions)==9
    def h(x):
        return bytes.fromhex(rpc('web3_sha3','0x'+x.hex())[2:])
    states=[continuation(r) for r in receipts[:7]]
    pts=[h(bytes([tag])+data) for tag,data in zip((10,10,10,10,11,2,4),states,strict=True)]
    pts.append(states[-1][:32])
    # These receipts serve as a deterministic off-chain trace oracle for
    # the experiment. A service needs to compute this locally as well.
    return packet,b''.join(pts),actions,relay.gas


def deployed_arguments(rpc,addr):
    block=rpc('eth_getBlockByNumber','latest',True)
    tx,=block['transactions']
    assert rpc('eth_getTransactionReceipt',tx['hash'])['contractAddress']==addr
    args=bytes.fromhex(tx['input'][2:])[-8*32:]
    assert args[-32:]==word(0)
    return args


def run(root,fixture,tier):
    vectors=payout_vectors(root)
    blocks,code=build(root,tier)
    with local_verifier(root,EVM,tier) as verifier:
        rpc,_,target,_,_=verifier
        params=deployed_arguments(rpc,target)
        packet,points,actions,base=record(verifier,blocks,fixture)
        accounts=rpc('eth_accounts')
        send=[transaction_sender(rpc,i) for i in range(4)]
        gate=send[0](code+params)['contractAddress']

        def call(name,args=b''):
            result=rpc('eth_call',dict(to=gate,data='0x'+(sig(name)+args).hex()),'latest')
            return int(result,16)
        def credit(i):
            return call('credit(address)',word(int(accounts[i],16)))
        def act(i,data,value=0,ok=True):
            r=send[i](data,gate,ok,value=value)
            return int(r['gasUsed'],16)
        def mine(n):
            rpc('anvil_mine',hex(n))
        def collect(i,value):
            assert credit(i)==value
            gas=act(i,sig('collect()'))
            assert credit(i)==0
            return gas
        def empty():
            assert int(rpc('eth_getBalance',gate,'latest'),16)==0
        def restore(snapshot):
            assert rpc('evm_revert',snapshot)
            return rpc('evm_snapshot')
        def challenge(i):
            return act(2,sig('contest(uint256)')+word(i),20*UNIT)
        def answer(i):
            return calldata('answer(uint256,address,bytes)',actions[i],fixed=word(i)+word(int(accounts[1],16)))
        buy=act(0,calldata('order(address,address,bytes)',packet,fixed=word(int(accounts[1],16))+word(int(accounts[3],16))),UNIT)
        order=rpc('evm_snapshot')
        mine(33)
        act(3,sig('close()'))
        collect(0,UNIT)
        empty()
        order=restore(order)
        issue=sig('certify(bytes32[8])')+points
        cert=act(1,issue,20*UNIT)
        snapshot=rpc('evm_snapshot')
        mine(13)
        close=act(3,sig('close()'))
        pay=collect(1,21*UNIT)
        empty()
        print('retainer path gas',buy,cert,close,pay,'sum',buy+cert+close+pay,flush=True)

        costs=[]
        for i in range(9):
            snapshot=restore(snapshot)
            dispute=challenge(i)
            assert call('pending()')==1<<i
            response=act(3,answer(i))
            # The caller can change. The assigned operator retains payment.
            assert credit(3)==0 and credit(1)==20*UNIT and call('pending()')==0
            act(3,answer(i),ok=False)
            mine(13)
            seal=act(3,sig('close()'))
            withdraw=collect(1,41*UNIT)
            empty()
            costs.append(response)
            print(i,'original',base[i],'dispute',dispute,'answer',response,
                  'all',buy+cert+dispute+response+seal+withdraw,flush=True)
        # Each possible cardinality of the two bitmaps has a checked
        # representative. Exact indices are exercised individually above.
        for n in range(10):
            snapshot=restore(snapshot)
            for i in range(n):
                challenge(i)
            for k in range(n+1):
                branch=rpc('evm_snapshot')
                mine(77)
                act(3,sig('close()'))
                assert [credit(i) for i in range(3)]==vectors[n,k]
                assert sum(vectors[n,k])==int(rpc('eth_getBalance',gate,'latest'),16)
                assert rpc('evm_revert',branch)
                if k<n:
                    act(1,answer(k))
        print('Lean / Osaka: 55 job credit vectors matched',flush=True)
        snapshot=restore(snapshot)
        challenge(0)
        challenge(5)
        act(3,answer(5))
        collect(1,20*UNIT)
        # The earlier payment is irreversible even if the job fails later.
        mine(77)
        act(3,sig('close()'))
        collect(2,20*UNIT)
        collect(0,21*UNIT)
        empty()
        restore(order)
        wrong=bytearray(issue)
        wrong[-1]^=1
        act(1,bytes(wrong),20*UNIT)
        challenge(7)
        act(3,answer(7),ok=False)
        assert call('pending()')==1<<7
        act(2,calldata('refute(uint256,bytes)',actions[7],fixed=word(7)))
        assert call('refuted()')==1
        collect(2,40*UNIT)
        collect(0,UNIT)
        empty()
        print('max response',max(costs),'original total',sum(base),'timeout and changed trace passed')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('fixture',type=Path)
    p.add_argument('--profile',default='Everyday80',choices=['Everyday80','Standard128'])
    args=p.parse_args()
    if not __debug__:
        p.error('enable assertions')
    with TemporaryDirectory() as tmp:
        run(Path(tmp),args.fixture,args.profile)
