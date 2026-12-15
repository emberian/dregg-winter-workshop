"""Measure staged proof verification in a fresh local Osaka Anvil."""
from contextlib import contextmanager
import json
import socket
import subprocess
import time
import urllib.request


def word(n):
    return n.to_bytes(32, 'big')


def calldata(sig, *parts, fixed=b''):
    selector = bytes.fromhex(subprocess.check_output(['cast', 'sig', sig], text=True).strip()[2:])
    offsets, tails = bytearray(), bytearray()
    for part in parts:
        offsets.extend(word(len(fixed) + 32*len(parts) + len(tails)))
        tails.extend(word(len(part)) + part + bytes(-len(part) % 32))
    return selector + fixed + offsets + tails


PROFILES = {
    'Everyday80': ('RowStatementEveryday', b'JSPER42\0'),
    'Standard128': ('RowStatement', b'JSPQR56\0'),
}


def verifier_front(profile, proof=None):
    if profile not in PROFILES:
        raise ValueError(f'unknown JSP2 profile {profile!r}')
    front, tag = PROFILES[profile]
    if proof is not None and not proof.startswith(tag):
        raise ValueError(f'proof tag does not match {profile}')
    return front


def measure(root, evm, envelope, profile, load, compact, hint, blocks):
    proof = load('proof')
    verifier_front(profile, proof)
    if envelope[352:] != proof:
        raise ValueError('envelope and proof disagree')
    tree = load('tree')
    n = int.from_bytes(tree[48:80], 'big')
    # The relay supplies expanded leaves. Compare the retained words and
    # siblings with the browser wire before replacing the compressed suffix.
    retained = b''.join(tree[i+72:i+288] for i in range(80, 80+288*n, 288))
    assert proof[44640:44640+216*n] == retained
    assert proof[44656+216*n:-16] == tree[80+288*n:]
    assert tree[:48] == proof[21688:21736]
    assert proof[23392:25952] == compact[-2560:]
    assert proof[26384:44624] == load('y')
    assert proof[-8:] == bytes(8)
    prefix = envelope[:352+44624]
    first = calldata('prepare(bytes,bytes)',prefix[:352+23392],blocks[0])

    with local_verifier(root,evm,profile) as (rpc,send,target,arithmetic,deploy):
        relay = Relay(rpc,send,target)
        state = continuation(relay.advance(first))
        for i,block in enumerate(blocks[1:]):
            if i==0:
                relay.reject(calldata('step(bytes,bytes)',state,block[:-1]+bytes([block[-1]^1])))
            state=continuation(relay.advance(calldata('step(bytes,bytes)',state,block)))
        relay.finish(arithmetic,state,proof,tree,load,compact,hint)
        print(json.dumps(dict(osakaVerified=True, settled=False, profile=profile, deploymentGas=deploy,
                              calldata=relay.sizes, gas=relay.gas, totalGas=sum(relay.gas))))


@contextmanager
def local_verifier(root,evm,profile):
    front = verifier_front(profile)
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    with subprocess.Popen(['anvil', '--host', '127.0.0.1', '--port', str(port),
                           '--hardfork', 'osaka', '--silent']) as node:
        try:
            def rpc(method, *params):
                payload = json.dumps(dict(jsonrpc='2.0', id=1, method=method, params=params)).encode()
                req = urllib.request.Request(f'http://127.0.0.1:{port}', payload,
                                             {'Content-Type': 'application/json'})
                with urllib.request.urlopen(req, timeout=10) as response:
                    obj = json.load(response)
                if 'error' in obj:
                    raise ValueError(obj['error'])
                return obj['result']

            for _ in range(100):
                if node.poll() is not None:
                    raise RuntimeError('local Anvil exited')
                try:
                    if rpc('eth_chainId') == '0x7a69':
                        break
                except OSError:
                    time.sleep(.05)
            else:
                raise RuntimeError('local Anvil unavailable')
            sender = rpc('eth_accounts')[0]

            def send(data, target=None):
                tx = {'from': sender, 'gas': '0x1000000', 'data': '0x'+data.hex()}
                if target:
                    tx['to'] = target
                txid = rpc('eth_sendTransaction', tx)
                for _ in range(100):
                    receipt = rpc('eth_getTransactionReceipt', txid)
                    if receipt:
                        if receipt['status'] != '0x1':
                            raise RuntimeError((txid, receipt['gasUsed']))
                        return receipt
                    time.sleep(.02)
                raise RuntimeError('missing local receipt')

            deploy = 0
            addresses = bytearray()
            for name in [front, front.replace('Statement', 'Prefix'), 'RowBind', 'RowScalar', 'RowFunctional', 'RowTree', 'RowFold','RowPage']:
                receipt = send((evm / f'artifacts/{name}.init.bin').read_bytes())
                address = receipt['contractAddress']
                assert rpc('eth_getCode', address, 'latest') == '0x'+(evm / f'artifacts/{name}.bin').read_bytes().hex()
                addresses.extend(word(int(address, 16)))
                deploy += int(receipt['gasUsed'], 16)
            arithmetic = address
            opening = json.loads((root / 'out/RowStages.sol/RowOpening.json').read_text())['bytecode']['object']
            receipt=send(bytes.fromhex(opening[2:])+addresses[-96:-32])
            deploy+=int(receipt['gasUsed'],16)
            addresses=addresses[:-96]+word(int(receipt['contractAddress'],16))+addresses[-32:]
            code = json.loads((root / 'out/RowStages.sol/RowStages.json').read_text())['bytecode']['object']
            receipt = send(bytes.fromhex(code[2:]) + addresses + word(0))
            target = receipt['contractAddress']
            deploy += int(receipt['gasUsed'], 16)
            yield rpc,send,target,arithmetic,deploy
        finally:
            node.terminate()


def continuation(receipt,index=-1):
    raw = bytes.fromhex(receipt['logs'][index]['data'][2:])
    assert int.from_bytes(raw[:32], 'big') == 32
    return raw[64:64+int.from_bytes(raw[32:64], 'big')]


class Relay:
    def __init__(self,rpc,send,target):
        self.rpc,self.send,self.target=rpc,send,target
        self.gas,self.sizes=[],[]

    def reject(self,data):
        try:
            self.rpc('eth_call', {'to':self.target,'data':'0x'+data.hex()},'latest')
        except ValueError as err:
            if 'revert' in str(err):
                return
            raise
        raise AssertionError('unexpected stage acceptance')

    def advance(self,data):
        receipt=self.send(data,self.target)
        self.gas.append(int(receipt['gasUsed'],16))
        self.sizes.append(len(data))
        return receipt

    def finish(self,arithmetic,state,proof,tree,load,compact,hint):
        digest=state[32:64]
        assert state[1120:]==compact[1032:-2560]
        selector = subprocess.check_output(['cast','sig','rowResidual()'],text=True).strip()
        check = selector + (state[1080:]+proof[:23344]).hex()
        assert self.rpc('eth_call',{'to':arithmetic,'data':check},'latest') == '0x'+compact[984:1024].hex()
        begin=self.advance(calldata('start(bytes,bytes)',state,proof[:44624]))
        frame=bytes.fromhex(begin['logs'][0]['data'][2:])[64:136]
        fs=frame+proof[25960:26360]+proof[-16:-8]
        assert fs==load('fs')
        second=calldata('finish(bytes32,bytes,bytes,bytes,bytes,bytes)',tree,fs,proof[26384:44624],hint,b'',fixed=digest)
        changed=bytearray(second)
        changed[4+192+32]^=1
        self.reject(second)
        state=continuation(begin)
        for sig, args in [
            ('basis(bytes)', []),
            ('project(bytes,bytes)', [load('y')]),
        ]:
            data = calldata(sig, state, *args)
            altered = bytearray(data)
            altered[4+32*(len(args)+2)] ^= 1
            self.reject(altered)
            receipt = self.advance(data)
            if receipt['logs']:
                state = continuation(receipt)
        self.reject(changed)
        self.advance(second)
        self.reject(second)
