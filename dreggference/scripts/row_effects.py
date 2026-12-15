"""Local Osaka effects-only measurements. Synthetic admission, no proof authority."""
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import socket
import subprocess
import time
import urllib.request

from row_osaka import word

HERE = Path(__file__).resolve().parent
VAULT = HERE.parent/'evm/artifacts/DreggFiVault.init.bin'


def compile_control(source, name):
    from tempfile import TemporaryDirectory
    with TemporaryDirectory() as directory:
        root = Path(directory)
        (root/'src').mkdir()
        (root/'src/Experiment.sol').write_text(source)
        subprocess.run(['forge','build','--root',str(root),'--offline','-j2','--use','0.8.30','--via-ir',
                        '--optimize','--optimizer-runs','10000','--evm-version','cancun','--silent'],
                       check=True,cwd=root)
        obj = json.loads((root/f'out/Experiment.sol/{name}.json').read_text())
        return bytes.fromhex(obj['bytecode']['object'][2:])


def sig(name):
    return bytes.fromhex(subprocess.check_output(['cast','sig',name],text=True).strip()[2:])


def transaction_sender(rpc, account=0):
    sender = rpc('eth_accounts')[account]

    def send(data, to=None, success=True, *, value=0, funding_limit=None):
        tx = dict(data='0x'+data.hex(),gas='0x1000000',value=hex(value))
        if funding_limit is not None:
            gas, max_price = funding_limit
            if gas <= 0 or max_price <= 0:
                raise ValueError("invalid funding ceiling")
            tx.update(gas=hex(gas), maxFeePerGas=hex(max_price), maxPriorityFeePerGas="0x0")
        tx['from'] = sender
        if to:
            tx['to'] = to
        txid = rpc('eth_sendTransaction',tx)
        for _ in range(100):
            receipt = rpc('eth_getTransactionReceipt',txid)
            if receipt:
                if int(receipt['status'], 16) != int(success):
                    raise RuntimeError(f'unexpected transaction status for {txid}, expected success={success}')
                return receipt
            time.sleep(.02)
        raise RuntimeError('no receipt')

    return send


def exercise(rpc,code,n,stride,conflict=False):
    sender = rpc('eth_accounts')[0]
    send = transaction_sender(rpc)
    vault = send(VAULT.read_bytes())['contractAddress']

    def view(name,param=b''):
        data = '0x'+(sig(name)+param).hex()
        return bytes.fromhex(rpc('eth_call',dict(to=vault,data=data),'latest')[2:])

    nonce = int(rpc('eth_getTransactionCount',sender,'latest'),16)+1
    address = subprocess.check_output(['cast','compute-address',sender,'--nonce',str(nonce)],text=True).split()[-1]
    send(sig('initialize(bytes32,address,address,bytes32,bytes32,uint64)')+
         b''.join(map(word,[123,int(address,16),789,1,2,3600])),vault)
    root = view('currentRoot()')

    def hash_bytes(data):
        return bytes.fromhex(rpc('web3_sha3','0x'+data.hex())[2:])

    def chunk(start,count,atomic):
        rows,delivery = [],bytearray()
        for i in range(start,start+count):
            fields = [hashlib.sha256(word(i)+word(j)).digest() for j in range(5)]
            if conflict and i==n-1:
                fields[0] = hashlib.sha256(word(0)*2).digest()
            data = hashlib.shake_256(word(i)).digest(stride)
            rows.append(root+b''.join(fields)+hash_bytes(data))
            delivery.extend(data)
        return (sig('applyList((bytes32,bytes32,bytes32,bytes32[3],bytes32)[],bytes,bool)')+
                word(96)+word(128+224*count)+word(atomic)+word(count)+b''.join(rows)+
                word(len(delivery))+delivery)

    chunks = [chunk(i,min(32,n-i),False) for i in range(0,n,32)]
    alternate = chunk(0,n,True) if conflict else b''
    assert len(chunks)<=2 and (not conflict or n<=32)
    deploy = code+word(int(vault,16))+hash_bytes(chunks[0])+hash_bytes(alternate if conflict else chunks[-1])
    assert send(deploy)['contractAddress'].lower()==address.lower()
    if conflict:
        send(alternate,address,False)
        assert view('nextLeafIndex()')==word(0) and view('currentRoot()')==root
        assert view('nullifiers(bytes32)',hashlib.sha256(word(0)*2).digest())==word(0)
    receipts = [send(data,address) for data in chunks]
    gas = [int(r['gasUsed'],16) for r in receipts]
    count = n-int(conflict)
    assert view('committedLeafCount()')==view('nextLeafIndex()')==word(3*count)
    assert sum(int(r['logs'][-1]['data'],16).bit_count() for r in receipts)==count
    if conflict:
        assert int(receipts[0]['logs'][-1]['data'],16)==(1<<count)-1
        assert view('nullifiers(bytes32)',hashlib.sha256(word(n-1)+word(1)).digest())==word(0)
        send(chunks[0],address,False)
        assert view('nextLeafIndex()')==word(3*count)
    print(n, stride, count, sum(map(len,chunks)),sum(gas),gas,flush=True)


def loopback_rpc(port):
    def rpc(method,*params):
        data = json.dumps(dict(jsonrpc='2.0',id=1,method=method,params=params)).encode()
        req = urllib.request.Request(f'http://127.0.0.1:{port}',data,{'Content-Type':'application/json'})
        with urllib.request.urlopen(req,timeout=10) as response:
            obj = json.load(response)
        if 'error' in obj:
            raise RuntimeError(obj['error'])
        return obj['result']
    return rpc


@contextmanager
def local_osaka():
    with socket.socket() as s:
        s.bind(('127.0.0.1',0))
        port = s.getsockname()[1]
    with subprocess.Popen(['anvil','--host','127.0.0.1','--port',str(port),'--hardfork','osaka','--silent']) as proc:
        rpc = loopback_rpc(port)
        try:
            for _ in range(100):
                if proc.poll() is not None:
                    raise RuntimeError('local Anvil exited')
                try:
                    if rpc('eth_chainId')=='0x7a69' and 'anvil' in rpc('web3_clientVersion').lower():
                        break
                except OSError:
                    time.sleep(.05)
            else:
                raise RuntimeError('local Osaka unavailable')
            yield rpc
        finally:
            proc.terminate()


def main():
    code = compile_control((HERE/'RowEffects.sol.in').read_text(), 'EffectsControl')
    with local_osaka() as rpc:
        print('rows bytes_per_row_delivery applied calldata gas receipt_gas')
        for n in (1,2,4,8,16,32,64):
            exercise(rpc,code,n,1280)
        exercise(rpc,code,64,3840)
        exercise(rpc,code,32,1280,True)


if __name__=='__main__':
    main()
