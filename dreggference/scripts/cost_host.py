"""Fresh local Osaka receipts. All targets are created from repository init code.

Usage: DSIG_THREADS=2 python3 -B dreggference/scripts/cost_host.py
No external endpoint or real account. Use --only to measure a single family.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import time

from row_effects import HERE, local_osaka, sig as selector, word

sig = lru_cache(None)(selector)
ART = HERE.parent/'evm/artifacts'
FIX = HERE.parent/'evm/test/fixtures'
ZERO = word(0)
ETH = 10**18


def enc(*xs):
    return b''.join(word(x) if isinstance(x,int) else x for x in xs)


def num(x,n=8):
    return x.to_bytes(n,'big')


def blob(v):
    return word(len(v))+v+bytes(-len(v)%32)


def args(*parts):
    # Bytes arguments are already static ABI words. A tuple holds one
    # dynamic part including its length prefix (bytes or bytes32[]).
    size = sum(32 if isinstance(p,tuple) else len(p) for p in parts)
    head,tail = bytearray(),bytearray()
    for p in parts:
        if isinstance(p,tuple):
            head += word(size+len(tail))
            tail += p[0]
        else:
            head += p
    return bytes(head+tail)


def summed_transport(calls):
    tokens = sum(4*len(data)-3*data.count(0) for data in calls)
    flat = 21000*len(calls)
    return dict(calldata=sum(map(len,calls)),intrinsic=flat+4*tokens,floor=flat+10*tokens)


def altered(v):
    return v[:-1]+bytes([v[-1]^1])


OSAKA_CAP = 1 << 24


def at_osaka_cap(name, data):
    # No receipt or measured gas for a failed eth_call. Any independent
    # Forge estimate belongs to that run and cannot follow new proof bytes.
    return dict(name=name, **summed_transport([data]), zero_bytes=data.count(0),
                cap=OSAKA_CAP, reason='no acceptance at Osaka gas cap')


class Local:
    def __init__(self,rpc):
        self.rpc = rpc
        self.accounts = rpc('eth_accounts')
        self.rows = []
        self.excluded = []

    def hash(self,*parts):
        return bytes.fromhex(self.rpc('web3_sha3','0x'+b''.join(parts).hex())[2:])

    def balance(self,addr):
        return int(self.rpc('eth_getBalance',addr,'latest'),16)

    def tx(self,to,data,value,actor):
        tx = dict(data='0x'+data.hex(),gas=hex(OSAKA_CAP),value=hex(value))
        tx['from'] = self.accounts[actor]
        if to:
            tx['to'] = to
        return tx

    def read(self,to,data,value=0,actor=0):
        if isinstance(data,str):
            data = sig(data)
        return bytes.fromhex(self.rpc('eth_call',self.tx(to,data,value,actor),'latest')[2:])

    def reject(self,to,data,value=0,actor=0):
        try:
            result = self.read(to,data,value,actor)
        except RuntimeError as err:
            if 'revert' in str(err):
                return
            raise
        assert result == ZERO, result[:32].hex()

    def send(self,label,to,data,value=0,actor=0,count=1,proof=0,scope='host'):
        h = self.rpc('eth_sendTransaction',self.tx(to,data,value,actor))
        for _ in range(100):
            r = self.rpc('eth_getTransactionReceipt',h)
            if r:
                break
            time.sleep(.01)
        assert r and int(r['status'],16)==1, (label,h,r and r['gasUsed'])
        if label:
            tokens = 4*len(data)-3*data.count(0)
            gas = int(r['gasUsed'],16)
            row = dict(name=label,scope=scope,items=count,gas=gas,calldata=len(data),proof=proof,transactions=1)
            if to:
                row.update(intrinsic=21000+4*tokens,floor=21000+10*tokens)
                assert max(row['intrinsic'],row['floor']) <= gas <= 1<<24
            self.rows.append(row)
            print(f'{scope:13s} {label:36s} {count:4d} {len(data):8,d} {gas:12,d}',flush=True)
        return r

    def deploy(self,name):
        init = (ART/f'{name}.init.bin').read_bytes()
        r = self.send(name,None,init,scope='deployment')
        addr = r['contractAddress']
        assert self.rpc('eth_getCode',addr,'latest') == '0x'+(ART/f'{name}.bin').read_bytes().hex()
        return addr

    def verify(self,addr,name,meta,proof,scope):
        def call(meta):
            return sig('verifyReceipt(bytes32,bytes32,bytes)')+meta[:64]+word(96)+blob(proof)
        # A successful transaction may simply have returned false.
        data = call(meta)
        assert self.read(addr,data)==word(1),name
        self.reject(addr,call(altered(meta[:64])))
        self.send(name,addr,data,proof=len(proof),scope=scope)


def checks(c):
    pikku = c.deploy('PikkuFoldVerifier')
    for path in sorted((ART/'kats').glob('s128_*.meta.bin')):
        name = path.name.split('.')[0]
        c.verify(pikku,name,path.read_bytes(),(ART/f'kats/{name}.bin').read_bytes(),'fold')
    w = [c.deploy('WhirKeccakVerifier'+s) for s in ('','Wide')]
    for name in ('n16_johnson106','n16_johnson106_zk','n16_johnson128','n16_johnson128_zk',
                 'n16_qrom128','n16_unique80','n20_johnson106','n20_johnson128'):
        meta,proof = [(FIX/f'whir/{name}.{kind}.bin').read_bytes() for kind in ('meta','proof')]
        c.verify(w[not name.startswith('n16_johnson')],name,meta,proof,'opening')
    # Four words, one AND row. No Pool5 witness or asset effect.
    vk = bytes.fromhex((FIX/'smoke_and_row.vk.hex').read_text())
    pcs = c.deploy('KeccakSlabPcs')
    for tier,suffix in [('johnson106','J106'),('johnson128','J128'),('unique80','U80')]:
        name = f'smoke_and_row_evm{tier}'
        meta = json.loads((FIX/f'{name}.json').read_text())
        proof = bytes.fromhex((FIX/f'{name}.proof.hex').read_text())
        assert len(proof)==meta['proof_bytes'] and len(vk)==meta['vk_payload_bytes']
        addr = c.deploy('KeccakSlabVerifier'+suffix)
        c.send('initialize '+suffix,addr,sig('initialize(address)')+word(int(pcs,16)),scope='setup')
        if suffix=='U80':
            # The valid Unique80 fixture exceeds the Osaka cap. Report it
            # separately, never price a failed call as successful verification.
            data = sig('verifyReceipt(bytes32,bytes32,bytes)')+args(
                bytes.fromhex(meta['vk_digest']+meta['statements_root']),(blob(num(len(vk),4)+vk+proof),))
            try:
                accepted = c.read(addr,data)==word(1)
            except RuntimeError as e:
                if 'revert' not in str(e):
                    raise
                accepted = False
            if not accepted:
                c.excluded.append(at_osaka_cap(name, data))
                print('no Osaka acceptance at cap:',name,len(data),'calldata B')
                continue
        c.verify(addr,name,bytes.fromhex(meta['vk_digest']+meta['statements_root']),
                 num(len(vk),4)+vk+proof,'one AND')
        c.rows[-1]['proof'] = len(proof)



def bridge(c):
    """Rebuild the exact historical fixture in emit_pikkufold_keccak_kats.rs.

    A fresh contract checks and pays this fixed test tip. The proof is a
    fold on independent test weights. No remote execution proof is implied.
    """
    h = c.hash
    name = ART/'kats/s128_bridge_tip_dom1'
    meta,proof = name.with_suffix('.meta.bin').read_bytes(),name.with_suffix('.bin').read_bytes()
    vk = meta[:32]
    genesis = h(b'spine.genesis.tip.v1')
    agent = h(b'spine.genesis.agent.v1')
    sid = h(b'dreggfi.layerless.spine.v1')
    scope = h(b'DRGPOOL5/SPINE/SCOPE/v1',sid,genesis)
    amount = 15*ETH//10
    stamp = 1_700_000_000
    def claim(is_pay):
        terms = bytes(96) if is_pay else enc(h(b'target.scope'),h(b'xc.intent'),h(b'xc.fillkey'))
        to,qty = (0xb0b,amount) if is_pay else (0x501f,0)
        nonce = h(b'direct.payout.1' if is_pay else b'xc.payout.1')
        leaf = h(b'DRGSPV02/EVM/OUTBOX/v1',scope,terms,ZERO,num(to,20),num(qty,16),
                 nonce,num(stamp),bytes(48))
        return leaf,enc(scope,terms,0,to,qty,nonce,stamp,0,0)
    pay,payout = claim(True)
    fill,_ = claim(False)
    def node(l,r):
        return h(b'DRGSPV02/EVM/NODE/v1',l,r)
    empty = node(ZERO,ZERO)
    outbox = node(node(pay,fill),empty)
    def nft(a,b,d,count):
        def leaf(x,y):
            return h(b'DRGSPNFT/LEAF/v1',x,y)
        return h(b'DRGSPNFT/STATE/v1',h(b'DRGSPNFT/NODE/v1',leaf(ZERO,a),leaf(b,d)),num(count))
    last,nf = bytes([255])*32,word(0x123456)
    admitted = h(b'DRGSPV02/ADMIT/NODE/v1',h(b'DRGSPV02/ADMIT/LEAF/v1',vk),ZERO)
    body = enc(outbox,nft(nf,nf,last,2),h(b'upfront.verified.receipts.1'),
               h(b'upfront.verified.lanes.1'),agent,h(b'agent.2'))
    packed = body+num(amount,16)+num(2)+num(2,4)
    tip = h(b'DRGSPT04/EVM/TIP/v1',num(1),genesis,packed)
    assert h(b'DRGSPT05/EVM/VALIDITY/v1',scope,num(1),genesis,tip,packed,num(1)) == meta[32:]
    v = c.deploy('PikkuFoldVerifier')
    b = c.deploy('DreggFiSpineBridge')
    init = sig('initialize(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,address,uint64,uint128,uint128)')
    c.send('bridge initialize',b,init+enc(sid,genesis,node(empty,empty),nft(last,ZERO,ZERO,1),
           agent,admitted,int(v,16),3600,ETH,ETH//10),scope='setup')
    assert c.read(b,'spineScope()')==scope
    c.send('fund domain 1',b,sig('depositDomainInflow(uint64)')+word(1),amount)
    call = sig('settleSpineTipVerified((uint64,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,uint128,uint64,uint32),uint64,bytes32,uint8,bytes32[],bytes)')
    tip_args = enc(1,genesis,tip,body,amount,2,2,1,vk,0)
    data = call+args(tip_args,(enc(1,0),),(blob(proof),))
    c.send('settle fixed tip',b,data,proof=len(proof),scope='fold + host')
    assert c.read(b,'finalizedTipRoot()')==tip and c.read(b,'outboxLiability()')==word(amount)
    release = sig('finalizeOutboxPayout((bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,address,uint128,bytes32,uint64,bytes32,bytes16),uint256,bytes32[])')
    data = release+args(enc(outbox,payout,0),(enc(2,fill,empty),))
    to = '0x'+num(0xb0b,20).hex()
    before = c.balance(to)
    c.send('outbox payout',b,data)
    assert c.balance(to)-before==amount and c.read(b,'outboxLiability()')==ZERO
    c.reject(b,data)



class Portal:
    def __init__(self,c):
        self.c = c
        self.v = c.deploy('KeccakReceiptVerifier')
        self.p = c.deploy('DreggPortal')
        self.kernel = c.hash(b'dregg.vk_kernel.v1')
        c.send('registrar initialize',self.v,sig('initialize(address)')+word(int(c.accounts[0],16)),scope='setup')
        c.send('portal initialize',self.p,sig('initialize(bytes32,address,bytes32,uint64)')+
               enc(c.hash(b'dregg.portal.v1'),int(self.v,16),self.kernel,10),scope='setup')
        self.scope = c.read(self.p,'portalScope()')
        self.leaf = c.hash(b'DRGFI/PQVERF02/LEAF/v1')
        self.node = c.hash(b'DRGFI/PQVERF02/NODE/v1')

    def register(self,label,book,keys):
        n = len(keys)
        assert n and n & (n-1)==0
        nodes = [ZERO]*n+[self.c.hash(self.leaf,book,key) for key in keys]
        for i in reversed(range(1,n)):
            nodes[i] = self.c.hash(self.node,nodes[2*i],nodes[2*i+1])
        root = nodes[1]
        self.c.send(label,self.v,sig('registerBatchRoot(bytes32)')+root,count=n,scope='registrar')
        def path(i):
            proof = enc(root,i,96,n.bit_length()-1)
            j = n+i
            while j>1:
                proof += nodes[j^1]
                j >>= 1
            return proof
        return root,path

    def receipt(self,label,statement):
        _,path = self.register(label+' root',self.kernel,[statement])
        return (blob(path(0)),)

    def rotate(self,era):
        c,h,p = self.c,self.c.hash,self.p
        prev = num(int.from_bytes(c.read(p,'currentEra()'),'big'))
        for f in ('stateRoot()','eternalGapRoot()','mortalWheelRoot()'):
            prev += c.read(p,f)
        new = b''.join(h(num(era),word(i)) for i in range(5))
        statement = h(b'DRG/SPINE/ROTATE/v1',self.scope,self.kernel,prev,num(era),new,num(0,16))
        proof = self.receipt('rotate '+str(era),statement)
        data = sig('rotateSpineTip(uint64,bytes32,bytes32,bytes32,bytes32,bytes32,uint128,bytes)')
        c.send('rotate '+str(era),p,data+args(enc(era,new,0),proof),scope='registered')
        assert c.read(p,'currentEra()')==word(era) and c.read(p,'stateRoot()')==new[:32]
        return new[:96]


def portal(c):
    s = Portal(c)
    p,h = s.p,c.hash
    who = c.accounts[2]
    addr = bytes.fromhex(who[2:])
    c.send('portal reserve',p,sig('depositPortalEth()'),5*ETH)
    roots = s.rotate(12)
    nf,commit,da,signal = [h(b'anchor',word(j)) for j in range(4)]
    packed = roots[:32]+num(12)+roots[32:]+nf+num(16)+commit+da+signal+addr+num(ETH,16)
    statement = h(b'DRG/ANCHORCALL/EVM/v1',s.scope,s.kernel,packed)
    call = sig('executeAnchorcall((bytes32,uint64,bytes32,bytes32,bytes32,uint64,bytes32,bytes32,bytes32,address,uint128),bytes)')
    data = call+args(enc(roots[:32],12,roots[32:],nf,16,commit,da,signal,int(who,16),ETH),
                     s.receipt('anchor',statement))
    before = c.balance(who)
    c.send('anchor burn + emit + ETH',p,data,scope='registered')
    assert c.balance(who)==before+ETH and c.read(p,'ethReserve()')==word(4*ETH)
    for key,fn in [(nf,'nullifiers(bytes32)'),(signal,'ptlcSignals(bytes32)')]:
        assert c.read(p,sig(fn)+key)==word(1)
    c.reject(p,data)
    def request(label,expiry):
        data = sig('powercallSendAsync(bytes32,bytes32,bytes32,uint128,uint64,address)')
        data += enc(h(b'cell'),h(b'swap'),h(label.encode()),2*ETH,expiry,int(who,16))
        out = c.read(p,data,ETH)
        assert len(out)==96
        c.send(label,p,data,ETH)
        assert c.read(p,sig('powercallStatus(uint64)')+out[:32])==word(1)
        return out
    req = request('request settled',20)
    lo,hi = h(b'answer'),h(b'high')[:16]
    qty = 2*ETH
    statement = h(b'DRG/POWERCALL/FULFILL/v1',s.scope,req[24:80],lo,hi,num(qty,16))
    data = sig('fulfillPowercall(uint64,bytes32,bytes16,bytes)')+args(
        enc(req[:32],lo,hi+bytes(16)),s.receipt('fulfill',statement))
    c.reject(p,data,qty-1,1)
    before,solver = c.balance(who),c.balance(c.accounts[1])
    r = c.send('fulfill + release',p,data,qty,1,scope='registered')
    fee = int(r['effectiveGasPrice'],16)*int(r['gasUsed'],16)
    assert c.balance(who)==before+qty and c.balance(c.accounts[1])==solver-qty+ETH-fee
    assert c.read(p,sig('powercallStatus(uint64)')+req[:32])==word(2)
    c.reject(p,data,qty,1)
    expired = request('request expired',15)
    refund = sig('refundExpiredPowercall(uint64)')+expired[:32]
    c.reject(p,refund,actor=1)
    s.rotate(15)
    before = c.balance(c.accounts[0])
    c.send('timeout refund',p,refund,actor=1)
    assert c.balance(c.accounts[0])==before+ETH
    assert c.read(p,sig('powercallStatus(uint64)')+expired[:32])==word(3)
    c.reject(p,refund,actor=1)


def ports(c):
    from row_effects import compile_control
    s = Portal(c)
    code = compile_control((HERE/'CostBatch.sol.in').read_text(),'CostBatch')
    helper = c.send('CostBatch',None,code+word(int(s.p,16)),scope='deployment')['contractAddress']
    book = c.hash(b'zolean.book.class.v1')
    consume = sig('powercallConsumePort(bytes32,bytes32,bytes32,bytes16,bytes)')
    for n in [1,2,4,8,16,32,64]:
        records = [b''.join(c.hash(b'port',word(n),word(i),word(j)) for j in range(3))[:80]
                   for i in range(n)]
        keys = [c.hash(b'DRG/POWERCALL/PORT/v1',s.scope,book,r) for r in records]
        root,path = s.register(f'register {n}',book,keys)
        calls = [consume+args(book+r+bytes(16),(blob(path(i)),)) for i,r in enumerate(records)]
        packed = book+b''.join(records)
        assert c.read(helper,packed)==enc(root,(1<<n)-1)
        c.reject(helper,altered(packed))
        c.reject(helper,packed[:-1])
        if n==4:
            c.reject(helper,book+records[0]+records[2]+records[1]+records[3])
        if n==32:
            initial = c.rpc('evm_snapshot')
            c.send('early port 31',s.p,calls[-1],scope='alternate')
            assert c.read(helper,packed)==enc(root,(1<<31)-1)
            r = c.send('remaining 31 of 32',helper,packed,actor=1,count=31,scope='alternate')
            assert len(r['logs'])==31
            c.reject(helper,packed)
            assert c.rpc('evm_revert',initial)
        snap = c.rpc('evm_snapshot')
        # Each comparison starts from the same registered root and live ports.
        singles = []
        for i,data in enumerate(calls):
            r = c.send(None,s.p,data)
            assert len(r['logs'])==1 and bytes.fromhex(r['logs'][0]['data'][2:])==records[i][32:]+bytes(16)
            singles.append(r)
        c.reject(s.p,calls[0])
        assert c.rpc('evm_revert',snap)
        gas = sum(int(r['gasUsed'],16) for r in singles)
        c.rows.append(dict(name=f'separate {n}',scope='registered',items=n,transactions=n,
                           gas=gas,proof=0,**summed_transport(calls)))
        r = c.send(f'packed {n}',helper,packed,count=n,scope='registered')
        assert r['logs'] and len(r['logs'])==n
        for i,(log,ref) in enumerate(zip(r['logs'],singles,strict=True)):
            for k in ('data','topics','address'):
                assert log[k]==ref['logs'][0][k]
        c.reject(helper,packed)
        c.reject(s.p,calls[-1])
        print('separate vs packed gas:',gas,int(r['gasUsed'],16),flush=True)



def helper(c,file,name,constructor=b''):
    obj = json.loads((HERE.parent/f'evm/out/{file}.sol/{name}.json').read_text())
    code = bytes.fromhex(obj['bytecode']['object'].removeprefix('0x'))
    return c.send(name,None,code+constructor,scope='deployment')['contractAddress']


def funding(c):
    h = c.hash
    v = c.deploy('KeccakReceiptVerifier')
    c.send('deposit registrar',v,sig('initialize(address)')+word(int(c.accounts[0],16)),scope='setup')
    vault = c.deploy('DreggFiVault')
    init = sig('initialize(bytes32,address,address,bytes32,bytes32,uint64)')
    c.send('vault init',vault,init+enc(123,int(v,16),789,1,2,3600),scope='setup')
    pool = int(vault,16)
    bundle = helper(c,'DepositBundle','DepositBundle')
    def note(i):
        return h(b'owner',word(i)),h(b'salt',word(i))[:24]+bytes(8),1_000_000+i
    notes = [note(i) for i in range(64)]
    address = lambda token: int(token,16)
    def liability(asset):
        return c.read(vault,sig('vaultLiability(bytes32)')+word(asset))
    direct = sig('depositEthAndCommit(bytes32,bytes32,bytes24)')
    for n in (1,4,16,64):
        snapshot = c.rpc('evm_snapshot')
        total = sum(x[2] for x in notes[:n])
        rows = [c.send(None,vault,direct+enc(owner,0,salt),qty) for owner,salt,qty in notes[:n]]
        root = c.read(vault,'currentRoot()')
        c.rows.append(dict(name=f'individual deposits {n}',scope='deposit',transactions=n,items=n,
                           gas=sum(int(r['gasUsed'],16) for r in rows),proof=0,
                           **summed_transport([direct+enc(o,0,s) for o,s,_ in notes[:n]])))
        assert c.rpc('evm_revert',snapshot)
        snapshot = c.rpc('evm_snapshot')
        packed = sig('bundle(address,(bytes32,bytes24,uint128)[])')+enc(pool,64,n)
        packed += b''.join(enc(*item) for item in notes[:n])
        c.send(f'fund + publish {n}',bundle,packed,total,count=n,scope='deposit')
        assert c.read(vault,'committedLeafCount()')==word(n)
        assert c.read(vault,'currentRoot()')==root
        assert c.balance(vault)==total and liability(0)==word(total)
        assert c.rpc('evm_revert',snapshot)
    owner,salt,amount = notes[0]
    c.send('first ETH deposit',vault,sig('depositEth(bytes32,bytes32,bytes24)')+enc(owner,0,salt),amount)
    c.send('publish first root',vault,sig('commitRoot()'))
    factory = c.deploy('DreggFiDepositFactory')
    a = 'address,bytes32,bytes32,bytes24,uint128,address'
    params = enc(pool,notes[1][0],0,notes[1][1],500,int(c.accounts[3],16))
    predicted = c.read(factory,sig('predictDepositAddress('+a+')')+params)[12:]
    c.send('fund counterfactual address','0x'+predicted.hex(),b'',amount)
    sweep = sig('sweepEth('+a+',uint128)')+params+word(500)
    c.send('sweep ETH into vault',factory,sweep,actor=1)
    assert c.balance(vault)==2*amount-500 and liability(0)==word(2*amount-500)
    c.send('publish swept root',vault,sig('commitRoot()'))
    assert c.read(vault,'committedLeafCount()')==word(2)
    token = helper(c,'DreggFiTestHelpers','MockERC20',args((blob(b'Quote'),),(blob(b'Q'),),word(6)))
    owner,salt,_ = notes[2]
    token_asset = address(token)
    def approve(to,label):
        c.send(label,token,sig('approve(address,uint256)')+enc(address(to),amount))
    c.send('mint mock token',token,sig('mint(address,uint256)')+enc(int(c.accounts[0],16),2*amount),scope='setup')
    approve(vault,'token approval')
    deposit = sig('depositErc20AndCommit(address,uint128,bytes32,bytes32,bytes24)')
    c.send('token deposit + publish',vault,deposit+enc(token_asset,amount,owner,0,salt),scope='mock token')
    assert liability(token_asset)==word(amount) and c.read(vault,'committedLeafCount()')==word(3)
    market = helper(c,'DreggFiYieldAdapter.t','MockAaveV3Pool')
    c.send('mock reserve',market,sig('initReserve(address)')+word(token_asset),scope='setup')
    a_token = c.read(market,sig('aTokenOf(address)')+word(token_asset))
    adapter = c.deploy('DreggFiYieldAdapter')
    c.send('yield init',adapter,sig('initialize(address,address,address,address)')+
           enc(pool,token_asset,address(market),a_token),scope='setup')
    approve(adapter,'yield approval')
    payload = sig('depositYieldAave(uint128,bytes32,bytes32,bytes24,uint128)')
    payload += enc(amount,notes[3][0],0,notes[3][1],amount)
    c.send('deposit yield',adapter,payload,scope='mock yield')
    assert c.read(adapter,'totalSupply()')==word(amount) and c.read(adapter,'totalAssets()')==word(amount)
    assert liability(address(adapter))==word(amount)
    c.send('publish yield root',vault,sig('commitRoot()'))
    assert c.read(vault,'committedLeafCount()')==word(4)
    # Isolate redemption effects. The test registrar admits the exact statement.
    receiver = int(c.accounts[2],16)
    memo = c.read(adapter,sig('exitMemoHash(address)')+word(receiver))
    fields = enc(c.read(vault,'currentRoot()'),h(b'nf-a'),h(b'nf-b'),0,0,0,
                 address(adapter),amount,address(adapter),memo)
    types = '(bytes32,bytes32,bytes32,bytes32[3],bytes32,uint128,address,bytes32)'
    statement = c.read(vault,sig('spendStatementsRoot('+types+')')+fields)
    root = c.read(v,sig('receiptLeaf(bytes32,bytes32)')+enc(1,statement))
    c.send('yield exit root',v,sig('registerBatchRoot(bytes32)')+root,scope='registrar')
    data = sig('withdrawYieldAave('+types+',bytes,address)')+args(
        fields,(blob(enc(root,0,96,0)),),word(receiver))
    c.send('redeem yield',adapter,data,scope='registered')
    assert c.read(token,sig('balanceOf(address)')+word(receiver))==word(amount)
    assert c.read(adapter,'totalSupply()')==ZERO and liability(address(adapter))==ZERO
    c.reject(adapter,data)


def run(families):
    with local_osaka() as rpc:
        c = Local(rpc)
        print('scope         name                                 items   calldata          gas')
        for bench in families:
            bench(c)
        return dict(client=rpc('web3_clientVersion'),hardfork='osaka',rows=c.rows,excluded=c.excluded)


def main():
    funcs = {fn.__name__:fn for fn in (checks,bridge,portal,ports,funding)}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only',nargs='+',choices=sorted(funcs),default=list(funcs))
    parser.add_argument('--json',type=Path)
    args_ = parser.parse_args()
    if not __debug__:
        parser.error('assertions must be enabled')
    result = run([funcs[n] for n in args_.only])
    if args_.json:
        args_.json.write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    main()
