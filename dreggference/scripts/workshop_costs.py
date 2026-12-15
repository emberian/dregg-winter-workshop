"""Offline comparison of separate workshop actions at a user-supplied price.

Read docs/notes/verification-costs.md for evidence and trust boundaries.
Local measurements and a saved devnet trace. No RPC or live price feed.
"""
import argparse
from decimal import Decimal
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NOTES = ROOT/'docs/notes'
DEFAULTS = dict(eth='1399.855',gwei='0.758122594',sol='56',bid='0',budget='30')


def costs(snapshot):
    raw = json.loads(snapshot.read_text())
    assert raw['hardfork']=='osaka'
    measurements = {r['name']:r for r in raw['rows'] if r['scope'] not in ('deployment','setup')}
    groups = {}

    def add(group,name,evidence,gas,tx,units=1,**more):
        assert gas>0 and tx>=1 and units>=1
        row = dict(name=name,evidence=evidence,gas=gas,tx=tx,units=units,**more)
        groups.setdefault(group,[]).append(row)
        return row

    def action(group,name,evidence,*keys,units=1):
        parts = [measurements[k] for k in keys]
        return add(group,name,evidence,sum(r['gas'] for r in parts),
                   sum(r['transactions'] for r in parts),units,components=keys,data=sum(r['calldata'] for r in parts),
                   **{k:sum(r[k] for r in parts) for k in ('floor','intrinsic') if all(k in r for r in parts)})

    # Cumulative rows include all earlier verification and publication calls.
    g = 'EVM · Wallets and trades'
    add(g,'Private transfer','Accepted · Everyday80',101589007,9)
    add(g,'Transfer through recipient exit','Accepted · Everyday80',203314961,19)
    add(g,'Private transfer','Accepted · Standard128',102613245,9)
    add(g,'Bilateral quote','Accepted · both legs',203330266,19)
    add(g,'Quote through both payouts','Accepted · both exits',406562675,37)
    add(g,'Quote through all four exits','Accepted · includes change',609773256,55)
    add(g,'Final pair call only','Requires two prior proofs',295807,1)

    # Keep experimental verifier reductions distinct from the original route.
    spends = runpy.run_path(str(HERE/'spend_price.py'))
    for g,loader,archive in [
            ('EVM · Funded verification experiments','catalog','settlement-spends.json'),
            ('EVM · DirectP3Lab experiments','direct_catalog','direct-p3-payment.json')]:
        for name,evidence,bill in spends[loader](json.loads((NOTES/archive).read_text())):
            add(g,name,evidence,**bill)

    g = 'EVM · Funding and yield'
    action(g,'ETH deposit and root','Same transaction','individual deposits 1')
    action(g,'ETH deposit then publish','Separate publication','first ETH deposit','publish first root')
    action(g,'Counterfactual deposit','Funding, sweep and root','fund counterfactual address',
           'sweep ETH into vault','publish swept root')
    action(g,'Token deposit','Mock ERC20 · approval and root','token approval','token deposit + publish')
    y = ['yield approval','deposit yield','publish yield root']
    action(g,'Yield deposit','Mock pool · approval and root',*y)
    action(g,'Yield exit','Mock pool · registered root','yield exit root','redeem yield')
    action(g,'Yield round trip','Mock pool · registered exit',*y,'yield exit root','redeem yield')

    g = 'EVM · Anchorcalls and Powercalls'
    action(g,'Fund reserve','Host only','portal reserve')
    action(g,'First rotation','Includes registration','rotate 12 root','rotate 12')
    action(g,'Anchorcall and ETH','Registered · reserve already funded','anchor root','anchor burn + emit + ETH')
    action(g,'Consume one port','Includes registration','register 1','separate 1')
    action(g,'Open asynchronous request','Escrow only','request settled')
    action(g,'Request through fulfillment','Registered response','request settled','fulfill root','fulfill + release')
    action(g,'Request through timeout','Includes registered rotation','request expired','rotate 15 root',
           'rotate 15','timeout refund')
    action(g,'Timeout refund alone','After era advancement','timeout refund')
    action(g,'Bridge tip through payout','Fixed fold fixture · includes inflow',
           'fund domain 1','settle fixed tip','outbox payout')
    action(g,'Outbox payout alone','Requires finalized tip','outbox payout')

    g = 'EVM · Deposits per group'
    for n in (1,4,16,64):
        for label,key in [('Separate','individual deposits'),('Bundled','fund + publish')]:
            action(g,f'{label} × {n}','Same payer · same final root',f'{key} {n}',units=n)
    g = 'EVM · Powercall ports per root'
    for n in (1,2,4,8,16,32,64):
        for mode in ('separate','packed'):
            action(g,f'{mode.title()} × {n}','Includes one registration',f'register {n}',f'{mode} {n}',units=n)
    action(g,'1 early and 31 remaining','Includes one registration','register 32','early port 31',
           'remaining 31 of 32',units=32)
    g = 'EVM · Proof checks'
    for r in measurements.values():
        if r['scope'] in ('opening','fold','one AND'):
            kind = {'opening':'WHIR opening','fold':'PikkuFold step','one AND':'One AND row'}[r['scope']]
            name = r['name'].replace('smoke_and_row_evm','').replace('_',' ')
            action(g,name,kind,r['name'])
    g = 'EVM · Experimental costs'
    for bits,gas,tx in [(128,12761443,1),(192,21338661,2),(256,44394204,3)]:
        add(g,f'GF{bits} rehearsal','Payment failed · effects reversed',gas,tx)
    add(g,'GF192 initial port layout','Arithmetic only',8416447,1)
    add(g,'GF192 aligned ports','Arithmetic only',8348559,1)

    g = 'Solana · Wallets and escrow'
    def sol(name,evidence,tx,cu,units=1,**more):
        assert (cu is None or cu>0) and tx>0 and units>0
        groups.setdefault(g,[]).append(dict(name=name,evidence=evidence,tx=tx,cu=cu,units=units,**more))

    native = runpy.run_path(str(ROOT/'scripts/solana-terminal-costs'))
    native['checks']()
    rent = native['reserve']
    spend = rent(176)+2*rent(8)
    for tier,(funding,pay,exit_,change) in native['RUNS'].items():
        for n,legs in [(1,[pay]),(2,[pay,exit_])]:
            size,_,packets,cu,_ = zip(*legs)
            sol(tier+(' transfer' if n==1 else ' through exit'),'Native SOL · signed v1',
                sum(packets),sum(cu),durable=spend*n,stage=native['stage'](max(size)))
        all_legs = [pay,exit_,change]
        sol(tier+' funding and exits','Native SOL · deposits and 3 spends',
            2+sum(r[2] for r in all_legs),funding+sum(r[3] for r in all_legs),
            durable=3*spend+rent(1600)+2*rent(112),stage=native['stage'](max(r[0] for r in all_legs)))
    sol('Ordered pair','Depth 2 · trusted joint prover',121,47543542+170950,2)
    sol('Separate payments','Depth 2 · warm key',222,93461685,2)
    sol('Flat JoinSplit and payout','Token-2022 · warm',160,90394574+203120)
    sol('Banked JoinSplit and payout','Token-2022 · warm',146,39229704+200564)
    sol('PayWord collection','Depth 12 · warm key',159,89783575)
    sol('PayWord refund','Depth 12 · warm key',157,89573551)
    sol('PayWord registration','Reusable key · one time',737,5649769)
    sol('Origin reserve and credit','Injected adapter root',2,20308+6507)
    sol('Reserve through refund','Host clock and escrow',3,20308+4319+4400)

    g = 'Solana · CoReceipt fills'
    # The saved devnet account history is separate from LiteSVM controls.
    # No devnet RPC access is necessary. Check release and retained delta.
    web = HERE.parent/'web/public'
    tape = json.loads((web/'coreceipt-cost.json').read_text())
    tx = json.loads((web/'coreceipt-devnet.json').read_text())
    proof = (web/'coreceipt-proof.bin').read_bytes()
    history = tape['rows']
    assert len(history)==len(tx['history']) and all(r['fee']==5000 for r in history)
    assert history[-1]['end']==len(proof) and hashlib.sha256(proof).hexdigest()==tape['sha256']
    payment = tx['transaction']
    begin = payment['transaction']['message']['instructions'][1]['accounts']
    stage,marker = begin[1],begin[4]
    balances = payment['meta']
    before,after = balances['preBalances'],balances['postBalances']
    assert all(r['stage']==before[stage] for r in history[:-1])
    assert after[stage]==history[-1]['stage']==0 and history[-1]['phase']=='settle'
    sol('Archived fill','Devnet · fee equivalent',len(history),sum(r['cu'] for r in history),
        durable=after[marker]-before[marker],stage=before[stage])
    for phase in ('upload','verify','settle'):
        rows = [r for r in history if r['phase']==phase]
        sol('↳ '+phase.capitalize(),'Within archived fill',len(rows),sum(r['cu'] for r in rows))
    sol('Public choice','LiteSVM · Everyday80, disclosed',100,36379159)
    sol('Proved choice','LiteSVM · Everyday80',142,41217858)
    sol('Proved choice · stronger','LiteSVM · Standard128',323,100791262)

    g = 'Solana · Verification and setup'
    for n,tx,cu in [(1,32,6053151),(4,41,6850608),(8,49,7542173)]:
        sol(f'zkLean × {n}','Word and 16 reads · warm',tx,cu,n)
    sol('ML-DSA direct','Signature only',1,1256116)
    sol('ML-DSA prepare','Two key groups',2,546400+455872)
    sol('ML-DSA prepared','Signature only',1,351244)
    sol('ML-DSA close','Reclaim public cache',1,9646)
    sol('PikkuFold TTRP','Everyday80 · append',5,2132050)
    sol('PikkuFold LRP','Standard128 · append',7,3244277)
    sol('PikkuFold TTRP','Standard128 · append',7,3242109)
    sol('OuterLab 16','Everyday80 · one round',24,14704068)
    sol('OuterLab 32','Everyday80 · two rounds',130,109126426)
    sol('OuterLab 32','Standard128 · two rounds',218,199692176)

    g = 'Host · Inference checks'
    for name,prove,verify,size in [
            ('MLP with weights',15.58,15.55,4195811),('MLP with checkpoint',10998,17.51,4721605),
            ('MLP committed activations',12269,9.77,792880),('Attention and MLP',11429,22.95,6819875)]:
        groups.setdefault(g,[]).append(dict(name=name,prove=prove,verify=verify,data=size,
                                             evidence='Local projection',units=1))
    g = 'Host · Upgrade certificates'
    for name,prove,verify,size,note in [
            ('HOL automatic',81670,21.26,753280,'Everyday80 · automatic capacity'),
            ('HOL pinned roles',8990,18.13,608288,'Everyday80 · narrower public class'),
            ('Lean floor automatic',28340,44.35,959176,'Everyday80 · automatic capacity'),
            ('Lean floor fixed',15180,36.53,893056,'Everyday80 · shared public tier'),
            ('Lean replacement automatic',32150,37.70,964408,'Everyday80 · automatic capacity'),
            ('Lean replacement fixed',15040,35.38,889072,'Everyday80 · shared public tier'),
            ('zkLean upgrade',35910,38.47,1152764,'Standard128 · gate exercise')]:
        groups.setdefault(g,[]).append(dict(name=name,prove=prove,verify=verify,data=size,
                                             evidence=note,units=1))
    return groups


def priced(groups,params):
    eth = params['eth']*params['gwei']/10**9
    sol = params['sol']*(5000+params['bid'])/10**9
    for group,rows in groups.items():
        for row in rows:
            if 'gas' in row:
                cost = row['gas']*eth
            elif 'cu' in row:
                cost = row['tx']*sol
            else:
                yield dict(group=group,**row)
                continue
            out = dict(group=group,**row,total=str(cost),each=str(cost/row['units']),
                       fits=cost<=params['budget'])
            for k in ['durable','stage']:
                if k in row:
                    out[k+'_usd'] = str(row[k]*params['sol']/10**9)
            yield out


def visual(groups,params,atlas=False):
    src = (HERE/'workshop_costs.html.in').read_text()
    values = {k:float(v) for k,v in params.items()}
    payload = json.dumps([values,groups],separators=(',',':')).replace('<','\\u003c')
    fragment = src.replace('@SCENARIOS@',payload)
    if not atlas:
        return fragment
    return """<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Workshop costs · Local scenarios</title>
<!-- Regenerate with python3 -B dreggference/scripts/workshop_costs.py --atlas docs/map/workshop-costs.html -->
<style>
body{--muted:#dbe7eb;--viz-series-1:#00776d;--orange:#af4810;background:#f7fafb;color:#122d3b;
font:16px/1.5 system-ui;max-width:48rem;margin:2rem auto;padding:0 1rem;font-variant-numeric:tabular-nums}
h2{margin:0}a{color:#086079}label{display:grid;gap:.3rem;font-size:.86rem;font-weight:600;min-width:0}
input,select{min-width:0;max-width:100%;border:1px solid #89a7b0;padding:.6rem;border-radius:.35rem;font:inherit;background:white;color:inherit}
.viz-controls:not([hidden]){display:grid;grid-template-columns:repeat(auto-fit,minmax(11rem,1fr));gap:.8rem}
.text-small{font-size:.88rem;color:#395765}.cost-entry{background:white;padding:.8rem;border:1px solid var(--muted);border-radius:.5rem}
</style>
<main>
<p>Local measurements and a historical Devnet trace. Change prices and budget to compare fees.
Totals overlap. Refundable balances and durable reserves appear separately.</p>
""" + fragment + "</main></html>\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key,default in DEFAULTS.items():
        parser.add_argument('--'+key,type=Decimal,default=default,
                            help='Additional lamports per signed packet' if key=='bid' else key+' scenario')
    parser.add_argument('--snapshot',type=Path,default=NOTES/'verification-costs.json')
    parser.add_argument('--json',action='store_true')
    parser.add_argument('--visual',type=Path,help='Write an interactive comparison fragment')
    parser.add_argument('--atlas',type=Path,help='Write the standalone offline comparison page')
    args_ = parser.parse_args()
    params = {k:getattr(args_,k) for k in DEFAULTS}
    for k,v in params.items():
        if not v.is_finite() or v < 0 or (k in ('eth','sol','budget') and v==0) or (k=='bid' and v%1):
            parser.error('invalid '+k)
    groups = costs(args_.snapshot)
    rows = list(priced(groups,params))
    if args_.visual or args_.atlas:
        if any(v > 10**12 for v in params.values()):
            parser.error('interactive prices must be at most 1e12')
        if args_.visual:
            args_.visual.write_text(visual(groups,params))
        if args_.atlas:
            args_.atlas.write_text(visual(groups,params,atlas=True))
    if args_.json:
        print(json.dumps(rows,indent=2))
        return
    print('Local scenarios, no live quote. Fees exclude reserve capital. One signature per packet assumed.')
    for group in groups:
        print('\n'+group)
        for entry in rows:
            if entry['group']!=group:
                continue
            if 'total' not in entry:
                print(f"{entry['name']:30} {entry['data']:11,} B   {entry['prove']:10,.2f} ms prove  {entry['verify']:6.2f} ms verify")
                continue
            cost = Decimal(entry['total'])
            unit = Decimal(entry['each'])
            note = 'over budget' if not entry['fits'] else 'within budget'
            print(f"{entry['name']:31} {entry['tx']:3d} tx  ${cost:10,.5f} total  ${unit:10,.5f} each  {note:13}  {entry['evidence']}")
            if 'proof_bytes' in entry:
                print(f"    browser proof work {entry['proof_bytes']:,} B  {entry['browser_prove_ms']:,.1f} ms")
            if 'stage_usd' in entry:
                print(f"    durable ${Decimal(entry['durable_usd']):.5f}  refundable peak ${Decimal(entry['stage_usd']):.5f}")


if __name__=='__main__':
    main()
