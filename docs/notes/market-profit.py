#!/usr/bin/env python3
"""Price completed four-step service windows. Reads local records only."""
import argparse
from dataclasses import asdict, dataclass, replace
from decimal import Decimal as D
from hashlib import sha256
from functools import cache
import json
import re
from pathlib import Path
from runpy import run_path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    def unique(pairs):
        record = dict(pairs)
        check(len(record) == len(pairs), 'duplicate report key')
        return record
    return json.loads(path.read_text(), parse_float=D, parse_constant=D, object_pairs_hook=unique)


@dataclass(frozen=True)
class Sample:
    seconds: D
    provider: D
    buyer: D
    restore: D
    responses: int
    prefix: int
    funding: int
    exits: int


# Two single runs, from scripts/check-service-recovery.py. Preserve the
# original timing precision. Restore sums both replay and archive scan cuts.
SAMPLES = {
    'Everyday80': Sample(D('36.0916823860025'), D('14.855973001999999'),
                         D('1.6566616889999999'), D('.005083522'),
                         4097509, 2148065, 262232, 527200),
    'Standard128': Sample(D('47.36619059898658'), D('14.540808948'),
                          D('1.629626594'), D('.0051085259999999998'),
                          4097605, 2148065, 576064, 1157592),
}
SHA = {
    'Everyday80': 'ffaab7d6cf0f1e951b8463c3df9a2691f49dc56a5b4dbf374039c44b7ab46cbe',
    'Standard128': '62ef1e47431841846cbe6a2703034a534ee7407c9dbb81533d0e268db78b73d9',
}


def reconcile(report, tier):
    check(report['auction'] == tier and report['worker_payments'] == [4, 4]
          and report['buyer'] == 132 and report['buyer_idle'] == 136, 'purchase mismatch')
    cuts = report['cuts']
    check([c['receipts'] for c in cuts] == [2, 3], 'unexpected recovery cuts')
    first, second = (c['retained_response_bytes'] for c in cuts)
    check(0 < first < second < report['worker_response_bytes']
          and first == report['avoided_prefix_rewrite_bytes'], 'inconsistent response archive')
    sample = Sample(report['elapsed_s'], report['prove_s'], report['verify_and_pay_s'],
                    sum(c['replay_s'] + c['proof_scan_s'] for c in cuts),
                    report['worker_response_bytes'], first, report['funding_proof_bytes'],
                    report['exit_proof_bytes'])
    check(sample == SAMPLES[tier], 'source sample differs')
    return sample


@dataclass(frozen=True)
class Plan:
    host_hour: D = D('.36')
    core_hour: D = D('.18')
    utilization: D = D('.60')
    egress_gb: D = D('.05')
    gb_month: D = D('.02')
    retention_days: D = D(7)
    fees: D = D(0)
    price: D = D('.001')
    buyer_controller_share: D = D(0)
    setup_s: D = D(1)
    audit_factor: D = D(1)
    pooled_runs: int = 8
    replays: int = 0

    def validate(self):
        check(all(D(x).is_finite() and x >= 0 for x in asdict(self).values()), 'negative or nonfinite rate')
        check(self.buyer_controller_share <= 1, 'invalid controller allocation')
        check(0 < self.utilization <= 1 and self.pooled_runs >= 1, 'invalid capacity')


def costs(compute, responses, prefix, settlement, plan, sent=None):
    """Every dollar has one owner. Transfers within the supply side cancel."""
    # DREGG_COST_V2 counts body sends. Legacy disruption reports measure
    # accepted responses only. Never infer retries from a different run.
    scope = 'accepted_only' if sent is None else 'attempted_sends'
    outbound = responses if sent is None else sent
    egress = plan.egress_gb / 10**9
    extra = plan.replays * responses
    relay_bytes = outbound + (prefix + responses) + settlement + extra
    retained = D(responses) * plan.gb_month * plan.retention_days / (30 * 10**9)
    provider = compute['provider'] + outbound * egress
    relay = relay_bytes * egress + retained
    supply_compute = sum(v for k,v in compute.items() if k != 'buyer')
    fixed = (outbound + relay_bytes) * egress + retained + plan.fees
    supply = supply_compute + fixed
    total = supply + compute['buyer']
    compute_available = 4 * plan.price - fixed
    required = (supply_compute * plan.utilization / compute_available
                if compute_available > 0 else None)
    return dict(required_utilization=required, compute_usd=compute,
                traffic_scope=scope, provider_egress_bytes=outbound, relay_egress_bytes=relay_bytes,
                provider_egress_usd=outbound * egress, relay_egress_usd=relay_bytes * egress,
                provider_usd=provider, relay_usd=relay, storage_in_relay_usd=retained,
                fees_usd=plan.fees, supply_usd=supply, combined_usd=total,
                provider_floor=provider / 4, supply_floor=supply / 4, buyer_cost_floor=total / 4,
                supply_margin=4 * plan.price - supply, buyer_outlay=4 * plan.price + compute['buyer'],
                implied_supply_break_even_usd_per_quote=supply / 8)


def window(sample, plan, warm=False):
    plan.validate()
    # A slot-second is charged only once. The auditor proxy partitions
    # uninstrumented time. It never adds time to the measured wall clock.
    buyer = sample.buyer + sample.restore
    residual = sample.seconds - buyer - sample.provider
    audit = sample.buyer * 6 / 4 * plan.audit_factor
    operator = residual - audit
    check(operator >= plan.setup_s, 'setup exceeds unattributed operator time')
    shared = plan.setup_s * (plan.pooled_runs - 1) / plan.pooled_runs if warm else D(0)
    slots = dict(provider=sample.provider, buyer=buyer, auditor=audit, operator=operator - shared)
    rate = plan.host_hour / (3600 * plan.utilization)
    priced = costs({k: v * rate for k,v in slots.items()}, sample.responses, sample.prefix,
                   sample.funding + sample.exits, plan)
    return dict(host_s=slots, amortized_saving_s=shared, **priced)


@cache
def buyer_tools():
    return run_path(str(Path(__file__).resolve().parents[2]/'scripts/buy-verified-service.py'))


def check_bill(path, tier, model, reference):
    check(type(reference) is str and re.fullmatch('[0-9a-f]{64}',reference), 'invalid order reference')
    check(model in ('synthetic','registered'), 'unknown model')
    buyer = buyer_tools()
    try:
        return buyer['reconcile'](path.read_bytes(), tier, model, reference)
    except buyer['Refused'] as exc:
        raise ValueError('unrecognized service bill') from exc


def traffic(row, accepted, idle):
    # service_network generated a third donor response after the two paid
    # steps. The successor sent the same saved response twice on tick one.
    keys = ('accepted_a','accepted_b','sent_a','sent_b','rate_a','rate_b')
    check(type(row) is dict and set(row) == set(keys)
          and all(type(x) is int and 0 < x < 2**64 for x in row.values()), 'bad V2 traffic')
    a,b,sa,sb,ra,rb = (row[k] for k in keys)
    check(a == idle and a+b == accepted, 'traffic differs from audit')
    check(sa > a and b < sb < 2*b, 'discard or resend missing')
    rate = buyer_tools()['break_even']
    check((ra,rb) == (rate(sa),rate(sb)), 'rates differ from sent volume')
    return dict(accepted_bytes=accepted, generated_bytes=sa+b, sent_bytes=sa+sb,
                late_donor_bytes=sa-a, cached_resend_bytes=sb-b,
                illustrative_quote_per_tick=[ra,rb])


def cpu_window(perf, bill, plan):
    """A separate purchase. Never add sampled wall times or reuse older proof sizes."""
    plan.validate()
    check(perf['schema'] == 'market.process.v1' and type(perf['exit_code']) is int
          and perf['exit_code'] == 0 and type(perf['samples']) is int and perf['samples'] > 0, 'unsuccessful profile')
    check(all(perf[k] == bill[k] for k in ('purchase_id','tier','model','verified_steps')),
          'profile and bill differ')
    total = perf['cpu_ms']
    role = {k: v['cpu_ms'] for k,v in perf['roles'].items()}
    check(set(role) == {'worker','controller','operator','auditor','unknown'}, 'unexpected roles')
    check(all(type(x) in (D,int) and D(x).is_finite() and x >= 0 for x in [total,*role.values()])
          and total > 0 and sum(role.values()) <= total, 'inconsistent CPU attribution')
    role.pop('unknown')
    unknown = total - sum(role.values())
    # Unassigned CPU remains a supply expense. Controller also includes
    # auction and settlement work. Show both extremes of its allocation.
    rate = plan.core_hour / (3600000 * plan.utilization)
    controller = role['controller'] * rate
    buyer_part = controller * plan.buyer_controller_share
    amounts = dict(provider=role['worker']*rate, auditor=role['auditor']*rate,
                   operator=role['operator']*rate, unassigned=unknown*rate, buyer=buyer_part,
                   controller=controller - buyer_part)
    final, idle = perf['response_bytes'], perf['idle_response_bytes']
    check(type(final) is int and type(idle) is int and 0 < idle < final, 'missing audit sizes')
    details = traffic(perf['cost_v2'], final, idle) if 'cost_v2' in perf else {}
    result = costs(amounts, final, idle, 0, plan, details.get('sent_bytes'))
    deficit = result['combined_usd'] - plan.price * 4
    allocation = D(0) if deficit <= 0 else deficit/controller if controller else None
    return dict(traffic=details, cpu_ms=total, sampled_cpu_ms=role, unassigned_cpu_ms=unknown,
                required_buyer_controller_share=allocation,
                supply_floor_if_buyer_hosts_controller=(result['combined_usd'] - controller)/4,
                supply_floor_if_operator_hosts_controller=result['combined_usd']/4,
                **result)


def reject(fn):
    try:
        fn()
    except (ValueError, KeyError):
        return
    raise ValueError('negative control accepted')


def self_test():
    mib = 1 << 20
    probe = dict(accepted_a=mib,accepted_b=mib,sent_a=mib+1,sent_b=mib+3,rate_a=2,rate_b=2)
    trace = traffic(probe,2*mib,mib)
    check(trace['generated_bytes'] == 2*mib+1 and trace['sent_bytes'] == 2*mib+4, 'reproved retry')
    for key,value in [('accepted_a',1),('sent_b',2*mib),('rate_b',1),('sent_a',mib)]:
        reject(lambda: traffic(dict(probe,**{key:value}),2*mib,mib))
    for sample in SAMPLES.values():
        plan = Plan()
        base = window(sample, plan)
        check(sum(base['host_s'].values()) == sample.seconds, 'duplicate host time')
        check(window(sample, replace(plan, pooled_runs=1), True) == base, 'amortized a single use')
        local = window(sample, replace(plan, egress_gb=D(0), gb_month=D(0)))
        expected = plan.host_hour * sample.seconds / (3600 * plan.utilization)
        check(abs(local['combined_usd']-expected) < D('1e-24'), 'host identity')
        reassigned = window(sample, replace(plan, audit_factor=D(0)))
        check(abs(reassigned['supply_usd']-base['supply_usd']) < D('1e-24'), 'proxy added work')
        check(window(sample, replace(plan, price=D(0)))['required_utilization'] is None,
              'free sale cannot recover fixed costs')
        flat = window(sample, replace(plan, fees=D(1)))
        check(abs(flat['supply_floor']-base['supply_floor']-D('.25')) < D('1e-24'), 'fee accounting')
        replay = window(sample, replace(plan, replays=1))
        check(replay['relay_egress_bytes']-base['relay_egress_bytes'] == sample.responses
              and replay['provider_usd'] == base['provider_usd'], 'replay was reproved')
        break_even = window(sample, replace(plan, price=base['supply_floor']))
        check(abs(break_even['required_utilization']-plan.utilization) < D('1e-24'), 'wrong utilization')
        check(abs(break_even['supply_margin']) < D('1e-24'), 'wrong break-even price')
        reject(lambda: window(sample, replace(plan, utilization=D(0))))
        reject(lambda: window(sample, replace(plan, setup_s=sample.seconds)))
        reject(lambda: window(sample, replace(plan, fees=D('NaN'))))


def check_note():
    text = Path(__file__).with_suffix('.md').read_text()
    plan = Plan()
    sample = SAMPLES['Everyday80']
    cases = [
        ('Everyday80 single', window(sample, plan)),
        ('Everyday80 pooled', window(sample, plan, True)),
        ('Everyday80 local traffic and storage free',
         window(sample, replace(plan, egress_gb=D(0), gb_month=D(0)))),
        ('Everyday80 one extra full relay delivery', window(sample, replace(plan, replays=1))),
        ('Standard128 single', window(SAMPLES['Standard128'], plan)),
    ]
    for label, row in cases:
        columns = [label]
        for key in ('provider_floor', 'supply_floor', 'buyer_cost_floor', 'supply_margin'):
            x = row[key]
            columns.append(('−' if x < 0 else '') + f'${abs(x):.8f}')
        check(text.count('| ' + ' | '.join(columns) + ' |') == 1, 'stale row '+label)
    for price in (D('.001'),D('.002')):
        row = window(sample, replace(plan, price=price))
        check(f"{row['required_utilization']:.2%}" in text, 'stale utilization')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tier', choices=SAMPLES, default='Everyday80')
    parser.add_argument('--check-note', action='store_true', help='verify the published scenario table')
    parser.add_argument('--reports', type=Path, help='check both original disruption JSON reports')
    parser.add_argument('--bill', type=Path, help='local bill matching a profile or order pin')
    parser.add_argument('--order-pin', type=Path, help='independent controller reference, required for bill alone')
    parser.add_argument('--perf', type=Path, help='independent process CPU scenario with a matching bill')
    parser.add_argument('--require-sends', action='store_true', help='require V2 worker traffic for CPU pricing')
    parser.add_argument('--json', action='store_true', help='include resources and assumptions')
    for k,v in asdict(Plan()).items():
        parser.add_argument('--'+k.replace('_','-'), default=v, type=type(v), help=f'default {v}')
    args = parser.parse_args()
    plan = Plan(**{k:getattr(args,k) for k in asdict(Plan())})
    self_test()
    if args.check_note:
        check_note()
    if args.reports:
        for tier,digest in SHA.items():
            file = args.reports/(tier+'.json')
            check(sha256(file.read_bytes()).hexdigest() == digest,'different disruption capture')
            report = read(file)
            reconcile(report,tier)
            reject(lambda: reconcile(dict(report,worker_payments=[3,5]),tier))
    if args.perf and not args.bill:
        parser.error('--perf requires the matching --bill')
    perf = read(args.perf) if args.perf else None
    model = perf['model'] if args.perf else 'synthetic'
    if args.require_sends:
        check(perf and 'cost_v2' in perf, 'missing V2 worker traffic')
    if args.order_pin and not args.bill:
        parser.error('--order-pin requires a bill')
    if args.bill:
        if not args.order_pin and not args.perf:
            parser.error('provide a matching profile or independent order pin')
        if args.order_pin:
            pin = args.order_pin.read_bytes()
            check(re.fullmatch(rb'[0-9a-f]{64}\n',pin), 'invalid controller pin')
            reference = pin[:64].decode('ascii')
        else:
            reference = perf['purchase_id']
        bill = check_bill(args.bill,args.tier,model,reference)
    rows = {}
    if model == 'synthetic':
        rows = {name:window(SAMPLES[args.tier],plan,warm)
                for name,warm in [('single',False),('pooled',True)]}
    if args.perf:
        rows['cpu'] = cpu_window(perf, bill, plan)
        reject(lambda: cpu_window(dict(perf,purchase_id='wrong'),bill,plan))
        reject(lambda: cpu_window(dict(perf,response_bytes=0),bill,plan))
        reject(lambda: cpu_window(dict(perf,exit_code=1),bill,plan))
        reject(lambda: cpu_window(dict(perf,cpu_ms=0),bill,plan))
        reject(lambda: cpu_window(dict(perf,tier='different'),bill,plan))
        reject(lambda: cpu_window(dict(perf,model='different'),bill,plan))
        if 'cost_v2' in perf:
            row = perf['cost_v2']
            reject(lambda: cpu_window(dict(perf,cost_v2=dict(row,accepted_a=row['accepted_a']+1)),bill,plan))
            # Evaluate the accepted-only counterfactual on the same CPU sample.
            old = cpu_window({k:v for k,v in perf.items() if k != 'cost_v2'},bill,plan)
            t = rows['cpu']['traffic']
            discarded = t['late_donor_bytes'] + t['cached_resend_bytes']
            surcharge = 2 * discarded * plan.egress_gb / 10**9
            check(abs(rows['cpu']['combined_usd'] - old['combined_usd'] - surcharge) < D('1e-20'),
                  'delivery surcharge double-counted')
            rows['cpu']['extra_egress_usd'] = surcharge
        moved = cpu_window(perf, bill, replace(plan, buyer_controller_share=D(1)))
        check(abs(moved['combined_usd']-rows['cpu']['combined_usd']) < D('1e-20'),
              'cost shifted twice')
    if args.json:
        print(json.dumps(dict(tier=args.tier, model=model, plan=asdict(plan), rows=rows),default=str,indent=2))
        return
    if args.bill:
        print('Bill terms reconciled.' + (' CPU profile matched by purchase ID.' if args.perf else ''))
    print(f'{args.tier} {model}, four verified steps. Local quote paid 8, refunded 12. No exchange rate.')
    print(f'Hypothetical USD. Retail {plan.price}/step, fees {plan.fees}/purchase, utilization {plan.utilization:.2%}.')
    print('Floors per step are cumulative. Last column is per four steps.')
    print('case       provider      supply     combined    supply margin per purchase')
    for name,r in rows.items():
        print(f"{name:<10} {r['provider_floor']:.8f}  {r['supply_floor']:.8f}  "
              f"{r['buyer_cost_floor']:.8f}  {r['supply_margin']:+.8f}")

    if 'single' in rows:
        single = rows['single']
        compute = single['compute_usd']
        print('Single window USD per purchase, provider and relay include data costs.')
        print(f"Provider {single['provider_usd']:.8f}  relay {single['relay_usd']:.8f}  "
              f"operator {compute['operator']:.8f}  auditor {compute['auditor']:.8f}  buyer {compute['buyer']:.8f}")
        need = single['required_utilization']
        print('Required utilization:', 'no compute budget' if need is None else f'{need:.2%}')
    if args.perf:
        cpu = rows['cpu']
        t = cpu['traffic']
        if t:
            print('Response bytes generated / sent / accepted:',
                  t['generated_bytes'], t['sent_bytes'], t['accepted_bytes'])
            print('Late donor / cached resend bytes:', t['late_donor_bytes'], t['cached_resend_bytes'])
            print(f"Extra two-hop transport USD per purchase: {cpu['extra_egress_usd']:.8f}")
        else:
            print('Historical profile. Only accepted traffic priced.')
        print('CPU ms by role:', ' '.join(f'{k}={v}' for k,v in cpu['sampled_cpu_ms'].items()),
              'unassigned:', cpu['unassigned_cpu_ms'])
        print('CPU alternative excludes settlement traffic. Controller share paid by buyer:',
              f'{plan.buyer_controller_share:.2%}')
        allocation = cpu['required_buyer_controller_share']
        print('Buyer share needed for supply break-even:',
              'unattainable' if allocation is None or allocation > 1 else f'{allocation:.2%}')
        print('CPU supply floor if buyer or operator covers all control work:',
              f"{cpu['supply_floor_if_buyer_hosts_controller']:.8f}",
              f"{cpu['supply_floor_if_operator_hosts_controller']:.8f}")
    print('Use --json for assumptions, attribution, utilization and byte counts.')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, ArithmeticError) as error:
        raise SystemExit(f'Cannot price this scenario ({error}).') from None
