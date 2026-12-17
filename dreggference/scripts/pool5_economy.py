#!/usr/bin/env python3
"""Simulate notes, then price them from local S03 receipts. No prover or RPC."""
import argparse
import hashlib
import json
import subprocess
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from random import Random
from statistics import median

NOTES = Path(__file__).resolve().parents[2] / 'docs' / 'notes'
WALLETS = 10
SLOTS = 7
DEPOSIT = 60
SEED = 151216
LIMIT = 2**128


def load_prices():
    receipts = json.loads((NOTES / 'pool5-next.json').read_text())
    assert 'DWWP3S03 rate 8' in receipts['profile']
    branch = receipts['alternateBranches']
    base = receipts['continuing']
    assert sum(t['gas'] for t in base) == receipts['continuingGas']
    deposits = [t['gas'] for t in base if t['action'] == 'Deposit']
    roots = [t['gas'] for t in base if t['action'] == 'Publish root']
    sends = [t['gas'] for t in base if t['action'] == 'Send']
    groups = [branch[name] for name in ('twoAndChange', 'three')]
    for g in groups:
        assert sum(t['gas'] for t in g['transactions']) == g['gasThroughPublication']
    solos = branch['separateExits'] + [branch['three']['thirdPayeeExit']]
    # The shared experiment has a distinct router. Keep the direct and
    # shared prices from matched groups for the separate sensitivity.
    archives = json.loads((NOTES / 'p3-paired-exits.json').read_text())['runs']
    run, = [r for r in archives if r['result']['rate'] == 8]
    result = run['result']
    assert result['width'] == 8 and result['salted'] and result['batchSettled']
    assert result['encryptedDelivery'] and result['emptyReserves']
    phases = [p for p in run['phases'] if not p['exit']]
    assert len(phases) == 2
    for p in phases:
        assert len(p['spends']) == len(p['control']) == 8
        assert sum(t['gas'] for t in p['spends']) + p['batch']['gas'] + p['publication'] == p['total']
        assert sum(p['control']) + p['ordinaryPublication'] == p['controlTotal']
    return dict(firstDeposit=deposits[0], furtherDeposit=deposits[1],
                singleSend=median(sends), twoSend=groups[0]['transactions'][0]['gas'],
                threeSend=groups[1]['transactions'][0]['gas'], publish=round(median(roots)),
                singleExit=median(t['gas'] for t in solos), pairExit=branch['combinedExit']['gas'],
                direct8=round(median(p['controlTotal'] for p in phases)),
                shared8=round(median(p['total'] for p in phases)),
                certificate8=round(median(p['batch']['gas'] for p in phases)),
                memoBytes=result['memoBytes'], weiPerGas=result['caps']['feeWei'])


def workload(seed, fine=False):
    """Ten instructions per wallet. No one may spend same-wave receipts."""
    rng = Random(seed)
    arrivals = [[] for _ in range(SLOTS)]
    for payer in range(WALLETS):
        cadence = [0, 1, 1, 1, 2, 2, 3]
        rng.shuffle(cadence)
        for slot, count in enumerate(cadence):
            payees = rng.sample([w for w in range(WALLETS) if w != payer], count)
            for payee in payees:
                arrivals[slot].append((slot, payer, payee, rng.randint(1, 5)))
    if fine:
        # Same payer, recipient, time, order. Perturb each bill by <1%.
        arrivals = [[(slot, src, dst, amount * 1_000_000 - rng.randrange(10_000))
                     for slot, src, dst, amount in rows] for rows in arrivals]
    return arrivals


def recirculation():
    """A balanced, deliberately exact ring. Pay out the whole balance each slot."""
    return [[(slot, payer, (payer + step) % WALLETS, value)
             for payer in range(WALLETS) for step, value in enumerate(bills, 1)]
            for slot, bills in enumerate(((6,), (1, 2, 3), (6,), (2, 4), (1, 2, 3)))]


def pick(notes, amount, exact, prefer_two):
    """(leaf, amount) pairs, enumerated for an independent selection oracle."""
    order = sorted(notes, key=lambda x: (x[1], x[0]))
    for k in ((2, 1) if prefer_two else (1, 2)):
        choices = []
        for inputs in combinations(order, k):
            change = sum(n[1] for n in inputs) - amount
            if (change == 0 or change > 0 and not exact) and amount + change < LIMIT:
                # The browser's two-pointer walk starts with the smallest
                # left and largest right leaf among tied amounts.
                choices.append((change, inputs))
        if choices:
            return min(choices, key=lambda c: (c[0], c[1][0][1], c[1][0][0], -c[1][-1][0]))
    return None


def plan(queue, notes, width, prefer_two, fee):
    """A sender never skips a pending instruction to improve packing."""
    for k in range(min(len(queue), width, 3 - fee), 0, -1):
        pay = queue[:k]
        if len({recipient for _, _, recipient, _ in pay}) != k:
            continue
        choice = pick(notes, sum(row[3] for row in pay) + fee, k + fee == 3, prefer_two)
        if choice is not None:
            change, inputs = choice
            return pay, inputs, change
    # Separate self-send to consolidate the two largest receipts. This
    # costs one whole proof and a publication. No service fee on self-sends.
    assert sum(x[1] for x in notes) >= queue[0][3] + fee and len(notes) > 2
    inputs = sorted(notes, key=lambda n: n[1])[-2:]
    return [], inputs, sum(n[1] for n in inputs)


def simulate(arrivals, price, *, width=3, prefer_two=False, interval=1, fee=0, deposit=DEPOSIT):
    # Fee is a flag for one extra positive service output in a send.
    assert fee in (0, 1)
    operator = WALLETS
    initial = [deposit] * WALLETS + [0] * fee
    expected = list(initial)
    instructions = [row for slot in arrivals for row in slot]
    assert len(instructions) == 100
    for _, payer, recipient, value in instructions:
        assert payer != recipient and 0 < value < LIMIT
        expected[payer] -= value
        expected[recipient] += value
    inventory = [[(i, amount)] if amount else [] for i, amount in enumerate(initial)]
    # Indices for padding leaves exist but never count as positive notes.
    live_history = [(i, i, amount) for i, amount in enumerate(initial) if amount]
    leaves = WALLETS
    spent = set()

    def check_recovery():
        # Ideal successful local opens and authenticated real burns. A fresh
        # reader starts without inventory. Include identical funded copies.
        reopened = [[] for _ in initial]
        for index, holder, value in live_history:
            if index not in spent:
                reopened[holder].append((index, value))
        assert reopened == inventory

    waves, waits, serial, payments, delivery = [], [], [], [], []
    changed = single_input = total_fees = solo_gas = peak = 0
    for start in range(0, len(arrivals), interval):
        last = min(len(arrivals), start + interval) - 1
        queues = [[] for _ in range(WALLETS)]
        for slot in arrivals[start:last+1]:
            for row in slot:
                queues[row[1]].append(row)
        wave = 0
        while any(queues):
            wave += 1
            ready = []
            for payer, queue in enumerate(queues):
                if not queue:
                    continue
                pay, inputs, change = plan(queue, inventory[payer], width, prefer_two, fee)
                paid = [(row[2], row[3]) for row in pay]
                if pay and fee:
                    paid.append((operator, fee))
                    expected[payer] -= fee
                    expected[operator] += fee
                    total_fees += fee
                if change:
                    paid.append((payer, change))
                    changed += 1
                assert 1 <= len(paid) <= 3
                assert sum(n[1] for n in inputs) == sum(n[1] for n in paid)
                for note in inputs:
                    assert note[0] not in spent
                    inventory[payer].remove(note)
                    spent.add(note[0])
                single_input += len(inputs) == 1
                del queue[:len(pay)]
                payments.extend(pay)
                waits.extend(last - row[0] for row in pay)
                serial.extend([wave] * len(pay))
                delivery.append(len(pay))
                ready.append(paid)
                outputs = max(1, len(paid) - int(bool(change)))  # Including the operator.
                solo_gas += price[{1: 'singleSend', 2: 'twoSend', 3: 'threeSend'}[outputs]]
            # Only after all senders have selected do we publish this wave.
            waves.append(len(ready))
            for paid in ready:
                for offset, (who, amount) in enumerate(paid):
                    inventory[who].append((leaves + offset, amount))
                    live_history.append((leaves + offset, who, amount))
                leaves += 3
            assert sum(v for wallet in inventory for _, v in wallet) == sum(initial)
            peak = max(peak, max(map(len, inventory)))
            check_recovery()
    assert Counter(payments) == Counter(instructions)
    # Each holder may exit independently, pairing notes only within one wallet.
    live = list(map(len, inventory))
    pairs = sum(n // 2 for n in live)
    odds = sum(n % 2 for n in live)
    payouts = [sum(v for _, v in wallet) for wallet in inventory]
    assert payouts == expected and sum(payouts) == sum(initial)
    for wallet in inventory:
        for index, amount in wallet:
            assert index not in spent and amount > 0
            spent.add(index)
        wallet.clear()
    check_recovery()
    sends = len(delivery)
    exits = pairs + odds
    assert 2 * (sends + exits) == WALLETS + len(payments) + total_fees + changed + single_input + odds
    assert leaves == WALLETS + 3 * sends
    funding = price['firstDeposit'] + (WALLETS-1) * price['furtherDeposit']
    published = sends * price['publish']
    exit_gas = pairs * price['pairExit'] + odds * price['singleExit']
    total = funding + solo_gas + published + exit_gas
    books = sum(r // 8 for r in waves)

    def groups(xs):
        return dict(sorted(Counter(xs).items()))

    return dict(sends=sends, fanout=[delivery.count(k) for k in range(4)],
                feeOutputs=total_fees, changeOrSelf=changed, oneInputSends=single_input,
                preExitNotes=live, peakNotesPerHolder=peak, exitProofs=exits,
                singleExits=odds, payouts=payouts, spendProofs=sends+exits,
                directTx=WALLETS+2*sends+exits, positiveOutputs=len(payments)+changed+total_fees,
                memoBytesPerColdWallet=sends*price['memoBytes'], leafCount=leaves,
                burnCount=2*(sends+exits), requiredWaves=len(waves), waveWidths=waves,
                waitSlots=groups(waits), depthWithinWindow=groups(serial),
                readyGroups8=books, matchedBookSaving=books*(price['direct8']-price['shared8']),
                abandonedBookCost=books*price['certificate8'],
                gas=dict(funding=funding, sends=solo_gas, publications=published, exits=exit_gas,
                         allIn=total, singleOnlyExitPenalty=sum(live)*price['singleExit']-exit_gas),
                gasFeesWei=str(total * price['weiPerGas']))


POLICIES = {
    'single': dict(width=1),
    'two': dict(width=2),
    'browser': {},
    'pairFirst': dict(prefer_two=True),
    'pairFirstWait': dict(prefer_two=True, interval=2),
    'feeNote': dict(prefer_two=True, fee=1),
}


def sensitivities(price, fine):
    samples = {name: [] for name in POLICIES if not (name == 'feeNote' and fine)}
    for seed in range(SEED, SEED + 256):
        rows = workload(seed, fine=fine)
        for name, values in samples.items():
            run = simulate(rows, price, deposit=DEPOSIT * (1_000_000 if fine else 1), **POLICIES[name])
            values.append(run)
    summary = {}
    for name, values in samples.items():
        gas = [r['gas']['allIn'] for r in values]
        summary[name] = {
            'lowerCostThanBrowser': sum(a < b['gas']['allIn'] for a, b in zip(gas, samples['browser'])),
            'minGas': min(gas), 'medianGas': median(gas), 'maxGas': max(gas),
            'medianProofs': median(r['spendProofs'] for r in values),
            'medianTriples': median(r['fanout'][3] for r in values),
            'medianBooks': median(r['readyGroups8'] for r in values),
        }
    return summary


def report():
    price = load_prices()
    rows = workload(SEED)
    policies = {name: simulate(rows, price, **policy) for name, policy in POLICIES.items()}
    unit_send = min(price[k] for k in ('singleSend', 'twoSend', 'threeSend')) + price['publish']
    unit_exit = min(price['singleExit'], price['pairExit'])
    assert unit_send > unit_exit
    # At least 34 sends and 55 total wallet proofs. This ignores extra
    # one-note inputs, change and odd holdings. It is deliberately loose.
    floor = policies['single']['gas']['funding'] + 34 * unit_send + 21 * unit_exit
    assert min(v['gas']['allIn'] for v in policies.values()) >= floor
    ring = {name: simulate(recirculation(), price, deposit=6, **POLICIES[name])
            for name in ('single', 'browser', 'pairFirst')}
    assert ring['browser']['fanout'][0] == 10
    assert all(r['payouts'] == [6] * WALLETS for r in ring.values())
    return {
        'kind': 'Synthetic note simulation priced from archived local gas. No chain execution.',
        'receiptSources': ['pool5-next.json', 'p3-paired-exits.json'],
        'prices': price,
        'wallets': WALLETS, 'depositUnitsEach': DEPOSIT,
        'seed': SEED, 'sweepCount': 256,
        'paymentUnits': sum(a for slot in rows for _, _, _, a in slot),
        'arrivalCounts': list(map(len, rows)),
        'intentSha256': hashlib.sha256(json.dumps(rows, separators=(',', ':')).encode()).hexdigest(),
        'modelLowerBoundGas': floor,
        'trace': policies,
        'recirculation': {'depositUnitsEach': 6, 'paymentUnits': 300, 'trace': ring},
        'coarseSweep': sensitivities(price, False),
        'fineSweep': sensitivities(price, True),
    }


def checks():
    # A pair that exactly fits must be found even behind a larger single.
    notes = [(0, 2), (1, 3), (2, 8)]
    assert pick(notes, 5, False, False) == (3, ((2, 8),))
    assert pick(notes, 5, False, True) == (0, ((0, 2), (1, 3)))
    assert pick(notes, 5, True, False) == (0, ((0, 2), (1, 3)))
    # Every bill is funded, but no two notes cover the first one.
    pay, inputs, change = plan([(0, 0, 1, 7)], [(0, 2), (1, 2), (2, 3)], 3, False, 0)
    assert not pay and len(inputs) == 2 and change == 5
    # Spare value or a paid service slot rules out three recipients.
    requests = [(0, 0, i, 1) for i in (1, 2, 3)]
    for amount, fee, n in ((3, 0, 3), (4, 0, 2), (3, 1, 2), (4, 1, 1)):
        assert len(plan(requests, [(0, amount)], 3, True, fee)[0]) == n


def compare_wallet():
    # Include reversed leaf order and ties. Compare chosen leaf indices, not
    # just the change total, for both user-selectable input preferences.
    cases = []
    for n in range(6):
        for values in combinations_with_replacement(range(1, 8), n):
            amounts = values[::-1]
            for target in range(1, 16):
                for exact in (False, True):
                    for prefer_pair in (False, True):
                        choice = pick(list(enumerate(amounts)), target, exact, prefer_pair)
                        leaves = [leaf for leaf, _ in choice[1]] if choice else None
                        cases.append([amounts, target, exact, prefer_pair, leaves])
    check = """
    import { selectEvmPayment } from './src/evm-select.ts';
    import { readFileSync } from 'node:fs';
    import assert from 'node:assert/strict';
    const cases = JSON.parse(readFileSync(0, 'utf8'));
    for (const [values, target, exact, preferPair, leaves] of cases) {
        const notes = values.map((v, i) => ({snapshot:{indices:[i]}, note:{amount:BigInt(v)}}));
        let found;
        try { found = selectEvmPayment(notes, BigInt(target), exact, preferPair); }
        catch (err) {
            assert.match(err.message, /balance|pair|exact/);
            assert.equal(leaves, null);
            continue;
        }
        assert.deepEqual(found.map(n => n.snapshot.indices[0]), leaves);
    }
    console.error(cases.length, 'comparisons matched evm-select.ts');
    """
    subprocess.run(['node', '--experimental-strip-types', '--input-type=module', '-e', check],
                   cwd=Path(__file__).resolve().parents[1] / 'web',
                   input=json.dumps(cases), text=True, check=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to retain accounting checks')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='compare to the checked-in forecast')
    parser.add_argument('--compare-wallet', action='store_true', help='run the actual TS selector with Node')
    args = parser.parse_args()
    if args.compare_wallet:
        compare_wallet()
    checks()
    result = report()
    text = json.dumps(result, indent=2) + '\n'
    if args.check:
        if text != (NOTES / 'pool5-economy.json').read_text():
            raise SystemExit('Forecast changed. Compare inputs and receipt prices.')
        print('Checked 100 payments, 6 policies, 256 matched seeds, 2 amount distributions.')
    else:
        print(text, end='')
