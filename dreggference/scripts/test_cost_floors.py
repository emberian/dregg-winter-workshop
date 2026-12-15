"""Check dimensions, recorded receipt counts and comparisons. No network."""
from decimal import Decimal as D
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from cost_floors import costs, catalog, GAS_USD, PACKET, NOTES, nullifier_bits, markdown, save_csv


class Floors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = catalog()
        cls.wire = json.loads((NOTES/'workshop-wire.json').read_text())

    def row(self,i):
        row = self.rows[i-1]
        self.assertEqual(row['id'],f'{i:03}')
        return row

    def test_coverage(self):
        self.assertEqual(len(self.rows),135)
        for i in range(1,136):
            r = self.row(i)
            if r['family']=='Host':
                self.assertNotIn('fee_usd',r)
                self.assertAlmostEqual(r['link_ms'],400*r['read_ms'])
            else:
                self.assertLessEqual(r['bound_usd'],r['fee_usd'])
                self.assertAlmostEqual(r['multiple'],float(r['fee_usd']/r['bound_usd']))
        self.assertEqual(sum(r['family']=='EVM' for r in self.rows),89)
        self.assertEqual(sum(r['family']=='Solana' for r in self.rows),35)

    def test_calculator_order_does_not_renumber_atlas(self):
        groups = costs(NOTES/'verification-costs.json')
        with patch('cost_floors.costs',return_value=dict(reversed(groups.items()))):
            self.assertEqual(catalog(), self.rows)

    def test_funded_experiments(self):
        self.assertEqual(self.row(113)['gas'],77145080)
        self.assertEqual(self.row(122)['transactions'],27)
        for i in (116,119):
            through = self.row(i)
            self.assertNotIn('bytes',through)
            self.assertNotIn('wire_floor_gas',through)
            parts = (self.row(i-2),self.row(i-1))
            self.assertEqual(through['known_bytes'],sum(r['bytes'] for r in parts))
            self.assertEqual(through['bound_gas'],21000+sum(r['wire_floor_gas'] for r in parts))
            self.assertGreater(through['gas'],21000+sum(r['gas'] for r in parts))

    def test_direct_lab_bills(self):
        root = self.row(123)
        self.assertEqual((root['bytes'],root['intrinsic_gas'],root['wire_floor_gas'],root['gas']),
                         (4,21064,21160,76021))
        for i,tx,gas,amount in [(126,3,28769277,140204),(129,3,26095784,119308),
                                (132,5,37413213,136436),(135,3,28780729,140716)]:
            parts = (self.row(i-2),self.row(i-1))
            total = self.row(i)
            self.assertEqual((total['transactions'],total['gas'],total['bytes']),(tx,gas,amount))
            for key in ('bytes','gas','bound_gas','wire_floor_gas','intrinsic_gas','transactions'):
                self.assertEqual(total[key],sum(x[key] for x in (*parts,root)))
            for key in ('proof_bytes','browser_prove_ms'):
                self.assertEqual(total[key],sum(x[key] for x in parts))

    def test_all_recorded_wires(self):
        for packets in self.wire.values():
            for p in packets:
                floor=21_000+10*p['zeros']+40*(p['bytes']-p['zeros'])
                self.assertEqual(floor,p['floor'])
                self.assertLessEqual(floor,p['gas'])
        self.assertEqual(self.row(1)['bytes'],385060)
        self.assertEqual(self.row(1)['gas'],101583333)
        self.assertEqual(self.row(1)['intrinsic_gas'],6251488)
        self.assertEqual(self.row(1)['bound_gas'],15345220)
        self.assertGreater(self.row(1)['bound_usd'],15)
        self.assertEqual(self.row(2)['transactions'],19)
        self.assertEqual(self.row(4)['transactions'],19)
        self.assertEqual(self.row(6)['transactions'],55)
        self.assertEqual(self.row(6)['gas'],609788768)
        self.assertEqual(self.row(63)['fee_usd'],GAS_USD*21338661)

    def test_state_and_data_are_distinct(self):
        first = self.row(19)
        self.assertEqual(first['fresh_slots_counted'],11)
        self.assertEqual(first['bound_gas'],first['intrinsic_gas']+22100*11)
        packed = self.row(46)
        self.assertEqual(packed['fresh_slots_counted'],65)
        self.assertEqual(packed['wire_floor_gas'],249070)
        self.assertEqual(packed['bound_gas'],1561328)
        self.assertEqual(packed['gas'],2419481)
        self.assertLess(self.row(55)['multiple'],1.37)
        self.assertGreater(self.row(48)['multiple'],26)

    def test_packet_examples(self):
        transfer = self.row(67)
        self.assertEqual(transfer['bytes_min_packets'],19)
        self.assertEqual(transfer['cu_min_packets'],25)
        self.assertEqual(transfer['bound_usd'],PACKET*25)
        self.assertLess(transfer['fee_usd'],transfer['stage_usd'])
        self.assertEqual(self.row(82)['bound_packets'],182)
        self.assertEqual(self.row(91)['bound_packets'],40)
        self.assertEqual(self.row(81)['bound_packets'],3)

    def test_dimension_and_state(self):
        self.assertEqual(42*(32-5)*8,9072)
        self.assertEqual(9072+486*48+44672,77072)
        self.assertEqual(nullifier_bits(1),256)
        self.assertAlmostEqual(nullifier_bits(10**6),237.51111518)

    def test_serialization(self):
        s = markdown(self.rows)
        with TemporaryDirectory() as tmp:
            p = Path(tmp)/'costs.csv'
            save_csv(self.rows,p)
            with p.open(encoding='utf-8-sig') as f:
                rows = list(csv.DictReader(f))
        for r,text in zip(self.rows,rows,strict=True):
            self.assertIn(f"| {r['id']} | {r['name']} |",s)
            self.assertEqual(text['name'],r['name'])
            if 'fee_usd' in r:
                self.assertLess(abs(D(text['fee_usd'])-r['fee_usd']),D('1e-9'))


if __name__=='__main__':
    unittest.main()
