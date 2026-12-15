"""Offline checks for the workshop price comparison. No build or RPC."""
from decimal import Decimal
import json
import unittest

from spend_price import direct_catalog
from workshop_costs import DEFAULTS, NOTES, costs, priced, visual


class Comparison(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        snapshot = NOTES/'verification-costs.json'
        cls.groups = costs(snapshot)
        cls.raw = json.loads(snapshot.read_text())
        cls.params = {k: Decimal(v) for k,v in DEFAULTS.items()}

    def table(self,**kwargs):
        return {(r['group'].split(' · ')[1],r['name']):r
                for r in priced(self.groups,{**self.params,**kwargs})}

    def test_offline_atlas(self):
        page = (NOTES.parent/'map/workshop-costs.html').read_text()
        self.assertTrue(page == visual(self.groups,self.params,atlas=True),
                        "Refresh with workshop_costs.py --atlas docs/map/workshop-costs.html")

    def test_direct_lab_scope(self):
        for key,value in [('tier','Everyday80'),('conditional',True),('settled',False),('publication',0)]:
            data = json.loads((NOTES/'direct-p3-payment.json').read_text())
            data['runs']['browser']['receipt'][key] = value
            with self.assertRaises(ValueError):
                list(direct_catalog(data))
        data = json.loads((NOTES/'direct-p3-payment.json').read_text())
        data['runs']['browser']['receipt']['publicationWire']['input'] = '0x00000000'
        with self.assertRaises(ValueError):
            list(direct_catalog(data))

    def test_snapshot(self):
        self.assertTrue(self.raw['excluded'])
        for row in self.raw['rows']:
            if row['transactions']==1:
                self.assertLessEqual(row['gas'],1<<24)
            if 'intrinsic' in row:
                self.assertGreaterEqual(row['gas'],max(row['intrinsic'],row['floor']))
        self.assertFalse(any(r['name']=='unique80' for r in self.groups['EVM · Proof checks']))

    def test_group_boundaries(self):
        table = self.table()
        g = 'Powercall ports per root'
        for n in (1,2,4,8,16,32,64):
            a,b = table[g,f'Separate × {n}'],table[g,f'Packed × {n}']
            self.assertEqual(a['tx'],n+1)
            self.assertEqual(b['tx'],2)
            self.assertEqual(a['gas']>b['gas'],n>1)
            self.assertEqual(Decimal(b['each'])*n,Decimal(b['total']))
        self.assertEqual(table[g,'1 early and 31 remaining']['units'],32)
        self.assertEqual(table[g,'1 early and 31 remaining']['tx'],3)
        self.assertEqual(table['Anchorcalls and Powercalls','Request through timeout']['tx'],4)

    def test_prices_and_reserves(self):
        a = self.table()
        b = self.table(eth=Decimal('2000'),gwei=Decimal('1'),bid=100000)
        key = ('Wallets and escrow','Everyday80 transfer')
        self.assertEqual(a[key]['stage_usd'],b[key]['stage_usd'])
        self.assertEqual(Decimal(b[key]['total'])/Decimal(a[key]['total']),21)
        self.assertEqual(Decimal(a[key]['total']),Decimal(a[key]['tx'])*5000*56/10**9)
        self.assertEqual(Decimal(a['CoReceipt fills','Archived fill']['total']),Decimal('0.10416'))
        key = ('Proof checks','n16 johnson128 zk')
        self.assertEqual(Decimal(b[key]['total']),Decimal(b[key]['gas'])*2/10**6)
        self.assertFalse(self.table(budget=1)[key]['fits'])
        self.assertTrue(self.table(budget=Decimal(a[key]['total']))[key]['fits'])

    def test_local_and_control_labels(self):
        for row in priced(self.groups,self.params):
            if 'prove' in row:
                self.assertNotIn('total',row)
            if row['group'].endswith('Experimental costs'):
                self.assertRegex(row['evidence'],'reversed|only')
            if row['group'].endswith('Proof checks'):
                self.assertNotIn('payment',row['evidence'])


if __name__=='__main__':
    unittest.main()
