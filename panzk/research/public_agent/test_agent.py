"""Policy-pinned integration checks. See scripts/check-public-agent."""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import agent, experiment, query
else:
    import agent
    import experiment
    import query


class PublicAgentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if "PUBLIC_AGENT_FIXTURES" not in os.environ:
            raise unittest.SkipTest("set PUBLIC_AGENT_FIXTURES")
        cls.source = Path(os.environ["PUBLIC_AGENT_FIXTURES"])
        cls.cert = Path(os.getenv("PUBLIC_AGENT_CERT", agent.chain.CERT))
        cls.trusted = cls.source/"proof/trusted"
        cls.reader = agent.observations.Reader(cls.source, cls.cert, trusted=cls.trusted)
        cls.items = agent.chain.packets()
        cls.final, cls.records, _ = experiment.replay(cls.items, cls.source, cls.cert, "public")

    def test_backwards_slices_equal_execution(self):
        cases = [([0], []), ([3], [11]), ([4,5,4], []), ([12,11], [13]),
                 ([10,11,12], [11,12,13]), (list(reversed(range(15))), [11,12,13])]
        for policy in ["public","omitted"]:
            for ids, edges in cases:
                with self.subTest(ids=ids, policy=policy), tempfile.TemporaryDirectory() as d:
                    packet = Path(d)/"packet"
                    query.issue(ids, self.reader, policy, packet)
                    reader = agent.observations.Reader(packet, self.cert, trusted=self.trusted)
                    got, cost = query.resolve(ids, reader, policy)
                    self.assertEqual(got,[self.records[i] for i in ids])
                    self.assertEqual(cost["clock_edges"],edges)
                    self.assertEqual(cost["total_bytes"],
                                     sum(f.stat().st_size for f in packet.rglob("*") if f.is_file()))
                    self.assertFalse((packet/"trusted").exists())

    def test_release_gate_and_bank_choice(self):
        with tempfile.TemporaryDirectory() as d:
            packet = Path(d)/"packet"
            query.issue([11],self.reader,"public",packet)
            reader = agent.observations.Reader(packet,self.cert,trusted=self.trusted)
            with self.assertRaises(ValueError):
                query.resolve([11],reader,"omitted")
            with self.assertRaises(ValueError):
                query.resolve([10,11],reader,"public")
            release = packet/"release.gz"
            release.write_bytes(query.gzip.compress(agent.encode([self.items[9]])))
            with self.assertRaises(ValueError):
                query.resolve([11],reader,"public")
            release.unlink()
            with self.assertRaises(FileNotFoundError):
                query.resolve([11],reader,"public")
            # An earlier observation doesn't need proof of a later release.
            self.assertEqual(query.resolve([4],reader,"public")[0],[self.records[4]])

    def test_wrong_history_and_repeated_index(self):
        pin = agent.publication.digest(self.final)
        opening = {"answer":self.records[1],"proof":agent.history.prove(list(map(agent.encode,self.records)),1)}
        with self.assertRaises(ValueError):
            agent.historical(self.final,pin,2,opening)
        with self.assertRaises(ValueError):
            agent.historical(self.final,pin,1)
        with self.assertRaises(ValueError):
            agent.historical(self.final,"00"*32,0)
        self.assertEqual(agent.historical(self.final,pin,1,opening),self.records[1])

    def test_bad_renewal_fails_before_publication(self):
        raw, _, _ = experiment.replay(self.items[:10], self.source, self.cert, "public")
        with patch.object(agent.history, "advance", return_value={"path": [], "peaks": []}):
            with self.assertRaisesRegex(ValueError, "damaged retained answer"):
                agent.transition(raw,agent.publication.digest(raw),self.items[10],self.cert)
        with patch.object(agent.chain,"advance",return_value=({"slot":14},{})):
            with self.assertRaisesRegex(ValueError, "clock jump"):
                agent.transition(raw,agent.publication.digest(raw),self.items[10],self.cert)

    def test_any_published_answer_reopens_from_untrusted_archive(self):
        pin = agent.publication.digest(self.final)
        for i, record in enumerate(self.records):
            proof = agent.issue_opening(self.final, pin, self.records, i)
            self.assertEqual(agent.historical(self.final,pin,i,proof),record)
        with self.assertRaises(ValueError):
            agent.issue_opening(self.final,pin,self.records[::-1],1)

    def test_unavailable_credit_does_not_block_independent_expiry_read(self):
        with tempfile.TemporaryDirectory() as d:
            packet=Path(d)/"expiry"
            query.issue([4, 5],self.reader,"public",packet)
            reader=agent.observations.Reader(packet,self.cert,trusted=self.trusted)
            self.assertEqual(query.resolve([4,5],reader,"public")[0],self.records[4:6])
            old,_,_=experiment.replay(self.items[:7],self.source,self.cert,"public")
            pin=agent.publication.digest(old)
            with self.assertRaises(ValueError):
                agent.advance(old,pin,self.items[7],self.cert,reader=reader)
            next_state,_,_=agent.advance(old,pin,self.items[7],self.cert,reader=self.reader)
            self.assertEqual(json.loads(next_state)["fills"],3)

    def test_cold_reconstruction_pins_slot_and_schedule(self):
        old, public = agent.reconstruct(12,self.items,self.cert,self.source,"public")
        other, proof = agent.reconstruct(12,self.items,self.cert,self.source,"omitted")
        self.assertEqual(old,other)
        self.assertNotEqual(old,self.final)
        self.assertLess(public,proof)
        with self.assertRaises(ValueError):
            agent.reconstruct(13,self.items[:10],self.cert,self.source,"public")
        bad=json.loads(old)
        bad["later"].pop("10")
        raw=agent.encode(bad)
        with self.assertRaises(ValueError):
            agent.open_state(raw,agent.publication.digest(raw))

    def test_no_speculative_answer_and_exact_retirement(self):
        raw = agent.initial()
        touched=[]
        for p in self.items:
            old = json.loads(raw)
            raw,answers,cost = agent.transition(raw,agent.publication.digest(raw),p,self.cert,
                                                self.source)
            state=json.loads(raw)
            self.assertEqual([row["id"] for row in answers],
                             list(range(old["history"]["count"],state["history"]["count"])))
            self.assertEqual(state["history"]["count"],state["fills"]+state["expiries"])
            if cost["banks"]:
                touched.append(p["slot"])
            for pending in state["later"]:
                self.assertGreater(agent.REQUESTS[int(pending)][0],p["slot"])
        self.assertEqual(touched,[10,12])
        self.assertEqual(state["later"],{})
        self.assertEqual(raw,self.final)
        self.assertEqual([state["fills"],state["expiries"]],[5,10])

    def test_deep_and_oversized_checkpoint_files_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as d:
            for raw in [b"["*2000+b"]"*2000, b"x"*32769]:
                path=experiment.write(Path(d)/"checkpoint", raw)
                experiment.worker(d, "answer", "--before", path, "--pin",
                                  agent.publication.digest(raw), refuse=True)

    def test_reenrollment_returns_the_current_head(self):
        with tempfile.TemporaryDirectory() as d:
            db=Path(d)/"agent.db"
            genesis=agent.initial()
            agent.publication.initialize(db,agent.SCOPE,genesis)
            prior=agent.publication.digest(genesis)
            after,_,_=agent.transition(genesis,prior,self.items[0],self.cert)
            self.assertEqual(agent.apply(db,genesis,prior,self.items[0],after,self.cert)[0],"won")
            result=experiment.worker(d,"init","--db",db)
            self.assertEqual(result["revision"],1)
            self.assertEqual(result["pin"],agent.publication.digest(after))

    def test_missing_live_data_cannot_advance(self):
        raw,_,_=experiment.replay(self.items[:7],self.source,self.cert,"public")
        pin=agent.publication.digest(raw)
        with self.assertRaises(ValueError):
            agent.transition(raw,pin,self.items[7],self.cert)
        # A valid order on the same chain from another slot is insufficient.
        facts,meta=self.reader.observe(["expire"])
        class Substitute:
            def observe(self,names,policy):
                return facts,meta
        with self.assertRaises(ValueError):
            agent.advance(raw,pin,self.items[7],self.cert,reader=Substitute())

if __name__=="__main__":
    unittest.main()
