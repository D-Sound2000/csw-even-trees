import concurrent.futures
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import ledger


class LedgerTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.wall, self.steady = 100000.0, 5000.0
        self.parser = ledger.parser()
        self.file("approval.txt", "Fixture approval of target and interpretation, epoch 1")
        self.file("interpretation.txt", "Finite simple graphs; exact inequality")
        self.cmd("init", "Fixture", "test source")

    def file(self, name, content):
        (self.root / name).write_text(content)

    def cmd(self, *args):
        a = self.parser.parse_args([str(self.root), *args])
        return ledger.run(a, lambda: (self.wall, self.steady))

    def tick(self, seconds):
        self.wall += seconds
        self.steady += seconds

    def approve(self):
        self.cmd("approve-target", "interpretation.txt", "approval.txt")

    def test_approval_windows_and_extensions(self):
        with self.assertRaises(ledger.Refused):
            self.cmd("guard")
        self.approve()
        self.assertEqual(self.cmd("guard")["deadline_epoch"], self.wall + 1800)
        self.tick(1750)
        self.cmd("pause", "interrupted")
        self.tick(20000)
        self.assertEqual(self.cmd("resume")["remaining_seconds"], 50)
        self.tick(55)
        with self.assertRaises(ledger.Refused):
            self.cmd("guard")
        self.assertEqual(self.cmd("status")["phase"], "checkpoint")
        with self.assertRaises(ledger.Refused):
            self.cmd("resume")
        with self.assertRaises(ledger.Refused):
            self.cmd("continue", "approval.txt")
        self.file("report", "Result R; next test T distinguishes A from B")
        self.cmd("checkpoint", "report")
        with self.assertRaises(ledger.Refused):
            self.cmd("continue", "approval.txt")
        self.file("next", "Fixture approval at minute 30")
        self.tick(90000)
        self.assertEqual(self.cmd("continue", "next")["remaining_seconds"], 5400)
        self.tick(5500)
        self.cmd("checkpoint", "report")
        self.file("extend", "Fixture approval for 10 extra minutes at minute 120")
        with self.assertRaises(ledger.Refused):
            self.cmd("continue", "extend")
        self.assertEqual(self.cmd("continue", "extend", "--extend-minutes", "10")["remaining_seconds"], 600)
        self.tick(30)
        s = self.cmd("finish", "inconclusive", "Bound reached without a candidate")
        self.assertEqual(s["active_seconds"], 7230)
        self.assertIsNone(s["deadline_epoch"])
        with self.assertRaises(ledger.Refused):
            self.cmd("resume")

    def test_backward_wall_clock_keeps_budget(self):
        self.approve()
        self.wall -= 60
        self.steady += 11
        self.assertEqual(self.cmd("status")["remaining_seconds"], 1789)

    def test_worker_slots_and_identity(self):
        self.approve()
        for worker in ("one", "two", "three"):
            self.cmd("delegate", worker, "interpretation.txt")
        with self.assertRaisesRegex(ledger.Refused, "limit"):
            self.cmd("delegate", "four", "interpretation.txt")
        self.cmd("retire", "one", "Invariant refuted")
        self.cmd("delegate", "four", "interpretation.txt")
        with self.assertRaisesRegex(ledger.Refused, "fresh"):
            self.cmd("freeze", "one", "interpretation.txt")
        self.tick(1800)
        s = self.cmd("status")
        self.assertFalse(any(w["active"] for w in s["workers"].values()))

    def test_candidate_order_objects_and_separate_assessments(self):
        self.approve()
        with self.assertRaises(ledger.Refused):
            self.cmd("mark", "human_review", "approved", "approval.txt")
        with self.assertRaises(ledger.Refused):
            self.cmd("present", "verifier1", "interpretation.txt")
        with self.assertRaises(ledger.Refused):
            self.cmd("finish", "verified", "no verification yet")
        initial = (self.root / "interpretation.txt").read_bytes()
        snap = self.cmd("freeze", "verifier1", "interpretation.txt")["verifiers"]["verifier1"]["interpretation"]
        self.file("interpretation.txt", "later draft")
        self.assertEqual((self.root / "objects" / snap["sha256"]).read_bytes(), initial)
        self.assertEqual(snap["sha256"], hashlib.sha256(initial).hexdigest())
        self.file("packet", "witness candidate")
        self.cmd("present", "verifier1", "packet")
        manifest = {"verdict": "accept", "kind": "exhaustive-proof", "computational": True}
        for k in ("argument", "assumptions", "adversarial", "checker", "reproduction"):
            self.file(k, f"Test artifact for {k}")
            manifest[k] = k
        self.file("manifest.json", json.dumps(manifest))
        with self.assertRaisesRegex(ledger.Refused, "coverage"):
            self.cmd("verify", "verifier1", "manifest.json")
        self.file("coverage", "Complete enumeration proof")
        manifest["coverage"] = "coverage"
        self.file("manifest.json", json.dumps(manifest))
        s = self.cmd("verify", "verifier1", "manifest.json")
        self.assertEqual(s["correctness"], "internally_verified")
        self.assertEqual([s[k] for k in ledger.AXES], ["unchecked", "pending", "none"])
        self.cmd("freeze", "verifier2", "interpretation.txt")
        self.file("other", "distinct second candidate")
        self.cmd("present", "verifier2", "other")
        manifest.update(verdict="reject")
        self.file("manifest.json", json.dumps(manifest))
        s = self.cmd("verify", "verifier2", "manifest.json")
        self.assertEqual(s["verifiers"]["verifier2"]["verdict"], "reject")
        self.assertEqual(s["correctness"], "internally_verified")
        self.assertEqual(self.cmd("finish", "verified", "Accepted first fixture")["outcome"], "verified")
        self.assertEqual(self.cmd("mark", "novelty", "prior-result-found", "packet")["novelty"], "prior-result-found")
        reviewed = self.cmd("mark", "human_review", "approved", "approval.txt")
        self.assertEqual(len(reviewed["events"][-1]["verified_candidates"]), 1)

    def test_conflicting_verdicts_for_same_candidate_block_verified_outcome(self):
        self.approve()
        self.file("claim", "Proposed proof for a fixture")
        for idx, verdict in enumerate(("accept", "reject")):
            role = f"independent-{idx}"
            self.cmd("freeze", role, "interpretation.txt")
            self.cmd("present", role, "claim")
            self.file("verdict", json.dumps({"verdict": verdict, "kind": "general-proof",
                                            "computational": False, "argument": "claim",
                                            "assumptions": "interpretation.txt", "adversarial": "claim"}))
            self.cmd("verify", role, "verdict")
        self.assertEqual(self.cmd("status")["correctness"], "disputed")
        with self.assertRaises(ledger.Refused):
            self.cmd("finish", "verified", "conflicting reviews")

    def test_structured_record_freezes_artifacts_and_respects_checkpoint(self):
        self.approve()
        self.file("evidence.txt", "original calculation")
        payload = {"kind": "attempt", "branch": "small-graphs", "observation": "bound checked",
                   "action": "close branch", "artifacts": ["evidence.txt"], "status": "verified"}
        self.file("entry.json", json.dumps(payload))
        s = self.cmd("record", "worker-A", "entry.json")
        self.assertEqual(s["correctness"], "unassessed")
        e = s["events"][-1]
        self.assertEqual(e["branch_status"], "verified")
        digest = e["artifacts"][0]["sha256"]
        self.file("evidence.txt", "edited later")
        self.assertEqual((self.root / "objects" / digest).read_text(), "original calculation")
        self.tick(1800)
        with self.assertRaises(ledger.Refused):
            self.cmd("record", "worker-A", "entry.json")
        payload.update(retrospective=True)
        self.file("entry.json", json.dumps(payload))
        s = self.cmd("record", "worker-A", "entry.json")
        self.assertTrue(s["events"][-1]["retrospective"])
        self.assertEqual(s["phase"], "checkpoint")
        self.assertEqual(s["correctness"], "unassessed")
        payload["artifacts"] = ["missing.txt"]
        self.file("entry.json", json.dumps(payload))
        with self.assertRaises(ledger.Refused):
            self.cmd("record", "worker-A", "entry.json")
        self.assertEqual(len(self.cmd("status")["events"]), len(s["events"]))

    def test_file_containment_and_empty_evidence(self):
        self.file("empty", " ")
        with self.assertRaises(ledger.Refused):
            self.cmd("approve-target", "interpretation.txt", "empty")
        with self.assertRaises(ledger.Refused):
            self.cmd("approve-target", str(Path(ledger.__file__).resolve()), "approval.txt")
        self.assertEqual(self.cmd("status")["phase"], "proposed")

    def test_simultaneous_cli_events_survive_restart(self):
        # Independent processes exercise flock and atomic persistence.
        executable = [sys.executable, ledger.__file__, str(self.root)]
        def call(i):
            subprocess.run([*executable, "note", f"agent-{i}", "finding", f"result-{i}"],
                           check=True, stdout=subprocess.DEVNULL)
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(call, range(8)))
        s = json.loads(subprocess.check_output([*executable, "status"]))
        self.assertEqual([e["sequence"] for e in s["events"]], list(range(1, 10)))
        self.assertEqual({e["text"] for e in s["events"][1:]}, {f"result-{i}" for i in range(8)})

    def test_cross_process_pause_restart_budget(self):
        executable = [sys.executable, ledger.__file__, str(self.root)]
        def call(*args):
            return json.loads(subprocess.check_output([*executable, *args]))
        call("approve-target", "interpretation.txt", "approval.txt")
        paused = call("pause", "test interruption")
        snapshot = call("status")
        self.assertEqual(paused["active_seconds"], snapshot["active_seconds"])
        resumed = call("resume")
        self.assertEqual(resumed["active_seconds"], paused["active_seconds"])
        self.assertEqual(len(resumed["approvals"]), 1)
        self.assertIsNotNone(resumed["deadline_epoch"])


if __name__ == "__main__":
    unittest.main()
