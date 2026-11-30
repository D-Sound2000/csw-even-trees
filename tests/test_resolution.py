import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import check_resolution
import ledger


class ResolutionScope(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for name in ("interpretation", "permission", "verifier-statement", "argument", "candidate"):
            (self.root / name).write_text(name)
        self.command("init", "synthetic test", "test fixture")
        self.command("approve-target", "interpretation", "permission")
        self.command("freeze", "first", "verifier-statement")
        self.state = self.command("present", "first", "candidate")
        self.manifest = {"kind": "general-proof", "verdict": "accept", "computational": False,
                         "argument": "argument", "assumptions": "argument", "adversarial": "argument",
                         "resolving_candidate_sha256": self.state["verifiers"]["first"]["candidate"]["sha256"],
                         "resolves_interpretation_sha256": self.state["interpretation"]["sha256"]}

    def command(self, *args):
        return ledger.run(ledger.parser().parse_args([str(self.root), *args]))

    def review(self):
        (self.root / "manifest").write_text(json.dumps(self.manifest))
        self.command("verify", "first", "manifest")

    def test_full_scope(self):
        self.review()
        receipt = check_resolution.check(self.root, "first")
        self.assertEqual(receipt["interpretation_sha256"], self.manifest["resolves_interpretation_sha256"])

    def test_partial_does_not_close(self):
        del self.manifest["resolves_interpretation_sha256"]
        self.review()
        with self.assertRaisesRegex(ValueError, "Full-target scope"):
            check_resolution.check(self.root, "first")

    def test_wrong_candidate_does_not_close(self):
        self.manifest["resolving_candidate_sha256"] = "0" * 64
        self.review()
        with self.assertRaisesRegex(ValueError, "presented candidate"):
            check_resolution.check(self.root, "first")

    def test_pending_second_review(self):
        self.review()
        self.command("freeze", "second", "verifier-statement")
        self.command("present", "second", "candidate")
        with self.assertRaisesRegex(ValueError, "unresolved or adverse"):
            check_resolution.check(self.root, "first")

    def test_computational_replay(self):
        self.manifest.update(computational=True, checker="checker.py", input="input", reproduction="output")
        for name, data in (("checker.py", "def solve(data):\n    return data + 1\n"),
                           ("input", "4"), ("output", "5")):
            (self.root / name).write_text(data)
        self.review()
        self.assertTrue(check_resolution.check(self.root, "first")["computational_replay"])
