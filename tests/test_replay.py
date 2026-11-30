import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import replay_verdict


class SealedReplay(unittest.TestCase):
    def test_changed_checker_is_detected_before_execution(self):
        with tempfile.TemporaryDirectory() as d:
            run = Path(d) / "run"
            shutil.copytree(ROOT / "demo/euler", run)
            state = json.loads((run / "ledger.json").read_bytes())
            digest = state["verifiers"]["v1"]["evidence"]["checker"]["sha256"]
            (run / "objects" / digest).write_text("modified evidence")
            with self.assertRaisesRegex(ValueError, "differs from archive record"):
                replay_verdict.reproduce(run, "v1")

    def test_json_booleans_differ_from_integer_counts(self):
        self.assertFalse(replay_verdict.same_json({"count": True}, {"count": 1}))
        self.assertTrue(replay_verdict.same_json({"a": 1, "b": 2}, {"b": 2, "a": 1}))
