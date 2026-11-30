import tempfile
import unittest
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import execute
import ledger


class WindowContinuity(unittest.TestCase):
    def test_old_experiment_cannot_return_after_pause_and_immediate_resume(self):
        with tempfile.TemporaryDirectory() as d:
            run = Path(d)
            def command(*args):
                ledger.run(ledger.parser().parse_args([str(run), *args]))
            command("init", "fixture", "source")
            (run / "approval").write_text("Synthetic test decision")
            (run / "claim").write_text("Test target")
            command("approve-target", "claim", "approval")
            _, serial = execute.live_window(run)
            command("pause", "session handoff")
            command("resume")
            with self.assertRaisesRegex(execute.Refused, "original research window closed"):
                execute.live_window(run, serial)
            self.assertGreater(execute.live_window(run)[1], serial)
