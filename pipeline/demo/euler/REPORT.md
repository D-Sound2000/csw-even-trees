# Acceptance fixture

The historical Lander–Parkin example expresses a fifth power as a sum of four positive fifth powers. The reduced discovery search used a supplied largest-term hint. One verifier accepted the valid example. A second rejected an exact cubic identity whose number of summands fails the required inequality. Both computations, controls and content-addressed evidence can be replayed with `python3 demo/euler/replay.py` from the pipeline directory.

This public fixture retains the original checker bytes and their original SHA-256 references. Its ledger is an extract limited to the verdicts, evidence references, and source-freeze and candidate-delivery sequence numbers needed for replay. Private operational correspondence is omitted. The full reference run was recorded at private project revision 60c7a2c.
