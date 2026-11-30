# Replaying the finite root certificate

From the repository root, replay any stored main input with
`python3 execute.py runs/dary/W3/B/base-v2.py --seconds 30 --steps 2000000 < runs/dary/W3/B/base-v2/04-03-0003-0071.in`.
The numerical stdout must match the same basename .out. Likewise feed each patch-v1/*.in through patch.py with the same limits. In an authorized active run append `--run-dir runs/dary` to the runner arguments; an archival replay can omit the live budget check. Inputs, stdout, stderr and process exit status are preserved separately for every run. `python3 runs/dary/W3/B/inventory.py` reads the preservation set, verifies disjoint row and patch coverage, and prints the totals also found in inventory-v1.out. The one-file mathematical checker does not read another file or require third-party packages.
