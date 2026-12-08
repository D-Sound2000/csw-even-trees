# Hosted continuous integration

GitHub Actions reports **Success** for the unrestricted kernel workflow on frozen commit `c9d1bc8a6623fd62427d174da7f64527605b89ef`. The public GitHub run page independently confirmed the exact Git revision, successful kernel job, and a total duration of 1 h 17 min 28 s. The Ubuntu job installed the Linux release of Lean 4.19.0, compiled 1,900 project modules, and accepted all 11 axiom reports. Its decoded job log records 241,729 audited project theorem records, 247,251 reachable constants, and all nine required dependencies. The axiom set was `propext`, `Classical.choice`, and `Quot.sound`. [Frozen run](https://github.com/D-Sound2000/csw-even-trees/actions/runs/46579095689) · [Kernel job](https://github.com/D-Sound2000/csw-even-trees/actions/runs/46579095689/job/142408850152)

The run began on November 30, 2026, at 8:54 p.m. Pacific and completed at 10:11 p.m. Pacific. GitHub displays artifact `kernel-c9d1bc8a6623fd62427d174da7f64527605b89ef-1` with SHA-256 `c83f07871f0025dbb2a2b5034237a87eae81b120937309d1896893edc2d5bae9`. [Artifact listing](https://github.com/D-Sound2000/csw-even-trees/actions/runs/46579095689#artifacts)

An additional run at the frozen commit failed before project compilation when its dependency installer received a 431-byte response for the leantar 0.1.15 archive and tar could not unpack it. Two other GitHub runs subsequently reported successful verification, one on the same frozen SHA and one on a commit adding first-checkout evidence. [Dependency installation failure](https://github.com/D-Sound2000/csw-even-trees/actions/runs/46580185491) · [Second frozen-SHA pass](https://github.com/D-Sound2000/csw-even-trees/actions/runs/46598168127) · [Evidence-branch pass](https://github.com/D-Sound2000/csw-even-trees/actions/runs/46599970242)

---

# Unrestricted d-ary Lean CI status

Checked 2026-12-08 17:28 UTC. This file records a CI investigation only; no Lean source, certificate, prior receipt, or verification log was modified.

## Original failure

- Workflow: `Unrestricted d-ary Lean verification` (`.github/workflows/lean.yml`).
- Tag: `v1.1.0-dary-preprint`.
- Frozen revision: `c9d1bc8a6623fd62427d174da7f64527605b89ef`.
- Failed run, attempt 1: https://github.com/D-Sound2000/csw-even-trees/actions/runs/46580185491
- Created: 1 December 2026, 05:03:29 UTC.
- Diagnosis from `gh run view 46580185491 --log-failed`: infrastructure/dependency-download failure during `lake exe cache get`, before the project theorem compilation.
- The `leantar-0.1.15.tar.gz` download contained only 431 bytes. At 05:04:25 UTC its extraction failed with `tar: This does not look like a tar archive` and `gzip: stdin: not in gzip format`. The dependency step exited 1. There is no Lean theorem/type-checking error in that failure.
- The log does not identify the contents of the 431-byte response, so an expired URL, proxy response, or similar transport cause is not asserted.

## Same-revision passing evidence

`gh run list` confirms successful hosted runs on the same full revision:

- https://github.com/D-Sound2000/csw-even-trees/actions/runs/46579095689 (branch `dary-frozen`, created 1 December 2026, 04:54:23 UTC), matching the README link. The kernel job ran from 04:54:26 to 06:11:50 UTC.
- https://github.com/D-Sound2000/csw-even-trees/actions/runs/46598168127 (branch `dary-first-lean-verified`, created 1 December 2026, 07:25:03 UTC).

## Rerun requested

Ran `gh run rerun 46580185491 --repo D-Sound2000/csw-even-trees` on 8 December 2026. GitHub accepted attempt 2. It started at 17:18:26 UTC. Dependency preparation, including the previously failing cache step, succeeded at 17:20:25 UTC, and the unrestricted theorem compilation started then.

At 2026-12-08 17:28 UTC, attempt 2 is **in_progress**, with conclusion **pending**. The theorem compilation step is still running. This record does not describe the rerun as passed; its eventual conclusion remains pending at the manuscript handoff. The earlier successful runs are separate evidence on the identical proof revision.

## Commands used

```sh
gh run list --repo D-Sound2000/csw-even-trees --workflow 'Unrestricted d-ary Lean verification' --limit 50 --json databaseId,headSha,headBranch,status,conclusion,createdAt,event,url
gh run view 46580185491 --repo D-Sound2000/csw-even-trees --log-failed
gh run rerun 46580185491 --repo D-Sound2000/csw-even-trees
gh run view 46580185491 --repo D-Sound2000/csw-even-trees --json status,conclusion,attempt,jobs,url
```
