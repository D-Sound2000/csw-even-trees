# Supplementary verification evidence

[Download the supplementary evidence](supplementary-evidence.zip) (2,865,078 bytes, 47 files). ZIP SHA-256 is `d139b69e79520c10054f763ae869d39898128ec927f85d009fd82a5e5497171c`.

This archive documents the first successful clean checkout of `c9d1bc8a6623fd62427d174da7f64527605b89ef` and the development audit. The first build checked 1,900 project modules. Its final theorem depends on `propext`, `Classical.choice` and `Quot.sound`. The dated static CI check is in `evidence/history/ci-static.json`. The archive asserts no hosted CI result.

After extraction, open `evidence/README.md` for the linked index. Run `python3 -B evidence/check.py` to verify file hashes, the clean-build log and receipt, the generated-source manifest, all 1,900 module records and their links. Run `python3 -B evidence/environment/check_dependencies.py --records-only` to verify the recorded upstream source-provenance graph.

| Contents | Location inside the archive |
|---|---|
| First clean checkout's commands, exit, log, per-module receipts and generated-source hashes | `evidence/first/` |
| Development axiom audit, named proof dependencies, paper correspondence and certificate coverage | `evidence/development/` |
| Internal AI reviews, three frozen review receipts and manuscript check | `evidence/reviews/` |
| Compiler and dependency provenance | `evidence/environment/` |
| Historical failures, successful mathematical replay and eleven supplemental Git commits | `evidence/history/` |
| Dated literature and public-repository review, including the earlier public binary claim | `evidence/literature/prior-work.md` |

The [compiled object collection](README.md) is distributed separately in the same directory.
