# taocp-lean

The Lean 4 code of the taocp project. The project states and proves the items of *The Art of Computer Programming* by Donald E. Knuth, Volumes 1 to 4B: the definitions, the theorems, the algorithms in Knuth's step format, the MIX and MMIX programs with their running times, and the exercises. Each exercise gets a faithful statement in Lean, and then a proof or a refutation. The research problems of the book are stated as `def ... : Prop` and get an honest status. They are never theorems and never axioms.

The map of the project, the milestones and the site are in [tamnd/taocp](https://github.com/tamnd/taocp). The site is [taocp.tamnd.com](https://taocp.tamnd.com). The `taocp` command that reads the records of this package is in [tamnd/taocp-agent](https://github.com/tamnd/taocp-agent). The handbook is in [tamnd/taocp-handbook](https://github.com/tamnd/taocp-handbook).

This repository has no text of the book. The docstrings give each exercise in the project's own words, with its number and its rating. You need a copy of the book to compare a statement with the exercise.

## Layout

| Directory | Content |
|---|---|
| `TAOCP/Notation/` | Knuth's notation, as thin definitions over Mathlib (spec 06.1) |
| `TAOCP/Algorithm/` | the computational method of Section 1.1 and the step format of the algorithms (spec 06.2) |
| `TAOCP/Base/` | the check that every Mathlib name the spec cites exists at the pin |
| `TAOCP/Problems/` | one file for each exercise: the paraphrase, the `answer` and the `statement`, pinned in `manifests/problems.sha256` |
| `TAOCP/Solutions/` | one file for each solved exercise: `theorem solved : statement` |
| `TAOCP/Fidelity/` | the fidelity checks F1 to F4: witnesses, small cases and the check of each answer |
| `TAOCP/WIP/` | unfinished work, not imported by `TAOCP.lean` |

The other folders of spec 09.1 (`Library`, `MIX`, `MMIX`, `Certificate`, `Open`, `Ported`) come with the milestones that need them.

## Build

You need [elan](https://github.com/leanprover/elan). The toolchain is in `lean-toolchain`.

```sh
lake exe cache get
lake build
sh scripts/scan.sh
```

The workflow `build` also writes `records/lean.json` with `scripts/Export.lean`. That record has the kind, the file, the type and the axioms of each declaration. `taocp index` in tamnd/taocp reads it.

## Pinned statements

A statement is pinned before any proof exists. `manifests/problems.sha256` has the SHA-256 of each file of `TAOCP/Problems/` and `TAOCP/Open/`. `manifests/notation.sha256` covers `TAOCP/Notation/` and `TAOCP/Algorithm/`, because a change there changes the meaning of many problems. Run `sh scripts/hashes.sh` after a change to a pinned file. The workflow `check` fails when a pinned file and its manifest do not agree.

## Trust

Each proof in the main tree uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The workflow `build` checks this on each push. A proof that needs `native_decide` or `bv_decide` gets the status `proved-native`, and its file must be listed in `manifests/native.yaml` (spec 06.7). At S0 no file is listed.

## Pins

| Item | Pin |
|---|---|
| Lean | v4.36.0 |
| Mathlib | v4.36.0 (fc4f59e577) |

## Licence

Apache-2.0. See [LICENSE](LICENSE).
