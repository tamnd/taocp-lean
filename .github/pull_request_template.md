## What this changes

Write one or two sentences.

## Milestone

Refers to tamnd/taocp#

## Checks

- [ ] `lake build` passes.
- [ ] `sh scripts/scan.sh` passes: no `sorry`, `admit`, `axiom` or `native_decide` outside `TAOCP/WIP/`.
- [ ] If a file of `TAOCP/Problems/`, `TAOCP/Notation/` or `TAOCP/Algorithm/` changes, `sh scripts/hashes.sh` was run and the manifest changes in the same pull request.
- [ ] No sentence of the book is in a docstring or a comment. Each docstring is in the project's own words.
- [ ] The pull request has one `area/*` label and one `type/*` label.
