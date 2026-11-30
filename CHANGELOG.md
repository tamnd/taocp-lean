# Changelog

All changes that a user can see are in this file. The format follows Keep a Changelog, and the versions follow Semantic Versioning.

## Unreleased

### Added

- The workflow `bump` runs on the first day of each month. It opens a pull request that moves the package to the latest stable Lean release and the Mathlib tag of the same name (spec 09.3).
- The Lake package `TAOCP` on Lean v4.36.0 and Mathlib v4.36.0, with the workflows `build` (the Mathlib cache, the build, the record `lean-record` and the axiom check), `check` (the writing rules, the escape hatches, the hashes of the pinned files and the workflow lint) and `scorecard`.

### Changed

### Fixed
