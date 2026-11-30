# The CSLib pilot

This folder is the pilot of spec 05.3 for the open question Q-06: does the project depend on CSLib? It is its own Lake package. It depends on Mathlib v4.36.0, on CSLib v4.36.0 and on the main package by path. The main `lakefile.toml` does not change, so the main package has no CSLib dependency.

The pilot writes three programs of the book in two ways each:

| File | Program | Without CSLib | With CSLib |
|---|---|---|---|
| `Pilot/Euclid.lean` | Algorithm 1.1E | `TAOCP.S1_1.E` of the main tree, made by `knuth_algorithm` | `euclidT` in `TimeM` |
| `Pilot/Insertion.lean` | Algorithm 5.2.1S | `S`, made by `knuth_algorithm` | `straight` in `FreeM (LEQuery α)`, and `insertionSort` of CSLib |
| `Pilot/Maximum.lean` | Program 1.3.2M | `M`, one step for each line of the program | `programT` in `TimeM`, with the MIX time of each line |

The comparison and the recommendation are in `reports/2026-11-30-cslib-pilot.md` of `tamnd/taocp`.

To build it, run `lake exe cache get` and then `lake build` in this folder. The workflow `pilot` does the same.
