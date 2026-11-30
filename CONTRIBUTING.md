# Contributing

Thank you for your help. Read this file before you open a pull request.

## Before you start

1. Find the node of the map that your work is for. The nodes are in `blueprint/nodes/` of [tamnd/taocp](https://github.com/tamnd/taocp). Each node names the Lean declaration that it needs.
2. Find the milestone issue of the node in [the issues of tamnd/taocp](https://github.com/tamnd/taocp/issues).

## The pull request

1. Use Mathlib style and Mathlib names in `TAOCP/Notation/` and in the library. Use the book's numbering in the names of the problems, for example `TAOCP.S1_2_6.Ex42`.
2. Give each definition and each theorem a docstring. In a problem file, the docstring has the exercise in your own words, its number and its rating.
3. Do not copy a sentence of the book into a docstring or a comment. The leak guard of tamnd/taocp checks this.
4. Do not put `sorry`, `admit` or `axiom` in the main tree. Put unfinished work in `TAOCP/WIP/`.
5. Do not use subtraction or division on `ℕ` in a statement unless a comment says why truncation cannot occur. Use `ℤ` or `ℚ` instead.
6. Run `lake build`, `sh scripts/scan.sh` and `sh scripts/hashes.sh` before you push.
7. Write "Refers to tamnd/taocp#N" in the description, with the number of the milestone issue.
8. Give the pull request one `area/*` label and one `type/*` label.

## Statements

A change to a file of `TAOCP/Problems/`, `TAOCP/Notation/` or `TAOCP/Algorithm/` changes the meaning of the project. Such a change needs the label `type/statement`, the new manifest lines and a reason in the description.

## Writing

Write in plain technical English. Use short sentences. Do not use an em dash or an en dash. Do not break a line in the middle of a sentence in Markdown.
