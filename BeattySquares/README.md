# Triangular numbers far from squares

By [Lightmessager](https://github.com/Lightmessager)

This folder contains the English preprint, its LaTeX source, a self-contained
Lean proof, the axiom report and an optional independent numerical check.
The preprint was prepared with AI assistance. It has not been submitted for
publication or peer review.

## What is proved

Ralf Stephan recorded a strict inequality on 14 September 2013 in
[OEIS A001952](https://oeis.org/A001952). Sela Fried proved the companion
weak inequality for A001951 in [Theorem 3 of his 2026 paper](https://cs.uwaterloo.ca/journals/JIS/VOL29/Fried/fried21.pdf).
The enclosed note proves the strict inequality, gives its converse and
determines the possible excesses. No claim of first discovery is made.

## Recheck the proof

The file `lean-toolchain` pins Lean 4.19.0 for Elan. A standalone installation
of the same release works as well. From the `BeattySquares` folder, run

```sh
lean --version
lean -DwarningAsError=true BeattySquares.lean
```

The only import is `Std`. No Lake project or Mathlib checkout is required.
A successful run ends with exit code 0 and prints the axiom dependencies of
39 public theorems. The enclosed `kernel-check.txt` records that output.
Only propext, Classical.choice and Quot.sound appear. The proof uses no
additional axioms, sorry, admit, or native_decide.

All declarations listed below are in the namespace `Beatty`.

| Part of the paper | Lean declarations |
| --- | --- |
| Floor and triangular number definitions | `root_spec`, `root_eq`, `twice_T`, `not_twice_sq` |
| Theorem 1 | `neighboring_gaps`, `near_formula`, `near_le`, `near_attained`, `stephan` |
| Theorem 2 | `close_iff`, `far_iff` |
| Lemma 3 | `excess_iff_band` |
| Theorem 4 | `seed_bounds`, `excess_iff_orbit`, `orbit_unique`, `index_unique` |
| Corollary 5 | `seed_one`, `sharp_iff`, `sharp_unbounded` |
| Theorem 6 | `occurs_iff`, `repeat_edge`, `recurs` |
| Theorem 7 | `missing_classes`, `residue_iff` |

All roots of squares may be taken nonnegative because changing their sign
does not change the square. The function `a n` computes the integer square
root of 2n². The function `b n` adds 2n. Together with `root_spec`, this
encodes the floor of (2 + √2)n exactly. The function `near n` denotes
D(bₙ), with both minimality and attainment proved. The elementary root
implementation favors short proofs over evaluation speed.

## Rebuild the paper

Compile `BeattySquares.tex` using Tectonic or XeLaTeX. All tables and
references are included in the source. The supplied PDF adds bookmarks
and clickable links to the typeset pages.

## Optional numerical check

Run `python crosscheck.py` with Python 3.9 or later. Only the Python
standard library is used. An optional positive integer argument changes the
default limit of 1,000,000. At the default limit there are 24 sharp indices,
271 indices with excess at most 16, and 14 different residues modulo 16.
The checks also reconstruct every sublevel set for r from 0 through 16.
The Lean proofs hold for all positive indices.
