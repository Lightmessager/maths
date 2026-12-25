# maths

Mathematical notes, preprints, and formal proofs. Each project has its own folder with sources and instructions for checking the results.

## [Triangular numbers far from squares](BeattySquares/)

Which triangular numbers lie more than half their index away from every perfect square?

The positive indices $m$ are precisely the terms of the Beatty sequence [A001952](https://oeis.org/A001952).

$$
\min_{k\in\mathbb{Z}}\left|\frac{m(m+1)}{2}-k^2\right|>\frac m2
\quad\Longleftrightarrow\quad
m=\left\lfloor(2+\sqrt{2})n\right\rfloor
\quad\text{for some integer } n\ge 1.
$$

The note proves both directions, gives the exact distance, and uses Pell equations to describe when the distance exceeds $\lfloor m/2\rfloor$ by just one.

[Read the preprint](BeattySquares/BeattySquares.pdf) · [Lean 4 proof](BeattySquares/BeattySquares.lean) · [LaTeX source](BeattySquares/BeattySquares.tex) · [Verification guide](BeattySquares/README.md)
