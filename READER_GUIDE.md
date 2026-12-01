# Reader and review guide: projective-plane determinant bounds

**John Tripodo** · [ORCID 0009-0006-9180-4953](https://orcid.org/0009-0006-9180-4953)

## Which version to read

- **Current:** [paper.pdf](paper.pdf), manuscript version 1.1.0 (1 December 2026). Same theorem and proof as version 1.0.0, with a clearer exposition. [TeX](paper.tex) · [changes](CHANGES.md).
- **Published record:** [Hexagon preprint hexagon:2610.00457v1](https://hexagonmath.org/2610.00457v1) is version 1.0.0 ([pinned GitHub PDF](https://github.com/jjtripodo-lgtm/sparse-projective-plane-determinants/blob/3e247aa28d47cb40f252f22df3db143d0bc8ceac/paper.pdf)). Hexagon is a moderated preprint repository, **not** independent peer review and **not** a DOI. Version 1.1.0 has not yet been posted there.
- The original Zenodo deposit was **withdrawn** on 22 October 2026. DOI 10.5281/zenodo.23550379 is retained only for historical provenance. See [publication history](publication_history/README.md).

## Main mathematical claim

For each integer density `3 <= r <= 14`, define

`v = r^2 - r + 1`, `D_r = r (r-1)^((v-1)/2)`.

For an `n x n` zero-one matrix `A` with **at most** `r*n` entries equal to one,

`|det A| <= D_r^(n/v)`.

Individual row and column degrees need **not** be bounded by `r`. The proof gives a stronger inequality valid for every number of ones, and characterizes equality as direct sums of incidence matrices of projective planes of order `r-1`, when such planes exist. The case `r = 3`, `|det A| <= 24^(n/7)`, is the Bruhn–Rautenbach conjecture. Claims are restricted to densities **3 through 14**.

## A fifteen-minute route through the paper

1. Section 1, "How the proof goes": six steps, each pointing to the lemma that carries it out.
2. Section 2: the notation table. Everything later uses only these symbols.
3. Inequality (8): `log|det A| <= n l + a (e - r n) - (1/2) (sum of deficits)`. Section 3 derives it by linear algebra alone.
4. Lemma 4 and Lemma 5: the deficits are distributed over the ones of the matrix, and each one's share is positive. Lemma 5 is the only computer-assisted step.
5. Lemma 6: lines of degree 1 (and 2 for `r >= 11`) are removed by cofactor expansion. This is where the all-count form is needed.
6. Section 7: equality forces actual plane blocks.

## What the evidence does, and does not, establish

- The written proof has not been peer reviewed.
- The exact scalar certificate (Lemma 5 and the peeling margins) reruns in a few seconds from the standard library; see [REPRODUCE.md](REPRODUCE.md).
- The Lean formalization was built from source on 1 December 2026, and `lake comparator` accepted the Solution against the short [Challenge.lean](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean/blob/main/Challenge.lean) of the [Lean repository](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean) with three kernels. See [FORMAL_SCOPE.md](FORMAL_SCOPE.md).
- None of this is an independent specialist review, a journal acceptance or a priority certification.

## Useful independent review tasks

Any one of these is valuable on its own:

1. Read [Challenge.lean](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean/blob/main/Challenge.lean) and check that its seven statements say what Theorem 1 and Corollary 2 say.
2. Run the exact scalar checker and compare the reconstructed certificate to its committed JSON.
3. Check Section 3 of the paper: the trace expansion and the inequality used for the term `Q`.
4. Check the equality argument of Section 7, including the distinction between a **global** budget of ones and per-row or per-column constraints.
5. Rebuild the [Lean project](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean) and rerun Comparator, independently of the recorded receipt.

A precise counterexample or flaw report is welcome. AI assistance is disclosed in the paper and in [AI_ASSISTANCE.md](AI_ASSISTANCE.md).

## Other public papers

- [Separated distances in fixed dimension](https://github.com/jjtripodo-lgtm/erdos-670-fixed-dimension)
- [Asymptotically optimal degree for the double Hall property](https://github.com/jjtripodo-lgtm/double-hall-optimal-degree)
