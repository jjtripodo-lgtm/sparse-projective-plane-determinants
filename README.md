# Projective-plane determinant bounds for sparse binary matrices

John Tripodo | [ORCID](https://orcid.org/0009-0006-9180-4953) | manuscript version 1.1.0 (1 December 2026)

**Start here:** [paper.pdf](paper.pdf) (version 1.1.0) · [Challenge.lean](Challenge.lean) (the formal statements, one page) · [Reader guide](READER_GUIDE.md) · [What changed](CHANGES.md)

**Published record:** [Hexagon preprint hexagon:2610.00457v1](https://hexagonmath.org/2610.00457v1) is manuscript version 1.0.0 ([pinned PDF](https://github.com/jjtripodo-lgtm/sparse-projective-plane-determinants/blob/3e247aa28d47cb40f252f22df3db143d0bc8ceac/paper.pdf)). Version 1.1.0 has the same theorem and proof with a revised exposition; it has not yet been posted to Hexagon. Hexagon is a moderated preprint server, not peer review.

**Other public papers:** [Separated distances](https://github.com/jjtripodo-lgtm/erdos-670-fixed-dimension) · [Double Hall](https://github.com/jjtripodo-lgtm/double-hall-optimal-degree).

## The result

How large can the determinant of an `n x n` matrix with entries in `{0,1}` be if the matrix has at most `r n` ones in total, with no restriction on individual rows or columns?

For an integer `r >= 3` put `v = r^2 - r + 1` and `D_r = r (r-1)^((v-1)/2)`. A projective plane of order `r-1`, when one exists, has a `v x v` incidence matrix with `r` ones per row and determinant `± D_r`; direct sums of such blocks have exactly `r n` ones and `|det| = D_r^(n/v)`.

**Theorem.** For each `3 <= r <= 14`, every `n x n` binary matrix `A` with `e` ones satisfies

`|det A| <= exp(n l_r + a_r (e - r n))`, with `l_r = log(D_r)/v` and an explicit constant `a_r > 0`.

In particular `e <= r n` implies `|det A| <= D_r^(n/v)`. Equality holds exactly for direct sums of incidence matrices of projective planes of order `r-1`.

The case `r = 3` reads `|det A| <= 24^(n/7)` for at most `3n` ones. This is the sparse determinant conjecture of Bruhn and Rautenbach, recorded as Conjecture 1 by Araujo, Balogh and Wang (2022).

Not proved here: density 15, any all-density statement, and the existence or nonexistence of planes (cited from the literature). Density 16 is a separate result.

## What supports it

| Evidence | What it covers | Status |
|---|---|---|
| Written proof, [paper.pdf](paper.pdf) | Theorem and equality classification | Not peer reviewed |
| Exact-integer certificate, `companion/scalar/` | The one computer-assisted lemma of the written proof | Reproduces in seconds; see [REPRODUCE.md](REPRODUCE.md) |
| Lean 4 formalization, 98 proof modules | The inequalities (compared via [Challenge.lean](Challenge.lean)) and the equality classification (project definitions) | Built from source 1 Dec 2026; standard axioms only |
| `lake comparator` | `Solution` proves exactly the `Challenge` statements | Passed locally with three kernels; not yet a registry entry |

Details and limits are in [FORMAL_SCOPE.md](FORMAL_SCOPE.md) and [verification/FRESH_LEAN_REPLAY_2026-12-01.md](verification/FRESH_LEAN_REPLAY_2026-12-01.md). A machine check certifies the formal statements. It does not establish novelty, and no independent human review of the mathematics has taken place.

## Repository layout

- `paper.tex`, `paper.pdf`, `build_paper.py`: the manuscript and its deterministic build.
- `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`: the Palomar-style statement surface, its proofs and metadata.
- `SparseComponent/`: the Lean proof development (Lean 4.35.0-rc2, Mathlib pinned in `lake-manifest.json`).
- `companion/scalar/`: the exact scalar certificate of the written proof and its independent controls.
- `scripts/`: `run_comparator.sh` (local Comparator run) and `check_port.py` (shows the Lean sources are a mechanical port of the frozen version-1.0.0 sources).
- `verification/`, `provenance/`, `publication_history/`: receipts and history.

The frozen Lean sources of version 1.0.0 (Lean 4.31.0-rc1) are in git history at commit `4b6c73baa4fb6afdaac83d114cea82987a39c6ec`, directory `companion/`. They were removed from the working tree because every Lean file in a registry submission must use the Lean module system; see [PORT_NOTES.md](PORT_NOTES.md).

## Licence and citation

Code and formalization: MIT ([LICENSE](LICENSE)). Manuscript (`paper.tex`, `paper.pdf`): CC BY 4.0. See [RIGHTS.md](RIGHTS.md) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md). Citation metadata is in [CITATION.cff](CITATION.cff) and [citation.bib](citation.bib). John Tripodo is the sole named author; AI assistance is disclosed in the paper and in [AI_ASSISTANCE.md](AI_ASSISTANCE.md).

Run `python3 verify_package.py` to check the file manifest. That command checks files and hashes; it does not certify a proof.
