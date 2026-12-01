# Projective-plane determinant bounds for sparse binary matrices

John Tripodo | [ORCID](https://orcid.org/0009-0006-9180-4953) | manuscript version 1.1.0 (1 December 2026)

**Start here:** [paper.pdf](paper.pdf) (version 1.1.0) · [Lean formalization](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean/tree/abdb961c27679d2ba91922d340d1296e13ac2ee2) (formal statements in its `Challenge.lean`) · [Reader guide](READER_GUIDE.md) · [What changed](CHANGES.md)

**Published record:** [Hexagon preprint hexagon:2610.00457v1](https://hexagonmath.org/2610.00457v1) is manuscript version 1.0.0 ([pinned PDF](https://github.com/jjtripodo-lgtm/sparse-projective-plane-determinants/blob/3e247aa28d47cb40f252f22df3db143d0bc8ceac/paper.pdf)). Hexagon received manuscript version 1.1.0 as a revision of work 2610.00457 on 1 December 2026. The revision compiled and is awaiting moderation. The publicly available Hexagon version is v1. Hexagon is a moderated preprint server, not peer review.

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
| Lean 4 formalization, [sparse-binary-determinant-bounds-lean](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean) | The inequalities and the equality cases (in row-class form) | Built from source 1 Dec 2026; standard axioms only |
| `lake comparator` on that repository | `Solution` proves exactly the `Challenge` statements | [Manual preflight](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean/actions/runs/46690367827) passed all seven statements. [Registry run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/46693109866) stopped during toolchain installation. |

Details and limits are in [FORMAL_SCOPE.md](FORMAL_SCOPE.md) and [verification/FRESH_LEAN_REPLAY_2026-12-01.md](verification/FRESH_LEAN_REPLAY_2026-12-01.md). A machine check certifies the formal statements. It does not establish novelty, and no independent human review of the mathematics has taken place.

## Repository layout

- `paper.tex`, `paper.pdf`, `build_paper.py`: the manuscript and its deterministic build.
- `companion/scalar/`: the exact scalar certificate of the written proof and its independent controls.
- `companion/SparseComponent/` and the other files under `companion/`: the Lean sources published with version 1.0.0 (Lean 4.31.0-rc1), kept unchanged. They were rebuilt from source on 1 December 2026. The maintained formalization, ported to Lean 4.35.0-rc2 with a `Challenge`/`Solution` pair, is in the [Lean repository](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean).
- `verification/`, `provenance/`, `publication_history/`: receipts and history.

## Licence and citation

Manuscript (`paper.tex`, `paper.pdf`): CC BY 4.0. Code and formalization: MIT. See [LICENSE](LICENSE) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md). Citation metadata is in [CITATION.cff](CITATION.cff) and [citation.bib](citation.bib). John Tripodo is the sole named author; AI assistance (ChatGPT/Codex and Claude, directed by John Tripodo) is disclosed in the paper and in [AI_ASSISTANCE.md](AI_ASSISTANCE.md).

Run `python3 verify_package.py` to check the file manifest. That command checks files and hashes; it does not certify a proof.
