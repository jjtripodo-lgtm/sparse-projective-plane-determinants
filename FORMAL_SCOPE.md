# Formal assurance

## Where the formalization is

The maintained Lean 4 formalization is the public repository [sparse-binary-determinant-bounds-lean](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean) (Lean 4.35.0-rc2, Mathlib pinned). This paper repository keeps, unchanged under `companion/`, the Lean sources published with manuscript version 1.0.0 (Lean 4.31.0-rc1); the Lean repository is their port.

## What is machine-checked

`Challenge.lean` of the Lean repository states seven theorems about real `n x n` matrices whose entries are each `0` or `1`, for `3 <= r <= 14` and every `n`:

| Lean name (namespace `SparseDeterminant`) | Paper |
|---|---|
| `det_le_all_count` | Theorem 1, inequality (1) |
| `slope_pos` | Theorem 1, positivity of the constant |
| `det_le_budget` | Corollary 2, total-budget bound |
| `det_lt_budget_of_not_dvd` | Corollary 2, strictness when `v` does not divide `n` |
| `bruhn_rautenbach` | Corollary 2 at `r = 3`: `24^(n/7)` |
| `det_eq_all_count_iff` | Theorem 1, equality case, in row-class form |
| `det_eq_budget_iff` | Corollary 2, equality in the budget bound, in row-class form |

The row-class form of equality: every class of rows connected by sharing a column has exactly `r^2 - r + 1` rows, each of degree `r`, any two sharing exactly one column. `Challenge.lean` imports only Mathlib and writes out every definition it uses.

On 1 December 2026 the Lean repository was built from source, and `lake comparator` accepted `Solution` against `Challenge` with the Lean kernel, NanoDa and con-ron, permitting only `propext`, `Quot.sound` and `Classical.choice`. The version-1.0.0 sources in `companion/` were rebuilt from source on their original pin the same day. Receipt: `verification/FRESH_LEAN_REPLAY_2026-12-01.md`.

## What is not formalized

- The existence or nonexistence of projective planes of any order, and hence the attainment statements of Corollary 2.
- The passage from the row-class description of equality to the block-diagonal form with `B^T B = tI + J` (Section 7 of the paper, paragraph "Square blocks").
- Anything for density 2, density 15 or above.

## Limits

The formal proof of the scalar edge inequality uses exact rational checks up to degree `3r` and an analytic tail. It is a different route from the certificate in the paper, which is checked separately by `companion/scalar/verify_family_exact.py`.

A passing Comparator run shows that the recorded Solution proves the recorded Challenge. It does not show that the result is new or that a human has reviewed the mathematics. The local run is not a Palomar registration; see `PALOMAR_READINESS.md`.
