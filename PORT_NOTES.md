# Port of the Lean sources to Lean 4.35.0-rc2

The 98 proof modules under `SparseComponent/` are the version-1.0.0 sources (git commit `4b6c73baa4fb6afdaac83d114cea82987a39c6ec`, directory `companion/SparseComponent/`, Lean 4.31.0-rc1, Mathlib `0ed37c9258f123a2c76a2175596f75c2bd50f941`) ported to Lean 4.35.0-rc2 with Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

## What changed in every file

1. A `module` header was added.
2. Each `import` became `public import`.
3. `@[expose] public section` and `set_option backward.isDefEq.respectTransparency false` were inserted after the imports. The option restores the unifier behaviour the proofs were written against. Mathlib itself uses the same option in several thousand places at this revision. It affects elaboration only; the kernel checks the resulting terms as usual.

No definition or theorem statement was changed.

## The three proof-script edits

| File | Change | Reason |
|---|---|---|
| `SparseComponent/MatchingBlocks.lean` | Added `public import Mathlib.Algebra.Order.BigOperators.Ring.Finset` | `Finset.abs_prod` is no longer imported transitively |
| `SparseComponent/TotalOnes/FanoEquality.lean` | `hg j k` became `by convert hg j k` | Two propositionally equal `DecidableEq` instances no longer unify automatically |
| `SparseComponent/TotalOnes/FanoEquality.lean` | Final `exact_mod_cast he` became a `have` with the instance written out, followed by `convert` | Same reason |

`python3 scripts/check_port.py` re-derives the port from git history and checks that the working tree matches it exactly, with these three edits and no others.

## New files

`Challenge.lean`, `SparseDeterminantStatement.lean` and `Solution.lean` are new. `Solution.lean` derives the five Challenge statements from `determinant_real_total_family`, `literal_real_total_family`, `literal_total_family_strict_of_order_not_dvd` and `slope_pos` in `SparseComponent.TotalFamily`, after identifying the three constants of the Challenge with those of the development.

## What was removed from the working tree

`companion/SparseComponent/`, `companion/audit/`, `companion/scripts/`, the old Lake files and the source-hash tooling bound to the frozen sources (`check_publication_sources.py`, `verify_publication_main.py`, `test_publication_checkers.py`, `MAIN_RELEASE_SOURCE_MANIFEST.json`, `SOURCE_CHECK_*.json`). A registry submission may not contain Lean files without a `module` header, so the frozen sources cannot sit next to the port. They remain available at the commit named above.
