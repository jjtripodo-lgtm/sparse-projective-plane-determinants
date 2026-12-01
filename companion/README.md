# Scalar certificate companion

This directory holds the computational part of the **written** proof in `paper.pdf`: the exact-integer certificate of the edge inequality (Lemma 5) and of the cofactor-peeling margins, for densities 3 through 14, together with independent controls.

The Lean formalization is no longer here. It is at the repository root (`SparseComponent/`, `Challenge.lean`, `Solution.lean`). The frozen Lean sources of manuscript version 1.0.0 are in git history at commit `4b6c73baa4fb6afdaac83d114cea82987a39c6ec` under this directory.

## Exact certificate

Python 3.10 or later, standard library only. From `scalar/`:

```sh
python3 verify_family_exact.py --output result.json
python3 -O verify_family_exact.py --output result-O.json
cmp result.json result-O.json
cmp result.json certificates/exact_family.json
```

The checker evaluates the edge function on 71,500 reciprocal-degree points and 1,220 tail boxes with integer interval arithmetic at scale `10^50`, and rejects three deliberately invalid configurations. A finite certificate does not by itself prove the theorem: the paper's argument is what reduces the theorem to these finitely many checks, including the unbounded degree tails.

## Controls

Under `scalar/validation/` (optional dependencies in `requirements-optional.txt`; NumPy for the last one):

- `check_exact_checker.py`: symbolic derivation of the expanded edge polynomial and tests of the interval arithmetic against exact fractions.
- `certify_family.py`, `controls.py`, `symbolic_identities.py`, `plane_witnesses.py` and their recorded outputs: the earlier outward-rounded certificate, its negative controls, the algebraic identities for general `r`, and finite-field plane constructions.
- `independent_edge_check.py`: a separate interval re-derivation of the edge inequality directly from the tangent definition of `T_r`. It does not share code with the main checker and reproduces the last column of Table 1 of the paper.
- `small_matrix_search.py`: exhaustive check of all binary matrices of order at most 5 against the all-count bound for every density, equality checks for planes of orders 2, 3, 5, 7, 11, 13, and hill-climbing at orders 6 to 10.

Controls are not premises of the proof, and a bounded search says nothing about all matrix orders.
