# Reproduction

From the root of a freshly extracted export:

```sh
python3 verify_package.py
mkdir -p .reproduce
python3 build_paper.py
```

The build writes .reproduce/manuscript/paper.pdf and preserves the frozen paper.pdf. With TeX Live 2023 (pdfTeX 1.40.25) and Latin Modern, the output is byte-identical to the committed `paper.pdf`; this was checked for version 1.1.0 by two independent builds. Across TeX installations typography and PDF bytes may differ; inspect the full output and the recorded tool version. No shell escape is enabled.

The proof-critical scalar check uses Python 3.10 or later and the standard library:

```sh
cd companion/scalar
python3 verify_family_exact.py --output ../../.reproduce/exact.json
python3 -O verify_family_exact.py --output ../../.reproduce/exact-O.json
cmp ../../.reproduce/exact.json ../../.reproduce/exact-O.json
cmp ../../.reproduce/exact.json certificates/exact_family.json
cd ../..
python3 companion/check_publication_sources.py --root companion --manifest companion/MAIN_RELEASE_SOURCE_MANIFEST.json
python3 companion/test_publication_checkers.py
```

The optional independent symbolic/enclosure check requires `sympy==1.14.0` (with `mpmath==1.3.0`). Run:

```sh
python3 companion/scalar/validation/check_exact_checker.py companion/scalar/verify_family_exact.py
```

It derives the edge polynomial from the vertex deficit, checks exact interval operations against rational fractions, and checks all anchor tangencies. The alternative outward-rounded checker and exact finite-field plane witnesses are in `companion/scalar/validation/`.

Two further controls were added with version 1.1.0 (mpmath for the first, NumPy for the second; about a minute each):

```sh
python3 companion/scalar/validation/independent_edge_check.py
python3 companion/scalar/validation/small_matrix_search.py
```

The first re-derives the edge inequality from the tangent definition of `T_r` with mpmath interval arithmetic, without the expanded formula or the main checker, and reproduces the last column of Table 1. The second checks every binary matrix of order at most 5 against the all-count bound for every `r`, checks equality for planes of orders 2, 3, 5, 7, 11 and 13, and hill-climbs at orders 6 to 10. Controls are not proof premises.

## Lean

The maintained formalization is the separate repository [sparse-binary-determinant-bounds-lean](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean): `lake exe cache get`, `lake build`, then `scripts/run_comparator.sh`. Its README has the details.

To rebuild the version-1.0.0 sources kept in this repository, use exactly the toolchain and package commits in DEPENDENCIES.json; do not update Lake pins. Follow companion/README.md. The driver compiles all 98 owned mathematics modules and audits the endpoints while reusing separately obtained, hashed mathlib dependencies. That is distinct from rebuilding mathlib from source. The version-1.0.0 release audit ran no Lean; a from-source build of these sources on 1 December 2026 (plain `lake build` after `lake exe cache get`, in `companion/`) compiled all 98 modules and is recorded in `verification/FRESH_LEAN_REPLAY_2026-12-01.md`.
