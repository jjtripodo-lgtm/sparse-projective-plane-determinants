# Reproduction

## File integrity and the manuscript

```sh
python3 verify_package.py
python3 build_paper.py
```

The build writes `.reproduce/manuscript/paper.pdf` and leaves `paper.pdf` untouched. With TeX Live 2023 (pdfTeX 1.40.25) and Latin Modern the output is byte-identical to the committed `paper.pdf`. Other TeX installations may change typography and bytes. No shell escape is used.

## The exact scalar certificate of the written proof

Python 3.10 or later, standard library only:

```sh
mkdir -p .reproduce
cd companion/scalar
python3 verify_family_exact.py --output ../../.reproduce/exact.json
python3 -O verify_family_exact.py --output ../../.reproduce/exact-O.json
cmp ../../.reproduce/exact.json ../../.reproduce/exact-O.json
cmp ../../.reproduce/exact.json certificates/exact_family.json
cd ../..
```

This is the only computation the written proof depends on (Lemma 5 and the peeling margins).

## Controls (not proof premises)

These need the optional packages in `requirements-optional.txt`; the small-matrix search also needs NumPy.

```sh
python3 companion/scalar/validation/check_exact_checker.py companion/scalar/verify_family_exact.py
python3 companion/scalar/validation/independent_edge_check.py
python3 companion/scalar/validation/small_matrix_search.py
```

- `check_exact_checker.py` derives the expanded edge polynomial symbolically and tests the interval arithmetic against exact fractions.
- `independent_edge_check.py` re-derives the edge inequality from the tangent definition of `T_r` with mpmath interval arithmetic, without using the expanded formula or the main checker. It reproduces the last column of Table 1 and takes about a minute.
- `small_matrix_search.py` checks every binary matrix of order at most 5 against the all-count bound for every `r`, checks equality for planes of orders 2, 3, 5, 7, 11 and 13, and hill-climbs at orders 6 to 10. It takes about a minute.

## The Lean formalization

Requirements: [elan](https://github.com/leanprover/elan), about 8 GiB of disk, network access for the Mathlib cache.

```sh
lake exe cache get
lake build
```

This compiles the 98 proof modules, `Challenge` and `Solution` on the pinned toolchain (`lean-toolchain`) and dependencies (`lake-manifest.json`). Do not run `lake update`. The only expected `sorry` warnings are the five statement holes in `Challenge.lean`.

To check that `Solution` proves exactly the `Challenge` statements with only the standard axioms (Linux, requires `bwrap`):

```sh
scripts/run_comparator.sh
```

To check that the Lean sources are the mechanical port of the frozen version-1.0.0 sources (needs the git history):

```sh
python3 scripts/check_port.py
```

To rebuild the frozen version-1.0.0 sources themselves, check out commit `4b6c73baa4fb6afdaac83d114cea82987a39c6ec` and follow `companion/README.md` there. The result of doing so on 1 December 2026 is recorded in `verification/FRESH_LEAN_REPLAY_2026-12-01.md`.
