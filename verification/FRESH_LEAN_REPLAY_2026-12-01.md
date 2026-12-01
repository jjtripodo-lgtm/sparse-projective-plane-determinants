# Fresh Lean builds, 1 December 2026

Both builds ran in a clean Linux x86_64 cloud container (4 cores, 15 GiB RAM) with toolchains installed by elan and Mathlib object files fetched by `lake exe cache get`. Mathlib itself was not rebuilt from source. These are local runs by the author's AI tooling, not an external verification.

## 1. Frozen version-1.0.0 sources

- Sources: `companion/` of this repository (identical at git commit `4b6c73baa4fb6afdaac83d114cea82987a39c6ec`), unmodified.
- Lean 4.31.0-rc1, compiler commit `fd009949156901e6cf15b6d9bf1122294b8e697a`; Mathlib `0ed37c9258f123a2c76a2175596f75c2bd50f941`. Both match `DEPENDENCIES.json` of version 1.0.0.
- Command: `lake build`. All 98 modules compiled from source with no errors. Lake's final status was nonzero only because the library glob `SparseComponent.**` also expects a root file `SparseComponent.lean`, which the package never had; no module failed.
- `#print axioms` on `determinant_total_family`, `determinant_total_family_budget`, `determinant_total_family_equality_iff`, `determinant_total_family_budget_equality_iff`, `literal_total_family`, `literal_real_total_family`, `literal_real_total_family_equality_iff` and `determinant_family_strict_of_order_not_dvd` reported exactly `propext`, `Classical.choice`, `Quot.sound`.
- A text search of the sources found no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by` or `extern`.

This is the fresh build that the version-1.0.0 release notes recorded as not run.

## 2. Ported sources

- Sources: the repository [sparse-binary-determinant-bounds-lean](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean), a port of the sources above (see its `PORT_NOTES.md`).
- Lean 4.35.0-rc2, compiler commit `11acb17ec6b07a8f9e9173e6845197929540936b`; Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
- `lake build`: all 98 proof modules, `SparseDeterminantStatement`, `Challenge` and `Solution` compiled. The only `sorry` warnings are the seven deliberate statement holes in `Challenge.lean`.
- `scripts/run_comparator.sh` (the toolchain's `lake comparator` in a bubblewrap sandbox): the Lean kernel, NanoDa and con-ron each accepted the Solution, and Comparator reported that the seven theorems named in `comparator.json` match the Challenge and use only the permitted axioms.

## What these runs do not show

They do not show that `Challenge.lean` says what the paper says (read it; it is short), that the result is new, or that a human has checked the mathematics. They are not a Palomar registration.
