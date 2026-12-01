# Palomar and Hexagon readiness (1 December 2026)

Hexagon received manuscript version 1.1.0 as a revision of work 2610.00457 on 1 December 2026. The revision compiled and is awaiting moderation. The publicly available Hexagon version is v1. The [manual Palomar preflight](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean/actions/runs/46690367827) passed all seven comparisons with zero warnings or errors. Palomar received the signed release at 16:35 UTC on 1 December 2026. Its [registry run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/46693109866) stopped while installing elan (HTTP 618), before it checked the proof. Registration is pending a registry-side rerun.

This file replaces the dossier of 23 November 2026. Its blockers are resolved in a separate repository, following the pattern of the author's other registered formalizations: the Palomar package is [sparse-binary-determinant-bounds-lean](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean), and this paper repository keeps the version-1.0.0 Lean sources untouched.

| Blocker of 23 November | Now |
|---|---|
| Toolchain 4.31.0-rc1 below the registry minimum | Ported to Lean 4.35.0-rc2 with matching Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`; full build passes |
| No `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` | All four are at the root of the Lean repository |
| Lean files without `module` headers | All Lean files of the Lean repository use the module system; the largest has 3,248 lines; `Challenge.lean` has 169 lines |
| Comparator never run | Passes locally: Lean kernel, NanoDa and con-ron accept; seven theorems match |
| Licence scope | The Lean repository is MIT only; the CC BY 4.0 manuscript stays here |
| Outside registration | [Manual preflight](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean/actions/runs/46690367827) passed all seven statements. [Registry run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/46693109866) stopped during toolchain installation. |

## Formal statements

One Comparator configuration comparing seven theorems in the namespace `SparseDeterminant`: `bruhn_rautenbach`, `det_le_budget`, `det_le_all_count`, `det_lt_budget_of_not_dvd`, `slope_pos`, `det_eq_all_count_iff`, `det_eq_budget_iff`. Densities 3 through 14 only. The separate density-16 result is not included.

## Submission records

The [signed Lean commit](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean/tree/abdb961c27679d2ba91922d340d1296e13ac2ee2) records the seven statements, their proofs and `comparator.json`. The [manual preflight](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean/actions/runs/46690367827) runs the registry verifier.

## What a registration would and would not mean

A Palomar entry records that the Solution proves the Challenge under the registry's mechanical checks and that an automated editorial review found no blocking problem. It is not peer review, not an endorsement and not a priority claim. `review.status` in the metadata is `unchecked`: no human specialist has reviewed the mathematics.
