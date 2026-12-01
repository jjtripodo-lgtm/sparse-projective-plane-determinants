# Palomar and Hexagon readiness (1 December 2026)

**Status: READY TO SUBMIT, NOT SUBMITTED.** Submission to either venue is the author's action: Hexagon requires the contributor's ORCID sign-in, and Palomar requires the responsible author's confirmation.

This file replaces the dossier of 23 November 2026. Its blockers are resolved in a separate repository, following the pattern of the author's other registered formalizations: the Palomar package is [sparse-binary-determinant-bounds-lean](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean), and this paper repository keeps the version-1.0.0 Lean sources untouched.

| Blocker of 23 November | Now |
|---|---|
| Toolchain 4.31.0-rc1 below the registry minimum | Ported to Lean 4.35.0-rc2 with matching Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`; full build passes |
| No `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` | All four are at the root of the Lean repository |
| Lean files without `module` headers | All Lean files of the Lean repository use the module system; the largest has 3,248 lines; `Challenge.lean` has 169 lines |
| Comparator never run | Passes locally: Lean kernel, NanoDa and con-ron accept; seven theorems match |
| Licence scope | The Lean repository is MIT only; the CC BY 4.0 manuscript stays here |
| Outside registration | Still to do, by the author |

## What will be registered

One Comparator configuration comparing seven theorems in the namespace `SparseDeterminant`: `bruhn_rautenbach`, `det_le_budget`, `det_le_all_count`, `det_lt_budget_of_not_dvd`, `slope_pos`, `det_eq_all_count_iff`, `det_eq_budget_iff`. Densities 3 through 14 only. The separate density-16 result is not included.

## Steps for the author

Policy sources, read on 1 December 2026: [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md), [template](https://github.com/PalomarRegistry/PalomarTemplate). Re-read the policy before submitting; it changes.

1. Make sure the Lean repository is public and note the full 40-character SHA of its head commit.
2. Optional: run its manual workflow `.github/workflows/palomar-preflight.yml`. It runs Palomar's own verifier as an advisory check and is not a submission.
3. Open [submit.palomar-registry.org](https://submit.palomar-registry.org/), give the repository, the commit SHA and the configuration path `comparator.json`, and answer that you are a responsible author or maintainer.
4. Read the preview of the abstract and the editorial review before choosing to register.
5. After registration, record the entry id in `VERSION.json` (`palomar_id`) and in both READMEs.

For Hexagon: sign in with ORCID, open work `2610.00457`, and post a new version with `paper.tex` as the source. Suggested version comment: "Exposition revised; theorem and proof unchanged. Adds a notation section, a proof outline and written-out intermediate steps; renames the anchor function and the logarithm majorant; Appendix B describes the Lean statement files, their public repository and the builds of 1 December 2026." Then update `VERSION.json` (`hexagon_id`, `hexagon_url`) and `CITATION.cff`.

## What a registration would and would not mean

A Palomar entry records that the Solution proves the Challenge under the registry's mechanical checks and that an automated editorial review found no blocking problem. It is not peer review, not an endorsement and not a priority claim. `review.status` in the metadata is `unchecked`: no human specialist has reviewed the mathematics.
