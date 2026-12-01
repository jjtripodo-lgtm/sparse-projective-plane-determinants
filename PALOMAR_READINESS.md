# Palomar and Hexagon readiness (1 December 2026)

**Status: READY TO SUBMIT, NOT SUBMITTED.** Nothing in this repository has been sent to Palomar or Hexagon for version 1.1.0. Submission is the author's action.

This file replaces the dossier of 23 November 2026, which listed six blockers. Their resolution:

| Blocker of 23 November | Now |
|---|---|
| Toolchain 4.31.0-rc1 below the registry minimum | Ported to Lean 4.35.0-rc2 with matching Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`; full build passes |
| No `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` | All four present at the repository root |
| Lean files without `module` headers | All 101 Lean files use the module system; the largest has 3,248 lines; `Challenge.lean` has 111 lines |
| Comparator never run | `scripts/run_comparator.sh` passes locally: Lean kernel, NanoDa and con-ron accept; five theorems match |
| Licence scope | Root `LICENSE` is the plain MIT text and `project.license` is `MIT`; see the note below |
| Outside registration | Still to do, by the author |

Local structural screen: `python3 palomar_preflight.py --repo . --project .` reports `STATIC_READY_ONLY` with no blockers.

## What will be registered

One Comparator configuration, `comparator.json`, comparing five theorems in the namespace `SparseDeterminant`: `bruhn_rautenbach`, `det_le_budget`, `det_le_all_count`, `det_lt_budget_of_not_dvd`, `slope_pos`. The equality classification is formalized but is not compared, because its statement uses project definitions. `formalization.yaml` says so.

## Steps for the author

Policy sources, read on 1 December 2026: [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md), [template](https://github.com/PalomarRegistry/PalomarTemplate). Re-read the policy before submitting; it changes.

1. Merge this branch so that the commit to be reviewed is on the public repository's default branch. Note its full 40-character SHA.
2. Optional: run the manual workflow `.github/workflows/palomar-preflight.yml` on that commit. It runs Palomar's own verifier as an advisory check and is not a submission.
3. Open [submit.palomar-registry.org](https://submit.palomar-registry.org/), give the repository `jjtripodo-lgtm/sparse-projective-plane-determinants`, the commit SHA and the configuration path `comparator.json`, and answer that you are a responsible author or maintainer.
4. Read the preview of the abstract (`project.description`) and the editorial review before choosing to register.
5. After registration, record the entry id in `VERSION.json` (`palomar_id`) and in the README.

For Hexagon, post `paper.pdf` (version 1.1.0) as version 2 of `2610.00457`. A suggested version comment: "Exposition revised; theorem and proof unchanged. Adds a notation section, a proof outline and written-out intermediate steps; renames the anchor function and the logarithm majorant; Appendix B describes the Lean statement files and the builds of 1 December 2026." Then update `VERSION.json` (`hexagon_id`, `hexagon_url`) and `CITATION.cff`.

## Points that need the author's judgement

- **Licence scope.** The root `LICENSE` is MIT and covers code, formalization and documentation. The manuscript files `paper.tex` and `paper.pdf` remain CC BY 4.0 (`RIGHTS.md`). Palomar asks that the root licence describe the submitted snapshot. Both licences permit everything Palomar does with a submission. If the registry's licence check or editorial review objects to the mixed scope, the simplest remedy is to state in `RIGHTS.md` that the manuscript files are also available under MIT; that is a licensing decision for the author.
- **Novelty wording.** `formalization.yaml` says that a bounded literature search found the `r = 3` conjecture still listed as open and that priority has not been independently established. Palomar marks down novelty claims without a search behind them, so the wording is deliberately modest.
- **Human review.** `review.status` is `unchecked`. Palomar's own review is automated. A human specialist reading remains the most valuable missing piece; `READER_GUIDE.md` lists small review tasks.

## What a registration would and would not mean

A Palomar entry records that the Solution proves the Challenge under the registry's mechanical checks and that an automated editorial review found no blocking problem. It is not peer review, not an endorsement and not a priority claim.
