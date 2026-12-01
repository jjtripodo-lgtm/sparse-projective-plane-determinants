# Changes

## Version 1.1.0 (1 December 2026)

The theorem, the constants, the certificate and the proof are unchanged.

Manuscript:

- The introduction now states the problem and the extremal examples (including an explicit Fano matrix) before the history, and explains why the all-count form of the inequality is needed.
- Added a numbered proof outline and a notation section.
- Wrote out the steps from the trace bound to the per-line bound and to the deficit inequality.
- Stated the edge decomposition as a lemma, and split the proof of the inequality into explicit cases.
- Renamed the anchor function to `phi` and the logarithm majorant to `h`. In version 1.0.0 the anchor was called `A`, the same letter as the matrix, and the majorant `q`, the same letter as the deficit.
- The corollary now has a proof and lists its strictness and attainment statements separately.
- Appendix B describes the current formal statement files and the builds of 1 December 2026.
- The AI-assistance statement now names both OpenAI and Anthropic tools.

Formalization and repository:

- The Lean development was rebuilt from source on its original pin (Lean 4.31.0-rc1) and passed. This is the first fresh build recorded for this package.
- The sources were ported to Lean 4.35.0-rc2 and the Lean module system. The port is mechanical apart from three proof-script edits; `scripts/check_port.py` checks this against git history.
- Added `Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml`. `lake comparator` accepts the pair locally.
- The Lean project moved from `companion/` to the repository root. The frozen version-1.0.0 sources and their source-hash tooling remain in git history at commit `4b6c73baa4fb6afdaac83d114cea82987a39c6ec`.
- The root `LICENSE` is now the plain MIT text, as licence detectors require. The scope note that used to be in `LICENSE` is in `RIGHTS.md`. The licence terms themselves are unchanged: MIT for code, CC BY 4.0 for the manuscript.
- Added two independent controls under `companion/scalar/validation/`: an interval re-derivation of the edge inequality from its tangent definition, and a search over small matrices.

## Version 1.0.0 (21 October 2026)

- Kept the Semonsen arXiv identifier together in the bibliography.
- Made author responsibility explicit alongside the substantive AI-use disclosure.
- Licensing release: applied CC BY 4.0 to the manuscript and MIT to original code, preserved third-party notices, added the copyright/license and ORCID notice to the first page. No mathematical statement or proof changed.
