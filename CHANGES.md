# Changes

## Version 1.1.0 (1 December 2026)

The theorem, the constants, the certificate and the proof are unchanged.

Manuscript:

- The introduction now states the problem and the extremal examples (including an explicit Fano matrix) before the history, and explains why the all-count form of the inequality is needed.
- Added a numbered proof outline and a notation section.
- Wrote out the steps from the trace bound to the per-line bound and to the deficit inequality.
- Stated the edge decomposition as a lemma, and split the proof of the inequality into explicit cases.
- Renamed the anchor function to `phi` and the logarithm majorant to `h`. In version 1.0.0 the anchor was called `A`, the same letter as the matrix, and the majorant `q`, the same letter as the deficit.
- The corollary now has a proof and lists its strictness and attainment statements separately. The abstract and introduction state the conditions for attainment.
- Appendix B describes the formal statement files, their public repository and the builds of 1 December 2026.
- The AI-assistance statement now names ChatGPT/Codex and Claude.

Formalization:

- All 98 Lean modules under `companion/` compiled from source on their original pin (Lean 4.31.0-rc1). The top-level command exited nonzero because the old library glob expects an absent root module. The sources themselves are unchanged.
- A port to Lean 4.35.0-rc2 and the Lean module system, with `Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml`, is published as the separate repository [sparse-binary-determinant-bounds-lean](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean). `lake comparator` accepts it locally. The Challenge states the inequalities and the equality cases.
- Added two independent controls under `companion/scalar/validation/`: an interval re-derivation of the edge inequality from its tangent definition, and a search over small matrices.

## Version 1.0.0 (21 October 2026)

- Kept the Semonsen arXiv identifier together in the bibliography.
- Made author responsibility explicit alongside the substantive AI-use disclosure.
- Licensing release: applied CC BY 4.0 to the manuscript and MIT to original code, preserved third-party notices, added the copyright/license and ORCID notice to the first page. No mathematical statement or proof changed.
