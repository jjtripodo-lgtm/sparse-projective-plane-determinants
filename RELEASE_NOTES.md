# Manuscript version 1.1.0 (1 December 2026)

John Tripodo is the sole named author. Manuscript: CC BY 4.0. Code and formalization: MIT.

Version 1.1.0 revises the exposition of the manuscript. The theorem, the constants, the scalar certificate and the proof are unchanged from version 1.0.0. See `CHANGES.md` for the list of changes. The Lean sources in `companion/` are unchanged; their port to Lean 4.35.0-rc2 is published separately as [sparse-binary-determinant-bounds-lean](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean).

New in this release:

- All 98 version-1.0.0 Lean modules compiled from source on their original pin. The top-level command exited nonzero because the old library glob expects an absent root module. The ported package passed the full `lake build`.
- In the Lean repository: `Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml`; `lake comparator` accepts the pair locally with three kernels.

Hexagon received manuscript version 1.1.0 as a revision of work 2610.00457 on 1 December 2026. The revision compiled and is awaiting moderation. The publicly available Hexagon version is v1. The [manual Palomar preflight](https://github.com/jjtripodo-lgtm/sparse-binary-determinant-bounds-lean/actions/runs/46690367827) passed all seven comparisons with zero warnings or errors. Palomar received the signed release at 16:35 UTC on 1 December 2026. Its [registry run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/46693109866) stopped while installing elan (HTTP 618), before it checked the proof. Registration is pending a registry-side rerun. See `VERSION.json` for the release records.

# Manuscript version 1.0.0 (21 October 2026)

The release contained the readable PDF, TeX source, deterministic build script, reproduction sources, verification receipts, exact file manifest, citation metadata, assumptions and AI-assistance disclosure. Internal written review and the scoped computational replays found no blocking defect. No external human peer review or fresh Lean compilation was claimed.

Hosting update, 22 October 2026: the author voluntarily withdrew the Zenodo deposit following review of repository eligibility, formerly DOI https://doi.org/10.5281/zenodo.23550379. The unchanged version-1.0.0 manuscript remains available at https://github.com/jjtripodo-lgtm/sparse-projective-plane-determinants/blob/3e247aa28d47cb40f252f22df3db143d0bc8ceac/paper.pdf. See publication_history/README.md for preserved deposition metadata. Hexagon published the manuscript as 2610.00457v1 on 22 October 2026.
