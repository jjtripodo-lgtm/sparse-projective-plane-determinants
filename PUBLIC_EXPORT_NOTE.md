# Public export provenance note

**This note describes the version-1.0.0 export.** The source-integrity tooling and frozen Lean sources it refers to are in git history at commit `4b6c73baa4fb6afdaac83d114cea82987a39c6ec`; version 1.1.0 replaced them with the ported Lean project at the repository root (see `PORT_NOTES.md`).

This public export omits private-origin repository names, URLs, paths, pull-request numbers and commit locators, and administrative approval records. Only provenance metadata and publication metadata were changed; the mathematical manuscript PDF/TeX, Lean sources, reproduction/checker code and license texts are unchanged.

Nested source-integrity manifests and the root file manifest were regenerated to describe this sanitized export. The legacy `original_audit_manifests` field now binds the sanitized copies of those audit manifests. Compiler and public dependency versions and every mathematical source hash are preserved.

The three historical source-integrity receipts (companion/SOURCE_CHECK_NORMAL.json, companion/SOURCE_CHECK_OPTIMIZED.json and verification/source_integrity.json) retain their historical results, timestamps and original manifest hashes, with private source commit locators redacted and explicit annotations. They do not claim verification of the modified provenance metadata. This export does not claim a fresh Lean compilation or new proof review.

Run `python3 verify_package.py` and the source-integrity command in REPRODUCE.md for the current exported files. Public export checks establish file integrity, not mathematical correctness.
