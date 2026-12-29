# Morales-Ruiz and Simon's (2009) Second N-Body Conjecture Holds for Global Meromorphic Integrals in 2D and 3D

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/MJPKJ.MJKNW  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25741582  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25741581

## Abstract

Newton's $N$-body problem conserves energy, momentum, angular momentum and the uniform motion of the center of mass. Bruns (1887) proved for three bodies that every algebraic first integral is an algebraic function of these classical ones. Morales-Ruiz and Simon (2009) conjectured that, except for an identifiable set of masses of measure zero, every meromorphic first integral that commutes with the classical ones depends on them. We prove this in the plane and in space for integrals that are single-valued and meromorphic on the whole complex phase space with nonzero mutual distances. No commutation is assumed, and every such integral is a meromorphic function of the classical ones, even if it depends explicitly on time and is given only for times in a small complex disc. For three, four or five bodies this holds for all positive masses. For every larger number of bodies it holds outside a proper real algebraic set of masses, and for given masses it suffices that one collinear central configuration has simple nontrivial spectrum. Holomorphic integrals are entire functions of the classical ones, and rational integrals are rational functions of them. The proof continues the linearized motion around collinear Kepler ellipses along loops in complex time. The variation of a period multiplier with the eccentricity rules out a residual dependence on the direction of periapsis.

## Lean 4 Source (Partial)

Lean 4 source: https://github.com/david44hello/paper_n_body_meromorphic_first_integrals/tree/main/lean

Theorem numbers as in version 1 of the paper.

This folder (`NBodyMeromorphic`, Lean 4 `v4.37.1`, checked with `lake comparator` against `lean/RegistryChallenge.lean` and `nanoda 0.4.32`, no custom Lean axioms) is a partial formalization with 8 compared declarations across Theorems 1.1 and 7.1 and the forward direction of Theorem 8.1 of version 1:

- **Unconditional (`1` declaration):** Theorem 1.1 mass simplicity for $3 \le N \le 5$ (`NBodyMeromorphic.theorem_1_masses_low_N`) is proved directly in pure Mathlib with no external hypotheses and no assumed steps of this paper's proof.
- **Conditional on cited literature only (`1` declaration):** Theorem 1.1 generic mass simplicity for $N \ge 3$ (`NBodyMeromorphic.theorem_1_masses_generic`) assumes only the cited Tarski–Seidenberg projection theorem (`TarskiSeidenbergQE`) with no step of this paper's own proof assumed.
- **Conditional on explicit bridge hypotheses (`6` declarations):** Global classification in Theorem 1.1 (`theorem_1_main_centered`, `theorem_1_main_full`), Theorem 7.1 (`theorem_2_time_centered`, `theorem_2_time_full`), and the forward direction of Theorem 8.1 (`theorem_3_descent_centered`, `theorem_3_descent_full`; the converse direction of Theorem 8.1 is omitted) assume explicitly typed hypotheses (`AnalyticODEAndMonodromyBridge` and/or `SubmersionDescentBridge`) representing both standard analytic inputs and listed steps of this paper's own proof (ODE/Floquet/monodromy derivations, symplectic apoapsis-section return and local factorization, distance-cover connectedness, and complex submersion descent).

See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statement scope and verification instructions.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_n_body_meromorphic_first_integrals/

## Contents

- `paper/n_body_meromorphic_first_integrals_v1.pdf`: the paper (v1, 14 pages).
- `paper/n_body_meromorphic_first_integrals_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 partial formalization (`v4.37.1`).
- `LICENSE`, `NOTICE`: repository license and copyright notice.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_n_body_meromorphic_first_integrals/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_n_body_meromorphic_first_integrals/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 06:40:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982120** (`2026-12-29 06:44:26 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_n_body_meromorphic_first_integrals/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_n_body_meromorphic_first_integrals/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (25 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 13:01:07 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 13:01 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
