<!-- LIVE-LINKS-START -->
**Machine-checked in Lean 4 (`v4.37.1`), checked by `lake comparator` and `nanoda 0.4.32`.**

Theorem 1.1 (mass simplicity for $3 \le N \le 5$) is proved from Lean's standard axioms with no external hypotheses; Theorem 1.1 (generic $N \ge 3$ mass simplicity) is proved from Lean's standard axioms together with the cited Tarski–Seidenberg projection theorem (`TarskiSeidenbergQE`) with no step of this paper's own proof assumed; Theorem 1.1 (global classification of first integrals), Theorem 7.1, and the forward direction of Theorem 8.1 are proved from Lean's standard axioms together with explicitly typed hypotheses (`AnalyticODEAndMonodromyBridge`, `SubmersionDescentBridge`) that assume both standard analytic literature inputs and listed steps of this paper's own proof (ODE/Floquet/monodromy derivations, symplectic apoapsis-section return and local factorization, distance-cover connectedness, and complex submersion descent) rather than proving them in this formalization.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 (`v4.37.1`) | Every proof module and statement builds with zero errors, zero warnings, zero `sorry`, and zero custom axioms | Pass |
| Comparator | The 8 compared theorems in `RegistrySolution.lean` match their stated Lean declarations in `RegistryChallenge.lean` and use only Lean's standard axioms | Pass |
| `nanoda 0.4.32` | Independent kernel type-checking of the exported proof environment | Pass |

Theorem numbers as in version 1 of the paper.

Lean 4 source: https://github.com/david44hello/paper_n_body_meromorphic_first_integrals/tree/main/lean

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_n_body_meromorphic_first_integrals/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Meromorphic First Integrals of the Newtonian $N$-Body Problem

This folder holds the Lean 4 (`v4.37.1`) formalization accompanying:

- **Paper:** *Morales-Ruiz and Simon's (2009) Second N-Body Conjecture Holds for Global Meromorphic Integrals in 2D and 3D*
- **Author:** Dave Goel, ORCID 0009-0008-7568-1943
- **Preprint (Zenodo v1):** https://doi.org/10.5281/zenodo.25741582
- **All versions (Zenodo):** https://doi.org/10.5281/zenodo.25741581
- **Permanent record:** https://mathpreprints.org/MJPKJ.MJKNW

Comments in the Lean files are short summaries. What is proved is the Lean statement itself.

## Scope and Main Results

For $N \ge 3$ bodies of positive masses in $d \in \{2, 3\}$ dimensions, over the complex phase space with nonzero mutual distances adjoined and any nonempty connected open complex time domain $D \subseteq \mathbb{C}$, the formalization states and proves Theorems 1.1 and 7.1 and the forward direction of Theorem 8.1 of version 1 of the paper in `NBodyMeromorphic/Paper/Statements.lean`:

1. **Theorem 1.1 (`main`, Section 1):**
   - `NBodyMeromorphic.theorem_1_masses_low_N`: for $N \in \{3, 4, 5\}$, every positive mass vector admits an ordering with simple nontrivial collinear spectrum (proved directly in pure Mathlib with no external hypotheses and no assumed paper steps).
   - `NBodyMeromorphic.theorem_1_masses_generic`: for every $N \ge 3$, the set of positive mass vectors failing simple nontrivial collinear spectrum lies inside a proper real algebraic subset of $\mathbb{R}^N$ (conditional only on the cited Tarski–Seidenberg projection theorem `TarskiSeidenbergQE`; no step of this paper's own proof is assumed).
   - `NBodyMeromorphic.theorem_1_main_centered` and `NBodyMeromorphic.theorem_1_main_full`: whenever some ordering of the positive masses has simple nontrivial collinear spectrum, every single-valued meromorphic first integral on $D \times \mathcal{X}$ (centered frame) or $D \times \mathcal{X}_{\mathrm{full}}$ (full frame) is the pullback of a meromorphic function of the classical integrals—entire when the integral is holomorphic and rational when the integral is rational (conditional on `AnalyticODEAndMonodromyBridge` and `SubmersionDescentBridge`, which assume the analytic/ODE/symplectic/submersion steps of this paper's own proof listed below).
2. **Theorem 7.1 (`thm:time`, Section 7):**
   - `NBodyMeromorphic.theorem_2_time_centered` and `NBodyMeromorphic.theorem_2_time_full`: elimination of explicit complex time ($\partial_\tau F = 0$) in the centered frame and differential dependence on the classical integrals in both frames (conditional on `AnalyticODEAndMonodromyBridge`).
3. **Theorem 8.1 (`thm:descent`, Section 8, forward direction):**
   - `NBodyMeromorphic.theorem_3_descent_centered` and `NBodyMeromorphic.theorem_3_descent_full`: global meromorphic, entire, and rational descent from differential dependence over connected punctured nondegenerate quadric velocity fibers in both frames (conditional on `SubmersionDescentBridge`; the converse direction of Theorem 8.1 is omitted).

The formalization does not claim results for real-only phase space, restricted position domains, spatial dimensions $d \ge 4$, or exceptional mass vectors for $N \ge 6$.

## What Is Proved Directly in Lean vs. What Is Assumed

The 8 main theorems and 17 key structural theorems depend solely on Lean's standard axioms (verified by `PrintAxioms.lean`). There are zero `sorry` stubs in the proof library and zero custom `axiom` declarations anywhere in the repository.

### 1. Proved directly in Lean (pure Mathlib, zero external hypotheses)

- **Section 2 (`Proofs/CollinearMinimizer.lean`):** existence and uniqueness of the ordered collinear minimizer, Euler–Lagrange equations, self-adjointness of the collinear Hessian, and $\lambda_j > 1$ for every nontrivial eigenvalue.
- **Section 6.1 (`Proofs/MassSpectrumLowN.lean`):** exact spectral resolution and second divided-difference proof that every positive mass vector has simple nontrivial collinear spectrum for $N = 3, 4, 5$ (`simple_spectrum_low_N`, wrapped as `theorem_1_masses_low_N` in `Paper/Statements.lean`).
- **Section 6.2 (`Proofs/MassSpectrumGeneric.lean`):** inductive exterior-body positive-mass witness for every $N \ge 3$ (`exists_positive_mass_simple_spectrum`), implicit-function real-analyticity of the minimizer and spectral discriminant, and empty-interior semialgebraic closure (`semialgebraic_empty_interior_subset_proper_algebraic`).
- **Sections 3.2 and 4 (`Proofs/PeriodVariation.lean`):** circular planar characteristic polynomial roots, five auxiliary algebraic identities for the Section 4 secular calculation (`kappaReal_secular_identity`), and strict positivity of the explicit formula $\kappa(\lambda) > 0$ (`kappaReal_pos`).
- **Sections 5.1 and 5.2 (`Proofs/AlternatingTensor.lean`):** non-existence of nonzero bounded-support solutions to the planar ($|j| \le 2$) and vertical ($|j| \le 1$) Laurent recurrences, and the algebraic identities $C^2 = s I$ ($s > 0$) for the apoapsis tensor `apoapsisC`.
- **Section 5.3 (`Proofs/MonodromyLieAlgebra.lean`):** two traceless nilpotents without a common kernel generate $\mathfrak{sl}_2(\mathbb{C})$, Goursat subdirect product classification for products of simple Lie algebras, strict monotonicity of circular hyperbolic and radial-limit trace formulas, and same-$\lambda$ frequency separation ($\kappa_V > 0$, and $\kappa_E > 0$ when $\omega > 3/2$).
- **Section 7 pure algebra and number theory (`Proofs/TimeElimination.lean`):** `zero_increment_ideal_eq_top` (an ideal of a perfect Lie algebra generated by four elements containing $X_1, X_2, [X_3, X_4]$ equals the whole algebra), `two_period_ratio_bounds`, and `two_period_bounded_partial_sums` (bounded partial sums for two incommensurable periods).
- **Section 8 pure geometry and algebra (`Proofs/GlobalDescent.lean`):** nonemptiness of $\mathcal{Q}_0 = \mathrm{nondegPosSet}\ m$, nonemptiness and connectedness (`IsPreconnected`) of punctured nondegenerate quadric velocity fibers of rank $\ge 3$, open-map connected-fiber connectedness, existence of an isotropic dual vector in $\ker B_q$, the isotropic polynomial section identity, and the explicit full-frame polynomial base change between $(H_{\mathrm{rel}}, L_{\mathrm{rel}}, \mathcal{P}, A)$ and $(H, L, \mathcal{P}, A)$.

### 2. Conditional deductions proved in Lean (given the typed external hypotheses below)

- **Section 6.2 (`Proofs/MassSpectrumGeneric.lean`, given `TarskiSeidenbergQE`):** `generic_mass_simple_spectrum` (wrapped as `theorem_1_masses_generic` in `Paper/Statements.lean`) places the bad mass set inside a proper real algebraic subset of $\mathbb{R}^N$.
- **Section 7 (`Proofs/TimeElimination.lean`, given `AnalyticODEAndMonodromyBridge`):** proves $\mathfrak{a}(e_*) = \bigoplus \mathfrak{sl}_2(\mathbb{C})$ at a non-exceptional eccentricity $e_* \in (0, 1)$ with nonzero trace derivative, deduces $\mathfrak{n}(e_*) = \mathfrak{a}(e_*)$ from the three assumed generator memberships, applies Schur's lemma to `B_diff_commutes` to get $B(\tau + P) = B(\tau)$, takes the trace of `intertwine` (cancelling $T B$ and $B T$ by trace commutativity, then dividing out $\operatorname{tr}(T') \ne 0$ and $2c/K \ne 0$) to get $c\,\partial_\tau F_0 - 2h\,\partial_\theta F_0 = 0$, integrates along characteristics to obtain the second period $Q_* = -\pi c / h$, applies `two_period_bounded_partial_sums` to yield $\partial_\tau F_0 = \partial_\theta F_0 = 0$, and proves the full-frame Galilean lift from the centered theorem.
- **Section 8 (`Proofs/GlobalDescent.lean`, given `SubmersionDescentBridge`):** proves rationality descent in both frames (using `phasePoly_ne_zero_on_nondegPos_*`, the descended `G`, isotropic polynomial sections, and clopen identity continuation) and composes with the full-frame polynomial base change to obtain `thm_3_descent_centered` and `thm_3_descent_full` (wrapped as `theorem_3_descent_centered` and `theorem_3_descent_full` in `Paper/Statements.lean`).

### 3. Cited literature hypothesis (no step of this paper's own proof assumed)

- **`TarskiSeidenbergQE`** (used only in `theorem_1_masses_generic`): the Tarski–Seidenberg projection theorem (Bochnak–Coste–Roy, *Real Algebraic Geometry*, Theorem 2.2.1) stating that the coordinate projection of a basic semialgebraic subset of $\mathbb{R}^{n+k}$ is a finite union of basic semialgebraic sets in $\mathbb{R}^n$.

### 4. Assumed steps of this paper's own proof and analytic infrastructure

The following two typed `Prop` structures in `NBodyMeromorphic/Defs/Basic.lean` are not proved in this formalization; they package standard analytic/ODE/symplectic/SCV literature inputs together with explicit steps of this paper's own proof:

- **`AnalyticODEAndMonodromyBridge`** (used in `theorem_2_time_centered`, `theorem_2_time_full`, `theorem_1_main_centered`, `theorem_1_main_full`):
  1. `monodromy_family` (`VariationalMonodromyFamily.logM`, `logM_nilp`, `logM_nonzero`): assumes the paper's §§2, 3, 5.1–5.2 deductions that the collinear variational equations decouple into invariant $\mathfrak{sl}_2(\mathbb{C})$ planes $H_\lambda, E_\lambda, V_\lambda$ (including $Y' = MY + YM^t$ and monodromy commutation) on which the four puncture monodromy logarithms are nilpotent and not all zero.
  2. `VariationalMonodromyFamily.common_ker_implies_laurent`: assumes the paper's §§3.2 and 5.1 rotating-frame derivation, support bounds $|j| \le 2$ and $|j| \le 1$ from the puncture residues, and resulting planar and vertical Laurent recurrences.
  3. `VariationalMonodromyFamily.{zeroIncIdeal, zeroInc_mem0, zeroInc_mem1, zeroInc_mem23}`: assumes the paper's §7 proofs that loops $0, 1$ have zero time increment, that their conjugate span $\mathfrak{n}$ is an ideal of $\mathfrak{a}$, and that the sphere relation forces $[\log M_2, \log M_3] \in \mathfrak{n}$.
  4. `VariationalMonodromyFamily.{trReal_H, trReal_E, trReal_V}`: assumes the paper's §§3.2, 4, 5.2, and 5.3 derivations identifying $\sigma, \omega, \nu$ with $H_\lambda, E_\lambda, V_\lambda$ and computing the local $O(e^2)$ Floquet exponent shifts `kappaReal`, `kappaPlanar`, and `kappaVert` near $e = 0$ (together with real-analyticity `trReal_analytic` of the invariant-plane traces on $(-1, 1)$ and trace equality `linked_traces_eq` for linked $\mathfrak{sl}_2(\mathbb{C})$ factors).
  5. `VariationalMonodromyFamily.trRad_tendsto`: assumes the paper's §§3.1, 5.2, and 5.3 radial-limit reduction, $c \to 0$ limit of $C$, and explicit limiting trace formula $-2\cos(\pi\sqrt{9 - 8\lambda})$ on $E_\lambda$ and $V_\lambda$.
  6. `apoapsis_section` (`ApoapsisSectionReturn` fields `K..F₀_periodic_P`): assumes the paper's §§2 and 7 constructions of the extended symplectic apoapsis section, Kepler scaling into $D$ (`hR_big`), the proof that the leading normal term $F_0$ has degree $0$ in $y$ and is $P(h)$-periodic, and pole-free differentiability of $F_0$ in $(\theta, \tau)$ on the section patch.
  7. `ApoapsisSectionReturn.B_diff_commutes` (with `B`, `B_trace`, `trace_T'_eq`, `trace_T'_cont`): assumes the paper's §7 derivation of eq. (7.2), polynomiality of $F_2$ in $y$, and $\mathfrak{n}$-invariance of $B(\tau + P) - B(\tau)$.
  8. `ApoapsisSectionReturn.intertwine`: assumes the paper's §7 symplectic intertwining identity and PDE coefficient derivation $(2c^2/K)\,\partial_\tau F_0 - (4hc/K)\,\partial_\theta F_0$ (with matrix dependence $T(e^2)$).
  9. `ApoapsisSectionReturn.local_factorization_and_identity`: assumes the paper's §7 final step (bivector rank and local factorization of $F_0$, section formula for $L$, subtraction of $\Phi(H, L)$, killing of all positive-degree normal terms, and global continuation to `DifferentialDepCentered F`), with no field in `ApoapsisSectionReturn` linking `F₀` directly to `F`.
  10. `full_meromorphic_slice_dense`: assumes generic-fiber restriction of meromorphic functions along Galilean slices of the product $D \times \mathcal{X}_{\mathrm{full}}$.
- **`SubmersionDescentBridge`** (used in `theorem_3_descent_centered`, `theorem_3_descent_full`, `theorem_1_main_centered`, `theorem_1_main_full`):
  1. `nondegPos_connected`: assumes the paper's §1.1 distance-cover connectedness via sign-flip loops combined with preservation of connectedness upon removing the proper complex analytic hypersurface $\{\det(B_q B_q^*) = 0\}$.
  2. `phasePoly_ne_zero_on_nondegPos_centered` and `phasePoly_ne_zero_on_nondegPos_full`: combines that same §1.1 connectedness with the complex identity theorem to produce a regular point over `nondegPosSet m` where a nontrivial phase-space polynomial is nonzero.
  3. `centered_submersion_descent` and `full_submersion_descent_rel`: assumes the paper's §8 orthogonal velocity decomposition, verification that $(H, L)$ (and $(H_{\mathrm{rel}}, L_{\mathrm{rel}}, \mathcal{P}, A)$) is a surjective holomorphic submersion onto the whole base with connected total fibers, deduction of vanishing vertical derivatives from `DifferentialDepCentered`/`DifferentialDepFull`, meromorphic and entire descent, and global extension from the nondegenerate open locus to all of $D \times \mathcal{X}$ / $D \times \mathcal{X}_{\mathrm{full}}$.

## Repository Layout

- `NBodyMeromorphic/Defs/Basic.lean`: core phase spaces, classical integrals, collinear potential/Hessian, Lie algebras, and the three typed external interfaces.
- `NBodyMeromorphic/Proofs/Witnesses.lean`: concrete non-vacuous 3-body witnesses (`witness3BodyPos_mem_nondegPosSet`, `witness_properRealAlgebraicSubset`).
- `NBodyMeromorphic/Proofs/CollinearMinimizer.lean`: Section 2 collinear central configuration existence, uniqueness, Euler–Lagrange equations, and eigenvalue lower bound $\lambda > 1$.
- `NBodyMeromorphic/Proofs/PeriodVariation.lean`: Sections 3.2 and 4 planar characteristic roots and $\kappa(\lambda) > 0$.
- `NBodyMeromorphic/Proofs/AlternatingTensor.lean`: Sections 5.1 and 5.2 planar/vertical Laurent recurrence non-existence and alternating-tensor splitting $C^2 = s I$.
- `NBodyMeromorphic/Proofs/MonodromyLieAlgebra.lean`: Section 5.3 $\mathfrak{sl}_2(\mathbb{C})$ generation, subdirect product classification, and trace/frequency separation.
- `NBodyMeromorphic/Proofs/MassSpectrumLowN.lean`: Section 6.1 simple nontrivial spectrum for all positive masses when $N \in \{3, 4, 5\}$.
- `NBodyMeromorphic/Proofs/MassSpectrumGeneric.lean`: Section 6.2 inductive exterior-body witness for every $N \ge 3$ and generic mass simplicity outside a proper real algebraic set.
- `NBodyMeromorphic/Proofs/TimeElimination.lean`: Section 7 Theorem 7.1 (`thm:time`) in centered and full frames.
- `NBodyMeromorphic/Proofs/GlobalDescent.lean`: Section 8 forward direction of Theorem 8.1 (`thm:descent`) in centered and full frames.
- `NBodyMeromorphic/Paper/Statements.lean`: public statement surface for Theorems 1.1, 7.1, and the forward direction of Theorem 8.1.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`: standalone statement file and comparator configuration for the 8 main declarations.
- `PrintAxioms.lean`: axiom check for all 8 main theorems and 17 key structural theorems.
- `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, `scripts/check.sh`: claim map, reader's guide, and verification script.

## Verification

Run from this directory (Lean `v4.37.1`):

```bash
./scripts/check.sh
```

This builds `NBodyMeromorphic`, `Solution`, `RegistryChallenge`, and `RegistrySolution`, scans the proof library for forbidden tokens, and checks `PrintAxioms.lean` against `comparator.json`.

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See `LICENSE`.
