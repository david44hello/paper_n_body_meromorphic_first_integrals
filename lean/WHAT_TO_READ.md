# What to Read

Comments in the Lean files are short summaries. What is proved is the Lean statement itself.

Theorem numbers as in version 1 of the paper.

## Start Here

1. **Main theorem statements:** `NBodyMeromorphic/Paper/Statements.lean` (8 public theorems covering Theorem 1.1, Theorem 7.1, and the forward direction of Theorem 8.1 in both centered and full frames).
2. **Core definitions and typed external hypotheses:** `NBodyMeromorphic/Defs/Basic.lean` (complex phase spaces `FullPhaseSpace` and `CenteredPhaseSpace`, classical integrals `energyH`, `angMomL`, `totalMomentum`, `centerAtZero`, collinear potential/Hessian, and the three typed `Prop` structures `TarskiSeidenbergQE`, `AnalyticODEAndMonodromyBridge`, and `SubmersionDescentBridge`).
3. **Standalone comparator statement file:** `RegistryChallenge.lean` and `comparator.json` (matching the 8 theorem signatures in `Statements.lean` with `RegistrySolution.lean`).
4. **Axiom report:** `PrintAxioms.lean` (verifies that all 8 main theorems and 17 key structural theorems depend only on Lean's standard axioms).
5. **Non-vacuity witnesses:** `NBodyMeromorphic/Proofs/Witnesses.lean` (`witness3BodyPos_mem_nondegPosSet` constructs an explicit equal-mass 3-body configuration in $\mathbb{C}^2$ with rational mutual distances $(5, 5, 6)$ and $\det(B_q B_q^*) \ne 0$; `witness_properRealAlgebraicSubset` witnesses a proper real algebraic subset of $\mathbb{R}^3$).

## What Is Proved Directly in Lean vs. What Is Assumed

- **Pure Mathlib (zero external hypotheses and zero assumed steps of this paper's own proof):**
  - Section 2 (`Proofs/CollinearMinimizer.lean`): unique ordered collinear minimizer, Euler–Lagrange equations, self-adjointness, and nontrivial eigenvalues $\lambda > 1$.
  - Section 6.1 (`Proofs/MassSpectrumLowN.lean`): simple nontrivial collinear spectrum for all positive masses when $N \in \{3, 4, 5\}$ (`simple_spectrum_low_N`, wrapped as `theorem_1_masses_low_N` in `Paper/Statements.lean`).
  - Section 6.2 (`Proofs/MassSpectrumGeneric.lean`): inductive exterior-body positive-mass witness for every $N \ge 3$ (`exists_positive_mass_simple_spectrum`), implicit-function analyticity of the minimizer and discriminant, and empty-interior semialgebraic closure.
  - Sections 3.2 and 4 (`Proofs/PeriodVariation.lean`): planar characteristic roots, five auxiliary algebraic identities for the Section 4 secular calculation (`kappaReal_secular_identity`), and $\kappa(\lambda) > 0$ (`kappaReal_pos`).
  - Sections 5.1 and 5.2 (`Proofs/AlternatingTensor.lean`): non-existence of bounded-support planar/vertical Laurent recurrence solutions and $C^2 = s I$ ($s > 0$) for `apoapsisC`.
  - Section 5.3 (`Proofs/MonodromyLieAlgebra.lean`): two nilpotents without a common kernel generate $\mathfrak{sl}_2(\mathbb{C})$, subdirect product classification of simple Lie algebras, circular/radial trace monotonicity, and same-$\lambda$ frequency separation ($\kappa_V > 0$, and $\kappa_E > 0$ when $\omega > 3/2$).
  - Section 7 pure algebra and number theory (`Proofs/TimeElimination.lean`): `zero_increment_ideal_eq_top`, `two_period_ratio_bounds`, and `two_period_bounded_partial_sums`.
  - Section 8 pure geometry and algebra (`Proofs/GlobalDescent.lean`): nonemptiness of $\mathcal{Q}_0$, nonemptiness and connectedness (`IsPreconnected`) of punctured quadric velocity fibers, existence of an isotropic dual vector in $\ker B_q$, isotropic polynomial section identity, and full-frame polynomial base change.
- **Conditional deductions proved in Lean (given the typed bridges below):**
  - Section 6.2 (`Proofs/MassSpectrumGeneric.lean`, given `TarskiSeidenbergQE`): `generic_mass_simple_spectrum` (wrapped as `theorem_1_masses_generic` in `Paper/Statements.lean`).
  - Section 7 (`Proofs/TimeElimination.lean`, given `AnalyticODEAndMonodromyBridge`): $\mathfrak{a}(e_*) = \bigoplus \mathfrak{sl}_2(\mathbb{C})$, $\mathfrak{n}(e_*) = \mathfrak{a}(e_*)$ from the three assumed generator memberships, Schur's lemma giving $B(\tau + P) = B(\tau)$ from `B_diff_commutes`, taking the trace of `intertwine` (cancelling $T B$ and $B T$ by trace commutativity, then dividing out $\operatorname{tr}(T') \ne 0$ and $2c/K \ne 0$) to get $c\,\partial_\tau F_0 - 2h\,\partial_\theta F_0 = 0$, second period $Q_* = -\pi c / h$, irrational bounded partial sums yielding $\partial_\tau F_0 = \partial_\theta F_0 = 0$, and the full-frame Galilean lift.
  - Section 8 (`Proofs/GlobalDescent.lean`, given `SubmersionDescentBridge` for `nondegPos_connected`, `phasePoly_ne_zero_*`, and meromorphic/entire descent): rationality descent via isotropic polynomial sections and clopen identity continuation, plus composition with the full-frame polynomial base change (`thm_3_descent_centered` and `thm_3_descent_full`, wrapped as `theorem_3_descent_centered` and `theorem_3_descent_full` in `Paper/Statements.lean`).
- **Cited literature hypothesis (zero steps of this paper's own proof assumed):**
  - `TarskiSeidenbergQE` (used only in `theorem_1_masses_generic`): Tarski–Seidenberg semialgebraic coordinate projection (Bochnak–Coste–Roy, Theorem 2.2.1).
- **Assumed steps of this paper's own proof + analytic/ODE/symplectic/SCV infrastructure (zero custom axioms):**
  - `AnalyticODEAndMonodromyBridge` (used in Theorems 7.1 and 1.1): assumes the paper's §§2–5.3 variational decoupling, unipotence and nonvanishing of puncture logarithms (`logM`, `logM_nilp`, `logM_nonzero`), rotating-frame Laurent recurrence reduction (`common_ker_implies_laurent`), §7 zero-increment ideal membership and sphere relation (`zeroIncIdeal`, `zeroInc_mem0/1/23`), local $O(e^2)$ Floquet expansion coefficients (`trReal_H/E/V`), radial-limit trace formula (`trRad_tendsto`), extended symplectic apoapsis section, Kepler scaling into $D$, leading degree-0 term $F_0$ with $P$-periodicity and pole-free differentiability (`apoapsis_section`), eq. (7.2) polynomiality of $F_2$ and $\mathfrak{n}$-invariance (`B_diff_commutes`), symplectic intertwining with matrix dependence $T(e^2)$ and PDE coefficients (`intertwine`), and final §7 local factorization, subtraction, and global continuation (`local_factorization_and_identity`, with no field tying $F_0$ directly to $F$), together with `linked_traces_eq`, `trReal_analytic`, and `full_meromorphic_slice_dense`.
  - `SubmersionDescentBridge` (used in the forward direction of Theorem 8.1 and Theorem 1.1): assumes the §1.1 distance-cover connectedness combined with analytic-hypersurface removal (`nondegPos_connected`), polynomial nonvanishing on `nondegPosSet` (`phasePoly_ne_zero_*`), and the §8 orthogonal velocity decomposition, surjective holomorphic submersion verification, meromorphic/entire descent, and global extension (`centered_submersion_descent`, `full_submersion_descent_rel`).

See `CLAIM_MAP.tsv` for the full claim-by-claim index.
