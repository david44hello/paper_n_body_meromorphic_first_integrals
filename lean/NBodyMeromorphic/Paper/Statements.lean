-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NBodyMeromorphic.Defs.Basic
import NBodyMeromorphic.Proofs.Witnesses
import NBodyMeromorphic.Proofs.CollinearMinimizer
import NBodyMeromorphic.Proofs.MassSpectrumLowN
import NBodyMeromorphic.Proofs.MassSpectrumGeneric
import NBodyMeromorphic.Proofs.PeriodVariation
import NBodyMeromorphic.Proofs.AlternatingTensor
import NBodyMeromorphic.Proofs.MonodromyLieAlgebra
import NBodyMeromorphic.Proofs.TimeElimination
import NBodyMeromorphic.Proofs.GlobalDescent

@[expose] public section

/-!
# Main Statements: Meromorphic First Integrals of the Newtonian N-Body Problem

Assembles all three main theorems of the paper:
- **Theorem 1.1 (`main`, §1):** Mass simplicity for all positive masses when `3 ≤ N ≤ 5` and
  outside a proper real algebraic subset of `ℝ^N` for every `N ≥ 3`; global classification of
  single-valued meromorphic / holomorphic / rational first integrals in both the centered frame
  and the full frame.
- **Theorem 7.1 (`thm:time`, §7):** Explicit complex-time elimination (`∂_τ F = 0`) and
  differential dependence on the classical integrals (centered and full frame).
- **Theorem 8.1 (`thm:descent`, §8):** Global meromorphic, entire, and rational descent over
  connected punctured nondegenerate quadric velocity fibers (centered and full frame).
-/

noncomputable section

open scoped BigOperators Matrix

namespace NBodyMeromorphic

/-! ## Theorem 1.1 (`main`, §1) — Mass Assertions -/

/-- Theorem 1.1 (mass part, `3 ≤ N ≤ 5`): every positive mass list for 3, 4, or 5 bodies has
    simple nontrivial collinear spectrum. Pure Mathlib — zero external hypotheses. -/
theorem theorem_1_masses_low_N {N : ℕ} (hN3 : 3 ≤ N) (hN5 : N ≤ 5)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) :
    HasSimpleCollinearOrdering m :=
  simple_spectrum_low_N hN3 hN5 hm

/-- Theorem 1.1 (mass part, generic `N ≥ 3`): for every `N ≥ 3`, the set of positive masses
    failing simple nontrivial collinear spectrum lies in a proper real algebraic subset of `ℝ^N`
    (given Tarski–Seidenberg quantifier elimination). -/
theorem theorem_1_masses_generic (N : ℕ) (hN : 3 ≤ N) (hTS : TarskiSeidenbergQE) :
    ProperRealAlgebraicSubset N
      {m : Fin N → ℝ | (∀ i, 0 < m i) ∧ ¬ HasSimpleCollinearOrdering m} :=
  generic_mass_simple_spectrum N hN hTS

/-! ## Theorem 1.1 (`main`, §1) — Global Classification of First Integrals -/

/-- Theorem 1.1 (`main`, centered frame): for `N ≥ 3`, `d ∈ {2, 3}`, positive masses `m` with
    simple nontrivial collinear spectrum, and any nonempty connected open `D ⊆ ℂ`, every
    single-valued meromorphic first integral `F` on `D × 𝒳` is the pullback by `(H, L)` of a
    meromorphic function `G` on `ℂ^{1 + C(d, 2)}`, entire when `F` is holomorphic and rational
    when `F` is rational. -/
theorem theorem_1_main_centered {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hspec : HasSimpleCollinearOrdering m)
    {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsPreconnected D) (hD_ne : D.Nonempty)
    (hODE : AnalyticODEAndMonodromyBridge N d m D)
    (hDesc : SubmersionDescentBridge N d m D)
    (F : CenteredMeroFun N d m D) (hF : IsFirstIntegralCentered F) :
    ∃ G : BaseMeroFun (CenteredBase d),
      IsPullbackCentered F G ∧
      (IsHolomorphicCentered F → IsEntireBase G) ∧
      (IsRationalCentered F → IsRationalCenteredBase G) :=
  thm_3_descent_centered hN hd hm hD_open hD_conn hD_ne hDesc F
    (thm_2_time_centered hN hd hm hspec hD_open hD_conn hD_ne hODE F hF)

/-- Theorem 1.1 (`main`, full frame): the same global classification in the full frame using
    `(H_full, L_full, 𝒫, A)`. -/
theorem theorem_1_main_full {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hspec : HasSimpleCollinearOrdering m)
    {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsPreconnected D) (hD_ne : D.Nonempty)
    (hODE : AnalyticODEAndMonodromyBridge N d m D)
    (hDesc : SubmersionDescentBridge N d m D)
    (F : FullMeroFun N d D) (hF : IsFirstIntegralFull m F) :
    ∃ G : BaseMeroFun (FullBase d),
      IsPullbackFull m F G ∧
      (IsHolomorphicFull F → IsEntireBase G) ∧
      (IsRationalFull F → IsRationalFullBase G) :=
  thm_3_descent_full hN hd hm hD_open hD_conn hD_ne hDesc F
    (thm_2_time_full hN hd hm hspec hD_open hD_conn hD_ne hODE F hF)

/-! ## Theorem 7.1 (`thm:time`, §7) -/

/-- Theorem 7.1 (`thm:time`, centered frame): `∂_τ F = 0` and `dF ∧ dH ∧ ⋀_{a < b} dL_{ab} = 0`. -/
theorem theorem_2_time_centered {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hspec : HasSimpleCollinearOrdering m)
    {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsPreconnected D) (hD_ne : D.Nonempty)
    (hODE : AnalyticODEAndMonodromyBridge N d m D)
    (F : CenteredMeroFun N d m D) (hF : IsFirstIntegralCentered F) :
    DifferentialDepCentered F :=
  thm_2_time_centered hN hd hm hspec hD_open hD_conn hD_ne hODE F hF

/-- Theorem 7.1 (`thm:time`, full frame): differential dependence on `(H_full, L_full, 𝒫, A)`. -/
theorem theorem_2_time_full {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hspec : HasSimpleCollinearOrdering m)
    {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsPreconnected D) (hD_ne : D.Nonempty)
    (hODE : AnalyticODEAndMonodromyBridge N d m D)
    (F : FullMeroFun N d D) (hF : IsFirstIntegralFull m F) :
    DifferentialDepFull m F :=
  thm_2_time_full hN hd hm hspec hD_open hD_conn hD_ne hODE F hF

/-! ## Theorem 8.1 (`thm:descent`, §8) -/

/-- Theorem 8.1 (`thm:descent`, centered frame): global meromorphic, entire, and rational descent
    from `DifferentialDepCentered F`. -/
theorem theorem_3_descent_centered {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsPreconnected D) (hD_ne : D.Nonempty)
    (hDesc : SubmersionDescentBridge N d m D)
    (F : CenteredMeroFun N d m D) (hdiff : DifferentialDepCentered F) :
    ∃ G : BaseMeroFun (CenteredBase d),
      IsPullbackCentered F G ∧
      (IsHolomorphicCentered F → IsEntireBase G) ∧
      (IsRationalCentered F → IsRationalCenteredBase G) :=
  thm_3_descent_centered hN hd hm hD_open hD_conn hD_ne hDesc F hdiff

/-- Theorem 8.1 (`thm:descent`, full frame): global meromorphic, entire, and rational descent
    from `DifferentialDepFull m F`. -/
theorem theorem_3_descent_full {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsPreconnected D) (hD_ne : D.Nonempty)
    (hDesc : SubmersionDescentBridge N d m D)
    (F : FullMeroFun N d D) (hdiff : DifferentialDepFull m F) :
    ∃ G : BaseMeroFun (FullBase d),
      IsPullbackFull m F G ∧
      (IsHolomorphicFull F → IsEntireBase G) ∧
      (IsRationalFull F → IsRationalFullBase G) :=
  thm_3_descent_full hN hd hm hD_open hD_conn hD_ne hDesc F hdiff

end NBodyMeromorphic
