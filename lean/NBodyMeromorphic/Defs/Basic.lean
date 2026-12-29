-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

/-!
# Core Definitions for Meromorphic First Integrals of the Newtonian N-Body Problem

*Meromorphic first integrals of the Newtonian N-body problem in space and in the plane.*

All definitions used in the main theorems and statements live in this single file so that
comparator checks and independent statement readings have one unified trust surface.
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate Topology

namespace NBodyMeromorphic

/-! ## Section 1: Masses, Collinear Central Configurations, and Spectrum (§§2, 6) -/

/-- Total mass `M₀ = ∑ i, m i`. -/
def totalMass {N : ℕ} (m : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, m i

/-- Mass-weighted inner product `⟨u, v⟩_m = ∑ i, m i * u i * v i` on `ℝ^N`. -/
def massInner {N : ℕ} (m u v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, m i * u i * v i

/-- Collinear central-configuration potential on ordered positions `x₁ < ⋯ < x_N`:
    `V(x) = (1/2) ∑ m_i x_i² + ∑_{i < j} m_i m_j / (x_j - x_i)`. -/
def collinearPotential {N : ℕ} (m x : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin N, m i * (x i) ^ 2) +
    ∑ i : Fin N, ∑ j : Fin N, if i < j then m i * m j / (x j - x i) else 0

/-- `x` is the ordered minimizer of `collinearPotential m` on `{x : Fin N → ℝ | StrictMono x}`. -/
def IsOrderedMinimizer {N : ℕ} (m x : Fin N → ℝ) : Prop :=
  StrictMono x ∧ ∀ y : Fin N → ℝ, StrictMono y → collinearPotential m x ≤ collinearPotential m y

/-- Wintner / collinear Hessian operator `A` acting on `ℝ^N` by
    `(A u)_i = ∑_{j ≠ i} m_j (u_i - u_j) / |x_i - x_j|³`. -/
def collinearMatrix {N : ℕ} (m x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if i = j then
      ∑ k : Fin N, if k ≠ i then m k / |x i - x k| ^ 3 else 0
    else
      -(m j / |x i - x j| ^ 3)

/-- Mass-symmetrized matrix `D^{1/2} A D^{-1/2}` (real symmetric when `m > 0`). -/
def massSymMatrix {N : ℕ} (m x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    Real.sqrt (m i) * collinearMatrix m x i j / Real.sqrt (m j)

/-- Simple nontrivial collinear spectrum for the fixed ordering `(m, x)` (§2):
    `x` is the ordered minimizer of `collinearPotential m`, and the `N - 2` eigenvalues
    `λ₁, ..., λ_{N-2}` of `collinearMatrix m x` on `{1, x}⊥` (in `massInner m`) are
    pairwise distinct. -/
def HasSimpleNontrivialSpectrum {N : ℕ} (m x : Fin N → ℝ) : Prop :=
  IsOrderedMinimizer m x ∧
    ∃ (lam : Fin (N - 2) → ℝ) (e : Fin (N - 2) → Fin N → ℝ),
      Function.Injective lam ∧
      (∀ a : Fin (N - 2), (collinearMatrix m x).mulVec (e a) = lam a • e a) ∧
      (∀ a : Fin (N - 2),
        massInner m (fun _ => 1) (e a) = 0 ∧ massInner m x (e a) = 0) ∧
      (∀ a b : Fin (N - 2), massInner m (e a) (e b) = if a = b then 1 else 0)

/-- Some ordering of the positive masses `m` has simple nontrivial collinear spectrum (§1). -/
def HasSimpleCollinearOrdering {N : ℕ} (m : Fin N → ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), HasSimpleNontrivialSpectrum (m ∘ σ) x

/-- A subset `S ⊆ ℝ^N` lies in a proper real algebraic subset if some nonzero real
    multivariate polynomial vanishes on all of `S`. -/
def ProperRealAlgebraicSubset (N : ℕ) (S : Set (Fin N → ℝ)) : Prop :=
  ∃ P : MvPolynomial (Fin N) ℝ, P ≠ 0 ∧ ∀ m ∈ S, MvPolynomial.eval m P = 0

/-- Basic semialgebraic set defined by finitely many polynomial equations and strict
    polynomial inequalities. -/
structure BasicSemialg (n : ℕ) where
  eqs : List (MvPolynomial (Fin n) ℝ)
  pos : List (MvPolynomial (Fin n) ℝ)

/-- The subset of `ℝ^n` cut out by a `BasicSemialg`. -/
def BasicSemialg.toSet {n : ℕ} (B : BasicSemialg n) : Set (Fin n → ℝ) :=
  {x | (∀ p ∈ B.eqs, MvPolynomial.eval x p = 0) ∧ (∀ q ∈ B.pos, 0 < MvPolynomial.eval x q)}

/-- A subset of `ℝ^n` is semialgebraic if it is a finite union of basic semialgebraic sets. -/
def IsSemialgebraic {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ Bs : List (BasicSemialg n), S = ⋃ B ∈ Bs, B.toSet

/-- Standard textbook input (Bochnak–Coste–Roy, *Real Algebraic Geometry*, Theorem 2.2.1):
    Tarski–Seidenberg real quantifier elimination — the coordinate projection of a
    semialgebraic subset of `ℝ^(n + k)` onto `ℝ^n` is semialgebraic. -/
def TarskiSeidenbergQE : Prop :=
  ∀ (n k : ℕ) (S : Set (Fin (n + k) → ℝ)),
    IsSemialgebraic S →
    IsSemialgebraic {x : Fin n → ℝ | ∃ y : Fin k → ℝ, Fin.append x y ∈ S}

/-! ## Section 2: Complex Phase Spaces, Classical Integrals, and Meromorphic Functions (§§1, 7, 8) -/

/-- Bilinear (non-Hermitian) dot product on `ℂ^d`: `u · v = ∑_k u_k v_k`. -/
def cdot {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ k : Fin d, u k * v k

/-- Component `(a, b)` of the bivector `u ∧ v`: `u_a v_b - u_b v_a`. -/
def wedgeComp {d : ℕ} (u v : Fin d → ℂ) (a b : Fin d) : ℂ :=
  u a * v b - u b * v a

/-- Ordered pairs `a < b` in `Fin d`, indexing the `C(d, 2)` components of angular momentum
    (`1` component for `d = 2`, `3` components for `d = 3`). -/
abbrev BivectorIdx (d : ℕ) : Type :=
  { p : Fin d × Fin d // p.1 < p.2 }

/-- Full complex phase space with nonzero mutual distances adjoined (`r_{ij}² = (q_i - q_j)²`,
    `r_{ij} ≠ 0` for `i ≠ j`). -/
structure FullPhaseSpace (N d : ℕ) where
  q : Fin N → Fin d → ℂ
  v : Fin N → Fin d → ℂ
  r : Fin N → Fin N → ℂ
  r_diag : ∀ i, r i i = 0
  r_symm : ∀ i j, r i j = r j i
  r_ne : ∀ i j, i ≠ j → r i j ≠ 0
  r_sq : ∀ i j, (r i j) ^ 2 = cdot (fun k => q i k - q j k) (fun k => q i k - q j k)

/-- Embedding of `FullPhaseSpace N d` into ambient complex Euclidean coordinates. -/
def FullPhaseSpace.toAmbient {N d : ℕ} (x : FullPhaseSpace N d) :
    (Fin N → Fin d → ℂ) × (Fin N → Fin d → ℂ) × (Fin N → Fin N → ℂ) :=
  (x.q, x.v, x.r)

instance instTopologicalSpaceFullPhaseSpace {N d : ℕ} :
    TopologicalSpace (FullPhaseSpace N d) :=
  TopologicalSpace.induced FullPhaseSpace.toAmbient inferInstance

/-- Centered complex phase space `𝒳` (`∑ m_i q_i = 0`, `∑ m_i v_i = 0`). -/
structure CenteredPhaseSpace (N d : ℕ) (m : Fin N → ℝ) extends FullPhaseSpace N d where
  cm_q : ∀ k : Fin d, ∑ i : Fin N, (m i : ℂ) * q i k = 0
  cm_v : ∀ k : Fin d, ∑ i : Fin N, (m i : ℂ) * v i k = 0

instance instTopologicalSpaceCenteredPhaseSpace {N d : ℕ} {m : Fin N → ℝ} :
    TopologicalSpace (CenteredPhaseSpace N d m) :=
  TopologicalSpace.induced CenteredPhaseSpace.toFullPhaseSpace inferInstance

/-- Centered complex position cover (`q` and nonzero signed mutual distances `r`). -/
structure CenteredPosSpace (N d : ℕ) (m : Fin N → ℝ) where
  q : Fin N → Fin d → ℂ
  r : Fin N → Fin N → ℂ
  r_diag : ∀ i, r i i = 0
  r_symm : ∀ i j, r i j = r j i
  r_ne : ∀ i j, i ≠ j → r i j ≠ 0
  r_sq : ∀ i j, (r i j) ^ 2 = cdot (fun k => q i k - q j k) (fun k => q i k - q j k)
  cm_q : ∀ k : Fin d, ∑ i : Fin N, (m i : ℂ) * q i k = 0

/-- Embedding of `CenteredPosSpace N d m` into ambient complex coordinates. -/
def CenteredPosSpace.toAmbient {N d : ℕ} {m : Fin N → ℝ} (x : CenteredPosSpace N d m) :
    (Fin N → Fin d → ℂ) × (Fin N → Fin N → ℂ) :=
  (x.q, x.r)

instance instTopologicalSpaceCenteredPosSpace {N d : ℕ} {m : Fin N → ℝ} :
    TopologicalSpace (CenteredPosSpace N d m) :=
  TopologicalSpace.induced CenteredPosSpace.toAmbient inferInstance

/-- Classical energy `H = (1/2) ∑ m_i v_i · v_i - ∑_{i < j} m_i m_j / r_{ij}`. -/
def energyH {N d : ℕ} (m : Fin N → ℝ) (x : FullPhaseSpace N d) : ℂ :=
  (1 / 2 : ℂ) * (∑ i : Fin N, (m i : ℂ) * cdot (x.v i) (x.v i)) -
    ∑ i : Fin N, ∑ j : Fin N,
      if i < j then ((m i * m j : ℝ) : ℂ) / x.r i j else 0

/-- Classical angular momentum bivector `L_{ab} = ∑ m_i (q_i ∧ v_i)_{ab}` for `a < b`. -/
def angMomL {N d : ℕ} (m : Fin N → ℝ) (x : FullPhaseSpace N d) (p : BivectorIdx d) : ℂ :=
  ∑ i : Fin N, (m i : ℂ) * wedgeComp (x.q i) (x.v i) p.1.1 p.1.2

/-- Total linear momentum `𝒫 = ∑ m_i v_i`. -/
def totalMomentum {N d : ℕ} (m : Fin N → ℝ) (x : FullPhaseSpace N d) (k : Fin d) : ℂ :=
  ∑ i : Fin N, (m i : ℂ) * x.v i k

/-- Center of mass extrapolated to time zero `A = M₀⁻¹ ∑ m_i q_i - τ 𝒫 / M₀`. -/
def centerAtZero {N d : ℕ} (m : Fin N → ℝ) (τ : ℂ) (x : FullPhaseSpace N d) (k : Fin d) : ℂ :=
  ((totalMass m : ℂ)⁻¹) * (∑ i : Fin N, (m i : ℂ) * x.q i k) -
    τ * totalMomentum m x k / (totalMass m : ℂ)

/-- Base space `ℂ^{1 + C(d, 2)}` of centered classical integrals `(H, L)`. -/
abbrev CenteredBase (d : ℕ) : Type :=
  ℂ × (BivectorIdx d → ℂ)

/-- Base space `ℂ^{1 + C(d, 2) + 2d}` of full-frame classical integrals `(H, L, 𝒫, A)`. -/
abbrev FullBase (d : ℕ) : Type :=
  ℂ × (BivectorIdx d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)

/-- Classical integral map `(H, L)` on the centered phase space `𝒳`. -/
def centeredIntegrals {N d : ℕ} (m : Fin N → ℝ) (x : CenteredPhaseSpace N d m) :
    CenteredBase d :=
  (energyH m x.toFullPhaseSpace, angMomL m x.toFullPhaseSpace)

/-- Classical integral map `(H, L, 𝒫, A)` on the full phase space `D × 𝒳_full`. -/
def fullIntegrals {N d : ℕ} (m : Fin N → ℝ) (τ : ℂ) (x : FullPhaseSpace N d) :
    FullBase d :=
  (energyH m x, angMomL m x, totalMomentum m x, centerAtZero m τ x)

/-- Newtonian gravitational acceleration `v̇_i = -∑_{j ≠ i} m_j (q_i - q_j) / r_{ij}³`. -/
def newtonAccel {N d : ℕ} (m : Fin N → ℝ) (q : Fin N → Fin d → ℂ) (r : Fin N → Fin N → ℂ)
    (i : Fin N) (k : Fin d) : ℂ :=
  -∑ j : Fin N, if j ≠ i then (m j : ℂ) * (q i k - q j k) / (r i j) ^ 3 else 0

/-- Complex linear subspace of centered configurations `{q : Fin N → Fin d → ℂ | ∑ m_i q_i = 0}`. -/
def centeredSubspace (N d : ℕ) (m : Fin N → ℝ) : Submodule ℂ (Fin N → Fin d → ℂ) where
  carrier := {q | ∀ k : Fin d, ∑ i : Fin N, (m i : ℂ) * q i k = 0}
  add_mem' {u v} hu hv k := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu k, hv k, add_zero]
  zero_mem' k := by simp
  smul_mem' c {u} hu k := by
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i : Fin N, (m i : ℂ) * (c * u i k)
          = c * ∑ i : Fin N, (m i : ℂ) * u i k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = 0 := by rw [hu k, mul_zero]

/-- Local coordinate tangent space for `CenteredPhaseSpace N d m`. -/
abbrev CenteredTangent (N d : ℕ) (m : Fin N → ℝ) : Type :=
  centeredSubspace N d m × centeredSubspace N d m

/-- Local coordinate tangent space for `FullPhaseSpace N d`. -/
abbrev FullTangent (N d : ℕ) : Type :=
  (Fin N → Fin d → ℂ) × (Fin N → Fin d → ℂ)

/-- A local holomorphic chart on `CenteredPhaseSpace N d m` around `x₀`: a holomorphic local
    section `(q, v) ↦ (q, v, r(q))` defined on an open neighborhood `U` of `(x₀.q, x₀.v)`. -/
structure CenteredChart {N d : ℕ} {m : Fin N → ℝ} (x₀ : CenteredPhaseSpace N d m) where
  U : Set (CenteredTangent N d m)
  isOpen_U : IsOpen U
  isPreconnected_U : IsPreconnected U
  mem_U : (⟨x₀.q, x₀.cm_q⟩, ⟨x₀.v, x₀.cm_v⟩) ∈ U
  sec : CenteredTangent N d m → CenteredPhaseSpace N d m
  sec_center : sec (⟨x₀.q, x₀.cm_q⟩, ⟨x₀.v, x₀.cm_v⟩) = x₀
  sec_q : ∀ p ∈ U, (sec p).q = p.1.1
  sec_v : ∀ p ∈ U, (sec p).v = p.2.1
  sec_r_analytic : ∀ i j, AnalyticOnNhd ℂ (fun p => (sec p).r i j) U

/-- A local holomorphic chart on `FullPhaseSpace N d` around `x₀`. -/
structure FullChart {N d : ℕ} (x₀ : FullPhaseSpace N d) where
  U : Set (FullTangent N d)
  isOpen_U : IsOpen U
  isPreconnected_U : IsPreconnected U
  mem_U : (x₀.q, x₀.v) ∈ U
  sec : FullTangent N d → FullPhaseSpace N d
  sec_center : sec (x₀.q, x₀.v) = x₀
  sec_q : ∀ p ∈ U, (sec p).q = p.1
  sec_v : ∀ p ∈ U, (sec p).v = p.2
  sec_r_analytic : ∀ i j, AnalyticOnNhd ℂ (fun p => (sec p).r i j) U

/-- Single-valued meromorphic function on a finite-dimensional complex normed space `B`. -/
structure BaseMeroFun (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] where
  val : B → ℂ
  reg : Set B
  isOpen_reg : IsOpen reg
  dense_reg : Dense reg
  holo_on_reg : AnalyticOnNhd ℂ val reg
  local_quot : ∀ b₀ : B,
    ∃ (U : Set B) (f g : B → ℂ),
      IsOpen U ∧ IsPreconnected U ∧ b₀ ∈ U ∧
      AnalyticOnNhd ℂ f U ∧ AnalyticOnNhd ℂ g U ∧
      (∃ b ∈ U, g b ≠ 0) ∧
      ∀ b ∈ U, g b ≠ 0 → b ∈ reg ∧ val b = f b / g b

/-- A `BaseMeroFun` is entire if it is holomorphic everywhere (`reg = univ`). -/
def IsEntireBase {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (G : BaseMeroFun B) : Prop :=
  G.reg = Set.univ

/-- Polynomial evaluation on `CenteredBase d` via `MvPolynomial (Option (BivectorIdx d)) ℂ`. -/
def evalCenteredBasePoly {d : ℕ} (P : MvPolynomial (Option (BivectorIdx d)) ℂ)
    (b : CenteredBase d) : ℂ :=
  MvPolynomial.eval (fun idx => match idx with | none => b.1 | some p => b.2 p) P

/-- A `BaseMeroFun (CenteredBase d)` is rational if it equals a ratio of multivariate
    polynomials on its regularity locus away from the denominator zero set. -/
def IsRationalCenteredBase {d : ℕ} (G : BaseMeroFun (CenteredBase d)) : Prop :=
  ∃ (P Q : MvPolynomial (Option (BivectorIdx d)) ℂ),
    Q ≠ 0 ∧
    ∀ b ∈ G.reg, evalCenteredBasePoly Q b ≠ 0 →
      G.val b = evalCenteredBasePoly P b / evalCenteredBasePoly Q b

/-- Index type for coordinates of `FullBase d`. -/
abbrev FullBaseIdx (d : ℕ) : Type :=
  Option (BivectorIdx d ⊕ (Fin d ⊕ Fin d))

/-- Polynomial evaluation on `FullBase d`. -/
def evalFullBasePoly {d : ℕ} (P : MvPolynomial (FullBaseIdx d) ℂ) (b : FullBase d) : ℂ :=
  MvPolynomial.eval (fun idx =>
    match idx with
    | none => b.1
    | some (Sum.inl p) => b.2.1 p
    | some (Sum.inr (Sum.inl k)) => b.2.2.1 k
    | some (Sum.inr (Sum.inr k)) => b.2.2.2 k) P

/-- A `BaseMeroFun (FullBase d)` is rational if it equals a ratio of multivariate polynomials. -/
def IsRationalFullBase {d : ℕ} (G : BaseMeroFun (FullBase d)) : Prop :=
  ∃ (P Q : MvPolynomial (FullBaseIdx d) ℂ),
    Q ≠ 0 ∧
    ∀ b ∈ G.reg, evalFullBasePoly Q b ≠ 0 →
      G.val b = evalFullBasePoly P b / evalFullBasePoly Q b

/-- Single-valued meromorphic function on `D × 𝒳` (`D ⊆ ℂ` open connected time domain). -/
structure CenteredMeroFun (N d : ℕ) (m : Fin N → ℝ) (D : Set ℂ) where
  val : ℂ × CenteredPhaseSpace N d m → ℂ
  reg : Set (ℂ × CenteredPhaseSpace N d m)
  reg_sub : reg ⊆ D ×ˢ Set.univ
  isOpen_reg : IsOpen reg
  dense_reg : Dense (Subtype.val ⁻¹' reg : Set {p : ℂ × CenteredPhaseSpace N d m // p.1 ∈ D})
  holo_on_reg : ∀ (τ₀ : ℂ) (x₀ : CenteredPhaseSpace N d m), (τ₀, x₀) ∈ reg →
    ∀ (ch : CenteredChart x₀),
      AnalyticAt ℂ (fun p : ℂ × CenteredTangent N d m => val (p.1, ch.sec p.2))
        (τ₀, (⟨x₀.q, x₀.cm_q⟩, ⟨x₀.v, x₀.cm_v⟩))
  local_quot : ∀ (τ₀ : ℂ) (x₀ : CenteredPhaseSpace N d m), τ₀ ∈ D →
    ∃ (V : Set ℂ) (ch : CenteredChart x₀) (f g : ℂ × CenteredTangent N d m → ℂ),
      IsOpen V ∧ IsPreconnected V ∧ τ₀ ∈ V ∧ V ⊆ D ∧
      AnalyticOnNhd ℂ f (V ×ˢ ch.U) ∧ AnalyticOnNhd ℂ g (V ×ˢ ch.U) ∧
      (∃ p ∈ V ×ˢ ch.U, g p ≠ 0) ∧
      ∀ p ∈ V ×ˢ ch.U, g p ≠ 0 → (p.1, ch.sec p.2) ∈ reg ∧ val (p.1, ch.sec p.2) = f p / g p

/-- A centered meromorphic function is holomorphic if `reg = D × 𝒳`. -/
def IsHolomorphicCentered {N d : ℕ} {m : Fin N → ℝ} {D : Set ℂ}
    (F : CenteredMeroFun N d m D) : Prop :=
  F.reg = D ×ˢ Set.univ

/-- Ambient polynomial variable index for `(τ, q, v, r)` on `D × 𝒳_full`. -/
abbrev PhasePolyIdx (N d : ℕ) : Type :=
  Option ((Fin N × Fin d) ⊕ ((Fin N × Fin d) ⊕ (Fin N × Fin N)))

/-- Evaluate a multivariate polynomial on `(τ, x : FullPhaseSpace N d)`. -/
def evalPhasePoly {N d : ℕ} (P : MvPolynomial (PhasePolyIdx N d) ℂ)
    (τ : ℂ) (x : FullPhaseSpace N d) : ℂ :=
  MvPolynomial.eval (fun idx =>
    match idx with
    | none => τ
    | some (Sum.inl (i, k)) => x.q i k
    | some (Sum.inr (Sum.inl (i, k))) => x.v i k
    | some (Sum.inr (Sum.inr (i, j))) => x.r i j) P

/-- A centered meromorphic function is rational if it equals a ratio of polynomials in
    `(τ, q, v, r)` with denominator not identically zero on `D × 𝒳`. -/
def IsRationalCentered {N d : ℕ} {m : Fin N → ℝ} {D : Set ℂ}
    (F : CenteredMeroFun N d m D) : Prop :=
  ∃ (P Q : MvPolynomial (PhasePolyIdx N d) ℂ),
    (∃ τ ∈ D, ∃ x : CenteredPhaseSpace N d m, evalPhasePoly Q τ x.toFullPhaseSpace ≠ 0) ∧
    ∀ p ∈ F.reg, evalPhasePoly Q p.1 p.2.toFullPhaseSpace ≠ 0 →
      F.val p = evalPhasePoly P p.1 p.2.toFullPhaseSpace /
        evalPhasePoly Q p.1 p.2.toFullPhaseSpace

/-- Single-valued meromorphic function on `D × 𝒳_full`. -/
structure FullMeroFun (N d : ℕ) (D : Set ℂ) where
  val : ℂ × FullPhaseSpace N d → ℂ
  reg : Set (ℂ × FullPhaseSpace N d)
  reg_sub : reg ⊆ D ×ˢ Set.univ
  isOpen_reg : IsOpen reg
  dense_reg : Dense (Subtype.val ⁻¹' reg : Set {p : ℂ × FullPhaseSpace N d // p.1 ∈ D})
  holo_on_reg : ∀ (τ₀ : ℂ) (x₀ : FullPhaseSpace N d), (τ₀, x₀) ∈ reg →
    ∀ (ch : FullChart x₀),
      AnalyticAt ℂ (fun p : ℂ × FullTangent N d => val (p.1, ch.sec p.2))
        (τ₀, (x₀.q, x₀.v))
  local_quot : ∀ (τ₀ : ℂ) (x₀ : FullPhaseSpace N d), τ₀ ∈ D →
    ∃ (V : Set ℂ) (ch : FullChart x₀) (f g : ℂ × FullTangent N d → ℂ),
      IsOpen V ∧ IsPreconnected V ∧ τ₀ ∈ V ∧ V ⊆ D ∧
      AnalyticOnNhd ℂ f (V ×ˢ ch.U) ∧ AnalyticOnNhd ℂ g (V ×ˢ ch.U) ∧
      (∃ p ∈ V ×ˢ ch.U, g p ≠ 0) ∧
      ∀ p ∈ V ×ˢ ch.U, g p ≠ 0 → (p.1, ch.sec p.2) ∈ reg ∧ val (p.1, ch.sec p.2) = f p / g p

/-- A full-frame meromorphic function is holomorphic if `reg = D × 𝒳_full`. -/
def IsHolomorphicFull {N d : ℕ} {D : Set ℂ} (F : FullMeroFun N d D) : Prop :=
  F.reg = D ×ˢ Set.univ

/-- A full-frame meromorphic function is rational if it equals a ratio of polynomials in
    `(τ, q, v, r)` with denominator not identically zero on `D × 𝒳_full`. -/
def IsRationalFull {N d : ℕ} {D : Set ℂ} (F : FullMeroFun N d D) : Prop :=
  ∃ (P Q : MvPolynomial (PhasePolyIdx N d) ℂ),
    (∃ τ ∈ D, ∃ x : FullPhaseSpace N d, evalPhasePoly Q τ x ≠ 0) ∧
    ∀ p ∈ F.reg, evalPhasePoly Q p.1 p.2 ≠ 0 →
      F.val p = evalPhasePoly P p.1 p.2 / evalPhasePoly Q p.1 p.2

/-- Newton's acceleration preserves total momentum zero (`∑ m_i v̇_i = 0`). -/
lemma newtonAccel_cm {N d : ℕ} (m : Fin N → ℝ) (x : FullPhaseSpace N d) (k : Fin d) :
    ∑ i : Fin N, (m i : ℂ) * newtonAccel m x.q x.r i k = 0 := by
  unfold newtonAccel
  have h0 :
      (∑ i : Fin N,
        (m i : ℂ) * -(∑ j : Fin N, if j ≠ i then (m j : ℂ) * (x.q i k - x.q j k) / (x.r i j) ^ 3 else 0)) =
      -(∑ i : Fin N, ∑ j : Fin N,
        (m i : ℂ) * (if j ≠ i then (m j : ℂ) * (x.q i k - x.q j k) / (x.r i j) ^ 3 else 0)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_neg, Finset.mul_sum]
  rw [h0, neg_eq_zero]
  have hterm : ∀ i j : Fin N,
      (m i : ℂ) * (if j ≠ i then (m j : ℂ) * (x.q i k - x.q j k) / (x.r i j) ^ 3 else 0) =
      -( (m j : ℂ) * (if i ≠ j then (m i : ℂ) * (x.q j k - x.q i k) / (x.r j i) ^ 3 else 0) ) := by
    intro i j
    by_cases hij : j ≠ i
    · have hji : i ≠ j := hij.symm
      rw [ite_eq_left hij, ite_eq_left hji, x.r_symm j i]
      ring
    · have hji : ¬ i ≠ j := fun h => hij h.symm
      rw [ite_eq_right hij, ite_eq_right hji, mul_zero, mul_zero, neg_zero]
  have hswap :
      (∑ i : Fin N, ∑ j : Fin N,
        (m i : ℂ) * (if j ≠ i then (m j : ℂ) * (x.q i k - x.q j k) / (x.r i j) ^ 3 else 0)) =
      -(∑ i : Fin N, ∑ j : Fin N,
        (m i : ℂ) * (if j ≠ i then (m j : ℂ) * (x.q i k - x.q j k) / (x.r i j) ^ 3 else 0)) := by
    calc
      (∑ i : Fin N, ∑ j : Fin N,
        (m i : ℂ) * (if j ≠ i then (m j : ℂ) * (x.q i k - x.q j k) / (x.r i j) ^ 3 else 0))
          = ∑ i : Fin N, ∑ j : Fin N,
            -((m j : ℂ) * (if i ≠ j then (m i : ℂ) * (x.q j k - x.q i k) / (x.r j i) ^ 3 else 0)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
      _ = -(∑ j : Fin N, ∑ i : Fin N,
            (m j : ℂ) * (if i ≠ j then (m i : ℂ) * (x.q j k - x.q i k) / (x.r j i) ^ 3 else 0)) := by
            rw [Finset.sum_comm]
            have hneg : ∀ j : Fin N,
                (∑ i : Fin N,
                  -((m j : ℂ) * (if i ≠ j then (m i : ℂ) * (x.q j k - x.q i k) / (x.r j i) ^ 3 else 0))) =
                -(∑ i : Fin N,
                  (m j : ℂ) * (if i ≠ j then (m i : ℂ) * (x.q j k - x.q i k) / (x.r j i) ^ 3 else 0)) :=
              fun j => Finset.sum_neg_distrib _
            rw [Finset.sum_congr rfl fun j _ => hneg j, Finset.sum_neg_distrib]
      _ = -(∑ i : Fin N, ∑ j : Fin N,
            (m i : ℂ) * (if j ≠ i then (m j : ℂ) * (x.q i k - x.q j k) / (x.r i j) ^ 3 else 0)) := rfl
  exact CharZero.eq_neg_self_iff.mp hswap

/-- First-integral PDE `∂_τ F + {F, H} = 0` on `D × 𝒳`, expressed via the Newtonian
    Hamiltonian vector field `(1, v, newtonAccel m q r)` in local charts. -/
def IsFirstIntegralCentered {N d : ℕ} {m : Fin N → ℝ} {D : Set ℂ}
    (F : CenteredMeroFun N d m D) : Prop :=
  ∀ (τ₀ : ℂ) (x₀ : CenteredPhaseSpace N d m), (τ₀, x₀) ∈ F.reg →
    ∀ (ch : CenteredChart x₀),
      fderiv ℂ (fun p : ℂ × CenteredTangent N d m => F.val (p.1, ch.sec p.2))
        (τ₀, (⟨x₀.q, x₀.cm_q⟩, ⟨x₀.v, x₀.cm_v⟩))
        (1, (⟨x₀.v, x₀.cm_v⟩, ⟨newtonAccel m x₀.q x₀.r, newtonAccel_cm m x₀.toFullPhaseSpace⟩)) = 0

/-- First-integral PDE `∂_τ F + {F, H} = 0` on `D × 𝒳_full`. -/
def IsFirstIntegralFull {N d : ℕ} (m : Fin N → ℝ) {D : Set ℂ}
    (F : FullMeroFun N d D) : Prop :=
  ∀ (τ₀ : ℂ) (x₀ : FullPhaseSpace N d), (τ₀, x₀) ∈ F.reg →
    ∀ (ch : FullChart x₀),
      fderiv ℂ (fun p : ℂ × FullTangent N d => F.val (p.1, ch.sec p.2))
        (τ₀, (x₀.q, x₀.v))
        (1, (x₀.v, newtonAccel m x₀.q x₀.r)) = 0

/-- Differential dependence `∂_τ F = 0` and `dF ∧ dH ∧ ⋀_{a < b} dL_{ab} = 0` on `D × 𝒳`
    (Theorem `thm:time`, centered frame). The wedge product vanishes iff for every tuple of
    `2 + C(d, 2)` tangent vectors, the determinant of the differentials `(dF, dH, dL)` is `0`. -/
def DifferentialDepCentered {N d : ℕ} {m : Fin N → ℝ} {D : Set ℂ}
    (F : CenteredMeroFun N d m D) : Prop :=
  ∀ (τ₀ : ℂ) (x₀ : CenteredPhaseSpace N d m), (τ₀, x₀) ∈ F.reg →
    ∀ (ch : CenteredChart x₀),
      let p₀ : ℂ × CenteredTangent N d m := (τ₀, (⟨x₀.q, x₀.cm_q⟩, ⟨x₀.v, x₀.cm_v⟩))
      let dF := fderiv ℂ (fun p : ℂ × CenteredTangent N d m => F.val (p.1, ch.sec p.2)) p₀
      let dH := fderiv ℂ (fun qv : CenteredTangent N d m => energyH m (ch.sec qv).toFullPhaseSpace) p₀.2
      let dL := fun (idx : BivectorIdx d) =>
        fderiv ℂ (fun qv : CenteredTangent N d m => angMomL m (ch.sec qv).toFullPhaseSpace idx) p₀.2
      dF (1, 0) = 0 ∧
      ∀ (w : Option (Option (BivectorIdx d)) → CenteredTangent N d m),
        Matrix.det (Matrix.of fun (row col : Option (Option (BivectorIdx d))) =>
          match row with
          | none => dF (0, w col)
          | some none => dH (w col)
          | some (some idx) => dL idx (w col)) = 0

/-- Differential dependence in the full frame on `(H_full, L_full, 𝒫, A)`
    (Theorem `thm:time`, full frame). -/
def DifferentialDepFull {N d : ℕ} (m : Fin N → ℝ) {D : Set ℂ}
    (F : FullMeroFun N d D) : Prop :=
  ∀ (τ₀ : ℂ) (x₀ : FullPhaseSpace N d), (τ₀, x₀) ∈ F.reg →
    ∀ (ch : FullChart x₀),
      let p₀ : ℂ × FullTangent N d := (τ₀, (x₀.q, x₀.v))
      let dF := fderiv ℂ (fun p : ℂ × FullTangent N d => F.val (p.1, ch.sec p.2)) p₀
      let dH := fderiv ℂ (fun p : ℂ × FullTangent N d => energyH m (ch.sec p.2)) p₀
      let dL := fun (idx : BivectorIdx d) =>
        fderiv ℂ (fun p : ℂ × FullTangent N d => angMomL m (ch.sec p.2) idx) p₀
      let dP := fun (k : Fin d) =>
        fderiv ℂ (fun p : ℂ × FullTangent N d => totalMomentum m (ch.sec p.2) k) p₀
      let dA := fun (k : Fin d) =>
        fderiv ℂ (fun p : ℂ × FullTangent N d => centerAtZero m p.1 (ch.sec p.2) k) p₀
      ∀ (w : Option (FullBaseIdx d) → ℂ × FullTangent N d),
        Matrix.det (Matrix.of fun (row col : Option (FullBaseIdx d)) =>
          match row with
          | none => dF (w col)
          | some none => dH (w col)
          | some (some (Sum.inl idx)) => dL idx (w col)
          | some (some (Sum.inr (Sum.inl k))) => dP k (w col)
          | some (some (Sum.inr (Sum.inr k))) => dA k (w col)) = 0

/-- `F` is the pullback of `G : BaseMeroFun (CenteredBase d)` by `(H, L)` on `D × 𝒳`. -/
def IsPullbackCentered {N d : ℕ} {m : Fin N → ℝ} {D : Set ℂ}
    (F : CenteredMeroFun N d m D) (G : BaseMeroFun (CenteredBase d)) : Prop :=
  ∀ (τ : ℂ) (x : CenteredPhaseSpace N d m),
    (τ, x) ∈ F.reg → centeredIntegrals m x ∈ G.reg →
      F.val (τ, x) = G.val (centeredIntegrals m x)

/-- `F` is the pullback of `G : BaseMeroFun (FullBase d)` by `(H, L, 𝒫, A)` on `D × 𝒳_full`. -/
def IsPullbackFull {N d : ℕ} (m : Fin N → ℝ) {D : Set ℂ}
    (F : FullMeroFun N d D) (G : BaseMeroFun (FullBase d)) : Prop :=
  ∀ (τ : ℂ) (x : FullPhaseSpace N d),
    (τ, x) ∈ F.reg → fullIntegrals m τ x ∈ G.reg →
      F.val (τ, x) = G.val (fullIntegrals m τ x)

/-! ## Section 3: Algebraic Objects of §§3–5 (Kepler Variation, Alternating Tensor, Lie Rank) -/

/-- The `2 × 2` symplectic rotation matrix `J = [[0, -1], [1, 0]]`. -/
def matJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- The `2 × 2` diagonal reflection matrix `K₀ = diag(1, -1)`. -/
def matK0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- `S₀ = J K₀ = [[0, 1], [1, 0]]`. -/
def matS0 : Matrix (Fin 2) (Fin 2) ℝ := matJ * matK0

/-- Planar diagonal force matrix `D_λ = diag(1 + 2λ, 1 - λ)`. -/
def matD (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 + 2 * lam, 0; 0, 1 - lam]

/-- Circular planar characteristic polynomial `p(z) = z⁴ + (2 - λ) z² + (1 + 2λ)(1 - λ)`. -/
def planarCharPoly (lam : ℝ) (z : ℂ) : ℂ :=
  z ^ 4 + ((2 - lam : ℝ) : ℂ) * z ^ 2 + (((1 + 2 * lam) * (1 - lam) : ℝ) : ℂ)

/-- Complex matrix `M_λ(z) = z² I + 2 z J - D_λ` from §4. -/
def matM (lam : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z ^ 2 - ((1 + 2 * lam : ℝ) : ℂ), -2 * z; 2 * z, z ^ 2 - ((1 - lam : ℝ) : ℂ)]

/-- Discriminant radical `d_* = √(9λ² - 8λ)` for `λ > 1`. -/
def dStar (lam : ℝ) : ℝ := Real.sqrt (9 * lam ^ 2 - 8 * lam)

/-- Square of the real growing circular exponent `σ² = (λ - 2 + √(9λ² - 8λ)) / 2`. -/
def sigmaSq (lam : ℝ) : ℝ := (lam - 2 + dStar lam) / 2

/-- Real growing circular exponent `σ = √(σ²)`. -/
def sigmaExp (lam : ℝ) : ℝ := Real.sqrt (sigmaSq lam)

/-- Square of the planar oscillatory circular frequency `ω² = (2 - λ + √(9λ² - 8λ)) / 2`. -/
def omegaSq (lam : ℝ) : ℝ := (2 - lam + dStar lam) / 2

/-- Planar oscillatory circular frequency `ω = √(ω²)`. -/
def omegaFreq (lam : ℝ) : ℝ := Real.sqrt (omegaSq lam)

/-- Vertical circular frequency `ν = √λ`. -/
def nuFreq (lam : ℝ) : ℝ := Real.sqrt lam

/-- Second-order real exponent variation `κ(λ)` from §4. -/
def kappaReal (lam : ℝ) : ℝ :=
  let d := dStar lam
  let S := sigmaSq lam
  let σ := sigmaExp lam
  let z : ℂ := (σ : ℂ) + Complex.I
  σ / (4 * d * Complex.normSq (planarCharPoly lam z)) *
    ((12 * d - 16) * S ^ 2 + (3 * d ^ 3 + 2 * d ^ 2 + 27 * d - 28) * S +
      (d - 1) * (d ^ 2 - d + 12))

/-- Second-order vertical frequency shift `κ_V(λ) = 3 ν (λ - 1) / (4 (4λ - 1))` from §5.3. -/
def kappaVert (lam : ℝ) : ℝ :=
  3 * nuFreq lam * (lam - 1) / (4 * (4 * lam - 1))

/-- Concave quadratic numerator `B_d(u)` from §5.3. -/
def quadB (d u : ℝ) : ℝ :=
  -(12 * d + 16) * u ^ 2 + (3 * d ^ 3 - 2 * d ^ 2 + 27 * d + 28) * u -
    (d + 1) * (d ^ 2 + d + 12)

/-- Second-order planar oscillatory frequency shift `κ_E(λ)` from §5.3. -/
def kappaPlanar (lam : ℝ) : ℝ :=
  let d := dStar lam
  let u := omegaSq lam
  let ω := omegaFreq lam
  let pProd : ℝ :=
    (planarCharPoly lam (Complex.I * (ω : ℂ) + Complex.I) *
      planarCharPoly lam (Complex.I * (ω : ℂ) - Complex.I)).re
  ω * quadB d u / (-4 * d * pProd)

/-- Alternating tensor scalar coefficients `a(f), x_*(f), b(f)` from §5.2. -/
def tensorRho (lam : ℝ) : ℝ := (3 * lam + 1)⁻¹
def tensorA (lam e f : ℝ) : ℝ := (1 + e * Real.cos f) * (1 + tensorRho lam * e * Real.cos f)
def tensorXStar (lam e f : ℝ) : ℝ :=
  (3 / 4 : ℝ) * lam + lam * tensorRho lam * e * Real.cos f -
    (1 / 2 : ℝ) * tensorRho lam * e ^ 2 * Real.cos (2 * f)
def tensorB (lam e f : ℝ) : ℝ :=
  1 - lam / 2 + tensorRho lam * e ^ 2 + (4 * lam + 2) * tensorRho lam * e * Real.cos f

/-- Apoapsis (`f = π`) commuting endomorphism `C` on `(w, p)` from §5.2. -/
def apoapsisC (lam e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let xπ := tensorXStar lam e Real.pi
  let aπ := tensorA lam e Real.pi
  let baπ := tensorB lam e Real.pi - aπ
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => xπ
    | 1, 1 => -xπ
    | 0, 3 => aπ
    | 1, 2 => -aπ
    | 2, 1 => -baπ
    | 3, 0 => baπ
    | 2, 2 => xπ
    | 3, 3 => -xπ
    | _, _ => 0

/-- Standard symplectic matrix `Ω₄ = [[0, I₂], [-I₂, 0]]`. -/
def matOmega4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 2 => 1
    | 1, 3 => 1
    | 2, 0 => -1
    | 3, 1 => -1
    | _, _ => 0

/-! ## Section 4: Angular Momentum Operator `B_q` and Quadric Velocity Fibers (§8) -/

/-- Linear operator `B_q : V_cm → ℂ^{C(d, 2)}` sending centered velocity `v` to
    `∑_i m_i q_i ∧ v_i` (§8). -/
def angMomOp {N d : ℕ} (m : Fin N → ℝ) (q : Fin N → Fin d → ℂ) :
    centeredSubspace N d m →ₗ[ℂ] (BivectorIdx d → ℂ) where
  toFun v p := ∑ i : Fin N, (m i : ℂ) * wedgeComp (q i) (v.1 i) p.1.1 p.1.2
  map_add' u v := by
    ext p
    simp only [Pi.add_apply, Submodule.coe_add, wedgeComp]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  map_smul' c u := by
    ext p; simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, wedgeComp, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- Bilinear complex mass form `⟨u, v⟩_m = ∑_i m_i (u_i · v_i)` on `ℂ^{dN}`. -/
def complexMassForm {N d : ℕ} (m : Fin N → ℝ) (u v : Fin N → Fin d → ℂ) : ℂ :=
  ∑ i : Fin N, (m i : ℂ) * cdot (u i) (v i)

/-- Matrix `G_q = B_q B_q^*` on `ℂ^{C(d, 2)}` with respect to `complexMassForm` (§8).
    For centered `q`, the transpose `B_q^*` maps a bivector `ℓ` to
    `(B_q^* ℓ)_i = -∑_{a < b} ℓ_{ab} (q_{i,a} e_b - q_{i,b} e_a)` (already centered since `∑ m_i q_i = 0`),
    so `(B_q B_q^*)_{p, p'} = ∑_i m_i (q_i ∧ (B_q^* e_{p'})_i)_p`. -/
def angMomAdjVec {N d : ℕ} (q : Fin N → Fin d → ℂ) (ℓ : BivectorIdx d → ℂ)
    (i : Fin N) (k : Fin d) : ℂ :=
  ∑ p : BivectorIdx d,
    ℓ p * ((if k = p.1.2 then q i p.1.1 else 0) - (if k = p.1.1 then q i p.1.2 else 0))

/-- Gram matrix `B_q B_q^* : Matrix (BivectorIdx d) (BivectorIdx d) ℂ` (§8). -/
def angMomGram {N d : ℕ} (m : Fin N → ℝ) (q : Fin N → Fin d → ℂ) :
    Matrix (BivectorIdx d) (BivectorIdx d) ℂ :=
  Matrix.of fun p₁ p₂ =>
    ∑ i : Fin N, (m i : ℂ) *
      wedgeComp (q i) (angMomAdjVec q (fun p => if p = p₂ then 1 else 0) i) p₁.1.1 p₁.1.2

/-- Nondegenerate position open subset `{q ∈ CenteredPosSpace | det (B_q B_q^*) ≠ 0}` (§8). -/
def nondegPosSet {N d : ℕ} (m : Fin N → ℝ) : Set (CenteredPosSpace N d m) :=
  {x | (angMomGram m x.q).det ≠ 0}

/-- Punctured complex quadric fiber `{w ∈ ker B_q \ {0} | (1/2) ⟨w, w⟩_m = c}` (§8). -/
def puncturedQuadricFiber {N d : ℕ} (m : Fin N → ℝ) (q : Fin N → Fin d → ℂ) (c : ℂ) :
    Set (centeredSubspace N d m) :=
  {w | w ≠ 0 ∧ angMomOp m q w = 0 ∧ (1 / 2 : ℂ) * complexMassForm m w.1 w.1 = c}

/-- Planar Laurent recurrence matrix `P_j = -j² I + 2 i j J` (§5.1). -/
def planarLaurentP (j : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(j : ℂ) ^ 2, -2 * Complex.I * (j : ℂ); 2 * Complex.I * (j : ℂ), -(j : ℂ) ^ 2]

/-- The simple complex Lie algebra `𝔰𝔩₂(ℂ)` of traceless `2 × 2` complex matrices. -/
abbrev sl2C : Type :=
  LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

/-- Product of `(N - 2) * d` copies of `𝔰𝔩₂(ℂ)` indexing the invariant symplectic planes
    `H_λ, E_λ` (for `d = 2`) and `H_λ, E_λ, V_λ` (for `d = 3`). -/
abbrev InvariantPlanesSL2 (N d : ℕ) : Type :=
  Fin (N - 2) × Fin d → sl2C

/-- Pointwise Lie ring structure on `InvariantPlanesSL2 N d`. -/
instance instLieRingInvariantPlanesSL2 {N d : ℕ} : LieRing (InvariantPlanesSL2 N d) where
  bracket x y p := ⁅x p, y p⁆
  add_lie x y z := by funext p; exact add_lie (x p) (y p) (z p)
  lie_add x y z := by funext p; exact lie_add (x p) (y p) (z p)
  lie_self x := by funext p; exact lie_self (x p)
  leibniz_lie x y z := by funext p; exact leibniz_lie (x p) (y p) (z p)

/-- Pointwise complex Lie algebra structure on `InvariantPlanesSL2 N d`. -/
instance instLieAlgebraInvariantPlanesSL2 {N d : ℕ} :
    LieAlgebra ℂ (InvariantPlanesSL2 N d) where
  lie_smul c x y := by funext p; exact lie_smul c (x p) (y p)

/-- Lie subalgebra of `InvariantPlanesSL2 N d` generated by four puncture monodromy logarithms. -/
def monodromyLieAlg {N d : ℕ} (logM : ℝ → Fin 4 → InvariantPlanesSL2 N d) (e : ℝ) :
    LieSubalgebra ℂ (InvariantPlanesSL2 N d) :=
  LieSubalgebra.lieSpan ℂ (InvariantPlanesSL2 N d)
    {logM e 0, logM e 1, logM e 2, logM e 3}

/-- Galilean shift embedding `CenteredPhaseSpace N d m` into `FullPhaseSpace N d` at
    prescribed center-of-mass parameters `(A, 𝒫)` and time `τ`. -/
def galileanShift {N d : ℕ} (m : Fin N → ℝ) (A P : Fin d → ℂ) (τ : ℂ)
    (x : CenteredPhaseSpace N d m) : FullPhaseSpace N d where
  q i k := x.q i k + A k + τ * P k / (totalMass m : ℂ)
  v i k := x.v i k + P k / (totalMass m : ℂ)
  r := x.r
  r_diag := x.r_diag
  r_symm := x.r_symm
  r_ne := x.r_ne
  r_sq i j := by
    rw [x.r_sq i j]
    unfold cdot
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- Inverse Galilean shift projecting `FullPhaseSpace N d` to `CenteredPhaseSpace N d m`
    at time `τ` (assuming `totalMass m ≠ 0`). -/
def galileanUnshift {N d : ℕ} (m : Fin N → ℝ) (hM : totalMass m ≠ 0) (τ : ℂ)
    (x : FullPhaseSpace N d) : CenteredPhaseSpace N d m where
  q i k := x.q i k - (centerAtZero m τ x k + τ * totalMomentum m x k / (totalMass m : ℂ))
  v i k := x.v i k - totalMomentum m x k / (totalMass m : ℂ)
  r := x.r
  r_diag := x.r_diag
  r_symm := x.r_symm
  r_ne := x.r_ne
  r_sq i j := by
    rw [x.r_sq i j]
    unfold cdot
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  cm_q k := by
    have hMc : (totalMass m : ℂ) ≠ 0 := by exact_mod_cast hM
    have hsum_m : (∑ i : Fin N, (m i : ℂ)) = (totalMass m : ℂ) := by
      unfold totalMass; push_cast; rfl
    have h1 :
        (∑ i : Fin N,
          (m i : ℂ) * (x.q i k - (centerAtZero m τ x k + τ * totalMomentum m x k / (totalMass m : ℂ)))) =
        (∑ i : Fin N, (m i : ℂ) * x.q i k) -
          (∑ i : Fin N, (m i : ℂ)) *
            (centerAtZero m τ x k + τ * totalMomentum m x k / (totalMass m : ℂ)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, hsum_m]
    unfold centerAtZero totalMomentum
    rw [mul_add, mul_sub, ← mul_assoc, mul_inv_cancel₀ hMc, one_mul, mul_div_cancel₀ _ hMc]
    ring
  cm_v k := by
    have hMc : (totalMass m : ℂ) ≠ 0 := by exact_mod_cast hM
    have hsum_m : (∑ i : Fin N, (m i : ℂ)) = (totalMass m : ℂ) := by
      unfold totalMass; push_cast; rfl
    have h1 :
        (∑ i : Fin N, (m i : ℂ) * (x.v i k - totalMomentum m x k / (totalMass m : ℂ))) =
        (∑ i : Fin N, (m i : ℂ) * x.v i k) -
          (∑ i : Fin N, (m i : ℂ)) * (totalMomentum m x k / (totalMass m : ℂ)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, hsum_m]
    unfold totalMomentum
    rw [mul_div_cancel₀ _ hMc]
    ring

/-! ## Section 5: Typed External Interfaces (Zero Custom Axioms)

These structures isolate foundational analytic/topological infrastructure absent from Mathlib
`v4.37.1` together with the paper's analytic ODE, Floquet, symplectic-section, and
complex-submersion derivations that depend on that infrastructure:
1. `VariationalMonodromyFamily`: decoupling of the collinear variational equations into
   invariant `𝔰𝔩₂(ℂ)` planes, unipotence and nonvanishing of the four puncture monodromy
   logarithms, rotating-frame Laurent recurrence reduction, zero-increment ideal membership
   and sphere relation, local `O(e²)` Floquet expansion coefficients (`kappaReal`, `kappaPlanar`,
   `kappaVert`), and the radial-limit trace formula.
2. `ApoapsisSectionReturn`: extended symplectic apoapsis section, Kepler scaling into `D`,
   leading degree-0 term `F₀` with its `θ`- and `P`-periodicities and differentiability,
   quadratic invariance `B_diff_commutes`, symplectic intertwining `intertwine` (with matrix
   dependence `T(e²)`), and local factorization plus identity continuation
   `local_factorization_and_identity` (no field links `F₀` directly to `F`).
3. `SubmersionDescentBridge`: connectedness of `nondegPosSet`, polynomial nonvanishing on
   `nondegPosSet`, and §8 orthogonal velocity decomposition, submersion verification,
   meromorphic/entire descent, and global extension.

All algebraic, spectral, Lie-theoretic, dynamical, and quadric-geometry steps proved in
`NBodyMeromorphic/Proofs/` depend only on Lean's standard axioms.
-/

/-- Typed interface for the variational monodromy family along the elliptic collinear Kepler
    orbit attached to a simple ordered collinear spectrum `lam : Fin (N - 2) → ℝ`
    (`1 < lam a`, `Injective lam`). Packages the paper's §§2–5.3 analytic/ODE/Floquet
    derivations together with ODE/regular-singular/Lie-automorphism inputs. Does NOT assume
    `𝔞 = ⊕ 𝔰𝔩₂`, `𝔫 = 𝔞`, or any non-integrability conclusion. -/
structure VariationalMonodromyFamily (N d : ℕ) (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    (lam : Fin (N - 2) → ℝ) where
  /-- Four unipotent puncture monodromy logarithms on the `(N - 2) * d` invariant planes. -/
  logM : ℝ → Fin 4 → InvariantPlanesSL2 N d
  /-- Real-period monodromy trace on each invariant plane, analytic in eccentricity `e ∈ (-1, 1)`. -/
  trReal : ℝ → Fin (N - 2) × Fin d → ℝ
  /-- Radial-limit two-pole loop trace on each invariant plane for `e ∈ (0, 1)`. -/
  trRad : ℝ → Fin (N - 2) × Fin d → ℝ
  /-- Floquet real exponent on `H_λ` and oscillatory frequencies on `E_λ, V_λ` near `e = 0`. -/
  freqH : ℝ → Fin (N - 2) → ℝ
  freqE : ℝ → Fin (N - 2) → ℝ
  freqV : ℝ → Fin (N - 2) → ℝ
  /-- Zero-increment ideal `𝔫(e)` inside `𝔞(e) = monodromyLieAlg logM e`. -/
  zeroIncIdeal : (e : ℝ) → LieIdeal ℂ (monodromyLieAlg logM e)
  /-- Each puncture monodromy logarithm is nilpotent (`X² = 0`) on every plane. -/
  logM_nilp : ∀ e ∈ Set.Ioo (0 : ℝ) 1, ∀ r p, (logM e r p).1 * (logM e r p).1 = 0
  /-- On every invariant plane, at least one puncture monodromy logarithm is nonzero. -/
  logM_nonzero : ∀ e ∈ Set.Ioo (0 : ℝ) 1, ∀ p, ∃ r : Fin 4, logM e r p ≠ 0
  /-- Rotating-frame Laurent recurrence reduction (§§3.2, 5.1): a common nonzero fixed vector
      of all four unipotent monodromies on plane `(a, k)` yields a nonzero bounded-support
      solution of the planar (`k < 2`) or vertical (`k = 2`) Laurent recurrence of §5.1. -/
  common_ker_implies_laurent :
    ∀ e ∈ Set.Ioo (0 : ℝ) 1, ∀ p : Fin (N - 2) × Fin d,
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ r : Fin 4, (logM e r p).1.mulVec v = 0) →
      (p.2.val < 2 →
        ∃ w : ℤ → Fin 2 → ℂ, (∃ j, w j ≠ 0) ∧ (∀ j, 2 < |j| → w j = 0) ∧
          ∀ j : ℤ,
            (planarLaurentP j - (matD (lam p.1)).map Complex.ofReal).mulVec (w j) +
              ((e / 2 : ℝ) : ℂ) •
                ((planarLaurentP (j - 1)).mulVec (w (j - 1)) +
                  (planarLaurentP (j + 1)).mulVec (w (j + 1))) = 0) ∧
      (p.2.val = 2 →
        ∃ w : ℤ → ℂ, (∃ j, w j ≠ 0) ∧ (∀ j, 1 < |j| → w j = 0) ∧
          ∀ j : ℤ,
            (((1 - (j : ℂ) ^ 2) - ((1 - lam p.1 : ℝ) : ℂ)) * w j) +
              ((e / 2 : ℝ) : ℂ) *
                ((1 - ((j - 1 : ℤ) : ℂ) ^ 2) * w (j - 1) +
                  (1 - ((j + 1 : ℤ) : ℂ) ^ 2) * w (j + 1)) = 0)
  /-- Zero-increment generators `logM e 0, logM e 1` lie in `zeroIncIdeal e`, and the sphere
      relation places `[logM e 2, logM e 3]` in `zeroIncIdeal e`. -/
  zeroInc_mem0 : ∀ e ∈ Set.Ioo (0 : ℝ) 1,
    (⟨logM e 0, LieSubalgebra.subset_lieSpan (Set.mem_insert _ _)⟩ : monodromyLieAlg logM e) ∈
      zeroIncIdeal e
  zeroInc_mem1 : ∀ e ∈ Set.Ioo (0 : ℝ) 1,
    (⟨logM e 1, LieSubalgebra.subset_lieSpan
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ : monodromyLieAlg logM e) ∈ zeroIncIdeal e
  zeroInc_mem23 : ∀ e ∈ Set.Ioo (0 : ℝ) 1,
    ⁅(⟨logM e 2, LieSubalgebra.subset_lieSpan
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))⟩ :
        monodromyLieAlg logM e),
     (⟨logM e 3, LieSubalgebra.subset_lieSpan
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))))⟩ :
        monodromyLieAlg logM e)⁆ ∈
      zeroIncIdeal e
  /-- Every Lie automorphism of `𝔰𝔩₂(ℂ)` is inner, hence preserves traces of products of
      exponentials of the linked monodromy logarithms. -/
  linked_traces_eq :
    ∀ e ∈ Set.Ioo (0 : ℝ) 1, ∀ (p q : Fin (N - 2) × Fin d) (φ : sl2C ≃ₗ⁅ℂ⁆ sl2C),
      (∀ s ∈ monodromyLieAlg logM e, φ (s p) = s q) →
      trReal e p = trReal e q ∧ trRad e p = trRad e q
  /-- Real-analyticity of the real-period traces on `(-1, 1)`. -/
  trReal_analytic : ∀ p, AnalyticOnNhd ℝ (fun e => trReal e p) (Set.Ioo (-1) 1)
  /-- Hyperbolic plane `H_λ` (`k = 0`): locally near `e = 0`, `trReal e = 2 cosh(2π freqH e)`
      with `freqH(0) = σ(λ)`, `freqH'(0) = 0`, `freqH''(0) = 2 κ(λ)` (§§3.2, 4, 5.2). -/
  trReal_H : ∀ a : Fin (N - 2),
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      AnalyticOnNhd ℝ (fun e => freqH e a) (Set.Ioo (-δ) δ) ∧
      (∀ e ∈ Set.Ioo (-δ) δ,
        trReal e (a, ⟨0, hd.elim (fun h => h ▸ Nat.zero_lt_two) (fun h => h ▸ Nat.zero_lt_succ 2)⟩) =
          2 * Real.cosh (2 * Real.pi * freqH e a)) ∧
      freqH 0 a = sigmaExp (lam a) ∧
      deriv (fun e => freqH e a) 0 = 0 ∧
      deriv (deriv (fun e => freqH e a)) 0 = 2 * kappaReal (lam a)
  /-- Planar elliptic plane `E_λ` (`k = 1`): at `e = 0`, `trReal 0 = 2 cos(2π ω(λ))`, and at
      a resonant sum `ω + ν ∈ ℤ`, locally near `e = 0`, `trReal e = 2 cos(2π freqE e)` with
      `freqE(0) = ω(λ)`, `freqE'(0) = 0`, and `freqE''(0) = 2 κ_E(λ)` (§§3.2, 5.2, 5.3). -/
  trReal_E : ∀ a : Fin (N - 2),
    trReal 0 (a, ⟨1, hd.elim (fun h => h ▸ Nat.one_lt_two)
        (fun h => h ▸ Nat.lt_succ_of_lt Nat.one_lt_two)⟩) =
      2 * Real.cos (2 * Real.pi * omegaFreq (lam a)) ∧
    ((∃ k : ℤ, omegaFreq (lam a) + nuFreq (lam a) = k) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        AnalyticOnNhd ℝ (fun e => freqE e a) (Set.Ioo (-δ) δ) ∧
        (∀ e ∈ Set.Ioo (-δ) δ,
          trReal e (a, ⟨1, hd.elim (fun h => h ▸ Nat.one_lt_two)
            (fun h => h ▸ Nat.lt_succ_of_lt Nat.one_lt_two)⟩) =
            2 * Real.cos (2 * Real.pi * freqE e a)) ∧
        freqE 0 a = omegaFreq (lam a) ∧
        deriv (fun e => freqE e a) 0 = 0 ∧
        deriv (deriv (fun e => freqE e a)) 0 = 2 * kappaPlanar (lam a))
  /-- Vertical plane `V_λ` (`k = 2`, when `d = 3`): at `e = 0`, `trReal 0 = 2 cos(2π ν(λ))`,
      and at a resonant sum `ω + ν ∈ ℤ`, locally near `e = 0`, `trReal e = 2 cos(2π freqV e)`
      with `freqV(0) = ν(λ)`, `freqV'(0) = 0`, and `freqV''(0) = 2 κ_V(λ)` (§§3.2, 5.2, 5.3). -/
  trReal_V : ∀ (h3 : d = 3) (a : Fin (N - 2)),
    trReal 0 (a, ⟨2, h3 ▸ Nat.lt_succ_self 2⟩) =
      2 * Real.cos (2 * Real.pi * nuFreq (lam a)) ∧
    ((∃ k : ℤ, omegaFreq (lam a) + nuFreq (lam a) = k) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        AnalyticOnNhd ℝ (fun e => freqV e a) (Set.Ioo (-δ) δ) ∧
        (∀ e ∈ Set.Ioo (-δ) δ,
          trReal e (a, ⟨2, h3 ▸ Nat.lt_succ_self 2⟩) = 2 * Real.cos (2 * Real.pi * freqV e a)) ∧
        freqV 0 a = nuFreq (lam a) ∧
        deriv (fun e => freqV e a) 0 = 0 ∧
        deriv (deriv (fun e => freqV e a)) 0 = 2 * kappaVert (lam a))
  /-- Radial-limit trace as `e → 1⁻` on `E_λ` and `V_λ` (§§3.1, 5.2, 5.3). -/
  trRad_tendsto : ∀ (a : Fin (N - 2)) (k : Fin d), 1 ≤ k.val →
    Filter.Tendsto (fun e => trRad e (a, k)) (nhdsWithin 1 (Set.Iio 1))
      (nhds (if lam a ≤ 9 / 8 then -2 * Real.cos (Real.pi * Real.sqrt (9 - 8 * lam a))
             else -2 * Real.cosh (Real.pi * Real.sqrt (8 * lam a - 9))))

/-- Typed interface for the extended symplectic apoapsis section return data (§§2, 7) for a
    centered first integral `F` at a Lean-proved full-rank eccentricity `e_* ∈ (0, 1)`.
    Packages the paper's §7 construction of the extended section, Kepler scaling into `D`,
    leading term `F₀(h, c, θ, τ)` with its periodicities and differentiability, eq. (7.2)
    quadratic invariance `B_diff_commutes`, symplectic intertwining `intertwine` (with matrix
    dependence `T(e²)`), and final local factorization plus identity continuation
    `local_factorization_and_identity` (with no field tying `F₀` directly to `F`). -/
structure ApoapsisSectionReturn {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} {D : Set ℂ} (F : CenteredMeroFun N d m D)
    {lam : Fin (N - 2) → ℝ} (fam : VariationalMonodromyFamily N d hN hd lam)
    (eStar : ℝ) where
  K : ℝ
  hK : 0 < K
  h₁ : ℝ
  h₂ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  τ₀ : ℝ
  R : ℝ
  hStar : ℝ
  cStar : ℝ
  hh_lt : h₁ < h₂
  hh₂_neg : h₂ < 0
  hc₁_pos : 0 < c₁
  hc_lt : c₁ < c₂
  hhc_bound : ∀ h ∈ Set.Ioo h₁ h₂, ∀ c ∈ Set.Ioo c₁ c₂, c < 1 / Real.sqrt (-2 * h)
  hStar_mem : hStar ∈ Set.Ioo h₁ h₂
  cStar_mem : cStar ∈ Set.Ioo c₁ c₂
  heStar_eq : 1 + 2 * hStar * cStar ^ 2 = eStar ^ 2
  hR_big : 4 * (2 * Real.pi * (-2 * h₂) ^ (-(3 / 2 : ℝ))) < R
  /-- Leading Laurent coefficient `F₀(h, c, θ, τ)` on the extended apoapsis section. -/
  F₀ : ℝ → ℝ → ℝ → ℝ → ℂ
  /-- Partial derivatives `∂_τ F₀` and `∂_θ F₀` on the patch. -/
  dτF₀ : ℝ → ℝ → ℝ → ℝ → ℂ
  dθF₀ : ℝ → ℝ → ℝ → ℝ → ℂ
  /-- Joint differentiability in `(θ, τ)` and continuity of `∂_τ F₀` in `c`. -/
  hasFDeriv_θτ : ∀ h ∈ Set.Ioo h₁ h₂, ∀ c ∈ Set.Ioo c₁ c₂, ∀ θ : ℝ,
    ∀ τ ∈ Set.Ioo (τ₀ - R) (τ₀ + R),
      HasFDerivAt (fun p : ℝ × ℝ => F₀ h c p.1 p.2)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (dθF₀ h c θ τ) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dτF₀ h c θ τ))
        (θ, τ)
  dτF₀_cont_c : ∀ h ∈ Set.Ioo h₁ h₂, ∀ θ : ℝ, ∀ τ ∈ Set.Ioo (τ₀ - R) (τ₀ + R),
    ContinuousOn (fun c => dτF₀ h c θ τ) (Set.Ioo c₁ c₂)
  /-- `2π`-periodicity of `F₀` in the periapsis angle `θ`. -/
  F₀_periodic_θ : ∀ h ∈ Set.Ioo h₁ h₂, ∀ c ∈ Set.Ioo c₁ c₂, ∀ θ : ℝ,
    ∀ τ ∈ Set.Ioo (τ₀ - R) (τ₀ + R), F₀ h c (θ + 2 * Real.pi) τ = F₀ h c θ τ
  /-- Real-period invariance `F₀(τ + P(h)) = F₀(τ)`. -/
  F₀_periodic_P : ∀ h ∈ Set.Ioo h₁ h₂, ∀ c ∈ Set.Ioo c₁ c₂, ∀ θ : ℝ,
    ∀ τ ∈ Set.Ioo (τ₀ - R) (τ₀ + R),
      τ + 2 * Real.pi * (-2 * h) ^ (-(3 / 2 : ℝ)) ∈ Set.Ioo (τ₀ - R) (τ₀ + R) →
      F₀ h c θ (τ + 2 * Real.pi * (-2 * h) ^ (-(3 / 2 : ℝ))) = F₀ h c θ τ
  /-- Normal linear monodromy matrix `T(e²)` and its `e²`-derivative `T'(e²)` on `H₀`,
      plus quadratic normal Hamiltonian matrix `B(h, c, θ, τ)` (traceless in `𝔰𝔩₂(ℂ)`). -/
  T : ℝ → Matrix (Fin 2) (Fin 2) ℂ
  T' : ℝ → Matrix (Fin 2) (Fin 2) ℂ
  B : ℝ → ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  B_trace : ∀ h c θ τ, Matrix.trace (B h c θ τ) = 0
  /-- `tr(T'(e²)) = (d/de trReal e) / (2e)` and continuity in `e²`. -/
  trace_T'_eq : ∀ e ∈ Set.Ioo (0 : ℝ) 1,
    Matrix.trace (T' (e ^ 2)) =
      ((deriv (fun u => fam.trReal u (⟨0, Nat.sub_pos_of_lt hN⟩,
          ⟨0, hd.elim (fun h => h ▸ Nat.zero_lt_two) (fun h => h ▸ Nat.zero_lt_succ 2)⟩)) e /
        (2 * e) : ℝ) : ℂ)
  trace_T'_cont : ContinuousAt (fun s => Matrix.trace (T' s)) (eStar ^ 2)
  /-- Quadratic difference invariance: `ΔB = B(τ + P) - B(τ)` commutes with every matrix in the
      `H₀`-projection of `zeroIncIdeal eStar` (from eq. (7) and `F₀(τ + P) = F₀(τ)`). -/
  B_diff_commutes : ∀ h ∈ Set.Ioo h₁ h₂, ∀ c ∈ Set.Ioo c₁ c₂, ∀ θ : ℝ,
    ∀ τ ∈ Set.Ioo (τ₀ - R) (τ₀ + R),
      τ + 2 * Real.pi * (-2 * h) ^ (-(3 / 2 : ℝ)) ∈ Set.Ioo (τ₀ - R) (τ₀ + R) →
      ∀ s ∈ fam.zeroIncIdeal eStar,
        let P := 2 * Real.pi * (-2 * h) ^ (-(3 / 2 : ℝ))
        let X := (s.1 (⟨0, Nat.sub_pos_of_lt hN⟩,
          ⟨0, hd.elim (fun h => h ▸ Nat.zero_lt_two) (fun h => h ▸ Nat.zero_lt_succ 2)⟩)).1
        X * (B h c θ (τ + P) - B h c θ τ) - (B h c θ (τ + P) - B h c θ τ) * X = 0
  /-- Symplectic pushforward intertwining `(dT)(X_{F₀}) + T B(τ) = B(τ + P) T` on `H₀`. -/
  intertwine : ∀ h ∈ Set.Ioo h₁ h₂, ∀ c ∈ Set.Ioo c₁ c₂, ∀ θ : ℝ,
    ∀ τ ∈ Set.Ioo (τ₀ - R) (τ₀ + R),
      τ + 2 * Real.pi * (-2 * h) ^ (-(3 / 2 : ℝ)) ∈ Set.Ioo (τ₀ - R) (τ₀ + R) →
      let P := 2 * Real.pi * (-2 * h) ^ (-(3 / 2 : ℝ))
      let s := 1 + 2 * h * c ^ 2
      (((2 * (c : ℂ) ^ 2 / (K : ℂ)) * dτF₀ h c θ τ -
          (4 * (h : ℂ) * (c : ℂ) / (K : ℂ)) * dθF₀ h c θ τ) • T' s) +
        T s * B h c θ τ = B h c θ (τ + P) * T s
  /-- Local factorization, subtraction of higher normal terms, and identity continuation (§7):
      once Lean proves `∂_τ F₀ = 0` and `∂_θ F₀ = 0` on a nonempty open subpatch and
      `zeroIncIdeal eStar = ⊤`, yields `DifferentialDepCentered F`. -/
  local_factorization_and_identity :
    fam.zeroIncIdeal eStar = ⊤ →
    (∃ (ha hb ca cb τa τb : ℝ),
      h₁ ≤ ha ∧ ha < hb ∧ hb ≤ h₂ ∧
      c₁ ≤ ca ∧ ca < cb ∧ cb ≤ c₂ ∧
      τ₀ - R ≤ τa ∧ τa < τb ∧ τb ≤ τ₀ + R ∧
      ∀ h ∈ Set.Ioo ha hb, ∀ c ∈ Set.Ioo ca cb, ∀ θ : ℝ, ∀ τ ∈ Set.Ioo τa τb,
        dτF₀ h c θ τ = 0 ∧ dθF₀ h c θ τ = 0) →
    DifferentialDepCentered F

/-- External bridge 1: packages `VariationalMonodromyFamily`, `ApoapsisSectionReturn`, and
    `full_meromorphic_slice_dense` (combining ODE/Floquet/symplectic/SCV infrastructure with
    the paper's §§2–5.3 and §7 analytic derivations). -/
structure AnalyticODEAndMonodromyBridge (N d : ℕ) (m : Fin N → ℝ) (D : Set ℂ) : Prop where
  /-- Existence of the variational monodromy family for a simple ordered collinear spectrum,
      using our Lean-proved `apoapsisC` splitting (`C² = pos · I`). -/
  monodromy_family :
    (hN : 3 ≤ N) → (hd : d = 2 ∨ d = 3) → (∀ i, 0 < m i) →
    ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) (lam : Fin (N - 2) → ℝ),
      IsOrderedMinimizer (m ∘ σ) x →
      Function.Injective lam →
      (∀ a, 1 < lam a) →
      (∀ lam' e : ℝ, 1 < lam' → 0 ≤ e → e < 1 →
        ∃ s : ℝ, 0 < s ∧
          apoapsisC lam' e * apoapsisC lam' e = s • (1 : Matrix (Fin 4) (Fin 4) ℝ)) →
      Nonempty (VariationalMonodromyFamily N d hN hd lam)
  /-- Existence of the extended symplectic apoapsis section return data for a centered first
      integral `F` at a Lean-proved full-rank eccentricity `e_* ∈ (0, 1)`. -/
  apoapsis_section :
    (hN : 3 ≤ N) → (hd : d = 2 ∨ d = 3) → (∀ i, 0 < m i) →
    IsOpen D → IsPreconnected D → D.Nonempty →
    ∀ {lam : Fin (N - 2) → ℝ} (fam : VariationalMonodromyFamily N d hN hd lam)
      (eStar : ℝ),
      eStar ∈ Set.Ioo (0 : ℝ) 1 →
      monodromyLieAlg fam.logM eStar = ⊤ →
      fam.zeroIncIdeal eStar = ⊤ →
      deriv (fun e => fam.trReal e (⟨0, Nat.sub_pos_of_lt hN⟩,
        ⟨0, hd.elim (fun h => h ▸ Nat.zero_lt_two) (fun h => h ▸ Nat.zero_lt_succ 2)⟩)) eStar ≠ 0 →
      ∀ (F : CenteredMeroFun N d m D), IsFirstIntegralCentered F →
        Nonempty (ApoapsisSectionReturn hN hd F fam eStar)
  /-- Meromorphic slice restriction on the product `D × 𝒳 × ℂ^{2d}` (Gunning–Rossi):
      given a `FullMeroFun N d D` `F`, any `(τ₀, x₀) ∈ F.reg`, and any open neighborhood `W`
      of `(τ₀, x₀)`, there is a point `(τ₁, x₁) ∈ W ∩ F.reg` whose Galilean slice
      `(A₁, 𝒫₁)` induces a `CenteredMeroFun N d m D` agreeing with `F ∘ galileanShift A₁ 𝒫₁`
      on its regularity locus (including the unshifted point `(τ₁, x₁_rel)`). -/
  full_meromorphic_slice_dense :
    (hM : totalMass m ≠ 0) →
    ∀ (F : FullMeroFun N d D) (τ₀ : ℂ) (x₀ : FullPhaseSpace N d),
      (τ₀, x₀) ∈ F.reg →
      ∀ (W : Set (ℂ × FullPhaseSpace N d)), IsOpen W → (τ₀, x₀) ∈ W →
        ∃ (τ₁ : ℂ) (x₁ : FullPhaseSpace N d) (Fc : CenteredMeroFun N d m D),
          (τ₁, x₁) ∈ W ∧ (τ₁, x₁) ∈ F.reg ∧
          (τ₁, galileanUnshift m hM τ₁ x₁) ∈ Fc.reg ∧
          (∀ p ∈ Fc.reg,
            (p.1, galileanShift m (centerAtZero m τ₁ x₁) (totalMomentum m x₁) p.1 p.2) ∈ F.reg ∧
            Fc.val p =
              F.val (p.1, galileanShift m (centerAtZero m τ₁ x₁) (totalMomentum m x₁) p.1 p.2))

/-- External bridge 2: packages connectedness of `nondegPosSet` (§1.1 + Gunning–Rossi),
    polynomial nonvanishing on `nondegPosSet` inside `F.reg`, and the §8 orthogonal velocity
    decomposition, surjective holomorphic submersion verification, meromorphic/entire descent,
    and global extension on `D × 𝒳` and `D × 𝒳_full`.
    Nonemptiness of `nondegPosSet`, punctured quadric fiber connectedness, isotropic dual
    vectors, isotropic polynomial sections, rationality descent, and the full-frame polynomial
    base change are proved directly in Lean. -/
structure SubmersionDescentBridge (N d : ℕ) (m : Fin N → ℝ) (D : Set ℂ) : Prop where
  /-- Connectedness of `nondegPosSet`: combines §1 connectedness of the distance cover
      `CenteredPosSpace` (via sign-flip loops) with Gunning–Rossi preservation of connectedness
      after removing the proper complex analytic subset `{det(B_q B_q^*) = 0}`. -/
  nondegPos_connected :
    (nondegPosSet (N := N) (d := d) m).Nonempty →
    IsPreconnected (nondegPosSet (N := N) (d := d) m)
  /-- Complex identity theorem on connected `D × 𝒳`: a phase-space polynomial `Q` not identically
      zero on `D × 𝒳` is nonzero at some point over `nondegPosSet m` in any open dense `F.reg`. -/
  phasePoly_ne_zero_on_nondegPos_centered :
    ∀ (F : CenteredMeroFun N d m D) (Q : MvPolynomial (PhasePolyIdx N d) ℂ),
      (∃ τ ∈ D, ∃ x : CenteredPhaseSpace N d m, evalPhasePoly Q τ x.toFullPhaseSpace ≠ 0) →
      ∃ (τ₀ : ℂ) (x₀ : CenteredPhaseSpace N d m),
        (τ₀, x₀) ∈ F.reg ∧
        (⟨x₀.q, x₀.r, x₀.r_diag, x₀.r_symm, x₀.r_ne, x₀.r_sq, x₀.cm_q⟩ :
          CenteredPosSpace N d m) ∈ nondegPosSet m ∧
        evalPhasePoly Q τ₀ x₀.toFullPhaseSpace ≠ 0
  /-- Complex identity theorem on connected `D × 𝒳_full`: a phase-space polynomial `Q` not
      identically zero on `D × 𝒳_full` is nonzero at some point whose unshifted position lies
      in `nondegPosSet m` in `F.reg`. -/
  phasePoly_ne_zero_on_nondegPos_full :
    (hM : totalMass m ≠ 0) →
    ∀ (F : FullMeroFun N d D) (Q : MvPolynomial (PhasePolyIdx N d) ℂ),
      (∃ τ ∈ D, ∃ x : FullPhaseSpace N d, evalPhasePoly Q τ x ≠ 0) →
      ∃ (τ₀ : ℂ) (x₀ : FullPhaseSpace N d),
        (τ₀, x₀) ∈ F.reg ∧
        let xr := galileanUnshift m hM τ₀ x₀
        (⟨xr.q, xr.r, xr.r_diag, xr.r_symm, xr.r_ne, xr.r_sq, xr.cm_q⟩ :
          CenteredPosSpace N d m) ∈ nondegPosSet m ∧
        evalPhasePoly Q τ₀ x₀ ≠ 0
  /-- Holomorphic surjective-submersion descent with connected fibers (Gunning–Rossi):
      given connected `nondegPosSet` and nonempty connected punctured quadric velocity fibers
      (proved in Lean §8), any meromorphic function `F` on `D × 𝒳` with `DifferentialDepCentered F`
      descends to a `BaseMeroFun (CenteredBase d)` `G`, entire when `F` is holomorphic. -/
  centered_submersion_descent :
    IsOpen D → IsPreconnected D → D.Nonempty →
    (nondegPosSet (N := N) (d := d) m).Nonempty →
    IsPreconnected (nondegPosSet (N := N) (d := d) m) →
    (∀ x : CenteredPosSpace N d m, x ∈ nondegPosSet m →
      ∀ c : ℂ, (puncturedQuadricFiber m x.q c).Nonempty ∧
        IsPreconnected (puncturedQuadricFiber m x.q c)) →
    ∀ (F : CenteredMeroFun N d m D), DifferentialDepCentered F →
      ∃ G : BaseMeroFun (CenteredBase d),
        IsPullbackCentered F G ∧
        (IsHolomorphicCentered F → IsEntireBase G)
  /-- Holomorphic surjective-submersion descent with connected fibers and passive center-of-mass
      parameters `(𝒫, A) ∈ ℂ^{2d}` (Gunning–Rossi): descends `F : FullMeroFun N d D` with
      `DifferentialDepFull m F` to a `BaseMeroFun (FullBase d)` `G_rel` in relative base
      coordinates `(H_rel, L_rel, 𝒫, A)`, entire when `F` is holomorphic.
      Lean then applies the explicit polynomial inverse base change to obtain `G` on
      `(H_full, L_full, 𝒫, A)` and proves rationality directly via isotropic polynomial sections. -/
  full_submersion_descent_rel :
    (hM : totalMass m ≠ 0) →
    IsOpen D → IsPreconnected D → D.Nonempty →
    (nondegPosSet (N := N) (d := d) m).Nonempty →
    IsPreconnected (nondegPosSet (N := N) (d := d) m) →
    (∀ x : CenteredPosSpace N d m, x ∈ nondegPosSet m →
      ∀ c : ℂ, (puncturedQuadricFiber m x.q c).Nonempty ∧
        IsPreconnected (puncturedQuadricFiber m x.q c)) →
    ∀ (F : FullMeroFun N d D), DifferentialDepFull m F →
      ∃ G_rel : BaseMeroFun (FullBase d),
        (∀ (τ : ℂ) (x : FullPhaseSpace N d),
          (τ, x) ∈ F.reg →
          let xr := galileanUnshift m hM τ x
          let b_rel : FullBase d :=
            (energyH m xr.toFullPhaseSpace, angMomL m xr.toFullPhaseSpace,
              totalMomentum m x, centerAtZero m τ x)
          b_rel ∈ G_rel.reg → F.val (τ, x) = G_rel.val b_rel) ∧
        (IsHolomorphicFull F → IsEntireBase G_rel)

end NBodyMeromorphic
