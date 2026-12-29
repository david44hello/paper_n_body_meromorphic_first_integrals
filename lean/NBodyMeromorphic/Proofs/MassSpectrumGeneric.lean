-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NBodyMeromorphic.Defs.Basic
public import NBodyMeromorphic.Proofs.CollinearMinimizer
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Order.Filter.Finite
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Section 6.2: Witness by Successive Exterior Bodies and Generic Mass Simplicity for All `N ≥ 3`

Proves:
1. Exterior test-point root `F(z) = z - ∑ m_i / (z - x_i)² = 0` and recursion `ℓ ↦ 1 + 3ℓ`.
2. Base two-body witness and inductive limit giving simple nontrivial collinear spectrum.
3. Existence of a positive mass vector `m : Fin N → ℝ` with simple nontrivial collinear spectrum
   for every `N ≥ 3` (pure Mathlib, zero external hypotheses!).
4. Any semialgebraic subset of `ℝ^n` with empty interior lies in a `ProperRealAlgebraicSubset n`.
5. Given `TarskiSeidenbergQE`, the set of positive mass vectors without a simple collinear
   ordering lies in a `ProperRealAlgebraicSubset N` for every `N ≥ 3`.
-/

noncomputable section

open scoped BigOperators Matrix Topology

namespace NBodyMeromorphic

/-! ## Part 1: Semialgebraic Sets with Empty Interior -/

private lemma isOpen_posList {n : ℕ} :
    ∀ (qs : List (MvPolynomial (Fin n) ℝ)),
      IsOpen {x : Fin n → ℝ | ∀ q ∈ qs, 0 < MvPolynomial.eval x q}
  | [] => by
    have h : {x : Fin n → ℝ |
        ∀ q ∈ ([] : List (MvPolynomial (Fin n) ℝ)), 0 < MvPolynomial.eval x q} = Set.univ := by
      apply Set.ext
      intro x
      simp
    rw [h]
    exact isOpen_univ
  | q :: qs => by
    have h : {x : Fin n → ℝ | ∀ r ∈ q :: qs, 0 < MvPolynomial.eval x r} =
        {x : Fin n → ℝ | 0 < MvPolynomial.eval x q} ∩
          {x : Fin n → ℝ | ∀ r ∈ qs, 0 < MvPolynomial.eval x r} := by
      apply Set.ext
      intro x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, List.mem_cons]
      constructor
      · intro hx
        exact ⟨hx q (Or.inl rfl), fun r hr => hx r (Or.inr hr)⟩
      · rintro ⟨hq, hqs⟩ r (rfl | hr)
        · exact hq
        · exact hqs r hr
    rw [h]
    exact (isOpen_lt continuous_const (MvPolynomial.continuous_eval q)).inter (isOpen_posList qs)

private lemma exists_nonzero_eq_of_empty_interior {n : ℕ} (B : BasicSemialg n)
    (hne : B.toSet.Nonempty) (hint : interior B.toSet = ∅) :
    ∃ p ∈ B.eqs, p ≠ 0 := by
  by_contra h_none
  have h_zero : ∀ p ∈ B.eqs, p = 0 := fun p hp =>
    Classical.not_not.mp fun hne' => h_none ⟨p, hp, hne'⟩
  have hset : B.toSet = {x : Fin n → ℝ | ∀ q ∈ B.pos, 0 < MvPolynomial.eval x q} := by
    apply Set.ext
    intro x
    simp only [BasicSemialg.toSet, Set.mem_ofPred_eq]
    constructor
    · exact fun hx => hx.2
    · intro hx
      refine ⟨fun p hp => ?_, hx⟩
      rw [h_zero p hp, map_zero]
  have hopen : IsOpen B.toSet := by
    rw [hset]
    exact isOpen_posList B.pos
  rw [hopen.interior_eq] at hint
  exact hne.ne_empty hint

private lemma exists_nonzero_poly_on_list {n : ℕ} :
    ∀ (Bs : List (BasicSemialg n)),
      (∀ B ∈ Bs, interior B.toSet = ∅) →
      ∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ ∀ B ∈ Bs, ∀ x ∈ B.toSet, MvPolynomial.eval x P = 0
  | [], _ => ⟨1, one_ne_zero, fun _ hB => by simp at hB⟩
  | B :: Bs, hint => by
    obtain ⟨P₂, hP₂_ne, hP₂_zero⟩ :=
      exists_nonzero_poly_on_list Bs (fun B' hB' => hint B' (List.mem_cons.mpr (Or.inr hB')))
    by_cases hB : B.toSet.Nonempty
    · obtain ⟨P₁, hP₁_mem, hP₁_ne⟩ :=
        exists_nonzero_eq_of_empty_interior B hB (hint B (List.mem_cons.mpr (Or.inl rfl)))
      refine ⟨P₁ * P₂, mul_ne_zero hP₁_ne hP₂_ne, ?_⟩
      intro B' hB' x hx
      rw [map_mul]
      rcases List.mem_cons.mp hB' with rfl | hB'
      · rw [hx.1 P₁ hP₁_mem, zero_mul]
      · rw [hP₂_zero B' hB' x hx, mul_zero]
    · refine ⟨P₂, hP₂_ne, ?_⟩
      intro B' hB' x hx
      rcases List.mem_cons.mp hB' with rfl | hB'
      · exact False.elim (hB ⟨x, hx⟩)
      · exact hP₂_zero B' hB' x hx

/-- Any semialgebraic subset of `ℝ^n` with empty interior is contained in the zero locus of
    a nonzero real multivariate polynomial (`ProperRealAlgebraicSubset n S`). -/
theorem semialgebraic_empty_interior_subset_proper_algebraic {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (hint : interior S = ∅) :
    ProperRealAlgebraicSubset n S := by
  rcases hS with ⟨Bs, rfl⟩
  have hBs : ∀ B ∈ Bs, interior B.toSet = ∅ := by
    intro B hB
    apply Set.subset_empty_iff.mp
    rw [← hint]
    apply interior_mono
    intro x hx
    simp only [Set.mem_iUnion]
    exact ⟨B, hB, hx⟩
  obtain ⟨P, hP_ne, hP_zero⟩ := exists_nonzero_poly_on_list Bs hBs
  refine ⟨P, hP_ne, ?_⟩
  intro m hm
  simp only [Set.mem_iUnion] at hm
  rcases hm with ⟨B, hB, hmB⟩
  exact hP_zero B hB m hmB

/-! ## Part 2: Collinear Matrix, Mass Inner Product, Uniqueness, and Full Eigenbasis -/

private lemma mulVec_smul' {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (v : Fin N → ℝ) :
    M.mulVec (c • v) = c • M.mulVec v := by
  funext i
  simp only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma mulVec_sum' {N : ℕ} {ι : Type*} (M : Matrix (Fin N) (Fin N) ℝ) (S : Finset ι)
    (f : ι → Fin N → ℝ) :
    M.mulVec (∑ s ∈ S, f s) = ∑ s ∈ S, M.mulVec (f s) := by
  funext i
  simp only [Matrix.mulVec_apply_eq_sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma mulVec_mulVec' {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    (A * B).mulVec v = A.mulVec (B.mulVec v) := by
  funext i
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma collinearMatrix_mulVec_apply {N : ℕ} (m x u : Fin N → ℝ) (i : Fin N) :
    (collinearMatrix m x).mulVec u i =
      ∑ j : Fin N, if j ≠ i then m j * (u i - u j) / |x i - x j| ^ 3 else 0 := by
  rw [Matrix.mulVec_apply_eq_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [collinearMatrix, Matrix.of_apply, ↓reduceIte, Finset.sum_mul]
  have h1 : (∑ j ∈ Finset.univ.erase i,
      (if i = j then ∑ k : Fin N, if k ≠ i then m k / |x i - x k| ^ 3 else 0
       else -(m j / |x i - x j| ^ 3)) * u j) =
      ∑ j ∈ Finset.univ.erase i, (-(m j * u j / |x i - x j| ^ 3)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [hij, ↓reduceIte]
    ring
  have h2 : (∑ k : Fin N, (if k ≠ i then m k / |x i - x k| ^ 3 else 0) * u i) =
      ∑ j ∈ Finset.univ.erase i, (m j * u i / |x i - x j| ^ 3) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hji]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  symm
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp [hji]
  ring

private lemma collinearMatrix_mulVec_self_of_strictMono {N : ℕ} (m z : Fin N → ℝ)
    (hz : StrictMono z) (i : Fin N) :
    (collinearMatrix m z).mulVec z i =
      ∑ j : Fin N,
        if i < j then -(m j / (z j - z i) ^ 2)
        else if j < i then m j / (z i - z j) ^ 2
        else 0 := by
  rw [collinearMatrix_mulVec_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have hne : j ≠ i := ne_of_gt hij
    have hpos : 0 < z j - z i := sub_pos.mpr (hz hij)
    have habs : |z i - z j| = z j - z i := by
      rw [abs_sub_comm, abs_of_pos hpos]
    simp only [hne, hij, ne_eq, not_false_eq_true, ↓reduceIte, habs]
    have hne_z : z j - z i ≠ 0 := ne_of_gt hpos
    field_simp
    ring
  · by_cases hji : j < i
    · have hne : j ≠ i := ne_of_lt hji
      have hpos : 0 < z i - z j := sub_pos.mpr (hz hji)
      have habs : |z i - z j| = z i - z j := abs_of_pos hpos
      simp only [hne, hij, hji, ne_eq, not_false_eq_true, ↓reduceIte, habs]
      have hne_z : z i - z j ≠ 0 := ne_of_gt hpos
      field_simp
    · have heq : j = i := le_antisymm (not_lt.mp hij) (not_lt.mp hji)
      simp [heq]

private lemma massInner_comm {N : ℕ} (m u v : Fin N → ℝ) :
    massInner m u v = massInner m v u := by
  unfold massInner
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma massInner_smul_left {N : ℕ} (m : Fin N → ℝ) (c : ℝ) (u v : Fin N → ℝ) :
    massInner m (c • u) v = c * massInner m u v := by
  unfold massInner
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma massInner_smul_right {N : ℕ} (m : Fin N → ℝ) (c : ℝ) (u v : Fin N → ℝ) :
    massInner m u (c • v) = c * massInner m u v := by
  rw [massInner_comm, massInner_smul_left, massInner_comm]

private lemma massInner_sum_right {N : ℕ} {ι : Type*} (m u : Fin N → ℝ) (S : Finset ι)
    (f : ι → Fin N → ℝ) :
    massInner m u (∑ s ∈ S, f s) = ∑ s ∈ S, massInner m u (f s) := by
  unfold massInner
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma massInner_sum_left {N : ℕ} {ι : Type*} (m : Fin N → ℝ) (S : Finset ι)
    (f : ι → Fin N → ℝ) (v : Fin N → ℝ) :
    massInner m (∑ s ∈ S, f s) v = ∑ s ∈ S, massInner m (f s) v := by
  rw [massInner_comm, massInner_sum_right]
  refine Finset.sum_congr rfl fun s _ => massInner_comm m v (f s)

private lemma totalMass_pos {N : ℕ} (hN : 1 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) :
    0 < totalMass m := by
  unfold totalMass
  let i₀ : Fin N := ⟨0, by omega⟩
  exact lt_of_lt_of_le (hm i₀)
    (Finset.single_le_sum (fun i _ => (hm i).le) (Finset.mem_univ i₀))

private lemma strictMono_ne_zero {N : ℕ} (hN : 2 ≤ N) {x : Fin N → ℝ} (hx : StrictMono x) :
    x ≠ 0 := by
  intro h0
  have hlt : x ⟨0, by omega⟩ < x ⟨1, by omega⟩ := hx (by simp [Fin.lt_def])
  simp [h0] at hlt

private lemma massInner_self_pos {N : ℕ} {m u : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hu : u ≠ 0) :
    0 < massInner m u u := by
  have hex : ∃ i₀ : Fin N, u i₀ ≠ 0 := by
    by_contra h
    apply hu
    funext i
    exact Classical.not_not.mp fun hi => h ⟨i, hi⟩
  rcases hex with ⟨i₀, hi₀⟩
  unfold massInner
  have hpos : 0 < m i₀ * u i₀ * u i₀ := by
    have hsq : 0 < (u i₀) ^ 2 := sq_pos_of_ne_zero hi₀
    nlinarith [hm i₀]
  refine lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun i => m i * u i * u i) (fun i _ => ?_) (Finset.mem_univ i₀))
  nlinarith [hm i, sq_nonneg (u i)]

private lemma massInner_collinearMatrix_nonneg {N : ℕ} {m x : Fin N → ℝ}
    (hm : ∀ i, 0 ≤ m i) (u : Fin N → ℝ) :
    0 ≤ massInner m u ((collinearMatrix m x).mulVec u) := by
  have h2 : 2 * massInner m u ((collinearMatrix m x).mulVec u) =
      ∑ i : Fin N, ∑ j : Fin N,
        if j ≠ i then m i * m j * (u i - u j) ^ 2 / |x i - x j| ^ 3 else 0 := by
    have hexp : massInner m u ((collinearMatrix m x).mulVec u) =
        ∑ i : Fin N, ∑ j : Fin N,
          if j ≠ i then m i * m j * u i * (u i - u j) / |x i - x j| ^ 3 else 0 := by
      unfold massInner
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [collinearMatrix_mulVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j ≠ i
      · simp [hji]; ring
      · simp [hji]
    have hswap : (∑ i : Fin N, ∑ j : Fin N,
          if j ≠ i then m i * m j * u i * (u i - u j) / |x i - x j| ^ 3 else 0) =
        ∑ i : Fin N, ∑ j : Fin N,
          if j ≠ i then m i * m j * u j * (u j - u i) / |x i - x j| ^ 3 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j ≠ i
      · have hij : i ≠ j := hji.symm
        simp only [hji, hij, ne_eq, not_false_eq_true, ↓reduceIte, abs_sub_comm (x j) (x i)]
        ring
      · have hij : ¬ (i ≠ j) := fun h => hji h.symm
        simp [hji, hij]
    rw [two_mul, hexp]
    nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j ≠ i
    · simp [hji]; ring
    · simp [hji]
  have hnonneg : 0 ≤ 2 * massInner m u ((collinearMatrix m x).mulVec u) := by
    rw [h2]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    by_cases hji : j ≠ i
    · simp only [hji, ne_eq, not_false_eq_true, ↓reduceIte]
      exact div_nonneg (mul_nonneg (mul_nonneg (hm i) (hm j)) (sq_nonneg _))
        (pow_nonneg (abs_nonneg _) 3)
    · simp [hji]
  linarith

private lemma eq_of_strictMono_of_euler_lagrange {N : ℕ} {m x y : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : StrictMono x) (hy : StrictMono y)
    (hx_el : (collinearMatrix m x).mulVec x = x) (hy_el : (collinearMatrix m y).mulVec y = y) :
    x = y := by
  let term : (Fin N → ℝ) → Fin N → Fin N → ℝ := fun z i j =>
    if i < j then -(m j / (z j - z i) ^ 2)
    else if j < i then m j / (z i - z j) ^ 2
    else 0
  have hsum : 2 * ∑ i : Fin N, m i * (x i - y i) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N,
        (m i * (x i - y i) * (term x i j - term y i j) +
         m j * (x j - y j) * (term x j i - term y j i)) := by
    have h1 : ∑ i : Fin N, m i * (x i - y i) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, m i * (x i - y i) * (term x i j - term y i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hxi : x i = ∑ j : Fin N, term x i j := by
        have := congr_fun hx_el i
        rw [collinearMatrix_mulVec_self_of_strictMono m x hx i] at this
        exact this.symm
      have hyi : y i = ∑ j : Fin N, term y i j := by
        have := congr_fun hy_el i
        rw [collinearMatrix_mulVec_self_of_strictMono m y hy i] at this
        exact this.symm
      calc
        m i * (x i - y i) ^ 2 = m i * (x i - y i) * (x i - y i) := by ring
        _ = m i * (x i - y i) * ((∑ j : Fin N, term x i j) - ∑ j : Fin N, term y i j) := by
              rw [← hxi, ← hyi]
        _ = ∑ j : Fin N, m i * (x i - y i) * (term x i j - term y i j) := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : (∑ i : Fin N, ∑ j : Fin N, m i * (x i - y i) * (term x i j - term y i j)) =
        ∑ i : Fin N, ∑ j : Fin N, m j * (x j - y j) * (term x j i - term y j i) := by
      rw [Finset.sum_comm]
    rw [two_mul, h1]
    nth_rw 2 [h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
  have hle : 2 * ∑ i : Fin N, m i * (x i - y i) ^ 2 ≤ 0 := by
    rw [hsum]
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    by_cases hij : i < j
    · have hnot_ji : ¬ (j < i) := not_lt_of_gt hij
      have ha : 0 < x j - x i := sub_pos.mpr (hx hij)
      have hb : 0 < y j - y i := sub_pos.mpr (hy hij)
      simp only [term, hij, hnot_ji, ↓reduceIte]
      have hid : m i * (x i - y i) * (-(m j / (x j - x i) ^ 2) - -(m j / (y j - y i) ^ 2)) +
          m j * (x j - y j) * (m i / (x j - x i) ^ 2 - m i / (y j - y i) ^ 2) =
          -(m i * m j * ((x j - x i) - (y j - y i)) ^ 2 * ((x j - x i) + (y j - y i)) /
            ((x j - x i) ^ 2 * (y j - y i) ^ 2)) := by
        have ha_ne : x j - x i ≠ 0 := ne_of_gt ha
        have hb_ne : y j - y i ≠ 0 := ne_of_gt hb
        field_simp
        ring
      rw [hid, neg_nonpos]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (hm i).le (hm j).le) (sq_nonneg _)) (by linarith))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · by_cases hji : j < i
      · have ha : 0 < x i - x j := sub_pos.mpr (hx hji)
        have hb : 0 < y i - y j := sub_pos.mpr (hy hji)
        simp only [term, hij, hji, ↓reduceIte]
        have hid : m i * (x i - y i) * (m j / (x i - x j) ^ 2 - m j / (y i - y j) ^ 2) +
            m j * (x j - y j) * (-(m i / (x i - x j) ^ 2) - -(m i / (y i - y j) ^ 2)) =
            -(m i * m j * ((x i - x j) - (y i - y j)) ^ 2 * ((x i - x j) + (y i - y j)) /
              ((x i - x j) ^ 2 * (y i - y j) ^ 2)) := by
          have ha_ne : x i - x j ≠ 0 := ne_of_gt ha
          have hb_ne : y i - y j ≠ 0 := ne_of_gt hb
          field_simp
          ring
        rw [hid, neg_nonpos]
        exact div_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (hm i).le (hm j).le) (sq_nonneg _)) (by linarith))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      · simp only [term, hij, hji, ↓reduceIte]
        linarith
  funext i₀
  have hsingle : m i₀ * (x i₀ - y i₀) ^ 2 ≤ ∑ i : Fin N, m i * (x i - y i) ^ 2 :=
    Finset.single_le_sum (f := fun i => m i * (x i - y i) ^ 2)
      (fun i _ => mul_nonneg (hm i).le (sq_nonneg _)) (Finset.mem_univ i₀)
  have hsq_le : (x i₀ - y i₀) ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have : 0 < m i₀ * (x i₀ - y i₀) ^ 2 := mul_pos (hm i₀) hpos
    linarith
  have hsq_zero : (x i₀ - y i₀) ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
  linarith [sq_eq_zero_iff.mp hsq_zero]

private def fullEig {N : ℕ} (hN : 3 ≤ N) (lam : Fin (N - 2) → ℝ) (s : Fin N) : ℝ :=
  if hs0 : s.1 = 0 then 0
  else if hs1 : s.1 = 1 then 1
  else lam ⟨s.1 - 2, by have := s.2; omega⟩

private def fullVec {N : ℕ} (hN : 3 ≤ N) (m x : Fin N → ℝ) (e : Fin (N - 2) → Fin N → ℝ)
    (s : Fin N) : Fin N → ℝ :=
  if hs0 : s.1 = 0 then (1 / Real.sqrt (totalMass m)) • (fun _ => 1)
  else if hs1 : s.1 = 1 then (1 / Real.sqrt (massInner m x x)) • x
  else e ⟨s.1 - 2, by have := s.2; omega⟩

private lemma fullVec_mulVec {N : ℕ} (hN : 3 ≤ N) {m x : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : IsOrderedMinimizer m x)
    {lam : Fin (N - 2) → ℝ} {e : Fin (N - 2) → Fin N → ℝ}
    (heig : ∀ a, (collinearMatrix m x).mulVec (e a) = lam a • e a) (s : Fin N) :
    (collinearMatrix m x).mulVec (fullVec hN m x e s) =
      fullEig hN lam s • fullVec hN m x e s := by
  unfold fullVec fullEig
  by_cases hs0 : s.1 = 0
  · simp only [hs0, ↓reduceDIte, mulVec_smul', collinearMatrix_selfAdjoint.2, smul_zero, zero_smul]
  · by_cases hs1 : s.1 = 1
    · simp [hs1, mulVec_smul', (collinearMinimizer_euler_lagrange (by omega) hm hx).1]
    · simp only [hs0, hs1, ↓reduceDIte]
      exact heig _

private lemma fullVec_orthonormal {N : ℕ} (hN : 3 ≤ N) {m x : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : IsOrderedMinimizer m x)
    {e : Fin (N - 2) → Fin N → ℝ}
    (horth : ∀ a, massInner m (fun _ => 1) (e a) = 0 ∧ massInner m x (e a) = 0)
    (hon : ∀ a b, massInner m (e a) (e b) = if a = b then 1 else 0) (s t : Fin N) :
    massInner m (fullVec hN m x e s) (fullVec hN m x e t) = if s = t then 1 else 0 := by
  have hM_pos : 0 < totalMass m := totalMass_pos (by omega) hm
  have hX_pos : 0 < massInner m x x :=
    massInner_self_pos hm (strictMono_ne_zero (by omega) hx.1)
  have h11 : massInner m (fun _ => 1) (fun _ => 1) = totalMass m := by
    unfold massInner totalMass
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h1x : massInner m (fun _ => 1) x = 0 :=
    (collinearMinimizer_euler_lagrange (by omega) hm hx).2.1
  unfold fullVec
  by_cases hs0 : s.1 = 0
  · by_cases ht0 : t.1 = 0
    · have hst : s = t := Fin.ext (by omega)
      simp only [ht0, hst, ↓reduceDIte, ↓reduceIte, massInner_smul_left, massInner_smul_right,
        h11]
      have hne : Real.sqrt (totalMass m) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM_pos)
      field_simp
      rw [Real.sq_sqrt hM_pos.le]
    · have hst : s ≠ t := fun h => ht0 (h ▸ hs0)
      by_cases ht1 : t.1 = 1
      · simp [hs0, ht1, hst, massInner_smul_left, massInner_smul_right, h1x]
      · simp [hs0, ht0, ht1, hst, massInner_smul_left, (horth _).1]
  · by_cases hs1 : s.1 = 1
    · by_cases ht0 : t.1 = 0
      · have hst : s ≠ t := fun h => hs0 (h ▸ ht0)
        simp [hs1, ht0, hst, massInner_smul_left, massInner_smul_right, massInner_comm m x _, h1x]
      · by_cases ht1 : t.1 = 1
        · have hst : s = t := Fin.ext (by omega)
          simp [ht1, hst, massInner_smul_left, massInner_smul_right]
          have hne : Real.sqrt (massInner m x x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
          field_simp
          rw [Real.sq_sqrt hX_pos.le]
        · have hst : s ≠ t := fun h => ht1 (h ▸ hs1)
          simp [hs1, ht0, ht1, hst, massInner_smul_left, (horth _).2]
    · by_cases ht0 : t.1 = 0
      · have hst : s ≠ t := fun h => hs0 (h ▸ ht0)
        simp [hs0, hs1, ht0, hst, massInner_smul_right, massInner_comm m _ (fun _ => 1), (horth _).1]
      · by_cases ht1 : t.1 = 1
        · have hst : s ≠ t := fun h => hs1 (h ▸ ht1)
          simp [hs0, hs1, ht1, hst, massInner_smul_right, massInner_comm m _ x, (horth _).2]
        · simp only [hs0, hs1, ht0, ht1, ↓reduceDIte, hon]
          have heq_iff : (⟨s.1 - 2, by have := s.2; omega⟩ : Fin (N - 2)) =
              ⟨t.1 - 2, by have := t.2; omega⟩ ↔ s = t := by
            simp only [Fin.ext_iff]
            omega
          by_cases hst : s = t
          · rw [ite_eq_left (heq_iff.mpr hst), ite_eq_left hst]
          · rw [ite_eq_right (fun h => hst (heq_iff.mp h)), ite_eq_right hst]

private def fullVecMatrix {N : ℕ} (hN : 3 ≤ N) (m x : Fin N → ℝ) (e : Fin (N - 2) → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i s => fullVec hN m x e s i

private lemma fullVecMatrix_left_inv {N : ℕ} (hN : 3 ≤ N) {m x : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : IsOrderedMinimizer m x)
    {e : Fin (N - 2) → Fin N → ℝ}
    (horth : ∀ a, massInner m (fun _ => 1) (e a) = 0 ∧ massInner m x (e a) = 0)
    (hon : ∀ a b, massInner m (e a) (e b) = if a = b then 1 else 0) :
    ((fullVecMatrix hN m x e)ᵀ * Matrix.diagonal m) * fullVecMatrix hN m x e = 1 := by
  let Q := fullVecMatrix hN m x e
  apply Matrix.ext
  intro s t
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrow : ∀ j : Fin N, (Qᵀ * Matrix.diagonal m) s j = m j * fullVec hN m x e s j := by
    intro j
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [Q, fullVecMatrix, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.diagonal_apply_eq]
      ring
    · intro k _ hkj
      simp [Matrix.diagonal_apply_ne _ hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hsum : (∑ j : Fin N, (Qᵀ * Matrix.diagonal m) s j * Q j t) =
      massInner m (fullVec hN m x e s) (fullVec hN m x e t) := by
    unfold massInner
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hrow j]
    simp only [Q, fullVecMatrix, Matrix.of_apply]
  rw [hsum, fullVec_orthonormal hN hm hx horth hon s t]

private lemma approx_eigenvalue_of_orthonormal_basis {N : ℕ} (hN : 3 ≤ N) {m x : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : IsOrderedMinimizer m x)
    {lam : Fin (N - 2) → ℝ} {e : Fin (N - 2) → Fin N → ℝ}
    (heig : ∀ a, (collinearMatrix m x).mulVec (e a) = lam a • e a)
    (horth : ∀ a, massInner m (fun _ => 1) (e a) = 0 ∧ massInner m x (e a) = 0)
    (hon : ∀ a b, massInner m (e a) (e b) = if a = b then 1 else 0)
    {v : Fin N → ℝ} {μ δ : ℝ} (hδ : 0 < δ) (hμ : 1 + δ ≤ μ) (hv_norm : massInner m v v = 1)
    (hv_res : massInner m ((collinearMatrix m x).mulVec v - μ • v)
        ((collinearMatrix m x).mulVec v - μ • v) < δ ^ 2) :
    ∃ a : Fin (N - 2), |lam a - μ| < δ := by
  let u := fullVec hN m x e
  let eig := fullEig hN lam
  let Q := fullVecMatrix hN m x e
  let c : Fin N → ℝ := fun s => massInner m (u s) v
  have hright : Q * (Qᵀ * Matrix.diagonal m) = 1 :=
    mul_eq_one_comm.mp (fullVecMatrix_left_inv hN hm hx horth hon)
  have hc_vec : (Qᵀ * Matrix.diagonal m).mulVec v = c := by
    funext s
    rw [Matrix.mulVec_apply_eq_sum]
    unfold c massInner
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [Q, fullVecMatrix, u, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.diagonal_apply_eq]
      ring
    · intro k _ hkj
      simp [Matrix.diagonal_apply_ne _ hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hv_exp : v = ∑ s : Fin N, c s • u s := by
    calc
      v = (1 : Matrix (Fin N) (Fin N) ℝ).mulVec v := by
            funext i
            rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single i]
            · simp
            · intro j _ hji
              simp [Matrix.one_apply_ne hji.symm]
            · intro hi
              exact False.elim (hi (Finset.mem_univ i))
      _ = (Q * (Qᵀ * Matrix.diagonal m)).mulVec v := by rw [hright]
      _ = Q.mulVec c := by rw [mulVec_mulVec', hc_vec]
      _ = ∑ s : Fin N, c s • u s := by
            funext i
            simp only [Matrix.mulVec_apply_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Q, fullVecMatrix, u, Matrix.of_apply]
            refine Finset.sum_congr rfl fun s _ => mul_comm _ _
  have horth_sum : ∀ d : Fin N → ℝ,
      massInner m (∑ s : Fin N, d s • u s) (∑ t : Fin N, d t • u t) = ∑ s : Fin N, (d s) ^ 2 := by
    intro d
    rw [massInner_sum_left]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [massInner_sum_right, Finset.sum_eq_single s]
    · rw [massInner_smul_left, massInner_smul_right, fullVec_orthonormal hN hm hx horth hon s s,
        ite_eq_left rfl]
      ring
    · intro t _ hts
      rw [massInner_smul_left, massInner_smul_right, fullVec_orthonormal hN hm hx horth hon s t,
        ite_eq_right hts.symm]
      ring
    · intro hs
      exact False.elim (hs (Finset.mem_univ s))
  have hc_sum : ∑ s : Fin N, (c s) ^ 2 = 1 := by
    rw [← horth_sum c, ← hv_exp, hv_norm]
  have hres_vec : (collinearMatrix m x).mulVec v - μ • v =
      ∑ s : Fin N, ((eig s - μ) * c s) • u s := by
    nth_rw 1 [hv_exp]
    nth_rw 1 [hv_exp]
    rw [mulVec_sum']
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hmul : (collinearMatrix m x).mulVec (c s • u s) i = c s * (eig s * u s i) := by
      rw [mulVec_smul', fullVec_mulVec hN hm hx heig s]
      simp [u, eig, smul_eq_mul]
    rw [hmul]
    ring
  have hres_sum : massInner m ((collinearMatrix m x).mulVec v - μ • v)
      ((collinearMatrix m x).mulVec v - μ • v) = ∑ s : Fin N, ((eig s - μ) * c s) ^ 2 := by
    rw [hres_vec, horth_sum]
  by_contra h_none
  push Not at h_none
  have hlow : ∀ s : Fin N, δ ^ 2 * (c s) ^ 2 ≤ ((eig s - μ) * c s) ^ 2 := by
    intro s
    have hsq_eig : δ ^ 2 ≤ (eig s - μ) ^ 2 := by
      unfold eig fullEig
      by_cases hs0 : s.1 = 0
      · simp only [hs0, ↓reduceDIte]
        nlinarith
      · by_cases hs1 : s.1 = 1
        · simp [hs1]
          nlinarith
        · simp only [hs0, hs1, ↓reduceDIte]
          have habs := h_none ⟨s.1 - 2, by have := s.2; omega⟩
          have hsq1 : (lam ⟨s.1 - 2, by have := s.2; omega⟩ - μ) ^ 2 =
              |lam ⟨s.1 - 2, by have := s.2; omega⟩ - μ| ^ 2 := (sq_abs _).symm
          rw [hsq1]
          nlinarith [abs_nonneg (lam ⟨s.1 - 2, by have := s.2; omega⟩ - μ)]
    calc
      δ ^ 2 * (c s) ^ 2 ≤ (eig s - μ) ^ 2 * (c s) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq_eig (sq_nonneg _)
      _ = ((eig s - μ) * c s) ^ 2 := by ring
  have hsum_low : δ ^ 2 ≤ ∑ s : Fin N, ((eig s - μ) * c s) ^ 2 := by
    calc
      δ ^ 2 = δ ^ 2 * ∑ s : Fin N, (c s) ^ 2 := by rw [hc_sum, mul_one]
      _ = ∑ s : Fin N, δ ^ 2 * (c s) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ s : Fin N, ((eig s - μ) * c s) ^ 2 := Finset.sum_le_sum fun s _ => hlow s
  rw [hres_sum] at hv_res
  linarith

private lemma collinearMatrix_charpoly_eq_prod {N : ℕ} (hN : 3 ≤ N) {m x : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : IsOrderedMinimizer m x)
    {lam : Fin (N - 2) → ℝ} {e : Fin (N - 2) → Fin N → ℝ}
    (heig : ∀ a, (collinearMatrix m x).mulVec (e a) = lam a • e a)
    (horth : ∀ a, massInner m (fun _ => 1) (e a) = 0 ∧ massInner m x (e a) = 0)
    (hon : ∀ a b, massInner m (e a) (e b) = if a = b then 1 else 0) :
    (collinearMatrix m x).charpoly =
      ∏ s : Fin N, (Polynomial.X - Polynomial.C (fullEig hN lam s)) := by
  let Q := fullVecMatrix hN m x e
  have hleft := fullVecMatrix_left_inv hN hm hx horth hon
  have hQ_det : Q.det ≠ 0 := by
    intro h0
    have h1 : ((Qᵀ * Matrix.diagonal m) * Q).det = (1 : Matrix (Fin N) (Fin N) ℝ).det :=
      congr_arg Matrix.det hleft
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hAQ : collinearMatrix m x * Q = Q * Matrix.diagonal (fullEig hN lam) := by
    apply Matrix.ext
    intro i s
    have hlhs : (collinearMatrix m x * Q) i s =
        (collinearMatrix m x).mulVec (fullVec hN m x e s) i := rfl
    rw [hlhs, fullVec_mulVec hN hm hx heig s, Matrix.mul_apply, Finset.sum_eq_single s]
    · simp only [Q, fullVecMatrix, Matrix.of_apply, Matrix.diagonal_apply_eq, Pi.smul_apply,
        smul_eq_mul]
      ring
    · intro t _ hts
      simp [Matrix.diagonal_apply_ne _ hts]
    · intro hs
      exact False.elim (hs (Finset.mem_univ s))
  rw [Matrix.charpoly_eq_of_mul_eq_mul hQ_det hAQ, Matrix.charpoly_diagonal]

/-! ## Part 3: Witness by Successive Exterior Bodies (`exists_positive_mass_simple_spectrum`) -/

private def extFunc {k : ℕ} (m x : Fin k → ℝ) (w : ℝ) : ℝ :=
  w - ∑ i : Fin k, m i / (w - x i) ^ 2

private def extEll {k : ℕ} (m x : Fin k → ℝ) (w : ℝ) : ℝ :=
  ∑ i : Fin k, m i / (w - x i) ^ 3

private lemma extFunc_strictMono {k : ℕ} {m x : Fin k → ℝ} (hm : ∀ i, 0 < m i)
    {w₁ w₂ : ℝ} (hw₁ : ∀ i, x i < w₁) (h12 : w₁ < w₂) :
    extFunc m x w₁ < extFunc m x w₂ := by
  unfold extFunc
  have hsum : (∑ i : Fin k, m i / (w₂ - x i) ^ 2) ≤ ∑ i : Fin k, m i / (w₁ - x i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hpos1 : 0 < w₁ - x i := sub_pos.mpr (hw₁ i)
    have hlt_sq : (w₁ - x i) ^ 2 < (w₂ - x i) ^ 2 := by nlinarith
    exact le_of_lt (div_lt_div_of_pos_left (hm i) (sq_pos_of_pos hpos1) hlt_sq)
  linarith

private lemma exists_extFunc_root {k : ℕ} (hk : 2 ≤ k) {m x : Fin k → ℝ}
    (hm : ∀ i, 0 < m i) (hx : StrictMono x) :
    ∃ z : ℝ, x ⟨k - 1, by omega⟩ < z ∧ extFunc m x z = 0 := by
  let i_last : Fin k := ⟨k - 1, by omega⟩
  have hx_le : ∀ i : Fin k, x i ≤ x i_last := fun i =>
    hx.monotone (Fin.le_def.mpr (by have := i.2; simp [i_last]; omega))
  let denom : ℝ := 2 * (|x i_last| + 1)
  have hdenom_pos : 0 < denom := by
    have : 0 ≤ |x i_last| := abs_nonneg _
    linarith
  let δ : ℝ := min (1 / 2) (Real.sqrt (m i_last / denom))
  have hrad_pos : 0 < m i_last / denom := div_pos (hm i_last) hdenom_pos
  have hsqrt_pos : 0 < Real.sqrt (m i_last / denom) := by
    rw [← Real.sqrt_zero]
    exact Real.sqrt_lt_sqrt le_rfl hrad_pos
  have hδ_pos : 0 < δ := lt_min (by norm_num) hsqrt_pos
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_sqrt : δ ≤ Real.sqrt (m i_last / denom) := min_le_right _ _
  have hδ_sq : δ ^ 2 ≤ m i_last / denom := by
    calc
      δ ^ 2 ≤ (Real.sqrt (m i_last / denom)) ^ 2 := by nlinarith
      _ = m i_last / denom := Real.sq_sqrt hrad_pos.le
  let a : ℝ := x i_last + δ
  let b : ℝ := |x i_last| + 1 + ∑ i : Fin k, m i
  have hsum_m_nonneg : 0 ≤ ∑ i : Fin k, m i := Finset.sum_nonneg fun i _ => (hm i).le
  have hx_abs : x i_last ≤ |x i_last| := le_abs_self _
  have hab : a ≤ b := by linarith
  have ha_neg : extFunc m x a < 0 := by
    unfold extFunc
    have hsingle : m i_last / δ ^ 2 ≤ ∑ i : Fin k, m i / (a - x i) ^ 2 := by
      have heq : m i_last / δ ^ 2 = m i_last / (a - x i_last) ^ 2 := by
        simp [a]
      rw [heq]
      exact Finset.single_le_sum (f := fun i => m i / (a - x i) ^ 2)
        (fun i _ => div_nonneg (hm i).le (sq_nonneg _)) (Finset.mem_univ i_last)
    have ha_lt : a < m i_last / δ ^ 2 := by
      have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      rw [lt_div_iff₀ hδ2_pos]
      have ha_le : a < denom := by
        dsimp only [a, denom]
        linarith [abs_nonneg (x i_last)]
      have hmul : δ ^ 2 * denom ≤ m i_last := (le_div_iff₀ hdenom_pos).mp hδ_sq
      nlinarith
    linarith
  have hb_pos : 0 < extFunc m x b := by
    unfold extFunc
    have hsum_le : (∑ i : Fin k, m i / (b - x i) ^ 2) ≤ ∑ i : Fin k, m i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hbi : 1 ≤ b - x i := by
        have hxi : x i ≤ |x i_last| := le_trans (hx_le i) hx_abs
        dsimp only [b]
        linarith
      have hbi2 : 1 ≤ (b - x i) ^ 2 := by nlinarith
      exact div_le_self (hm i).le hbi2
    dsimp only [b]
    linarith [abs_nonneg (x i_last)]
  have hcont : ContinuousOn (extFunc m x) (Set.Icc a b) := by
    unfold extFunc
    refine continuousOn_id.sub (continuousOn_finsetSum Finset.univ fun i _ => ?_)
    refine continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2) ?_
    intro w hw
    have hxi := hx_le i
    have : 0 < w - x i := by
      dsimp only [a] at hw
      linarith [hw.1]
    exact pow_ne_zero 2 (ne_of_gt this)
  have h0_mem : (0 : ℝ) ∈ extFunc m x '' Set.Icc a b :=
    intermediate_value_Icc hab hcont ⟨ha_neg.le, hb_pos.le⟩
  rcases h0_mem with ⟨z, ⟨haz, _⟩, hz0⟩
  exact ⟨z, by dsimp only [a] at haz; linarith, hz0⟩

private def WitnessAt (k : ℕ) (hk : 2 ≤ k) : Prop :=
  ∃ (m x : Fin k → ℝ) (z : ℝ) (lam : Fin (k - 2) → ℝ) (e : Fin (k - 2) → Fin k → ℝ),
    (∀ i, 0 < m i) ∧
    IsOrderedMinimizer m x ∧
    x ⟨k - 1, by omega⟩ < z ∧
    extFunc m x z = 0 ∧
    1 < extEll m x z ∧
    StrictMono lam ∧
    (∀ a, 1 < lam a) ∧
    (∀ a, lam a < extEll m x z) ∧
    (∀ a, (collinearMatrix m x).mulVec (e a) = lam a • e a) ∧
    (∀ a, massInner m (fun _ => 1) (e a) = 0 ∧ massInner m x (e a) = 0) ∧
    (∀ a b, massInner m (e a) (e b) = if a = b then 1 else 0)

private lemma witnessAt_two : WitnessAt 2 (by omega) := by
  let m : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)
  have hm : ∀ i : Fin 2, 0 < m i := fun _ => by norm_num
  obtain ⟨x, hx, _⟩ := collinearPotential_exists_unique_minimizer (by omega : 2 ≤ 2) hm
  let x₀ : Fin 2 → ℝ := fun i => if i = 0 then (-1 / 2 : ℝ) else (1 / 2 : ℝ)
  have hx₀_strict : StrictMono x₀ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x₀] at hij ⊢
    norm_num
  have hx₀_el : (collinearMatrix m x₀).mulVec x₀ = x₀ := by
    funext i
    rw [collinearMatrix_mulVec_self_of_strictMono m x₀ hx₀_strict i, Fin.sum_univ_two]
    fin_cases i <;> simp [m, x₀] <;> norm_num
  have hx_el : (collinearMatrix m x).mulVec x = x :=
    (collinearMinimizer_euler_lagrange (by omega) hm hx).1
  have hx_eq : x = x₀ := eq_of_strictMono_of_euler_lagrange hm hx.1 hx₀_strict hx_el hx₀_el
  obtain ⟨z, hz_gt, hz_root⟩ := exists_extFunc_root (by omega : 2 ≤ 2) hm hx.1
  have hz_gt' : (1 / 2 : ℝ) < z := by
    have h1 : x ⟨2 - 1, by omega⟩ = (1 / 2 : ℝ) := by
      rw [hx_eq]
      simp [x₀]
    linarith
  have hF65 : 0 < extFunc m x (6 / 5 : ℝ) := by
    rw [hx_eq]
    unfold extFunc
    rw [Fin.sum_univ_two]
    simp [m, x₀]
    norm_num
  have hz_lt : z < (6 / 5 : ℝ) := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have hall : ∀ i : Fin 2, x i < (6 / 5 : ℝ) := by
        intro i
        rw [hx_eq]
        fin_cases i <;> simp [x₀] <;> norm_num
      have := extFunc_strictMono hm hall hgt
      linarith
  have hell_gt : 1 < extEll m x z := by
    rw [hx_eq]
    unfold extEll
    rw [Fin.sum_univ_two]
    simp only [m, x₀, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one]
    have hsub1 : 0 < z - (1 / 2 : ℝ) := by
      have hz0 : x ⟨1, by omega⟩ < z := hz_gt
      rw [hx_eq] at hz0
      have : x₀ ⟨1, by omega⟩ = 1 / 2 := by simp [x₀]
      linarith
    have hterm0 : 0 < (1 / 2 : ℝ) / (z - (-1 / 2)) ^ 3 := by
      have : 0 < z - (-1 / 2 : ℝ) := by linarith
      positivity
    have hsub2 : z - (1 / 2 : ℝ) < (7 / 10 : ℝ) := by linarith
    have hcube : (z - (1 / 2 : ℝ)) ^ 3 < (7 / 10 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hsub2 hsub1.le (by norm_num)
    have hterm1 : (1 / 2 : ℝ) / (7 / 10 : ℝ) ^ 3 < (1 / 2 : ℝ) / (z - (1 / 2 : ℝ)) ^ 3 :=
      div_lt_div_of_pos_left (by norm_num) (pow_pos hsub1 3) hcube
    have hnum : (1 : ℝ) < (1 / 2 : ℝ) / (7 / 10 : ℝ) ^ 3 := by norm_num
    linarith
  refine ⟨m, x, z, Fin.elim0, Fin.elim0, hm, hx, hz_gt, hz_root, hell_gt,
    fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
    fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩

private lemma collinearPotential_snoc {k : ℕ} (m : Fin k → ℝ) (ε : ℝ) (y : Fin (k + 1) → ℝ) :
    collinearPotential (Fin.snoc m ε) y =
      collinearPotential m (fun i => y i.castSucc) +
      ε * ((1 / 2 : ℝ) * (y (Fin.last k)) ^ 2 +
        ∑ i : Fin k, m i / (y (Fin.last k) - y i.castSucc)) := by
  unfold collinearPotential
  rw [Fin.sum_univ_castSucc, Fin.snoc_last]
  have h1 : (∑ i : Fin k, Fin.snoc (α := fun _ => ℝ) m ε i.castSucc * (y i.castSucc) ^ 2) =
      ∑ i : Fin k, m i * (y i.castSucc) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.snoc_castSucc (α := fun _ => ℝ)]
  rw [h1]
  rw [Fin.sum_univ_castSucc (f := fun i : Fin (k + 1) =>
    ∑ j : Fin (k + 1), if i < j then
      Fin.snoc (α := fun _ => ℝ) m ε i * Fin.snoc (α := fun _ => ℝ) m ε j / (y j - y i)
    else 0)]
  have hlast : (∑ j : Fin (k + 1),
      if Fin.last k < j then
        Fin.snoc (α := fun _ => ℝ) m ε (Fin.last k) * Fin.snoc (α := fun _ => ℝ) m ε j /
          (y j - y (Fin.last k))
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ (Fin.last k < j) := not_lt.mpr (Fin.le_last j)
    simp [hnot]
  rw [hlast, add_zero]
  have hpair : (∑ i : Fin k, ∑ j : Fin (k + 1),
      if i.castSucc < j then
        Fin.snoc (α := fun _ => ℝ) m ε i.castSucc * Fin.snoc (α := fun _ => ℝ) m ε j /
          (y j - y i.castSucc)
      else 0) =
      (∑ i : Fin k, ∑ j : Fin k,
        if i < j then m i * m j / (y j.castSucc - y i.castSucc) else 0) +
      ∑ i : Fin k, ε * (m i / (y (Fin.last k) - y i.castSucc)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_castSucc (f := fun j : Fin (k + 1) =>
      if i.castSucc < j then
        Fin.snoc (α := fun _ => ℝ) m ε i.castSucc * Fin.snoc (α := fun _ => ℝ) m ε j /
          (y j - y i.castSucc)
      else 0)]
    have hlt_last : i.castSucc < Fin.last k := Fin.lt_def.mpr (by simp)
    have hlast_term :
        (if i.castSucc < Fin.last k then
          Fin.snoc (α := fun _ => ℝ) m ε i.castSucc * Fin.snoc (α := fun _ => ℝ) m ε (Fin.last k) /
            (y (Fin.last k) - y i.castSucc)
        else 0) = ε * (m i / (y (Fin.last k) - y i.castSucc)) := by
      simp only [hlt_last, ↓reduceIte]
      rw [Fin.snoc_castSucc (α := fun _ => ℝ), Fin.snoc_last (α := fun _ => ℝ)]
      ring
    rw [hlast_term]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : (i.castSucc < j.castSucc) ↔ (i < j) := by
      simp only [Fin.lt_def, Fin.val_castSucc]
    by_cases hij : i < j
    · simp only [hiff.mpr hij, hij, ↓reduceIte]
      rw [Fin.snoc_castSucc (α := fun _ => ℝ), Fin.snoc_castSucc (α := fun _ => ℝ)]
    · simp only [mt hiff.mp hij, hij, ↓reduceIte]
  rw [hpair, ← Finset.mul_sum]
  ring

private lemma mulVec_snoc_zero {k : ℕ} (m : Fin k → ℝ) (ε : ℝ) (y : Fin (k + 1) → ℝ)
    (u : Fin k → ℝ) :
    (∀ i : Fin k, (collinearMatrix (Fin.snoc m ε) y).mulVec (Fin.snoc u 0) i.castSucc =
      (collinearMatrix m (fun j => y j.castSucc)).mulVec u i +
        ε * u i / |y i.castSucc - y (Fin.last k)| ^ 3) ∧
    (collinearMatrix (Fin.snoc m ε) y).mulVec (Fin.snoc u 0) (Fin.last k) =
      ∑ j : Fin k, -(m j * u j) / |y (Fin.last k) - y j.castSucc| ^ 3 := by
  constructor
  · intro i
    rw [collinearMatrix_mulVec_apply, Fin.sum_univ_castSucc,
      collinearMatrix_mulVec_apply]
    have hne_last : Fin.last k ≠ i.castSucc := by
      have := i.2
      simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
      omega
    simp [hne_last, Fin.snoc_last, Fin.snoc_castSucc]
  · rw [collinearMatrix_mulVec_apply, Fin.sum_univ_castSucc]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero, Fin.snoc_last]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : j.castSucc ≠ Fin.last k := by
      have := j.2
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      omega
    simp [hne, Fin.snoc_castSucc]

private lemma mulVec_zero_snoc {k : ℕ} (m : Fin k → ℝ) (ε : ℝ) (y : Fin (k + 1) → ℝ) (c : ℝ) :
    (∀ i : Fin k, (collinearMatrix (Fin.snoc m ε) y).mulVec (Fin.snoc 0 c) i.castSucc =
      -(ε * c) / |y i.castSucc - y (Fin.last k)| ^ 3) ∧
    (collinearMatrix (Fin.snoc m ε) y).mulVec (Fin.snoc 0 c) (Fin.last k) =
      (∑ j : Fin k, m j / |y (Fin.last k) - y j.castSucc| ^ 3) * c := by
  constructor
  · intro i
    rw [collinearMatrix_mulVec_apply, Fin.sum_univ_castSucc]
    have h0 : (∑ j : Fin k,
        if j.castSucc ≠ i.castSucc then
          Fin.snoc (α := fun _ => ℝ) m ε j.castSucc *
            (Fin.snoc (α := fun _ => ℝ) (0 : Fin k → ℝ) c i.castSucc -
            Fin.snoc (α := fun _ => ℝ) (0 : Fin k → ℝ) c j.castSucc) /
            |y i.castSucc - y j.castSucc| ^ 3
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Fin.snoc_castSucc (α := fun _ => ℝ)]
    have hne_last : Fin.last k ≠ i.castSucc := by
      have := i.2
      simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
      omega
    rw [h0, zero_add]
    simp [hne_last, Fin.snoc_last, Fin.snoc_castSucc (α := fun _ => ℝ)]
  · rw [collinearMatrix_mulVec_apply, Fin.sum_univ_castSucc, Finset.sum_mul]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero, Fin.snoc_last]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : j.castSucc ≠ Fin.last k := by
      have := j.2
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      omega
    simp [hne, Fin.snoc]
    ring

private lemma exists_pos_gap_of_strictMono :
    ∀ (M : ℕ) (μ : Fin M → ℝ), StrictMono μ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin M, i < j → μ i + 2 * δ < μ j
  | 0, _, _ => ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩
  | 1, _, _ => ⟨1, zero_lt_one, fun i j hij => by
      have := i.2
      have := j.2
      rw [Fin.lt_def] at hij
      omega⟩
  | m + 2, μ, hμ => by
    have hμ' : StrictMono (fun i : Fin (m + 1) => μ i.castSucc) :=
      fun i j hij => hμ (Fin.lt_def.mpr (Fin.lt_def.mp hij))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_gap⟩ := exists_pos_gap_of_strictMono (m + 1) _ hμ'
    let i_prev : Fin (m + 1) := Fin.last m
    have hlt_last : i_prev.castSucc < Fin.last (m + 1) :=
      Fin.lt_def.mpr (by simp [i_prev])
    have hgap_last : 0 < (μ (Fin.last (m + 1)) - μ i_prev.castSucc) / 3 := by
      have := hμ hlt_last
      linarith
    refine ⟨min δ₁ ((μ (Fin.last (m + 1)) - μ i_prev.castSucc) / 3),
      lt_min hδ₁_pos hgap_last, ?_⟩
    intro i j hij
    have hδ_le₁ : min δ₁ ((μ (Fin.last (m + 1)) - μ i_prev.castSucc) / 3) ≤ δ₁ :=
      min_le_left _ _
    have hδ_le₂ : min δ₁ ((μ (Fin.last (m + 1)) - μ i_prev.castSucc) / 3) ≤
        (μ (Fin.last (m + 1)) - μ i_prev.castSucc) / 3 :=
      min_le_right _ _
    by_cases hj : j.1 < m + 1
    · have hi : i.1 < m + 1 := by
        rw [Fin.lt_def] at hij
        omega
      have hij' : (⟨i.1, hi⟩ : Fin (m + 1)) < ⟨j.1, hj⟩ := by
        rw [Fin.lt_def] at hij ⊢
        exact hij
      have hstep := hδ₁_gap ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij'
      have hi_eq : (⟨i.1, hi⟩ : Fin (m + 1)).castSucc = i := Fin.ext rfl
      have hj_eq : (⟨j.1, hj⟩ : Fin (m + 1)).castSucc = j := Fin.ext rfl
      rw [hi_eq, hj_eq] at hstep
      linarith
    · have hj_bound := j.2
      have hj_eq : j = Fin.last (m + 1) := Fin.ext (by simp; omega)
      have hi_le : i ≤ i_prev.castSucc := by
        rw [Fin.lt_def] at hij
        rw [Fin.le_def]
        simp only [i_prev, Fin.val_castSucc, Fin.val_last]
        omega
      have hμ_le : μ i ≤ μ i_prev.castSucc := hμ.monotone hi_le
      rw [hj_eq]
      linarith

private lemma witnessAt_succ (k : ℕ) (hk : 2 ≤ k) (hw : WitnessAt k hk) :
    WitnessAt (k + 1) (by omega) := by
  rcases hw with ⟨m, x, z, lam, e, hm, hx, hz_gt, hz_root, hell_gt,
    hlam_strict, hlam_gt, hlam_lt, heig, horth, hon⟩
  let i_last : Fin k := ⟨k - 1, by omega⟩
  have hx_lt_z : ∀ i : Fin k, x i < z := fun i =>
    lt_of_le_of_lt (hx.1.monotone (Fin.le_def.mpr (by have := i.2; simp; omega))) hz_gt
  let εSeq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n => by
    dsimp only [εSeq]
    positivity
  have hε_le_one : ∀ n : ℕ, εSeq n ≤ 1 := fun n => by
    dsimp only [εSeq]
    exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tendsto : Filter.Tendsto εSeq Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let mSeq : ℕ → Fin (k + 1) → ℝ := fun n => Fin.snoc m (εSeq n)
  have hmSeq : ∀ n : ℕ, ∀ s : Fin (k + 1), 0 < mSeq n s := by
    intro n s
    by_cases hs : s.1 < k
    · have h_eq : s = (⟨s.1, hs⟩ : Fin k).castSucc := Fin.ext rfl
      rw [h_eq]
      dsimp only [mSeq]
      rw [Fin.snoc_castSucc (α := fun _ => ℝ)]
      exact hm ⟨s.1, hs⟩
    · have := s.2
      have h_eq : s = Fin.last k := Fin.ext (by simp; omega)
      rw [h_eq]
      dsimp only [mSeq]
      rw [Fin.snoc_last (α := fun _ => ℝ)]
      exact hε_pos n
  let xSeq : ℕ → Fin (k + 1) → ℝ := fun n =>
    (collinearPotential_exists_unique_minimizer (by omega : 2 ≤ k + 1) (hmSeq n)).choose
  have hxSeq : ∀ n : ℕ, IsOrderedMinimizer (mSeq n) (xSeq n) := fun n =>
    (collinearPotential_exists_unique_minimizer (by omega : 2 ≤ k + 1) (hmSeq n)).choose_spec.1
  let y₀ : Fin (k + 1) → ℝ := Fin.snoc x z
  have hy₀_strict : StrictMono y₀ := by
    intro s t hst
    by_cases ht : t.1 < k
    · have hs : s.1 < k := lt_trans (Fin.lt_def.mp hst) ht
      have hs_eq : s = (⟨s.1, hs⟩ : Fin k).castSucc := Fin.ext rfl
      have ht_eq : t = (⟨t.1, ht⟩ : Fin k).castSucc := Fin.ext rfl
      rw [hs_eq, ht_eq]
      simp only [y₀, Fin.snoc_castSucc]
      exact hx.1 (Fin.lt_def.mpr (Fin.lt_def.mp hst))
    · have ht_bound := t.2
      have ht_eq : t = Fin.last k := Fin.ext (by simp; omega)
      have hs : s.1 < k := by
        rw [Fin.lt_def] at hst
        omega
      have hs_eq : s = (⟨s.1, hs⟩ : Fin k).castSucc := Fin.ext rfl
      rw [hs_eq, ht_eq]
      simp only [y₀, Fin.snoc_castSucc, Fin.snoc_last]
      exact hx_lt_z ⟨s.1, hs⟩
  let Vmax : ℝ := collinearPotential (Fin.snoc m 1) y₀ + 1
  have hV_nonneg : ∀ (m' y' : Fin (k + 1) → ℝ), (∀ s, 0 < m' s) → StrictMono y' →
      0 ≤ collinearPotential m' y' := by
    intro m' y' hm' hy'
    unfold collinearPotential
    refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ =>
      mul_nonneg (hm' s).le (sq_nonneg _))) ?_
    refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => ?_
    by_cases hst : s < t
    · simp only [hst, ↓reduceIte]
      exact div_nonneg (mul_nonneg (hm' s).le (hm' t).le) (sub_pos.mpr (hy' hst)).le
    · simp [hst]
  have hVmax_pos : 0 < Vmax := by
    have hm1 : ∀ s : Fin (k + 1), 0 < Fin.snoc (α := fun _ => ℝ) m 1 s := by
      intro s
      by_cases hs : s.1 < k
      · have h_eq : s = (⟨s.1, hs⟩ : Fin k).castSucc := Fin.ext rfl
        rw [h_eq, Fin.snoc_castSucc (α := fun _ => ℝ)]
        exact hm ⟨s.1, hs⟩
      · have := s.2
        have h_eq : s = Fin.last k := Fin.ext (by simp; omega)
        rw [h_eq, Fin.snoc_last (α := fun _ => ℝ)]
        norm_num
    have := hV_nonneg (Fin.snoc (α := fun _ => ℝ) m 1) y₀ hm1 hy₀_strict
    dsimp only [Vmax]
    linarith
  have hV_le_Vmax : ∀ n : ℕ, collinearPotential (mSeq n) (xSeq n) ≤ Vmax := by
    intro n
    have hmin : collinearPotential (mSeq n) (xSeq n) ≤ collinearPotential (mSeq n) y₀ :=
      (hxSeq n).2 y₀ hy₀_strict
    have hmon : collinearPotential (mSeq n) y₀ ≤ collinearPotential (Fin.snoc m 1) y₀ := by
      rw [collinearPotential_snoc, collinearPotential_snoc]
      have hterm_nonneg : 0 ≤ (1 / 2 : ℝ) * (y₀ (Fin.last k)) ^ 2 +
          ∑ i : Fin k, m i / (y₀ (Fin.last k) - y₀ i.castSucc) := by
        refine add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Finset.sum_nonneg fun i _ => ?_)
        simp only [y₀, Fin.snoc_last, Fin.snoc_castSucc]
        exact div_nonneg (hm i).le (sub_pos.mpr (hx_lt_z i)).le
      nlinarith [hε_le_one n]
    dsimp only [Vmax]
    linarith
  have hV_lower_k : ∀ n : ℕ,
      collinearPotential m (fun i => xSeq n i.castSucc) ≤
        collinearPotential (mSeq n) (xSeq n) := by
    intro n
    rw [show mSeq n = Fin.snoc m (εSeq n) from rfl, collinearPotential_snoc]
    have hextra : 0 ≤ εSeq n * ((1 / 2 : ℝ) * (xSeq n (Fin.last k)) ^ 2 +
        ∑ i : Fin k, m i / (xSeq n (Fin.last k) - xSeq n i.castSucc)) := by
      refine mul_nonneg (hε_pos n).le (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) ?_)
      refine Finset.sum_nonneg fun i _ => ?_
      have hlt : xSeq n i.castSucc < xSeq n (Fin.last k) :=
        (hxSeq n).1 (by simp [Fin.lt_def])
      exact div_nonneg (hm i).le (sub_pos.mpr hlt).le
    linarith
  let B₁ : ℝ := ∑ i : Fin k, Real.sqrt (2 * Vmax / m i)
  have hB₁_nonneg : 0 ≤ B₁ := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have h_abs_k : ∀ n : ℕ, ∀ i : Fin k, |xSeq n i.castSucc| ≤ B₁ := by
    intro n i
    have hV_n : collinearPotential m (fun j => xSeq n j.castSucc) ≤ Vmax :=
      le_trans (hV_lower_k n) (hV_le_Vmax n)
    have hpair_nn : 0 ≤ ∑ p : Fin k, ∑ q : Fin k,
        if p < q then m p * m q / (xSeq n q.castSucc - xSeq n p.castSucc) else 0 := by
      refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
      by_cases hpq : p < q
      · simp only [hpq, ↓reduceIte]
        have hlt : xSeq n p.castSucc < xSeq n q.castSucc :=
          (hxSeq n).1 (Fin.lt_def.mpr (Fin.lt_def.mp hpq))
        exact div_nonneg (mul_nonneg (hm p).le (hm q).le) (sub_pos.mpr hlt).le
      · simp [hpq]
    have hquad_i : m i * (xSeq n i.castSucc) ^ 2 ≤
        ∑ p : Fin k, m p * (xSeq n p.castSucc) ^ 2 :=
      Finset.single_le_sum (f := fun p => m p * (xSeq n p.castSucc) ^ 2)
        (fun p _ => mul_nonneg (hm p).le (sq_nonneg _)) (Finset.mem_univ i)
    have hsq_le : (xSeq n i.castSucc) ^ 2 ≤ 2 * Vmax / m i := by
      rw [le_div_iff₀ (hm i)]
      unfold collinearPotential at hV_n
      linarith
    have habs_i : |xSeq n i.castSucc| ≤ Real.sqrt (2 * Vmax / m i) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    exact le_trans habs_i
      (Finset.single_le_sum (f := fun p => Real.sqrt (2 * Vmax / m p))
        (fun p _ => Real.sqrt_nonneg _) (Finset.mem_univ i))
  have h_sep_k : ∀ n : ℕ, ∀ i j : Fin k, i < j →
      m i * m j / Vmax ≤ xSeq n j.castSucc - xSeq n i.castSucc := by
    intro n i j hij
    have hV_n : collinearPotential m (fun p => xSeq n p.castSucc) ≤ Vmax :=
      le_trans (hV_lower_k n) (hV_le_Vmax n)
    have hquad_nn : 0 ≤ (1 / 2 : ℝ) * ∑ p : Fin k, m p * (xSeq n p.castSucc) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => mul_nonneg (hm p).le (sq_nonneg _))
    have hterm_le : m i * m j / (xSeq n j.castSucc - xSeq n i.castSucc) ≤
        ∑ p : Fin k, ∑ q : Fin k,
          if p < q then m p * m q / (xSeq n q.castSucc - xSeq n p.castSucc) else 0 := by
      have hinner : m i * m j / (xSeq n j.castSucc - xSeq n i.castSucc) ≤
          ∑ q : Fin k, if i < q then m i * m q / (xSeq n q.castSucc - xSeq n i.castSucc) else 0 := by
        simpa only [hij, ↓reduceIte] using
          (Finset.single_le_sum (f := fun q : Fin k =>
            if i < q then m i * m q / (xSeq n q.castSucc - xSeq n i.castSucc) else 0)
            (fun q _ => by
              by_cases hiq : i < q
              · simp only [hiq, ↓reduceIte]
                have hlt : xSeq n i.castSucc < xSeq n q.castSucc :=
                  (hxSeq n).1 (Fin.lt_def.mpr (Fin.lt_def.mp hiq))
                exact div_nonneg (mul_nonneg (hm i).le (hm q).le) (sub_pos.mpr hlt).le
              · simp [hiq])
            (Finset.mem_univ j))
      refine le_trans hinner (Finset.single_le_sum
        (f := fun p : Fin k => ∑ q : Fin k,
          if p < q then m p * m q / (xSeq n q.castSucc - xSeq n p.castSucc) else 0)
        (fun p _ => Finset.sum_nonneg fun q _ => ?_)
        (Finset.mem_univ i))
      by_cases hpq : p < q
      · simp only [hpq, ↓reduceIte]
        have hlt : xSeq n p.castSucc < xSeq n q.castSucc :=
          (hxSeq n).1 (Fin.lt_def.mpr (Fin.lt_def.mp hpq))
        exact div_nonneg (mul_nonneg (hm p).le (hm q).le) (sub_pos.mpr hlt).le
      · simp [hpq]
    have hdiff_pos : 0 < xSeq n j.castSucc - xSeq n i.castSucc :=
      sub_pos.mpr ((hxSeq n).1 (Fin.lt_def.mpr (Fin.lt_def.mp hij)))
    have hterm_V : m i * m j / (xSeq n j.castSucc - xSeq n i.castSucc) ≤ Vmax := by
      unfold collinearPotential at hV_n
      linarith
    rw [div_le_iff₀ hVmax_pos]
    have := (div_le_iff₀ hdiff_pos).mp hterm_V
    linarith
  have h_last_el : ∀ n : ℕ,
      extFunc m (fun i => xSeq n i.castSucc) (xSeq n (Fin.last k)) = 0 := by
    intro n
    have hel := congr_fun
      (collinearMinimizer_euler_lagrange (by omega : 2 ≤ k + 1) (hmSeq n) (hxSeq n)).1
      (Fin.last k)
    rw [collinearMatrix_mulVec_self_of_strictMono (mSeq n) (xSeq n) (hxSeq n).1 (Fin.last k),
      Fin.sum_univ_castSucc] at hel
    simp only [lt_self_iff_false, ↓reduceIte, add_zero] at hel
    have hsum_eq : (∑ i : Fin k,
        if Fin.last k < i.castSucc then
          -(mSeq n i.castSucc / (xSeq n i.castSucc - xSeq n (Fin.last k)) ^ 2)
        else if i.castSucc < Fin.last k then
          mSeq n i.castSucc / (xSeq n (Fin.last k) - xSeq n i.castSucc) ^ 2
        else 0) =
        ∑ i : Fin k, m i / (xSeq n (Fin.last k) - xSeq n i.castSucc) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlt : i.castSucc < Fin.last k := by simp [Fin.lt_def]
      have hnot : ¬ (Fin.last k < i.castSucc) := not_lt_of_gt hlt
      simp [hlt, hnot, mSeq]
    rw [hsum_eq] at hel
    unfold extFunc
    linarith
  let C : ℝ := B₁ + 1 + ∑ i : Fin k, m i
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ i : Fin k, m i := Finset.sum_nonneg fun i _ => (hm i).le
    dsimp only [C]
    linarith
  have h_box : ∀ n : ℕ, ∀ s : Fin (k + 1), xSeq n s ∈ Set.Icc (-C) C := by
    intro n s
    have hsum_m_nn : 0 ≤ ∑ i : Fin k, m i := Finset.sum_nonneg fun i _ => (hm i).le
    by_cases hs : s.1 < k
    · have hs_eq : s = (⟨s.1, hs⟩ : Fin k).castSucc := Fin.ext rfl
      rw [hs_eq]
      have habs := h_abs_k n ⟨s.1, hs⟩
      rw [abs_le] at habs
      exact ⟨by dsimp only [C]; linarith [habs.1], by dsimp only [C]; linarith [habs.2]⟩
    · have hs_bound := s.2
      have hs_eq : s = Fin.last k := Fin.ext (by simp; omega)
      rw [hs_eq]
      have hlow : -C ≤ xSeq n (Fin.last k) := by
        let i₀ : Fin k := ⟨0, by omega⟩
        have hlt : xSeq n i₀.castSucc < xSeq n (Fin.last k) :=
          (hxSeq n).1 (by simp [Fin.lt_def])
        have habs := (abs_le.mp (h_abs_k n i₀)).1
        dsimp only [C]
        linarith
      have hhigh : xSeq n (Fin.last k) ≤ C := by
        by_cases hgt : B₁ + 1 < xSeq n (Fin.last k)
        · have hel := h_last_el n
          unfold extFunc at hel
          have hsum_le : (∑ i : Fin k, m i / (xSeq n (Fin.last k) - xSeq n i.castSucc) ^ 2) ≤
              ∑ i : Fin k, m i := by
            refine Finset.sum_le_sum fun i _ => ?_
            have habs := (abs_le.mp (h_abs_k n i)).2
            have h1 : 1 ≤ xSeq n (Fin.last k) - xSeq n i.castSucc := by linarith
            have h2 : 1 ≤ (xSeq n (Fin.last k) - xSeq n i.castSucc) ^ 2 := by nlinarith
            exact div_le_self (hm i).le h2
          dsimp only [C]
          linarith
        · dsimp only [C]
          linarith
      exact ⟨hlow, hhigh⟩
  have h_sep_last : ∀ n : ℕ,
      Real.sqrt (m i_last / C) ≤ xSeq n (Fin.last k) - xSeq n i_last.castSucc := by
    intro n
    have hel := h_last_el n
    unfold extFunc at hel
    have hsingle : m i_last / (xSeq n (Fin.last k) - xSeq n i_last.castSucc) ^ 2 ≤
        ∑ i : Fin k, m i / (xSeq n (Fin.last k) - xSeq n i.castSucc) ^ 2 :=
      Finset.single_le_sum (f := fun i => m i / (xSeq n (Fin.last k) - xSeq n i.castSucc) ^ 2)
        (fun i _ => div_nonneg (hm i).le (sq_nonneg _))
        (Finset.mem_univ i_last)
    have hle_C : m i_last / (xSeq n (Fin.last k) - xSeq n i_last.castSucc) ^ 2 ≤ C := by
      linarith [(h_box n (Fin.last k)).2]
    have hdiff_pos : 0 < xSeq n (Fin.last k) - xSeq n i_last.castSucc :=
      sub_pos.mpr ((hxSeq n).1 (by simp [Fin.lt_def]))
    have hsq_ge : m i_last / C ≤ (xSeq n (Fin.last k) - xSeq n i_last.castSucc) ^ 2 := by
      rw [div_le_iff₀ hC_pos]
      have := (div_le_iff₀ (sq_pos_of_pos hdiff_pos)).mp hle_C
      linarith
    calc
      Real.sqrt (m i_last / C) ≤
          Real.sqrt ((xSeq n (Fin.last k) - xSeq n i_last.castSucc) ^ 2) :=
        Real.sqrt_le_sqrt hsq_ge
      _ = xSeq n (Fin.last k) - xSeq n i_last.castSucc := Real.sqrt_sq hdiff_pos.le
  let K : Set (Fin (k + 1) → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-C) C
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hx_in_K : ∀ n : ℕ, xSeq n ∈ K := fun n s _ => h_box n s
  obtain ⟨xStar, _, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.tendsto_subseq hx_in_K
  have hφ_coord : ∀ s : Fin (k + 1),
      Filter.Tendsto (fun n => xSeq (φ n) s) Filter.atTop (𝓝 (xStar s)) :=
    tendsto_pi_nhds.mp hφ_tendsto
  have hε_sub : Filter.Tendsto (fun n => εSeq (φ n)) Filter.atTop (𝓝 0) :=
    hε_tendsto.comp hφ_mono.tendsto_atTop
  let xLim : Fin k → ℝ := fun i => xStar i.castSucc
  let zLim : ℝ := xStar (Fin.last k)
  have hxLim_strict : StrictMono xLim := by
    intro i j hij
    have hlim_diff : Filter.Tendsto
        (fun n => xSeq (φ n) j.castSucc - xSeq (φ n) i.castSucc)
        Filter.atTop (𝓝 (xLim j - xLim i)) :=
      (hφ_coord j.castSucc).sub (hφ_coord i.castSucc)
    have hge : m i * m j / Vmax ≤ xLim j - xLim i :=
      ge_of_tendsto' hlim_diff fun n => h_sep_k (φ n) i j hij
    have hpos : 0 < m i * m j / Vmax := div_pos (mul_pos (hm i) (hm j)) hVmax_pos
    linarith
  have hxLim_min : IsOrderedMinimizer m xLim := by
    refine ⟨hxLim_strict, fun y hy => ?_⟩
    let W : ℝ := y i_last + 1
    let yExt : Fin (k + 1) → ℝ := Fin.snoc y W
    have hyExt_strict : StrictMono yExt := by
      intro s t hst
      by_cases ht : t.1 < k
      · have hs : s.1 < k := lt_trans (Fin.lt_def.mp hst) ht
        have hs_eq : s = (⟨s.1, hs⟩ : Fin k).castSucc := Fin.ext rfl
        have ht_eq : t = (⟨t.1, ht⟩ : Fin k).castSucc := Fin.ext rfl
        rw [hs_eq, ht_eq]
        simp only [yExt, Fin.snoc_castSucc]
        exact hy (Fin.lt_def.mpr (Fin.lt_def.mp hst))
      · have ht_bound := t.2
        have ht_eq : t = Fin.last k := Fin.ext (by simp; omega)
        have hs : s.1 < k := by rw [Fin.lt_def] at hst; omega
        have hs_eq : s = (⟨s.1, hs⟩ : Fin k).castSucc := Fin.ext rfl
        rw [hs_eq, ht_eq]
        simp only [yExt, Fin.snoc_castSucc, Fin.snoc_last, W]
        have hy_le : y ⟨s.1, hs⟩ ≤ y i_last :=
          hy.monotone (Fin.le_def.mpr (by simp [i_last]; omega))
        linarith
    have h_ineq : ∀ n : ℕ,
        collinearPotential m (fun i => xSeq (φ n) i.castSucc) ≤
          collinearPotential (mSeq (φ n)) yExt := fun n =>
      le_trans (hV_lower_k (φ n)) ((hxSeq (φ n)).2 yExt hyExt_strict)
    have h_lhs : Filter.Tendsto
        (fun n => collinearPotential m (fun i => xSeq (φ n) i.castSucc))
        Filter.atTop (𝓝 (collinearPotential m xLim)) := by
      unfold collinearPotential
      refine (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_const_nhds.mul ((hφ_coord i.castSucc).pow 2))).add ?_
      refine tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte]
        exact tendsto_const_nhds.div
          ((hφ_coord j.castSucc).sub (hφ_coord i.castSucc))
          (ne_of_gt (sub_pos.mpr (hxLim_strict hij)))
      · simp only [hij, ↓reduceIte]
        exact tendsto_const_nhds
    have h_rhs : Filter.Tendsto
        (fun n => collinearPotential (mSeq (φ n)) yExt)
        Filter.atTop (𝓝 (collinearPotential m y)) := by
      have h_eq : (fun n => collinearPotential (mSeq (φ n)) yExt) =
          fun n => collinearPotential m y +
            εSeq (φ n) * ((1 / 2 : ℝ) * W ^ 2 + ∑ i : Fin k, m i / (W - y i)) := by
        funext n
        rw [show mSeq (φ n) = Fin.snoc m (εSeq (φ n)) from rfl, collinearPotential_snoc]
        simp [yExt]
      rw [h_eq]
      simpa using tendsto_const_nhds.add (hε_sub.mul tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto' h_lhs h_rhs h_ineq
  have hxLim_eq : xLim = x :=
    (collinearPotential_exists_unique_minimizer hk hm).unique hxLim_min hx
  have hx_coord_tendsto : ∀ i : Fin k,
      Filter.Tendsto (fun n => xSeq (φ n) i.castSucc) Filter.atTop (𝓝 (x i)) := by
    intro i
    rw [← hxLim_eq]
    exact hφ_coord i.castSucc
  have hzLim_gt : x i_last < zLim := by
    have hlim_diff : Filter.Tendsto
        (fun n => xSeq (φ n) (Fin.last k) - xSeq (φ n) i_last.castSucc)
        Filter.atTop (𝓝 (zLim - x i_last)) :=
      (hφ_coord (Fin.last k)).sub (hx_coord_tendsto i_last)
    have hge : Real.sqrt (m i_last / C) ≤ zLim - x i_last :=
      ge_of_tendsto' hlim_diff fun n => h_sep_last (φ n)
    have hpos : 0 < Real.sqrt (m i_last / C) := by
      rw [← Real.sqrt_zero]
      exact Real.sqrt_lt_sqrt le_rfl (div_pos (hm i_last) hC_pos)
    linarith
  have hzLim_root : extFunc m x zLim = 0 := by
    have hlim_F : Filter.Tendsto
        (fun n => extFunc m (fun i => xSeq (φ n) i.castSucc) (xSeq (φ n) (Fin.last k)))
        Filter.atTop (𝓝 (extFunc m x zLim)) := by
      unfold extFunc
      refine (hφ_coord (Fin.last k)).sub (tendsto_finsetSum Finset.univ fun i _ => ?_)
      have hxi : x i < zLim := lt_of_le_of_lt
        (hx.1.monotone (Fin.le_def.mpr (by have := i.2; simp [i_last]; omega))) hzLim_gt
      exact tendsto_const_nhds.div
        (((hφ_coord (Fin.last k)).sub (hx_coord_tendsto i)).pow 2)
        (pow_ne_zero 2 (ne_of_gt (sub_pos.mpr hxi)))
    have hzero : Filter.Tendsto
        (fun n => extFunc m (fun i => xSeq (φ n) i.castSucc) (xSeq (φ n) (Fin.last k)))
        Filter.atTop (𝓝 0) := by
      simp_rw [h_last_el]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim_F hzero
  have hzLim_eq : zLim = z := by
    rcases lt_trichotomy zLim z with hlt | heq | hgt
    · have hall : ∀ i : Fin k, x i < zLim := fun i =>
        lt_of_le_of_lt
          (hx.1.monotone (Fin.le_def.mpr (by have := i.2; simp [i_last]; omega))) hzLim_gt
      have := extFunc_strictMono hm hall hlt
      linarith
    · exact heq
    · have := extFunc_strictMono hm hx_lt_z hgt
      linarith
  have hz_coord_tendsto :
      Filter.Tendsto (fun n => xSeq (φ n) (Fin.last k)) Filter.atTop (𝓝 z) := by
    rw [← hzLim_eq]
    exact hφ_coord (Fin.last k)
  -- Next exterior root and convergence of ℓ_next to 1 + 3 * extEll m x z
  let zNext : ℕ → ℝ := fun n =>
    (exists_extFunc_root (by omega : 2 ≤ k + 1) (hmSeq (φ n)) (hxSeq (φ n)).1).choose
  have hzNext_spec : ∀ n : ℕ,
      xSeq (φ n) (Fin.last k) < zNext n ∧
        extFunc (mSeq (φ n)) (xSeq (φ n)) (zNext n) = 0 := by
    intro n
    have hspec :=
      (exists_extFunc_root (by omega : 2 ≤ k + 1) (hmSeq (φ n)) (hxSeq (φ n)).1).choose_spec
    have hlast_eq : (⟨(k + 1) - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
    have h1 : xSeq (φ n) ⟨(k + 1) - 1, by omega⟩ < zNext n := hspec.1
    rw [hlast_eq] at h1
    exact ⟨h1, hspec.2⟩
  let Δ : ℕ → ℝ := fun n => zNext n - xSeq (φ n) (Fin.last k)
  have hΔ_pos : ∀ n : ℕ, 0 < Δ n := fun n => sub_pos.mpr (hzNext_spec n).1
  have hΔ_ratio : ∀ n : ℕ,
      εSeq (φ n) / (Δ n) ^ 3 =
        1 + ∑ i : Fin k,
          m i * (2 * (xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) + Δ n) /
            ((xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) ^ 2 *
              (zNext n - xSeq (φ n) i.castSucc) ^ 2) := by
    intro n
    have hroot_next := (hzNext_spec n).2
    unfold extFunc at hroot_next
    rw [Fin.sum_univ_castSucc] at hroot_next
    simp only [mSeq, Fin.snoc_castSucc, Fin.snoc_last] at hroot_next
    have hroot_a := h_last_el (φ n)
    unfold extFunc at hroot_a
    have hdiff_F : (zNext n - xSeq (φ n) (Fin.last k)) +
        ∑ i : Fin k, (m i / (xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) ^ 2 -
          m i / (zNext n - xSeq (φ n) i.castSucc) ^ 2) =
        εSeq (φ n) / (Δ n) ^ 2 := by
      rw [Finset.sum_sub_distrib]
      dsimp only [Δ]
      linarith
    have hsum_alg : (∑ i : Fin k, (m i / (xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) ^ 2 -
        m i / (zNext n - xSeq (φ n) i.castSucc) ^ 2)) =
        Δ n * ∑ i : Fin k,
          m i * (2 * (xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) + Δ n) /
            ((xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) ^ 2 *
              (zNext n - xSeq (φ n) i.castSucc) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hu : 0 < xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc :=
        sub_pos.mpr ((hxSeq (φ n)).1 (by simp [Fin.lt_def]))
      have hv : 0 < zNext n - xSeq (φ n) i.castSucc := by
        have := (hzNext_spec n).1
        linarith
      have hu_ne : xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc ≠ 0 := ne_of_gt hu
      have hv_ne : zNext n - xSeq (φ n) i.castSucc ≠ 0 := ne_of_gt hv
      have hv_eq : zNext n - xSeq (φ n) i.castSucc =
          (xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) + Δ n := by
        dsimp only [Δ]
        ring
      rw [hv_eq] at hv_ne ⊢
      field_simp
      ring
    rw [hsum_alg] at hdiff_F
    have hΔ_ne : Δ n ≠ 0 := ne_of_gt (hΔ_pos n)
    have hfact : Δ n * (1 + ∑ i : Fin k,
        m i * (2 * (xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) + Δ n) /
          ((xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) ^ 2 *
            (zNext n - xSeq (φ n) i.castSucc) ^ 2)) = εSeq (φ n) / (Δ n) ^ 2 := by
      dsimp only [Δ] at hdiff_F ⊢
      linarith
    rw [div_eq_iff (pow_ne_zero 3 hΔ_ne)]
    have h2 : εSeq (φ n) = Δ n * (1 + ∑ i : Fin k,
        m i * (2 * (xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) + Δ n) /
          ((xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) ^ 2 *
            (zNext n - xSeq (φ n) i.castSucc) ^ 2)) * (Δ n) ^ 2 :=
      ((eq_div_iff (pow_ne_zero 2 hΔ_ne)).mp hfact).symm
    linarith [show Δ n * (1 + ∑ i : Fin k,
        m i * (2 * (xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) + Δ n) /
          ((xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) ^ 2 *
            (zNext n - xSeq (φ n) i.castSucc) ^ 2)) * (Δ n) ^ 2 =
      (1 + ∑ i : Fin k,
        m i * (2 * (xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) + Δ n) /
          ((xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) ^ 2 *
            (zNext n - xSeq (φ n) i.castSucc) ^ 2)) * (Δ n) ^ 3 by ring]
  have hΔ_cube_le : ∀ n : ℕ, (Δ n) ^ 3 ≤ εSeq (φ n) := by
    intro n
    have hsum_nn : 0 ≤ ∑ i : Fin k,
        m i * (2 * (xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) + Δ n) /
          ((xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc) ^ 2 *
            (zNext n - xSeq (φ n) i.castSucc) ^ 2) := by
      refine Finset.sum_nonneg fun i _ => ?_
      have hu : 0 < xSeq (φ n) (Fin.last k) - xSeq (φ n) i.castSucc :=
        sub_pos.mpr ((hxSeq (φ n)).1 (by simp [Fin.lt_def]))
      have hΔn := hΔ_pos n
      exact div_nonneg (mul_nonneg (hm i).le (by linarith))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have h1 : 1 ≤ εSeq (φ n) / (Δ n) ^ 3 := by
      rw [hΔ_ratio n]
      linarith
    exact (one_le_div (pow_pos (hΔ_pos n) 3)).mp h1
  have hΔ_tendsto : Filter.Tendsto Δ Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    have hr3 : 0 < r ^ 3 := pow_pos hr 3
    refine (Metric.tendsto_nhds.mp hε_sub (r ^ 3) hr3).mono fun n hn => ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos (φ n))] at hn
    have hcube := hΔ_cube_le n
    have hlt : Δ n < r := by
      by_contra hge
      push Not at hge
      have : r ^ 3 ≤ (Δ n) ^ 3 := pow_le_pow_left₀ hr.le hge 3
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos (hΔ_pos n)]
    exact hlt
  have hzNext_tendsto : Filter.Tendsto zNext Filter.atTop (𝓝 z) := by
    have heq : zNext = fun n => xSeq (φ n) (Fin.last k) + Δ n := by
      funext n
      dsimp only [Δ]
      ring
    rw [heq]
    simpa using hz_coord_tendsto.add hΔ_tendsto
  have hell_next_tendsto : Filter.Tendsto
      (fun n => extEll (mSeq (φ n)) (xSeq (φ n)) (zNext n))
      Filter.atTop (𝓝 (1 + 3 * extEll m x z)) := by
    have hexp : (fun n => extEll (mSeq (φ n)) (xSeq (φ n)) (zNext n)) =
        fun n => (∑ i : Fin k, m i / (zNext n - xSeq (φ n) i.castSucc) ^ 3) +
          εSeq (φ n) / (Δ n) ^ 3 := by
      funext n
      unfold extEll
      rw [Fin.sum_univ_castSucc]
      simp [mSeq, Δ]
    rw [hexp]
    have h1 : Filter.Tendsto
        (fun n => ∑ i : Fin k, m i / (zNext n - xSeq (φ n) i.castSucc) ^ 3)
        Filter.atTop (𝓝 (extEll m x z)) := by
      unfold extEll
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      exact tendsto_const_nhds.div
        ((hzNext_tendsto.sub (hx_coord_tendsto i)).pow 3)
        (pow_ne_zero 3 (ne_of_gt (sub_pos.mpr (hx_lt_z i))))
    have h2 : Filter.Tendsto (fun n => εSeq (φ n) / (Δ n) ^ 3)
        Filter.atTop (𝓝 (1 + 2 * extEll m x z)) := by
      simp_rw [hΔ_ratio]
      have hlim_eq : 1 + 2 * extEll m x z =
          1 + ∑ i : Fin k,
            m i * (2 * (z - x i) + 0) / ((z - x i) ^ 2 * (z - x i) ^ 2) := by
        unfold extEll
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : z - x i ≠ 0 := ne_of_gt (sub_pos.mpr (hx_lt_z i))
        field_simp
        ring
      rw [hlim_eq]
      refine tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun i _ => ?_)
      have hne : (z - x i) ^ 2 * (z - x i) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (ne_of_gt (sub_pos.mpr (hx_lt_z i))))
          (pow_ne_zero 2 (ne_of_gt (sub_pos.mpr (hx_lt_z i))))
      exact (tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul (hz_coord_tendsto.sub (hx_coord_tendsto i))).add hΔ_tendsto)).div
        (((hz_coord_tendsto.sub (hx_coord_tendsto i)).pow 2).mul
          ((hzNext_tendsto.sub (hx_coord_tendsto i)).pow 2))
        hne
    have hgoal : 1 + 3 * extEll m x z = extEll m x z + (1 + 2 * extEll m x z) := by ring
    rw [hgoal]
    exact h1.add h2
  -- Approximate eigenvectors and spectral perturbation
  let μ : Fin ((k + 1) - 2) → ℝ := fun j =>
    if h : j.1 < k - 2 then lam ⟨j.1, h⟩ else extEll m x z
  have hμ_strict : StrictMono μ := by
    intro j₁ j₂ hj12
    have hj2_lt := j₂.2
    dsimp only [μ]
    by_cases h2 : j₂.1 < k - 2
    · have h1 : j₁.1 < k - 2 := lt_trans (Fin.lt_def.mp hj12) h2
      simp only [h1, h2, ↓reduceDIte]
      exact hlam_strict (Fin.lt_def.mpr (Fin.lt_def.mp hj12))
    · have h1 : j₁.1 < k - 2 := by
        rw [Fin.lt_def] at hj12
        omega
      simp only [h1, h2, ↓reduceDIte]
      exact hlam_lt ⟨j₁.1, h1⟩
  have hμ_gt_one : ∀ j : Fin ((k + 1) - 2), 1 < μ j := by
    intro j
    dsimp only [μ]
    by_cases h : j.1 < k - 2
    · simp only [h, ↓reduceDIte]; exact hlam_gt ⟨j.1, h⟩
    · simp only [h, ↓reduceDIte]; exact hell_gt
  have hμ_lt_next : ∀ j : Fin ((k + 1) - 2), μ j < 1 + 3 * extEll m x z := by
    intro j
    dsimp only [μ]
    by_cases h : j.1 < k - 2
    · simp only [h, ↓reduceDIte]; linarith [hlam_lt ⟨j.1, h⟩, hell_gt]
    · simp only [h, ↓reduceDIte]; linarith [hell_gt]
  let vSeq : Fin ((k + 1) - 2) → ℕ → Fin (k + 1) → ℝ := fun j n =>
    if h : j.1 < k - 2 then Fin.snoc (e ⟨j.1, h⟩) 0
    else Fin.snoc 0 (1 / Real.sqrt (εSeq (φ n)))
  have hvSeq_norm : ∀ j : Fin ((k + 1) - 2), ∀ n : ℕ,
      massInner (mSeq (φ n)) (vSeq j n) (vSeq j n) = 1 := by
    intro j n
    unfold massInner
    rw [Fin.sum_univ_castSucc]
    dsimp only [vSeq, mSeq]
    by_cases h : j.1 < k - 2
    · simp only [h, ↓reduceDIte, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
      have hh := hon ⟨j.1, h⟩ ⟨j.1, h⟩
      unfold massInner at hh
      simpa using hh
    · simp only [h, ↓reduceDIte, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, mul_zero]
      rw [Finset.sum_const_zero, zero_add]
      have hne : Real.sqrt (εSeq (φ n)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hε_pos (φ n)))
      field_simp
      rw [Real.sq_sqrt (hε_pos (φ n)).le]
  have hvSeq_res : ∀ j : Fin ((k + 1) - 2),
      Filter.Tendsto (fun n =>
        massInner (mSeq (φ n))
          ((collinearMatrix (mSeq (φ n)) (xSeq (φ n))).mulVec (vSeq j n) - μ j • vSeq j n)
          ((collinearMatrix (mSeq (φ n)) (xSeq (φ n))).mulVec (vSeq j n) - μ j • vSeq j n))
        Filter.atTop (𝓝 0) := by
    intro j
    by_cases h : j.1 < k - 2
    · let a : Fin (k - 2) := ⟨j.1, h⟩
      have hexp : (fun n =>
          massInner (mSeq (φ n))
            ((collinearMatrix (mSeq (φ n)) (xSeq (φ n))).mulVec (vSeq j n) - μ j • vSeq j n)
            ((collinearMatrix (mSeq (φ n)) (xSeq (φ n))).mulVec (vSeq j n) - μ j • vSeq j n)) =
          fun n =>
            (∑ i : Fin k, m i *
              (((collinearMatrix m (fun q => xSeq (φ n) q.castSucc)).mulVec (e a) i +
                εSeq (φ n) * e a i / |xSeq (φ n) i.castSucc - xSeq (φ n) (Fin.last k)| ^ 3) -
                lam a * e a i) ^ 2) +
            εSeq (φ n) *
              (∑ q : Fin k, -(m q * e a q) /
                |xSeq (φ n) (Fin.last k) - xSeq (φ n) q.castSucc| ^ 3) ^ 2 := by
        funext n
        unfold massInner
        rw [Fin.sum_univ_castSucc]
        have hmul := mulVec_snoc_zero m (εSeq (φ n)) (xSeq (φ n)) (e a)
        dsimp only [vSeq, μ, mSeq]
        simp only [h, ↓reduceDIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc,
          Fin.snoc_last, mul_zero, sub_zero]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [hmul.1 i]
          ring
        · rw [hmul.2]
          ring
      rw [hexp]
      have hfirst : Filter.Tendsto (fun n =>
          ∑ i : Fin k, m i *
            (((collinearMatrix m (fun q => xSeq (φ n) q.castSucc)).mulVec (e a) i +
              εSeq (φ n) * e a i / |xSeq (φ n) i.castSucc - xSeq (φ n) (Fin.last k)| ^ 3) -
              lam a * e a i) ^ 2) Filter.atTop (𝓝 0) := by
        have hzero_sum : (0 : ℝ) = ∑ _i : Fin k, (0 : ℝ) := by simp
        rw [hzero_sum]
        refine tendsto_finsetSum Finset.univ fun i _ => ?_
        have hA_lim : Filter.Tendsto
            (fun n => (collinearMatrix m (fun q => xSeq (φ n) q.castSucc)).mulVec (e a) i)
            Filter.atTop (𝓝 ((collinearMatrix m x).mulVec (e a) i)) := by
          simp_rw [collinearMatrix_mulVec_apply]
          refine tendsto_finsetSum Finset.univ fun q _ => ?_
          by_cases hqi : q ≠ i
          · simp [hqi]
            have hne_abs : |x i - x q| ^ 3 ≠ 0 := by
              have hne_x : x i - x q ≠ 0 := sub_ne_zero.mpr (hx.1.injective.ne hqi.symm)
              exact pow_ne_zero 3 (abs_ne_zero.mpr hne_x)
            exact tendsto_const_nhds.div
              (((continuous_abs.tendsto (x i - x q)).comp
                ((hx_coord_tendsto i).sub (hx_coord_tendsto q))).pow 3)
              hne_abs
          · simp [hqi]
        have hε_term : Filter.Tendsto
            (fun n => εSeq (φ n) * e a i / |xSeq (φ n) i.castSucc - xSeq (φ n) (Fin.last k)| ^ 3)
            Filter.atTop (𝓝 0) := by
          have hne_z : |x i - z| ^ 3 ≠ 0 :=
            pow_ne_zero 3 (abs_ne_zero.mpr (ne_of_lt (sub_neg.mpr (hx_lt_z i))))
          have h1 : Filter.Tendsto (fun n => εSeq (φ n) * e a i) Filter.atTop (𝓝 (0 * e a i)) :=
            hε_sub.mul tendsto_const_nhds
          have h2 : Filter.Tendsto
              (fun n => |xSeq (φ n) i.castSucc - xSeq (φ n) (Fin.last k)| ^ 3)
              Filter.atTop (𝓝 (|x i - z| ^ 3)) :=
            ((continuous_abs.tendsto (x i - z)).comp
              ((hx_coord_tendsto i).sub hz_coord_tendsto)).pow 3
          have h3 : Filter.Tendsto
              (fun n => εSeq (φ n) * e a i / |xSeq (φ n) i.castSucc - xSeq (φ n) (Fin.last k)| ^ 3)
              Filter.atTop (𝓝 (0 * e a i / |x i - z| ^ 3)) := h1.div h2 hne_z
          rw [zero_mul, zero_div] at h3
          exact h3
        have heig_i : (collinearMatrix m x).mulVec (e a) i = lam a * e a i := by
          simpa using congr_fun (heig a) i
        have hbase : Filter.Tendsto
            (fun n => (((collinearMatrix m (fun q => xSeq (φ n) q.castSucc)).mulVec (e a) i +
              εSeq (φ n) * e a i / |xSeq (φ n) i.castSucc - xSeq (φ n) (Fin.last k)| ^ 3) -
              lam a * e a i) ^ 2)
            Filter.atTop (𝓝 ((((collinearMatrix m x).mulVec (e a) i + 0) - lam a * e a i) ^ 2)) :=
          ((hA_lim.add hε_term).sub tendsto_const_nhds).pow 2
        have hmul : Filter.Tendsto
            (fun n => m i *
              (((collinearMatrix m (fun q => xSeq (φ n) q.castSucc)).mulVec (e a) i +
                εSeq (φ n) * e a i / |xSeq (φ n) i.castSucc - xSeq (φ n) (Fin.last k)| ^ 3) -
                lam a * e a i) ^ 2)
            Filter.atTop
            (𝓝 (m i * ((((collinearMatrix m x).mulVec (e a) i + 0) - lam a * e a i) ^ 2))) :=
          tendsto_const_nhds.mul hbase
        rw [heig_i, add_zero, sub_self, sq, mul_zero, mul_zero] at hmul
        exact hmul
      have hsecond : Filter.Tendsto (fun n =>
          εSeq (φ n) *
            (∑ q : Fin k, -(m q * e a q) /
              |xSeq (φ n) (Fin.last k) - xSeq (φ n) q.castSucc| ^ 3) ^ 2)
          Filter.atTop (𝓝 0) := by
        have hsum_lim : Filter.Tendsto (fun n =>
            ∑ q : Fin k, -(m q * e a q) /
              |xSeq (φ n) (Fin.last k) - xSeq (φ n) q.castSucc| ^ 3)
            Filter.atTop (𝓝 (∑ q : Fin k, -(m q * e a q) / |z - x q| ^ 3)) := by
          refine tendsto_finsetSum Finset.univ fun q _ => ?_
          have hne : |z - x q| ^ 3 ≠ 0 :=
            pow_ne_zero 3 (abs_ne_zero.mpr (ne_of_gt (sub_pos.mpr (hx_lt_z q))))
          exact tendsto_const_nhds.div
            (((continuous_abs.tendsto (z - x q)).comp
              (hz_coord_tendsto.sub (hx_coord_tendsto q))).pow 3) hne
        simpa using hε_sub.mul (hsum_lim.pow 2)
      simpa using hfirst.add hsecond
    · have hexp : (fun n =>
          massInner (mSeq (φ n))
            ((collinearMatrix (mSeq (φ n)) (xSeq (φ n))).mulVec (vSeq j n) - μ j • vSeq j n)
            ((collinearMatrix (mSeq (φ n)) (xSeq (φ n))).mulVec (vSeq j n) - μ j • vSeq j n)) =
          fun n =>
            (∑ i : Fin k, m i * εSeq (φ n) /
              (|xSeq (φ n) i.castSucc - xSeq (φ n) (Fin.last k)| ^ 3) ^ 2) +
            ((∑ q : Fin k, m q / |xSeq (φ n) (Fin.last k) - xSeq (φ n) q.castSucc| ^ 3) -
              extEll m x z) ^ 2 := by
        funext n
        unfold massInner
        rw [Fin.sum_univ_castSucc]
        have hmul := mulVec_zero_snoc m (εSeq (φ n)) (xSeq (φ n)) (1 / Real.sqrt (εSeq (φ n)))
        have hsq' : Real.sqrt (εSeq (φ n)) ^ 2 = εSeq (φ n) :=
          Real.sq_sqrt (hε_pos (φ n)).le
        have hne : Real.sqrt (εSeq (φ n)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hε_pos (φ n)))
        dsimp only [vSeq, μ, mSeq]
        simp only [h, ↓reduceDIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc,
          Fin.snoc_last, Pi.zero_apply, mul_zero, sub_zero]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [hmul.1 i]
          field_simp
          rw [hsq']
          ring
        · rw [hmul.2]
          field_simp
          rw [hsq']
      rw [hexp]
      have hfirst : Filter.Tendsto (fun n =>
          ∑ i : Fin k, m i * εSeq (φ n) /
            (|xSeq (φ n) i.castSucc - xSeq (φ n) (Fin.last k)| ^ 3) ^ 2)
          Filter.atTop (𝓝 0) := by
        have hzero_sum : (0 : ℝ) = ∑ _i : Fin k, (0 : ℝ) := by simp
        rw [hzero_sum]
        refine tendsto_finsetSum Finset.univ fun i _ => ?_
        have hne : (|x i - z| ^ 3) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (pow_ne_zero 3 (abs_ne_zero.mpr (ne_of_lt (sub_neg.mpr (hx_lt_z i)))))
        have h1 : Filter.Tendsto (fun n => m i * εSeq (φ n)) Filter.atTop (𝓝 (m i * 0)) :=
          tendsto_const_nhds.mul hε_sub
        have h2 : Filter.Tendsto
            (fun n => (|xSeq (φ n) i.castSucc - xSeq (φ n) (Fin.last k)| ^ 3) ^ 2)
            Filter.atTop (𝓝 ((|x i - z| ^ 3) ^ 2)) :=
          (((continuous_abs.tendsto (x i - z)).comp
            ((hx_coord_tendsto i).sub hz_coord_tendsto)).pow 3).pow 2
        have h3 : Filter.Tendsto
            (fun n => m i * εSeq (φ n) /
              (|xSeq (φ n) i.castSucc - xSeq (φ n) (Fin.last k)| ^ 3) ^ 2)
            Filter.atTop (𝓝 (m i * 0 / (|x i - z| ^ 3) ^ 2)) := h1.div h2 hne
        rw [mul_zero, zero_div] at h3
        exact h3
      have hsecond : Filter.Tendsto (fun n =>
          ((∑ q : Fin k, m q / |xSeq (φ n) (Fin.last k) - xSeq (φ n) q.castSucc| ^ 3) -
            extEll m x z) ^ 2) Filter.atTop (𝓝 0) := by
        have hsum_lim : Filter.Tendsto (fun n =>
            ∑ q : Fin k, m q / |xSeq (φ n) (Fin.last k) - xSeq (φ n) q.castSucc| ^ 3)
            Filter.atTop (𝓝 (extEll m x z)) := by
          unfold extEll
          refine tendsto_finsetSum Finset.univ fun q _ => ?_
          have hpos_q : 0 < z - x q := sub_pos.mpr (hx_lt_z q)
          have habs_eq : |z - x q| = z - x q := abs_of_pos hpos_q
          have hden : Filter.Tendsto
              (fun n => |xSeq (φ n) (Fin.last k) - xSeq (φ n) q.castSucc| ^ 3)
              Filter.atTop (𝓝 ((z - x q) ^ 3)) := by
            rw [← habs_eq]
            exact ((continuous_abs.tendsto (z - x q)).comp
              (hz_coord_tendsto.sub (hx_coord_tendsto q))).pow 3
          exact tendsto_const_nhds.div hden (pow_ne_zero 3 (ne_of_gt hpos_q))
        have := (hsum_lim.sub (tendsto_const_nhds (x := extEll m x z))).pow 2
        simpa using this
      simpa using hfirst.add hsecond
  -- Choose separation radius δ > 0 and one large index n₀
  obtain ⟨δ_gap, hδ_gap_pos, hδ_gap⟩ := exists_pos_gap_of_strictMono ((k + 1) - 2) μ hμ_strict
  let j_first : Fin ((k + 1) - 2) := ⟨0, by omega⟩
  let j_last : Fin ((k + 1) - 2) := ⟨(k + 1) - 3, by omega⟩
  have hlow_gap : 0 < (μ j_first - 1) / 3 := by linarith [hμ_gt_one j_first]
  have hhigh_gap : 0 < (1 + 3 * extEll m x z - μ j_last) / 3 := by
    linarith [hμ_lt_next j_last]
  let δ : ℝ := min δ_gap (min ((μ j_first - 1) / 3) ((1 + 3 * extEll m x z - μ j_last) / 3))
  have hδ_pos : 0 < δ := lt_min hδ_gap_pos (lt_min hlow_gap hhigh_gap)
  have hδ_le_gap : δ ≤ δ_gap := min_le_left _ _
  have hδ_le_low : δ ≤ (μ j_first - 1) / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_high : δ ≤ (1 + 3 * extEll m x z - μ j_last) / 3 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have h_ev_res : ∀ᶠ n in Filter.atTop, ∀ j : Fin ((k + 1) - 2),
      massInner (mSeq (φ n))
        ((collinearMatrix (mSeq (φ n)) (xSeq (φ n))).mulVec (vSeq j n) - μ j • vSeq j n)
        ((collinearMatrix (mSeq (φ n)) (xSeq (φ n))).mulVec (vSeq j n) - μ j • vSeq j n) <
        δ ^ 2 := by
    rw [Filter.eventually_all]
    intro j
    refine (Metric.tendsto_nhds.mp (hvSeq_res j) (δ ^ 2) (sq_pos_of_pos hδ_pos)).mono fun n hn => ?_
    rw [Real.dist_eq, sub_zero] at hn
    exact lt_of_le_of_lt (le_abs_self _) hn
  have h_ev_ell : ∀ᶠ n in Filter.atTop,
      |extEll (mSeq (φ n)) (xSeq (φ n)) (zNext n) - (1 + 3 * extEll m x z)| < δ := by
    refine (Metric.tendsto_nhds.mp hell_next_tendsto δ hδ_pos).mono fun n hn => ?_
    rwa [Real.dist_eq] at hn
  obtain ⟨n₀, hn₀_res, hn₀_ell⟩ := (h_ev_res.and h_ev_ell).exists
  obtain ⟨lam₀, e₀, hlam₀_gt, heig₀, horth₀, hon₀⟩ :=
    collinearMatrix_nontrivial_eigenbasis (by omega : 3 ≤ k + 1) (hmSeq (φ n₀)) (hxSeq (φ n₀))
  have hex_f : ∀ j : Fin ((k + 1) - 2), ∃ a : Fin ((k + 1) - 2), |lam₀ a - μ j| < δ := by
    intro j
    have hμ_ge : 1 + δ ≤ μ j := by
      have hle : μ j_first ≤ μ j := hμ_strict.monotone (Fin.le_def.mpr (Nat.zero_le _))
      linarith
    exact approx_eigenvalue_of_orthonormal_basis (by omega : 3 ≤ k + 1)
      (hmSeq (φ n₀)) (hxSeq (φ n₀)) heig₀ horth₀ hon₀ hδ_pos hμ_ge
      (hvSeq_norm j n₀) (hn₀_res j)
  let f : Fin ((k + 1) - 2) → Fin ((k + 1) - 2) := fun j => (hex_f j).choose
  have hf_spec : ∀ j : Fin ((k + 1) - 2), |lam₀ (f j) - μ j| < δ :=
    fun j => (hex_f j).choose_spec
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hfj
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · have hgap := hδ_gap j₁ j₂ hlt
      have h1 := abs_lt.mp (hf_spec j₁)
      have h2 := abs_lt.mp (hf_spec j₂)
      rw [hfj] at h1
      linarith
    · exact heq
    · have hgap := hδ_gap j₂ j₁ hgt
      have h1 := abs_lt.mp (hf_spec j₁)
      have h2 := abs_lt.mp (hf_spec j₂)
      rw [hfj] at h1
      linarith
  let lam' : Fin ((k + 1) - 2) → ℝ := fun j => lam₀ (f j)
  let e' : Fin ((k + 1) - 2) → Fin (k + 1) → ℝ := fun j => e₀ (f j)
  have hlam'_strict : StrictMono lam' := by
    intro j₁ j₂ hj12
    have hgap := hδ_gap j₁ j₂ hj12
    have h1 := abs_lt.mp (hf_spec j₁)
    have h2 := abs_lt.mp (hf_spec j₂)
    dsimp only [lam']
    linarith
  have hlam'_gt : ∀ j : Fin ((k + 1) - 2), 1 < lam' j := fun j => hlam₀_gt (f j)
  have hlam'_lt : ∀ j : Fin ((k + 1) - 2),
      lam' j < extEll (mSeq (φ n₀)) (xSeq (φ n₀)) (zNext n₀) := by
    intro j
    have hj_le : μ j ≤ μ j_last :=
      hμ_strict.monotone (Fin.le_def.mpr (by have := j.2; simp [j_last]; omega))
    have h1 := abs_lt.mp (hf_spec j)
    have h2 := abs_lt.mp hn₀_ell
    dsimp only [lam']
    linarith
  have hell_next_gt : 1 < extEll (mSeq (φ n₀)) (xSeq (φ n₀)) (zNext n₀) :=
    lt_trans (hlam'_gt j_first) (hlam'_lt j_first)
  have hon' : ∀ a b : Fin ((k + 1) - 2),
      massInner (mSeq (φ n₀)) (e' a) (e' b) = if a = b then 1 else 0 := by
    intro a b
    dsimp only [e']
    rw [hon₀ (f a) (f b)]
    by_cases hab : a = b
    · rw [ite_eq_left (congr_arg f hab), ite_eq_left hab]
    · rw [ite_eq_right (fun h => hab (hf_inj h)), ite_eq_right hab]
  refine ⟨mSeq (φ n₀), xSeq (φ n₀), zNext n₀, lam', e', hmSeq (φ n₀), hxSeq (φ n₀),
    ?_, (hzNext_spec n₀).2, hell_next_gt, hlam'_strict, hlam'_gt, hlam'_lt,
    fun a => heig₀ (f a), fun a => horth₀ (f a), hon'⟩
  have hlast_eq : (⟨(k + 1) - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
  rw [hlast_eq]
  exact (hzNext_spec n₀).1

private lemma witnessAt_of_le : ∀ (N : ℕ) (hN : 2 ≤ N), WitnessAt N hN
  | 0, hN => absurd hN (by omega)
  | 1, hN => absurd hN (by omega)
  | 2, _ => witnessAt_two
  | k + 3, _ => witnessAt_succ (k + 2) (by omega) (witnessAt_of_le (k + 2) (by omega))

/-- For every `N ≥ 3`, there exists a positive mass vector `m : Fin N → ℝ` having simple
    nontrivial collinear spectrum (constructed by successive small exterior bodies, §6.2). -/
theorem exists_positive_mass_simple_spectrum (N : ℕ) (hN : 3 ≤ N) :
    ∃ m : Fin N → ℝ, (∀ i, 0 < m i) ∧ HasSimpleCollinearOrdering m := by
  obtain ⟨m, x, _, lam, e, hm, hx, _, _, _, hlam_strict, _, _, heig, horth, hon⟩ :=
    witnessAt_of_le N (by omega)
  refine ⟨m, hm, Equiv.refl (Fin N), x, ?_⟩
  have hrefl : m ∘ Equiv.refl (Fin N) = m := rfl
  rw [hrefl]
  exact ⟨hx, lam, e, hlam_strict.injective, heig, horth, hon⟩

/-! ## Part 4: Polynomial Discriminant, Analytic Minimizer, and `generic_mass_simple_spectrum` -/

private def univMat (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℝ) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

private def discMatPoly (N : ℕ) : MvPolynomial (Fin N × Fin N) ℝ :=
  Polynomial.resultant (univMat N).charpoly
    (Polynomial.derivative (univMat N).charpoly) N (N - 1)

private def matDisc {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Polynomial.resultant A.charpoly (Polynomial.derivative A.charpoly) N (N - 1)

private lemma eval_discMatPoly {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    MvPolynomial.eval (fun p : Fin N × Fin N => A p.1 p.2) (discMatPoly N) = matDisc A := by
  let φ : MvPolynomial (Fin N × Fin N) ℝ →+* ℝ := MvPolynomial.eval fun p => A p.1 p.2
  have hM : (univMat N).map φ = A := by
    apply Matrix.ext
    intro i j
    simp [univMat, φ]
  change φ (Polynomial.resultant (univMat N).charpoly
    (Polynomial.derivative (univMat N).charpoly) N (N - 1)) = matDisc A
  rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map, ← Matrix.charpoly_map, hM]
  rfl

private lemma resultant_prod_X_sub_C_deriv {N : ℕ} (eig : Fin N → ℝ) :
    Polynomial.resultant
      (∏ s : Fin N, (Polynomial.X - Polynomial.C (eig s)))
      (Polynomial.derivative (∏ s : Fin N, (Polynomial.X - Polynomial.C (eig s))))
      N (N - 1) =
    ∏ s : Fin N, ∏ t ∈ Finset.univ.erase s, (eig s - eig t) := by
  let P : Polynomial ℝ := ∏ s : Fin N, (Polynomial.X - Polynomial.C (eig s))
  have h_monic : ∀ s ∈ (Finset.univ : Finset (Fin N)),
      (Polynomial.X - Polynomial.C (eig s)).Monic :=
    fun s _ => Polynomial.monic_X_sub_C (eig s)
  have hP_deg : P.natDegree = N := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic (Finset.univ : Finset (Fin N))
      (fun s => Polynomial.X - Polynomial.C (eig s)) h_monic]
    simp
  have hP'_deg : (Polynomial.derivative P).natDegree ≤ N - 1 := by
    calc
      (Polynomial.derivative P).natDegree ≤ P.natDegree - 1 := Polynomial.natDegree_derivative_le P
      _ = N - 1 := by rw [hP_deg]
  have h_lc : (∏ s ∈ (Finset.univ : Finset (Fin N)),
      (Polynomial.X - Polynomial.C (eig s)).leadingCoeff) ≠ 0 := by
    have h1 : ∀ s ∈ (Finset.univ : Finset (Fin N)),
        (Polynomial.X - Polynomial.C (eig s)).leadingCoeff = 1 :=
      fun s hs => (h_monic s hs).leadingCoeff
    rw [Finset.prod_congr rfl h1, Finset.prod_const_one]
    exact one_ne_zero
  have h_res := Polynomial.resultant_prod_left (Finset.univ : Finset (Fin N))
    (fun s => Polynomial.X - Polynomial.C (eig s)) (Polynomial.derivative P) (N - 1) h_lc hP'_deg
  change P.resultant (Polynomial.derivative P) P.natDegree (N - 1) = _ at h_res
  rw [hP_deg] at h_res
  change P.resultant (Polynomial.derivative P) N (N - 1) = _
  rw [h_res]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Polynomial.natDegree_X_sub_C,
    Polynomial.resultant_X_sub_C_left (Polynomial.derivative P) (N - 1) (eig s) hP'_deg]
  dsimp only [P]
  rw [Polynomial.derivative_prod_finset, ← Polynomial.coe_evalRingHom, map_sum,
    Finset.sum_eq_single s]
  · rw [map_mul, Polynomial.derivative_X_sub_C, map_one, mul_one, map_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp
  · intro a _ has
    rw [map_mul, Polynomial.derivative_X_sub_C, map_one, mul_one, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨has.symm, Finset.mem_univ s⟩) ?_
    simp
  · intro hs
    exact False.elim (hs (Finset.mem_univ s))

private lemma matDisc_eq_zero_iff_not_injective {N : ℕ} (hN : 3 ≤ N) {m x : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : IsOrderedMinimizer m x)
    {lam : Fin (N - 2) → ℝ} {e : Fin (N - 2) → Fin N → ℝ}
    (hlam_gt : ∀ a, 1 < lam a)
    (heig : ∀ a, (collinearMatrix m x).mulVec (e a) = lam a • e a)
    (horth : ∀ a, massInner m (fun _ => 1) (e a) = 0 ∧ massInner m x (e a) = 0)
    (hon : ∀ a b, massInner m (e a) (e b) = if a = b then 1 else 0) :
    matDisc (collinearMatrix m x) = 0 ↔ ¬ Function.Injective lam := by
  unfold matDisc
  rw [collinearMatrix_charpoly_eq_prod hN hm hx heig horth hon,
    resultant_prod_X_sub_C_deriv]
  have hinj_iff : Function.Injective (fullEig hN lam) ↔ Function.Injective lam := by
    constructor
    · intro hinj a b hab
      let s : Fin N := ⟨a.1 + 2, by have := a.2; omega⟩
      let t : Fin N := ⟨b.1 + 2, by have := b.2; omega⟩
      have hs0 : s.1 ≠ 0 := by simp [s]
      have hs1 : s.1 ≠ 1 := by simp [s]
      have ht0 : t.1 ≠ 0 := by simp [t]
      have ht1 : t.1 ≠ 1 := by simp [t]
      have heq_eig : fullEig hN lam s = fullEig hN lam t := by
        unfold fullEig
        simp only [hs0, hs1, ht0, ht1, ↓reduceDIte]
        have hsa : (⟨s.1 - 2, by have := s.2; omega⟩ : Fin (N - 2)) = a :=
          Fin.ext (by simp [s])
        have htb : (⟨t.1 - 2, by have := t.2; omega⟩ : Fin (N - 2)) = b :=
          Fin.ext (by simp [t])
        rw [hsa, htb, hab]
      have hst := hinj heq_eig
      apply Fin.ext
      have : s.1 = t.1 := congr_arg Fin.val hst
      dsimp only [s, t] at this
      omega
    · intro hinj s t hst
      unfold fullEig at hst
      by_cases hs0 : s.1 = 0
      · by_cases ht0 : t.1 = 0
        · exact Fin.ext (by omega)
        · by_cases ht1 : t.1 = 1
          · simp [hs0, ht1] at hst
          · simp only [hs0, ht0, ht1, ↓reduceDIte] at hst
            linarith [hlam_gt ⟨t.1 - 2, by have := t.2; omega⟩]
      · by_cases hs1 : s.1 = 1
        · by_cases ht0 : t.1 = 0
          · simp [hs1, ht0] at hst
          · by_cases ht1 : t.1 = 1
            · exact Fin.ext (by omega)
            · simp [hs1, ht0, ht1] at hst
              linarith [hlam_gt ⟨t.1 - 2, by have := t.2; omega⟩]
        · by_cases ht0 : t.1 = 0
          · simp [hs0, hs1, ht0] at hst
            linarith [hlam_gt ⟨s.1 - 2, by have := s.2; omega⟩]
          · by_cases ht1 : t.1 = 1
            · simp [hs0, hs1, ht1] at hst
              linarith [hlam_gt ⟨s.1 - 2, by have := s.2; omega⟩]
            · simp only [hs0, hs1, ht0, ht1, ↓reduceDIte] at hst
              have hab := hinj hst
              have hval : s.1 - 2 = t.1 - 2 := congr_arg Fin.val hab
              exact Fin.ext (by omega)
  rw [← hinj_iff]
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Finset.mem_erase,
    sub_eq_zero]
  constructor
  · rintro ⟨s, t, ⟨hts, _⟩, heq⟩ hinj
    exact hts (hinj heq).symm
  · intro hnot
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨s, t, heq, hne⟩
    exact ⟨s, t, ⟨hne.symm, trivial⟩, heq⟩

private def xMin {N : ℕ} (hN : 2 ≤ N) (m : Fin N → ℝ) : Fin N → ℝ :=
  if hm : ∀ i, 0 < m i then
    (collinearPotential_exists_unique_minimizer hN hm).choose
  else 0

private lemma xMin_spec {N : ℕ} (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) :
    IsOrderedMinimizer m (xMin hN m) := by
  unfold xMin
  rw [dite_eq_left hm]
  exact (collinearPotential_exists_unique_minimizer hN hm).choose_spec.1

private lemma isOpen_posOrthant (N : ℕ) : IsOpen {m : Fin N → ℝ | ∀ i : Fin N, 0 < m i} := by
  have h : {m : Fin N → ℝ | ∀ i : Fin N, 0 < m i} =
      ⋂ i : Fin N, {m : Fin N → ℝ | 0 < m i} := by
    apply Set.ext
    intro m
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

private lemma isOpen_strictMonoSet (N : ℕ) : IsOpen {x : Fin N → ℝ | StrictMono x} := by
  have h : {x : Fin N → ℝ | StrictMono x} =
      ⋂ p : {q : Fin N × Fin N // q.1 < q.2}, {x : Fin N → ℝ | x p.1.1 < x p.1.2} := by
    apply Set.ext
    intro x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Prod.forall]
    exact ⟨fun hx i j hij => hx hij, fun hx i j hij => hx i j hij⟩
  rw [h]
  exact isOpen_iInter_of_finite fun p =>
    isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2)

private def elMap {N : ℕ} (p : (Fin N → ℝ) × (Fin N → ℝ)) : Fin N → ℝ :=
  fun i =>
    p.2 i - ∑ j : Fin N,
      if i < j then -(p.1 j / (p.2 j - p.2 i) ^ 2)
      else if j < i then p.1 j / (p.2 i - p.2 j) ^ 2
      else 0

private def iftPhi {N : ℕ} (p : (Fin N → ℝ) × (Fin N → ℝ)) :
    (Fin N → ℝ) × (Fin N → ℝ) :=
  (p.1, elMap p)

private lemma elMap_eq_zero_iff_of_strictMono {N : ℕ} {m x : Fin N → ℝ} (hx : StrictMono x) :
    elMap (m, x) = 0 ↔ (collinearMatrix m x).mulVec x = x := by
  constructor
  · intro h0
    funext i
    have hi : elMap (m, x) i = 0 := congr_fun h0 i
    unfold elMap at hi
    rw [collinearMatrix_mulVec_self_of_strictMono m x hx i]
    linarith
  · intro hel
    funext i
    have hi := congr_fun hel i
    rw [collinearMatrix_mulVec_self_of_strictMono m x hx i] at hi
    change x i - ∑ j : Fin N,
      (if i < j then -(m j / (x j - x i) ^ 2)
       else if j < i then m j / (x i - x j) ^ 2 else 0) = 0
    exact sub_eq_zero.mpr hi.symm

private lemma analyticAt_iftPhi {N : ℕ} {m₀ x₀ : Fin N → ℝ} (hx₀ : StrictMono x₀) :
    AnalyticAt ℝ iftPhi (m₀, x₀) := by
  let p₀ : (Fin N → ℝ) × (Fin N → ℝ) := (m₀, x₀)
  have hm_coord : ∀ j : Fin N, AnalyticAt ℝ (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.1 j) p₀ :=
    fun j => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))).analyticAt p₀)
  have hx_coord : ∀ j : Fin N, AnalyticAt ℝ (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.2 j) p₀ :=
    fun j => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))).analyticAt p₀)
  have hel : AnalyticAt ℝ elMap p₀ := by
    refine AnalyticAt.pi fun i => ?_
    unfold elMap
    refine (hx_coord i).sub (Finset.univ.analyticAt_fun_sum fun j _ => ?_)
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hne : (x₀ j - x₀ i) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (sub_pos.mpr (hx₀ hij)))
      exact ((hm_coord j).div (((hx_coord j).sub (hx_coord i)).pow 2) hne).neg
    · by_cases hji : j < i
      · simp only [hij, hji, ↓reduceIte]
        have hne : (x₀ i - x₀ j) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (sub_pos.mpr (hx₀ hji)))
        exact (hm_coord j).div (((hx_coord i).sub (hx_coord j)).pow 2) hne
      · simp only [hij, hji, ↓reduceIte]
        exact analyticAt_const
  exact analyticAt_fst.prod hel

private lemma hasDerivAt_const_div_linear_sq (c a b : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun t : ℝ => c / (a + t * b) ^ 2) (-2 * c * b / a ^ 3) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have hpow : HasDerivAt (fun t : ℝ => (a + t * b) ^ 2) (2 * a * b) 0 := by
    convert hlin.fun_pow 2 using 1
    simp [mul_comm, mul_left_comm]
  have hdiv := (hasDerivAt_const (x := (0 : ℝ)) (c := c)).fun_div hpow
    (by simpa using pow_ne_zero 2 ha)
  convert hdiv using 1
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha
  simp only [zero_mul, add_zero, zero_sub]
  field_simp

private lemma hasDerivAt_elMap_line {N : ℕ} {m₀ x₀ : Fin N → ℝ} (hx₀ : StrictMono x₀)
    (δx : Fin N → ℝ) (i : Fin N) :
    HasDerivAt (fun t : ℝ => elMap (m₀, x₀ + t • δx) i)
      (δx i + 2 * ((collinearMatrix m₀ x₀).mulVec δx) i) 0 := by
  have hfirst : HasDerivAt (fun t : ℝ => (x₀ + t • δx) i) (δx i) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (δx i)).const_add (x₀ i)
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ j : Fin N,
        if i < j then -(m₀ j / ((x₀ + t • δx) j - (x₀ + t • δx) i) ^ 2)
        else if j < i then m₀ j / ((x₀ + t • δx) i - (x₀ + t • δx) j) ^ 2
        else 0)
      (∑ j : Fin N,
        if j ≠ i then -(2 * m₀ j * (δx i - δx j) / |x₀ i - x₀ j| ^ 3) else 0) 0 := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    by_cases hij : i < j
    · have hne : j ≠ i := ne_of_gt hij
      have ha_pos : 0 < x₀ j - x₀ i := sub_pos.mpr (hx₀ hij)
      have habs : |x₀ i - x₀ j| = x₀ j - x₀ i := by
        rw [abs_sub_comm, abs_of_pos ha_pos]
      simp only [hij, hne, ne_eq, not_false_eq_true, ↓reduceIte, habs]
      have hfn : (fun t : ℝ => -(m₀ j / ((x₀ + t • δx) j - (x₀ + t • δx) i) ^ 2)) =
          fun t : ℝ => -(m₀ j / ((x₀ j - x₀ i) + t * (δx j - δx i)) ^ 2) := by
        funext t
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring_nf
      rw [hfn]
      convert (hasDerivAt_const_div_linear_sq (m₀ j) (x₀ j - x₀ i) (δx j - δx i)
        (ne_of_gt ha_pos)).neg using 1
      ring
    · by_cases hji : j < i
      · have hne : j ≠ i := ne_of_lt hji
        have ha_pos : 0 < x₀ i - x₀ j := sub_pos.mpr (hx₀ hji)
        have habs : |x₀ i - x₀ j| = x₀ i - x₀ j := abs_of_pos ha_pos
        simp only [hij, hji, hne, ne_eq, not_false_eq_true, ↓reduceIte, habs]
        have hfn : (fun t : ℝ => m₀ j / ((x₀ + t • δx) i - (x₀ + t • δx) j) ^ 2) =
            fun t : ℝ => m₀ j / ((x₀ i - x₀ j) + t * (δx i - δx j)) ^ 2 := by
          funext t
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring_nf
        rw [hfn]
        convert hasDerivAt_const_div_linear_sq (m₀ j) (x₀ i - x₀ j) (δx i - δx j)
          (ne_of_gt ha_pos) using 1
        ring
      · have heq : j = i := le_antisymm (not_lt.mp hij) (not_lt.mp hji)
        simp only [heq, lt_self_iff_false, ne_eq, not_true_eq_false, ↓reduceIte]
        exact hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))
  have hsub := hfirst.sub hsum
  unfold elMap
  convert hsub using 1
  rw [collinearMatrix_mulVec_apply, Finset.mul_sum]
  have hneg : -(∑ j : Fin N,
      if j ≠ i then -(2 * m₀ j * (δx i - δx j) / |x₀ i - x₀ j| ^ 3) else 0) =
      ∑ j : Fin N, 2 * (if j ≠ i then m₀ j * (δx i - δx j) / |x₀ i - x₀ j| ^ 3 else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j ≠ i
    · simp [hji]; ring
    · simp [hji]
  linarith

private lemma analyticAt_xMin {N : ℕ} (hN : 2 ≤ N) {m₀ : Fin N → ℝ} (hm₀ : ∀ i, 0 < m₀ i) :
    AnalyticAt ℝ (xMin hN) m₀ := by
  let E := (Fin N → ℝ) × (Fin N → ℝ)
  let x₀ := xMin hN m₀
  have hx₀_min : IsOrderedMinimizer m₀ x₀ := xMin_spec hN hm₀
  have hx₀_el : (collinearMatrix m₀ x₀).mulVec x₀ = x₀ :=
    (collinearMinimizer_euler_lagrange hN hm₀ hx₀_min).1
  let p₀ : E := (m₀, x₀)
  have hPhi_p₀ : iftPhi p₀ = (m₀, 0) := by
    unfold iftPhi
    rw [(elMap_eq_zero_iff_of_strictMono hx₀_min.1).mpr hx₀_el]
  have hPhi_ana : AnalyticAt ℝ iftPhi p₀ := analyticAt_iftPhi hx₀_min.1
  let L : E →L[ℝ] E := fderiv ℝ iftPhi p₀
  have hPhi_fderiv : HasFDerivAt iftPhi L p₀ := hPhi_ana.hasStrictFDerivAt.hasFDerivAt
  have hL_inj : Function.Injective L := by
    intro v₁ v₂ hv
    have hzero : L (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    set δm : Fin N → ℝ := (v₁ - v₂).1
    set δx : Fin N → ℝ := (v₁ - v₂).2
    have hzero' : L (δm, δx) = 0 := hzero
    have hγm : HasDerivAt (fun t : ℝ => m₀ + t • δm) δm 0 := by
      rw [hasDerivAt_pi]
      intro i
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const (δm i)).const_add (m₀ i)
    have hγx : HasDerivAt (fun t : ℝ => x₀ + t • δx) δx 0 := by
      rw [hasDerivAt_pi]
      intro i
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const (δx i)).const_add (x₀ i)
    have hγ : HasDerivAt (fun t : ℝ => (m₀ + t • δm, x₀ + t • δx)) (δm, δx) 0 :=
      hγm.prodMk hγx
    have hfst_L : HasDerivAt (fun t : ℝ => (iftPhi (m₀ + t • δm, x₀ + t • δx)).1)
        (L (δm, δx)).1 0 :=
      hPhi_fderiv.fst.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp [p₀])
    have hδm_eq : (L (δm, δx)).1 = δm := hfst_L.unique hγm
    have hδm_zero : δm = 0 := by
      rw [← hδm_eq, hzero']
      rfl
    have hγ₀ : HasDerivAt (fun t : ℝ => (m₀, x₀ + t • δx)) (0, δx) 0 :=
      (hasDerivAt_const (x := (0 : ℝ)) (c := m₀)).prodMk hγx
    have hsnd_L : HasDerivAt (fun t : ℝ => (iftPhi (m₀, x₀ + t • δx)).2) (L (0, δx)).2 0 :=
      hPhi_fderiv.snd.comp_hasDerivAt_of_eq (0 : ℝ) hγ₀ (by simp [p₀])
    have hL2_zero : (L (0, δx)).2 = 0 := by
      have h0 : L (0, δx) = 0 := by
        rw [← hδm_zero]
        exact hzero'
      rw [h0]
      rfl
    have hI2A : ∀ i : Fin N, δx i + 2 * ((collinearMatrix m₀ x₀).mulVec δx) i = 0 := by
      intro i
      have h1 : HasDerivAt (fun t : ℝ => elMap (m₀, x₀ + t • δx) i) ((L (0, δx)).2 i) 0 :=
        (hasDerivAt_pi.mp hsnd_L) i
      have h2 := hasDerivAt_elMap_line (m₀ := m₀) hx₀_min.1 δx i
      have heq := h2.unique h1
      rw [hL2_zero] at heq
      exact heq
    have hinner_zero : massInner m₀ δx δx +
        2 * massInner m₀ δx ((collinearMatrix m₀ x₀).mulVec δx) = 0 := by
      unfold massInner
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      linear_combination (m₀ i * δx i) * hI2A i
    have hpsd : 0 ≤ massInner m₀ δx ((collinearMatrix m₀ x₀).mulVec δx) :=
      massInner_collinearMatrix_nonneg (fun i => (hm₀ i).le) δx
    have hδx_zero : δx = 0 := by
      by_contra hne
      have hpos : 0 < massInner m₀ δx δx := massInner_self_pos hm₀ hne
      linarith
    have hsub_zero : v₁ - v₂ = 0 := Prod.ext hδm_zero hδx_zero
    exact sub_eq_zero.mp hsub_zero
  let eLin : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo L.toLinearMap hL_inj
  let eL : E ≃L[ℝ] E := eLin.toContinuousLinearEquiv
  have heL : (eL : E →L[ℝ] E) = L := by
    apply ContinuousLinearMap.ext
    intro v
    change (eLin.toContinuousLinearEquiv : E → E) v = L v
    rw [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_ofInjectiveEndo]
    rfl
  have hf_strict : HasStrictFDerivAt iftPhi (eL : E →L[ℝ] E) p₀ := by
    rw [heL]
    exact hPhi_ana.hasStrictFDerivAt
  let R : OpenPartialHomeomorph E E := hf_strict.toOpenPartialHomeomorph iftPhi
  have hp₀_src : p₀ ∈ R.source := hf_strict.mem_toOpenPartialHomeomorph_source
  have hR_ana : AnalyticAt ℝ R p₀ := hPhi_ana
  have hR_fderiv : fderiv ℝ R p₀ = (eL : E →L[ℝ] E) := hf_strict.hasFDerivAt.fderiv
  have hR_symm_ana : AnalyticAt ℝ R.symm (R p₀) :=
    R.analyticAt_symm' hp₀_src hR_ana hR_fderiv
  have hRp₀ : R p₀ = (m₀, 0) := hPhi_p₀
  rw [hRp₀] at hR_symm_ana
  let ι : (Fin N → ℝ) → E := fun m => (m, 0)
  have hι_ana : AnalyticAt ℝ ι m₀ := analyticAt_id.prod analyticAt_const
  let ψ : (Fin N → ℝ) → (Fin N → ℝ) := Prod.snd ∘ (R.symm ∘ ι)
  have hR_symm_ana' : AnalyticAt ℝ R.symm (ι m₀) := hR_symm_ana
  have hψ_ana : AnalyticAt ℝ ψ m₀ :=
    (((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).analyticAt
      (R.symm (ι m₀))).comp hR_symm_ana').comp hι_ana
  have hι_tendsto : Filter.Tendsto ι (𝓝 m₀) (𝓝 (iftPhi p₀)) := by
    rw [hPhi_p₀]
    exact (continuous_id.prodMk continuous_const).continuousAt
  have hsymm_tendsto : Filter.Tendsto (R.symm ∘ ι) (𝓝 m₀) (𝓝 p₀) :=
    hf_strict.localInverse_tendsto.comp hι_tendsto
  have hψ_tendsto : Filter.Tendsto ψ (𝓝 m₀) (𝓝 x₀) :=
    (continuous_snd.continuousAt (x := p₀)).tendsto.comp hsymm_tendsto
  have h_ev_pos : ∀ᶠ m in 𝓝 m₀, ∀ i : Fin N, 0 < m i :=
    (isOpen_posOrthant N).mem_nhds hm₀
  have h_ev_strict : ∀ᶠ m in 𝓝 m₀, StrictMono (ψ m) :=
    hψ_tendsto.eventually ((isOpen_strictMonoSet N).mem_nhds hx₀_min.1)
  have h_ev_right : ∀ᶠ m in 𝓝 m₀, iftPhi (R.symm (ι m)) = ι m :=
    hι_tendsto.eventually hf_strict.eventually_right_inverse
  have h_ev_eq : ψ =ᶠ[𝓝 m₀] xMin hN := by
    refine (h_ev_pos.and (h_ev_strict.and h_ev_right)).mono fun m ⟨hm, hψ_sm, hright⟩ => ?_
    have hm_fst : (R.symm (ι m)).1 = m := congr_arg Prod.fst hright
    have hel_zero : elMap (m, ψ m) = 0 := by
      have hsnd : elMap (R.symm (ι m)) = 0 := congr_arg Prod.snd hright
      have hpair : R.symm (ι m) = (m, ψ m) := Prod.ext hm_fst rfl
      rwa [hpair] at hsnd
    have hψ_el : (collinearMatrix m (ψ m)).mulVec (ψ m) = ψ m :=
      (elMap_eq_zero_iff_of_strictMono hψ_sm).mp hel_zero
    have hxmin_min : IsOrderedMinimizer m (xMin hN m) := xMin_spec hN hm
    have hxmin_el : (collinearMatrix m (xMin hN m)).mulVec (xMin hN m) = xMin hN m :=
      (collinearMinimizer_euler_lagrange hN hm hxmin_min).1
    exact eq_of_strictMono_of_euler_lagrange hm hψ_sm hxmin_min.1 hψ_el hxmin_el
  exact hψ_ana.congr h_ev_eq

private lemma analyticAt_mvEval {σ : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MvPolynomial σ ℝ) {f : σ → E → ℝ} {x₀ : E}
    (hf : ∀ s : σ, AnalyticAt ℝ (f s) x₀) :
    AnalyticAt ℝ (fun x => MvPolynomial.eval (fun s => f s x) P) x₀ := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C] using (analyticAt_const (𝕜 := ℝ) (v := c) (x := x₀))
  | add p q hp hq =>
    exact (hp.add hq).congr (Filter.Eventually.of_forall fun x => by simp [MvPolynomial.eval_add])
  | mul_X p s hp =>
    exact (hp.mul (hf s)).congr (Filter.Eventually.of_forall fun x => by
      simp [MvPolynomial.eval_mul, MvPolynomial.eval_X])

private lemma analyticOnNhd_discFn {N : ℕ} (hN : 2 ≤ N) :
    AnalyticOnNhd ℝ (fun m : Fin N → ℝ => matDisc (collinearMatrix m (xMin hN m)))
      {m : Fin N → ℝ | ∀ i, 0 < m i} := by
  intro m₀ hm₀
  have hx_ana : AnalyticAt ℝ (xMin hN) m₀ := analyticAt_xMin hN hm₀
  have hx₀_sm : StrictMono (xMin hN m₀) := (xMin_spec hN hm₀).1
  have h_ev_sm : ∀ᶠ m in 𝓝 m₀, StrictMono (xMin hN m) :=
    hx_ana.continuousAt.eventually ((isOpen_strictMonoSet N).mem_nhds hx₀_sm)
  have hx_coord : ∀ i : Fin N, AnalyticAt ℝ (fun m => xMin hN m i) m₀ :=
    fun i => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).analyticAt
      (xMin hN m₀)).comp hx_ana
  have hm_coord : ∀ i : Fin N, AnalyticAt ℝ (fun m : Fin N → ℝ => m i) m₀ :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).analyticAt m₀
  let invDistOrdCube : (Fin N → ℝ) → Fin N → Fin N → ℝ := fun x a b =>
    if a < b then 1 / (x b - x a) ^ 3
    else if b < a then 1 / (x a - x b) ^ 3
    else 0
  have hinv_ana : ∀ a b : Fin N, AnalyticAt ℝ (fun m => invDistOrdCube (xMin hN m) a b) m₀ := by
    intro a b
    dsimp only [invDistOrdCube]
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte]
      have hne : (xMin hN m₀ b - xMin hN m₀ a) ^ 3 ≠ 0 :=
        pow_ne_zero 3 (ne_of_gt (sub_pos.mpr (hx₀_sm hab)))
      exact analyticAt_const.div (((hx_coord b).sub (hx_coord a)).pow 3) hne
    · by_cases hba : b < a
      · simp only [hab, hba, ↓reduceIte]
        have hne : (xMin hN m₀ a - xMin hN m₀ b) ^ 3 ≠ 0 :=
          pow_ne_zero 3 (ne_of_gt (sub_pos.mpr (hx₀_sm hba)))
        exact analyticAt_const.div (((hx_coord a).sub (hx_coord b)).pow 3) hne
      · simp only [hab, hba, ↓reduceIte]
        exact analyticAt_const
  have hinv_eq : ∀ {x : Fin N → ℝ}, StrictMono x → ∀ a b : Fin N, a ≠ b →
      invDistOrdCube x a b = 1 / |x a - x b| ^ 3 := by
    intro x hx a b hab_ne
    dsimp only [invDistOrdCube]
    rcases lt_trichotomy a b with hab | rfl | hba
    · have habs : |x a - x b| = x b - x a := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hx hab))]
      simp [hab, habs]
    · exact False.elim (hab_ne rfl)
    · have hnot : ¬ (a < b) := not_lt_of_gt hba
      have habs : |x a - x b| = x a - x b := abs_of_pos (sub_pos.mpr (hx hba))
      simp [hnot, hba, habs]
  have hentry_ana : ∀ p : Fin N × Fin N,
      AnalyticAt ℝ (fun m => collinearMatrix m (xMin hN m) p.1 p.2) m₀ := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      have hord_ana : AnalyticAt ℝ
          (fun m => ∑ k : Fin N, if k ≠ i then m k * invDistOrdCube (xMin hN m) i k else 0) m₀ := by
        refine Finset.univ.analyticAt_fun_sum fun k _ => ?_
        by_cases hki : k ≠ i
        · simp [hki]
          exact (hm_coord k).mul (hinv_ana i k)
        · simp [hki]
          exact analyticAt_const
      refine hord_ana.congr (h_ev_sm.mono fun m hsm => ?_)
      simp only [collinearMatrix, Matrix.of_apply, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k ≠ i
      · simp [hki, hinv_eq hsm i k hki.symm]
        ring
      · simp [hki]
    · have hord_ana : AnalyticAt ℝ
          (fun m => -(m j * invDistOrdCube (xMin hN m) i j)) m₀ :=
        ((hm_coord j).mul (hinv_ana i j)).neg
      refine hord_ana.congr (h_ev_sm.mono fun m hsm => ?_)
      simp only [collinearMatrix, Matrix.of_apply, hij, ↓reduceIte, hinv_eq hsm i j hij]
      ring
  have hpoly := analyticAt_mvEval (discMatPoly N) hentry_ana
  have hfn_eq : (fun m => MvPolynomial.eval
      (fun s : Fin N × Fin N => collinearMatrix m (xMin hN m) s.1 s.2) (discMatPoly N)) =
      fun m => matDisc (collinearMatrix m (xMin hN m)) := by
    funext m
    exact eval_discMatPoly (collinearMatrix m (xMin hN m))
  rwa [hfn_eq] at hpoly

private def discSet (N : ℕ) : Set (Fin N → ℝ) :=
  {m : Fin N → ℝ | (∀ i, 0 < m i) ∧
    ∃ x : Fin N → ℝ, StrictMono x ∧ (collinearMatrix m x).mulVec x = x ∧
      matDisc (collinearMatrix m x) = 0}

private lemma isSemialgebraic_discSet (N : ℕ) (hTS : TarskiSeidenbergQE) :
    IsSemialgebraic (discSet N) := by
  let K : ℕ := N + N * N
  let varM : Fin N → Fin (N + K) := fun i => Fin.castAdd K i
  let varX : Fin N → Fin (N + K) := fun i => Fin.natAdd N (Fin.castAdd (N * N) i)
  let varD : Fin N → Fin N → Fin (N + K) := fun i j =>
    Fin.natAdd N (Fin.natAdd N (finProdFinEquiv (i, j)))
  let invDistPoly : Fin N → Fin N → MvPolynomial (Fin (N + K)) ℝ := fun i j =>
    if i < j then MvPolynomial.X (varD i j)
    else if j < i then MvPolynomial.X (varD j i)
    else 0
  let matPoly : Fin N → Fin N → MvPolynomial (Fin (N + K)) ℝ := fun i j =>
    if i = j then
      ∑ k : Fin N, if k ≠ i then MvPolynomial.X (varM k) * (invDistPoly i k) ^ 3 else 0
    else
      -(MvPolynomial.X (varM j) * (invDistPoly i j) ^ 3)
  let elPoly : Fin N → MvPolynomial (Fin (N + K)) ℝ := fun i =>
    (∑ j : Fin N, matPoly i j * MvPolynomial.X (varX j)) - MvPolynomial.X (varX i)
  let dEqPoly : Fin N × Fin N → MvPolynomial (Fin (N + K)) ℝ := fun p =>
    if p.1 < p.2 then
      (MvPolynomial.X (varX p.2) - MvPolynomial.X (varX p.1)) *
        MvPolynomial.X (varD p.1 p.2) - 1
    else 0
  let xOrdPoly : Fin N × Fin N → MvPolynomial (Fin (N + K)) ℝ := fun p =>
    if p.1 < p.2 then MvPolynomial.X (varX p.2) - MvPolynomial.X (varX p.1) else 1
  let discLiftPoly : MvPolynomial (Fin (N + K)) ℝ :=
    MvPolynomial.eval₂ MvPolynomial.C (fun p : Fin N × Fin N => matPoly p.1 p.2) (discMatPoly N)
  let B : BasicSemialg (N + K) := {
    eqs := ((Finset.univ : Finset (Fin N × Fin N)).toList.map dEqPoly) ++
           ((Finset.univ : Finset (Fin N)).toList.map elPoly) ++
           [discLiftPoly]
    pos := ((Finset.univ : Finset (Fin N)).toList.map fun i => MvPolynomial.X (varM i)) ++
           ((Finset.univ : Finset (Fin N × Fin N)).toList.map xOrdPoly)
  }
  have hLifted : IsSemialgebraic B.toSet := ⟨[B], by simp⟩
  have hProj := hTS N K B.toSet hLifted
  have hSetEq : {m : Fin N → ℝ | ∃ y : Fin K → ℝ, Fin.append m y ∈ B.toSet} = discSet N := by
    apply Set.ext
    intro m
    simp only [Set.mem_ofPred_eq, discSet]
    constructor
    · rintro ⟨y, hEqs, hPos⟩
      let x : Fin N → ℝ := fun i => y (Fin.castAdd (N * N) i)
      let z : Fin (N + K) → ℝ := Fin.append m y
      have hz_m : ∀ i : Fin N, z (varM i) = m i := fun i => Fin.append_left m y i
      have hz_x : ∀ i : Fin N, z (varX i) = x i := fun i => Fin.append_right m y _
      have hm_pos : ∀ i : Fin N, 0 < m i := by
        intro i
        have hmem : MvPolynomial.X (varM i) ∈ B.pos := by
          simp [B]
        have := hPos _ hmem
        simpa [z, hz_m i] using this
      have hx_sm : StrictMono x := by
        intro i j hij
        have hmem : xOrdPoly (i, j) ∈ B.pos := by
          simp [B]
        have hval := hPos _ hmem
        simp only [xOrdPoly, hij, ↓reduceIte, map_sub, MvPolynomial.eval_X] at hval
        change 0 < z (varX j) - z (varX i) at hval
        rw [hz_x j, hz_x i] at hval
        linarith
      have hd_inv : ∀ i j : Fin N, i < j → z (varD i j) = 1 / (x j - x i) := by
        intro i j hij
        have hmem : dEqPoly (i, j) ∈ B.eqs := by
          simp [B]
        have hval := hEqs _ hmem
        simp only [dEqPoly, hij, ↓reduceIte, map_sub, map_mul, map_one,
          MvPolynomial.eval_X] at hval
        change (z (varX j) - z (varX i)) * z (varD i j) - 1 = 0 at hval
        rw [hz_x j, hz_x i] at hval
        have hne : x j - x i ≠ 0 := ne_of_gt (sub_pos.mpr (hx_sm hij))
        rw [eq_div_iff hne, mul_comm]
        linarith
      have hinv_eval : ∀ i j : Fin N, i ≠ j →
          MvPolynomial.eval z (invDistPoly i j) = 1 / |x i - x j| := by
        intro i j hne
        dsimp only [invDistPoly]
        rcases lt_trichotomy i j with hij | rfl | hji
        · have habs : |x i - x j| = x j - x i := by
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hx_sm hij))]
          simp [hij, hd_inv i j hij, habs]
        · exact False.elim (hne rfl)
        · have hnot : ¬ (i < j) := not_lt_of_gt hji
          have habs : |x i - x j| = x i - x j := abs_of_pos (sub_pos.mpr (hx_sm hji))
          simp [hnot, hji, hd_inv j i hji, habs]
      have hmat_eval : ∀ i j : Fin N,
          MvPolynomial.eval z (matPoly i j) = collinearMatrix m x i j := by
        intro i j
        dsimp only [matPoly, collinearMatrix]
        rw [Matrix.of_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hki : k ≠ i
          · simp [hki, hz_m k, hinv_eval i k hki.symm]
            ring
          · simp [hki]
        · simp only [hij, ↓reduceIte, map_neg, map_mul, map_pow, MvPolynomial.eval_X, hz_m j,
            hinv_eval i j hij]
          ring
      have hx_el : (collinearMatrix m x).mulVec x = x := by
        funext i
        have hmem : elPoly i ∈ B.eqs := by
          simp [B]
        have hval := hEqs _ hmem
        change MvPolynomial.eval z (elPoly i) = 0 at hval
        simp only [elPoly, map_sub, map_sum, map_mul, MvPolynomial.eval_X, hz_x,
          hmat_eval] at hval
        rw [Matrix.mulVec_apply_eq_sum]
        linarith
      have hdisc_zero : matDisc (collinearMatrix m x) = 0 := by
        have hmem : discLiftPoly ∈ B.eqs := by
          simp [B]
        have hval := hEqs _ hmem
        dsimp only [discLiftPoly] at hval
        rw [← MvPolynomial.eval_assoc] at hval
        have hcomp : (MvPolynomial.eval z ∘ fun p : Fin N × Fin N => matPoly p.1 p.2) =
            fun p : Fin N × Fin N => collinearMatrix m x p.1 p.2 := by
          funext p
          exact hmat_eval p.1 p.2
        change MvPolynomial.eval (MvPolynomial.eval z ∘ _) (discMatPoly N) = 0 at hval
        rw [hcomp, eval_discMatPoly] at hval
        exact hval
      exact ⟨hm_pos, x, hx_sm, hx_el, hdisc_zero⟩
    · rintro ⟨hm_pos, x, hx_sm, hx_el, hdisc_zero⟩
      let dVec : Fin (N * N) → ℝ := fun idx =>
        1 / |x (finProdFinEquiv.symm idx).1 - x (finProdFinEquiv.symm idx).2|
      let y : Fin K → ℝ := Fin.append x dVec
      let z : Fin (N + K) → ℝ := Fin.append m y
      have hz_m : ∀ i : Fin N, z (varM i) = m i := fun i => Fin.append_left m y i
      have hz_x : ∀ i : Fin N, z (varX i) = x i := by
        intro i
        dsimp only [z, y, varX]
        rw [Fin.append_right, Fin.append_left]
      have hz_d : ∀ i j : Fin N, z (varD i j) = 1 / |x i - x j| := by
        intro i j
        dsimp only [z, y, varD, dVec]
        rw [Fin.append_right, Fin.append_right, finProdFinEquiv.symm_apply_apply]
      have hinv_eval : ∀ i j : Fin N, i ≠ j →
          MvPolynomial.eval z (invDistPoly i j) = 1 / |x i - x j| := by
        intro i j hne
        dsimp only [invDistPoly]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, hz_d i j]
        · exact False.elim (hne rfl)
        · have hnot : ¬ (i < j) := not_lt_of_gt hji
          simp [hnot, hji, hz_d j i, abs_sub_comm (x j) (x i)]
      have hmat_eval : ∀ i j : Fin N,
          MvPolynomial.eval z (matPoly i j) = collinearMatrix m x i j := by
        intro i j
        dsimp only [matPoly, collinearMatrix]
        rw [Matrix.of_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hki : k ≠ i
          · simp [hki, hz_m k, hinv_eval i k hki.symm]
            ring
          · simp [hki]
        · simp only [hij, ↓reduceIte, map_neg, map_mul, map_pow, MvPolynomial.eval_X, hz_m j,
            hinv_eval i j hij]
          ring
      refine ⟨y, ?_, ?_⟩
      · intro p hp
        simp only [B, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
          true_and, List.mem_singleton] at hp
        rcases hp with (⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩) | rfl
        · dsimp only [dEqPoly]
          by_cases hij : i < j
          · have habs : |x i - x j| = x j - x i := by
              rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hx_sm hij))]
            have hne : x j - x i ≠ 0 := ne_of_gt (sub_pos.mpr (hx_sm hij))
            simp only [hij, ↓reduceIte, map_sub, map_mul, map_one, MvPolynomial.eval_X]
            change (z (varX j) - z (varX i)) * z (varD i j) - 1 = 0
            rw [hz_x j, hz_x i, hz_d i j, habs]
            field_simp
            ring
          · simp [hij]
        · change MvPolynomial.eval z (elPoly i) = 0
          simp only [elPoly, map_sub, map_sum, map_mul, MvPolynomial.eval_X, hz_x, hmat_eval]
          have hi := congr_fun hx_el i
          rw [Matrix.mulVec_apply_eq_sum] at hi
          linarith
        · dsimp only [discLiftPoly]
          rw [← MvPolynomial.eval_assoc]
          have hcomp : (MvPolynomial.eval z ∘ fun q : Fin N × Fin N => matPoly q.1 q.2) =
              fun q : Fin N × Fin N => collinearMatrix m x q.1 q.2 := by
            funext q
            exact hmat_eval q.1 q.2
          change MvPolynomial.eval (MvPolynomial.eval z ∘ _) (discMatPoly N) = 0
          rw [hcomp, eval_discMatPoly]
          exact hdisc_zero
      · intro q hq
        simp only [B, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
          true_and] at hq
        rcases hq with ⟨i, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
        · simpa [z, hz_m i] using hm_pos i
        · dsimp only [xOrdPoly]
          by_cases hij : i < j
          · simp only [hij, ↓reduceIte, map_sub, MvPolynomial.eval_X]
            change 0 < z (varX j) - z (varX i)
            rw [hz_x j, hz_x i]
            exact sub_pos.mpr (hx_sm hij)
          · simp [hij]
  rwa [hSetEq] at hProj

/-- Generic-mass theorem for all `N ≥ 3` (§6.2, Theorem 1 mass part):
    outside a proper real algebraic subset of `ℝ^N`, every positive mass vector has some
    ordering with simple nontrivial collinear spectrum. -/
theorem generic_mass_simple_spectrum (N : ℕ) (hN : 3 ≤ N) (hTS : TarskiSeidenbergQE) :
    ProperRealAlgebraicSubset N
      {m : Fin N → ℝ | (∀ i, 0 < m i) ∧ ¬ HasSimpleCollinearOrdering m} := by
  have hN2 : 2 ≤ N := by omega
  let U : Set (Fin N → ℝ) := {m : Fin N → ℝ | ∀ i, 0 < m i}
  let Δ : (Fin N → ℝ) → ℝ := fun m => matDisc (collinearMatrix m (xMin hN2 m))
  have hU_preconn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro m₁ hm₁ m₂ hm₂ a b ha hb hab i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]
        linarith [hm₂ i]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hm₁ i)) (mul_nonneg hb (hm₂ i).le)
    exact hconv.isPreconnected
  have hΔ_ana : AnalyticOnNhd ℝ Δ U := analyticOnNhd_discFn hN2
  have h_zero_on_disc : ∀ m ∈ discSet N, Δ m = 0 := by
    rintro m ⟨hm, x, hx_sm, hx_el, hdisc0⟩
    have hmin : IsOrderedMinimizer m (xMin hN2 m) := xMin_spec hN2 hm
    have hmin_el : (collinearMatrix m (xMin hN2 m)).mulVec (xMin hN2 m) = xMin hN2 m :=
      (collinearMinimizer_euler_lagrange hN2 hm hmin).1
    have hx_eq : x = xMin hN2 m :=
      eq_of_strictMono_of_euler_lagrange hm hx_sm hmin.1 hx_el hmin_el
    dsimp only [Δ]
    rw [← hx_eq]
    exact hdisc0
  -- Witness m* ∈ U with Δ m* ≠ 0
  obtain ⟨m₀, hm₀, σ, x_wit, hx_wit⟩ := exists_positive_mass_simple_spectrum N hN
  let m_star : Fin N → ℝ := m₀ ∘ σ
  have hm_star : m_star ∈ U := fun i => hm₀ (σ i)
  have hx_star_eq : x_wit = xMin hN2 m_star :=
    (collinearPotential_exists_unique_minimizer hN2 hm_star).unique hx_wit.1
      (xMin_spec hN2 hm_star)
  have hΔ_star_ne : Δ m_star ≠ 0 := by
    rcases hx_wit.2 with ⟨lam_w, e_w, hlam_inj, heig_w, horth_w, hon_w⟩
    have hlam_gt : ∀ a : Fin (N - 2), 1 < lam_w a := by
      intro a
      have he_ne : e_w a ≠ 0 := by
        intro h0
        have h1 := hon_w a a
        simp [h0, massInner] at h1
      exact collinearMatrix_nontrivial_eigenvalue_gt_one hN hm_star hx_wit.1
        he_ne (horth_w a).1 (horth_w a).2 (heig_w a)
    dsimp only [Δ]
    rw [← hx_star_eq]
    intro h0
    exact (matDisc_eq_zero_iff_not_injective hN hm_star hx_wit.1 hlam_gt heig_w horth_w hon_w).mp
      h0 hlam_inj
  have hint_empty : interior (discSet N) = ∅ := by
    by_contra hne
    obtain ⟨m₁, hm₁⟩ := Set.ne_empty_iff_nonempty.mp hne
    have hm₁_U : m₁ ∈ U := (interior_subset hm₁).1
    have h_ev_zero : Δ =ᶠ[𝓝 m₁] 0 := by
      refine Filter.Eventually.mono (isOpen_interior.mem_nhds hm₁) fun m hm => ?_
      exact h_zero_on_disc m (interior_subset hm)
    have h_all_zero :=
      hΔ_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_preconn hm₁_U h_ev_zero hm_star
    exact hΔ_star_ne h_all_zero
  obtain ⟨P, hP_ne, hP_zero⟩ :=
    semialgebraic_empty_interior_subset_proper_algebraic
      (isSemialgebraic_discSet N hTS) hint_empty
  refine ⟨P, hP_ne, fun m ⟨hm_pos, hnot_ord⟩ => hP_zero m ?_⟩
  have hmin : IsOrderedMinimizer m (xMin hN2 m) := xMin_spec hN2 hm_pos
  have hmin_el : (collinearMatrix m (xMin hN2 m)).mulVec (xMin hN2 m) = xMin hN2 m :=
    (collinearMinimizer_euler_lagrange hN2 hm_pos hmin).1
  obtain ⟨lam, e, hlam_gt, heig, horth, hon⟩ :=
    collinearMatrix_nontrivial_eigenbasis hN hm_pos hmin
  have hnot_inj : ¬ Function.Injective lam := by
    intro hinj
    apply hnot_ord
    refine ⟨Equiv.refl (Fin N), xMin hN2 m, ?_⟩
    have hrefl : m ∘ Equiv.refl (Fin N) = m := rfl
    rw [hrefl]
    exact ⟨hmin, lam, e, hinj, heig, horth, hon⟩
  have hdisc0 : matDisc (collinearMatrix m (xMin hN2 m)) = 0 :=
    (matDisc_eq_zero_iff_not_injective hN hm_pos hmin hlam_gt heig horth hon).mpr hnot_inj
  exact ⟨hm_pos, xMin hN2 m, hmin.1, hmin_el, hdisc0⟩

end NBodyMeromorphic
