-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NBodyMeromorphic.Defs.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Section 2: Ordered Collinear Central Configuration and `λ_j > 1`

Proves:
1. Existence and uniqueness of the ordered minimizer `x₁ < ⋯ < x_N` of `collinearPotential m`
   for every positive mass vector `m` (`N ≥ 2`).
2. First-order optimality: `A x = x`, `∑ m_i x_i = 0`, and `∑_{i < j} m_i m_j / |x_i - x_j| = K`.
3. Self-adjointness of `collinearMatrix m x` in `massInner m` and `A 1 = 0`.
4. Strict positivity of nontrivial eigenvalues above `1`: every eigenvector `u ≠ 0` orthogonal
   to `1` and `x` in `massInner m` satisfies `1 < λ`.
-/

noncomputable section

open scoped BigOperators Matrix Topology

namespace NBodyMeromorphic

set_option maxHeartbeats 800000

private def pairCost {N : ℕ} (m x : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if i < j then m i * m j / (x j - x i) else 0

private lemma pairCost_nonneg {N : ℕ} {m x : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : StrictMono x) (i j : Fin N) :
    0 ≤ pairCost m x i j := by
  unfold pairCost
  split_ifs with h
  · exact div_nonneg (mul_pos (hm i) (hm j)).le (sub_pos.mpr (hx h)).le
  · exact le_rfl

private lemma potential_bounds {N : ℕ} {m x : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : StrictMono x)
    {M : ℝ} (hM : collinearPotential m x ≤ M) :
    (∀ i, x i ^ 2 ≤ 2 * M / m i) ∧
    (∀ i j, i < j → m i * m j ≤ M * (x j - x i)) := by
  let Q := ∑ i, m i * x i ^ 2
  let P := ∑ i, ∑ j, pairCost m x i j
  change (1 / 2 : ℝ) * Q + P ≤ M at hM
  have hq (i : Fin N) : 0 ≤ m i * x i ^ 2 :=
    mul_nonneg (hm i).le (sq_nonneg _)
  have hp (i : Fin N) : 0 ≤ ∑ j, pairCost m x i j :=
    Finset.sum_nonneg fun j _ => pairCost_nonneg hm hx i j
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => hq i
  have hP : 0 ≤ P := Finset.sum_nonneg fun i _ => hp i
  constructor
  · intro i
    have hi : m i * x i ^ 2 ≤ Q :=
      Finset.single_le_sum (f := fun k => m k * x k ^ 2)
        (fun k _ => hq k) (Finset.mem_univ i)
    apply (le_div_iff₀ (hm i)).mpr
    nlinarith only [hi, hM, hP]
  · intro i j hij
    have hi : (∑ k, pairCost m x i k) ≤ P :=
      Finset.single_le_sum (f := fun l => ∑ k, pairCost m x l k)
        (fun l _ => hp l) (Finset.mem_univ i)
    have hj : pairCost m x i j ≤ ∑ k, pairCost m x i k :=
      Finset.single_le_sum (f := fun k => pairCost m x i k)
        (fun k _ => pairCost_nonneg hm hx i k) (Finset.mem_univ j)
    have h : pairCost m x i j ≤ M := by
      linarith only [hi, hj, hM, hQ]
    rw [pairCost, ite_eq_left hij] at h
    exact (div_le_iff₀ (sub_pos.mpr (hx hij))).mp h

private lemma continuousOn_sum_aux {ι α : Type*} [TopologicalSpace α]
    {s : Set α} (t : Finset ι) (F : ι → α → ℝ)
    (h : ∀ i, ContinuousOn (F i) s) :
    ContinuousOn (fun y => ∑ i ∈ t, F i y) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousOn_const
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private lemma potential_continuousOn {N : ℕ} (m : Fin N → ℝ)
    {s : Set (Fin N → ℝ)} (hs : ∀ x ∈ s, StrictMono x) :
    ContinuousOn (collinearPotential m) s := by
  unfold collinearPotential
  apply ContinuousOn.add
  · apply ContinuousOn.const_mul
    exact continuousOn_sum_aux Finset.univ
      (fun i (x : Fin N → ℝ) => m i * x i ^ 2)
      (fun i => by fun_prop)
  · refine continuousOn_sum_aux Finset.univ
      (fun i (x : Fin N → ℝ) => ∑ j, pairCost m x i j) ?_
    intro i
    refine continuousOn_sum_aux Finset.univ
      (fun j (x : Fin N → ℝ) => pairCost m x i j) ?_
    intro j
    by_cases hij : i < j
    · simp only [pairCost, ite_eq_left hij]
      apply ContinuousOn.div
      · exact continuousOn_const
      · fun_prop
      · intro x hx
        exact (sub_pos.mpr (hs x hx hij)).ne'
    · simp only [pairCost, ite_eq_right hij]
      exact continuousOn_const

private lemma potential_exists {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) :
    ∃ x : Fin N → ℝ, IsOrderedMinimizer m x := by
  classical
  let x₀ : Fin N → ℝ := fun i => (i.val : ℝ)
  have hx₀ : StrictMono x₀ := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from hij)
  let M : ℝ := |collinearPotential m x₀| + 1
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have h₀ : collinearPotential m x₀ ≤ M := by
    dsimp [M]
    linarith [le_abs_self (collinearPotential m x₀)]
  let R : Fin N → ℝ := fun i => 2 * M / m i + 1
  let I := {p : Fin N × Fin N // p.1 < p.2}
  let S : Set (Fin N → ℝ) :=
    ⋂ p : I, {y | m p.val.1 * m p.val.2 ≤ M * (y p.val.2 - y p.val.1)}
  let K : Set (Fin N → ℝ) := Set.Icc (-R) R ∩ S
  have hS : IsClosed S := by
    unfold S
    apply isClosed_iInter
    intro p
    apply isClosed_le
    · exact continuous_const
    · fun_prop
  have hK : IsCompact K := by
    exact isCompact_Icc.inter_right hS
  have hordered : ∀ y ∈ K, StrictMono y := by
    intro y hy i j hij
    have h := Set.mem_iInter.mp hy.2 (⟨(i, j), hij⟩ : I)
    change m i * m j ≤ M * (y j - y i) at h
    have hp : 0 < M * (y j - y i) :=
      lt_of_lt_of_le (mul_pos (hm i) (hm j)) h
    by_contra! hji
    exact (not_le_of_gt hp) (mul_nonpos_of_nonneg_of_nonpos hM.le
      (sub_nonpos.mpr hji))
  have hmem : ∀ y : Fin N → ℝ, StrictMono y →
      collinearPotential m y ≤ M → y ∈ K := by
    intro y hy hval
    obtain ⟨hq, hp⟩ := potential_bounds hm hy hval
    constructor
    · constructor
      · intro i
        change -(2 * M / m i + 1) ≤ y i
        nlinarith only [hq i, sq_nonneg (y i + 1), sq_nonneg (y i)]
      · intro i
        change y i ≤ 2 * M / m i + 1
        nlinarith only [hq i, sq_nonneg (y i - 1), sq_nonneg (y i)]
    · apply Set.mem_iInter.mpr
      intro p
      exact hp p.val.1 p.val.2 p.property
  have hx₀K := hmem x₀ hx₀ h₀
  obtain ⟨x, hx, hmin⟩ :=
    hK.exists_isMinOn ⟨x₀, hx₀K⟩ (potential_continuousOn m hordered)
  refine ⟨x, hordered x hx, ?_⟩
  intro y hy
  by_cases hval : collinearPotential m y ≤ M
  · exact hmin (hmem y hy hval)
  · exact le_trans (hmin hx₀K) (le_trans h₀ (le_of_not_ge hval))

private lemma reciprocal_midpoint {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2 * (c / ((a + b) / 2)) ≤ c / a + c / b := by
  have hab : 0 < a + b := add_pos ha hb
  have hab' : 0 < (a + b) / 2 := by positivity
  field_simp
  nlinarith only [sq_nonneg (a - b), mul_nonneg hc.le (sq_nonneg (a - b))]

private lemma potential_midpoint {N : ℕ} {m x y : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : StrictMono x) (hy : StrictMono y)
    (hne : x ≠ y) :
    let z : Fin N → ℝ := fun i => (x i + y i) / 2
    StrictMono z ∧
      2 * collinearPotential m z < collinearPotential m x + collinearPotential m y := by
  classical
  let z : Fin N → ℝ := fun i => (x i + y i) / 2
  have hz : StrictMono z := by
    intro i j hij
    dsimp [z]
    linarith [hx hij, hy hij]
  refine ⟨hz, ?_⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hQ :
      (∑ i, 2 * (m i * z i ^ 2)) <
        ∑ i, (m i * x i ^ 2 + m i * y i ^ 2) := by
    refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ k, ?_⟩
    · intro i _
      dsimp [z]
      nlinarith only [mul_nonneg (hm i).le (sq_nonneg (x i - y i))]
    · dsimp [z]
      nlinarith only [mul_pos (hm k) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))]
  have hP :
      (∑ i, ∑ j, 2 * (pairCost m z i j)) ≤
        ∑ i, ∑ j, (pairCost m x i j + pairCost m y i j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i < j
    · simp only [pairCost, ite_eq_left hij]
      have he :
          z j - z i = ((x j - x i) + (y j - y i)) / 2 := by
        dsimp [z]
        ring
      rw [he]
      exact reciprocal_midpoint (sub_pos.mpr (hx hij)) (sub_pos.mpr (hy hij))
        (mul_pos (hm i) (hm j))
    · simp [pairCost, hij]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hQ hP
  unfold pairCost at hP
  change 2 * collinearPotential m z <
    collinearPotential m x + collinearPotential m y
  unfold collinearPotential
  linarith only [hQ, hP]

/-- For `N ≥ 2` and positive masses `m`, `collinearPotential m` has a unique ordered minimizer
    `x₁ < ⋯ < x_N` (§2). -/
theorem collinearPotential_exists_unique_minimizer {N : ℕ} (hN : 2 ≤ N)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) :
    ∃! x : Fin N → ℝ, IsOrderedMinimizer m x := by
  have _ := hN
  obtain ⟨x, hx⟩ := potential_exists hm
  refine ⟨x, hx, ?_⟩
  intro y hy
  by_contra hne
  let z : Fin N → ℝ := fun i => (y i + x i) / 2
  obtain ⟨hz, hlt⟩ := potential_midpoint hm hy.1 hx.1 hne
  have h₁ := hx.2 z hz
  have h₂ := hy.2 z hz
  change 2 * collinearPotential m z <
    collinearPotential m y + collinearPotential m x at hlt
  linarith only [h₁, h₂, hlt]

private lemma collinear_apply {N : ℕ} (m x u : Fin N → ℝ) (i : Fin N) :
    (collinearMatrix m x).mulVec u i =
      ∑ j, m j * (u i - u j) / |x i - x j| ^ 3 := by
  classical
  let w : Fin N → ℝ := fun j => m j / |x i - x j| ^ 3
  have hdiag : collinearMatrix m x i i = ∑ j, w j := by
    rw [collinearMatrix, Matrix.of_apply, ite_eq_left (show i = i from rfl)]
    have hw (j : Fin N) :
        (if j ≠ i then m j / |x i - x j| ^ 3 else 0) = w j := by
      by_cases h : j = i
      · subst j
        simp [w]
      · simp [h, w]
    exact Finset.sum_congr rfl fun j _ => hw j
  calc
    (collinearMatrix m x).mulVec u i =
        (∑ j, if i = j then (∑ k, w k) * u i else 0) -
          ∑ j, w j * u j := by
      rw [← Finset.sum_sub_distrib]
      change (∑ j, collinearMatrix m x i j * u j) = _
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst j
        rw [hdiag]
        simp [w]
      · simp [collinearMatrix, hij, w]
    _ = (∑ j, w j) * u i - ∑ j, w j * u j := by simp
    _ = ∑ j, m j * (u i - u j) / |x i - x j| ^ 3 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [w]
      ring

private lemma sum_over_pairs {N : ℕ} (F : Fin N → Fin N → ℝ)
    (hd : ∀ i, F i i = 0) :
    (∑ i, ∑ j, F i j) =
      ∑ i, ∑ j, if i < j then F i j + F j i else 0 := by
  classical
  let f : Fin N → Fin N → ℝ := fun i j => if i < j then F i j else 0
  let g : Fin N → Fin N → ℝ := fun i j => if i < j then F j i else 0
  calc
    (∑ i, ∑ j, F i j) = ∑ i, ∑ j, (f i j + g j i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp [f, g, h, not_lt.mpr h.le]
      · subst j
        simp [f, g, hd]
      · simp [f, g, h, not_lt.mpr h.le]
    _ = ∑ i, ∑ j, (f i j + g i j) := by
      simp only [Finset.sum_add_distrib]
      have he : (∑ i, ∑ j, g j i) = ∑ j, ∑ i, g j i := Finset.sum_comm
      rw [he]
    _ = ∑ i, ∑ j, if i < j then F i j + F j i else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i < j <;> simp [f, g, h]

private lemma mass_pair_formula {N : ℕ} (m x u v : Fin N → ℝ) :
    massInner m ((collinearMatrix m x).mulVec u) v =
      ∑ i, ∑ j, if i < j then
        m i * m j * (u j - u i) * (v j - v i) / |x i - x j| ^ 3
        else 0 := by
  unfold massInner
  simp only [collinear_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_over_pairs]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [ite_eq_left hij]
      rw [abs_sub_comm (x j) (x i)]
      ring
    · simp only [ite_eq_right hij]
  · intro i
    simp

private lemma mass_comm {N : ℕ} (m u v : Fin N → ℝ) :
    massInner m u v = massInner m v u := by
  unfold massInner
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `collinearMatrix m x` is self-adjoint with respect to `massInner m` and annihilates constants. -/
theorem collinearMatrix_selfAdjoint {N : ℕ} {m x : Fin N → ℝ} :
    (∀ u v : Fin N → ℝ,
      massInner m ((collinearMatrix m x).mulVec u) v =
        massInner m u ((collinearMatrix m x).mulVec v)) ∧
    (collinearMatrix m x).mulVec (fun _ => 1) = 0 := by
  constructor
  · intro u v
    rw [mass_comm m u ((collinearMatrix m x).mulVec v),
      mass_pair_formula, mass_pair_formula]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  · funext i
    rw [collinear_apply]
    simp

private lemma hasDerivAt_sum_aux {ι : Type*}
    (s : Finset ι) (F : ι → ℝ → ℝ) (d : ι → ℝ)
    (h : ∀ i, HasDerivAt (F i) (d i) 0) :
    HasDerivAt (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, d i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private lemma ordered_stationary {N : ℕ} {m x : Fin N → ℝ}
    (hx : IsOrderedMinimizer m x) (v : Fin N → ℝ) :
    massInner m x v = massInner m ((collinearMatrix m x).mulVec x) v := by
  classical
  let z : ℝ → Fin N → ℝ := fun t i => x i + t * v i
  have hz₀ : z 0 = x := by
    funext i
    simp [z]
  have hz (i : Fin N) :
      HasDerivAt (fun t => z t i) (v i) (0 : ℝ) := by
    have hd := (hasDerivAt_const (0 : ℝ) (x i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (v i))
    simp only [one_mul, zero_add] at hd
    exact hd
  have hnear (i j : Fin N) :
      ∀ᶠ t : ℝ in 𝓝 0, i < j → z t i < z t j := by
    by_cases hij : i < j
    · have ho : IsOpen {t : ℝ | z t i < z t j} := by
        apply isOpen_lt <;> unfold z <;> fun_prop
      have hzero : (0 : ℝ) ∈ {t : ℝ | z t i < z t j} := by
        change z 0 i < z 0 j
        rw [hz₀]
        exact hx.1 hij
      have he : ∀ᶠ t : ℝ in 𝓝 0, z t i < z t j := ho.mem_nhds hzero
      exact he.mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => (hij h).elim
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i < j → z t i < z t j :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hnear i)
  have hmin : IsLocalMin (fun t => collinearPotential m (z t)) (0 : ℝ) := by
    apply hall.mono
    intro t ht
    change collinearPotential m (z 0) ≤ collinearPotential m (z t)
    rw [hz₀]
    apply hx.2
    intro i j hij
    exact ht i j hij
  have hQ :
      HasDerivAt (fun t => ∑ i, m i * (z t i) ^ 2)
        (∑ i, 2 * (m i * x i * v i)) 0 := by
    refine hasDerivAt_sum_aux Finset.univ
      (fun i t => m i * (z t i) ^ 2)
      (fun i => 2 * (m i * x i * v i)) ?_
    intro i
    simp only [pow_two]
    convert ((hz i).mul (hz i)).const_mul (m i) using 1
    simp [z]
    ring
  let D : Fin N → Fin N → ℝ := fun i j =>
    if i < j then
      m i * m j * (x j - x i) * (v j - v i) / |x i - x j| ^ 3
    else 0
  have hP :
      HasDerivAt (fun t => ∑ i, ∑ j, pairCost m (z t) i j)
        (∑ i, ∑ j, -(D i j)) 0 := by
    refine hasDerivAt_sum_aux Finset.univ
      (fun i t => ∑ j, pairCost m (z t) i j)
      (fun i => ∑ j, -(D i j)) ?_
    intro i
    refine hasDerivAt_sum_aux Finset.univ
      (fun j t => pairCost m (z t) i j)
      (fun j => -(D i j)) ?_
    intro j
    by_cases hij : i < j
    · have hpos := sub_pos.mpr (hx.1 hij)
      have hne : z 0 j - z 0 i ≠ 0 := by
        rw [hz₀]
        exact hpos.ne'
      simp only [pairCost, D, ite_eq_left hij]
      rw [abs_sub_comm (x i) (x j), abs_of_pos hpos]
      have hd := (hasDerivAt_const (0 : ℝ) (m i * m j)).div
        ((hz j).sub (hz i)) hne
      convert hd using 1
      simp [z]
      field_simp
    · simp only [pairCost, D, ite_eq_right hij, neg_zero]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hd := (hQ.const_mul (1 / 2 : ℝ)).add hP
  have he :
      (1 / 2 : ℝ) * (∑ i, 2 * (m i * x i * v i)) +
        (∑ i, ∑ j, -(D i j)) = 0 :=
    hd.deriv.symm.trans hmin.deriv_eq_zero
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at he
  rw [mass_pair_formula]
  change (∑ i, m i * x i * v i) = ∑ i, ∑ j, D i j
  linarith only [he]

/-- First-order criticality at the ordered minimizer `x`:
    `A x = x`, `∑ m_i x_i = 0`, and `∑_{i < j} m_i m_j / |x_i - x_j| = ∑ m_i x_i²` (§2). -/
theorem collinearMinimizer_euler_lagrange {N : ℕ} (hN : 2 ≤ N)
    {m x : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hx : IsOrderedMinimizer m x) :
    (collinearMatrix m x).mulVec x = x ∧
    massInner m (fun _ => 1) x = 0 ∧
    (∑ i : Fin N, ∑ j : Fin N, if i < j then m i * m j / |x i - x j| else 0) =
      massInner m x x := by
  have _ := hN
  classical
  have hAx : (collinearMatrix m x).mulVec x = x := by
    funext i
    have he := ordered_stationary hx (fun j => if j = i then 1 else 0)
    simp [massInner, mul_ite] at he
    exact (he.resolve_right (hm i).ne').symm
  obtain ⟨hsa, hzero⟩ := collinearMatrix_selfAdjoint (m := m) (x := x)
  refine ⟨hAx, ?_, ?_⟩
  · have he := hsa (fun _ => 1) x
    rw [hzero, hAx] at he
    rw [← he]
    simp [massInner]
  · rw [ordered_stationary hx x, mass_pair_formula]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · have hp := sub_pos.mpr (hx.1 hij)
      simp only [ite_eq_left hij]
      rw [abs_sub_comm (x i) (x j), abs_of_pos hp]
      field_simp
    · simp only [ite_eq_right hij]

private lemma mass_positive {N : ℕ} {m u : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hu : u ≠ 0) :
    0 < massInner m u u := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  unfold massInner
  have hnn (j : Fin N) : 0 ≤ m j * u j * u j := by
    rw [mul_assoc, ← pow_two]
    exact mul_nonneg (hm j).le (sq_nonneg _)
  have hp : 0 < m i * u i * u i := by
    rw [mul_assoc, ← pow_two]
    exact mul_pos (hm i) (sq_pos_of_ne_zero hi)
  exact lt_of_lt_of_le hp
    (Finset.single_le_sum (f := fun j => m j * u j * u j)
      (fun j _ => hnn j) (Finset.mem_univ i))

private lemma orthogonal_not_affine {N : ℕ} {m x u : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hu : u ≠ 0)
    (hu1 : massInner m (fun _ => 1) u = 0)
    (hux : massInner m x u = 0) (c b : ℝ) :
    ∃ i, u i ≠ c * x i + b := by
  by_contra! h
  have he : massInner m u u =
      c * massInner m x u + b * massInner m (fun _ => 1) u := by
    unfold massInner
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h i]
    ring
  rw [hux, hu1, mul_zero, mul_zero, add_zero] at he
  exact (mass_positive hm hu).ne' he

private lemma flat_interval_strict {N : ℕ} {m x w : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : StrictMono x)
    (hw : Monotone w) {a b : Fin N} (hab : a < b)
    (he : w a = w b) (hne : ∃ j, w j ≠ w a) :
    (collinearMatrix m x).mulVec w b <
      (collinearMatrix m x).mulVec w a := by
  classical
  let T : Fin N → Fin N → ℝ :=
    fun i j => m j * (w i - w j) / |x i - x j| ^ 3
  have hcube {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (hst : s < t) :
      r / t ^ 3 < r / s ^ 3 := by
    have ht : 0 < t := hs.trans hst
    apply (div_lt_div_iff₀ (pow_pos ht 3) (pow_pos hs 3)).mpr
    apply mul_lt_mul_of_pos_left _ hr
    have hp : 0 < t ^ 2 + t * s + s ^ 2 := by positivity
    nlinarith only [mul_pos (sub_pos.mpr hst) hp]
  have hstrict (j : Fin N) (hj : w j ≠ w a) : T b j < T a j := by
    rcases lt_or_gt_of_ne hj with hj | hj
    · have hja : j < a := by
        by_contra! h
        exact (not_le_of_gt hj) (hw h)
      have h₁ : 0 < x a - x j := sub_pos.mpr (hx hja)
      have h₂ : 0 < x b - x j := sub_pos.mpr (hx (hja.trans hab))
      have h₃ : x a - x j < x b - x j := by
        linarith only [hx hab]
      dsimp only [T]
      rw [← he, abs_of_pos h₂, abs_of_pos h₁]
      exact hcube (mul_pos (hm j) (sub_pos.mpr hj)) h₁ h₃
    · have hbj : b < j := by
        by_contra! h
        have h' := hw h
        rw [← he] at h'
        exact (not_le_of_gt hj) h'
      have h₁ : 0 < x j - x b := sub_pos.mpr (hx hbj)
      have h₂ : 0 < x j - x a := sub_pos.mpr (hx (hab.trans hbj))
      have h₃ : x j - x b < x j - x a := by
        linarith only [hx hab]
      have hdiv :
          m j * (w j - w a) / (x j - x a) ^ 3 <
            m j * (w j - w a) / (x j - x b) ^ 3 :=
        hcube (mul_pos (hm j) (sub_pos.mpr hj)) h₁ h₃
      dsimp only [T]
      rw [← he, abs_of_neg (sub_neg.mpr (hx hbj)),
        abs_of_neg (sub_neg.mpr (hx (hab.trans hbj))), neg_sub, neg_sub]
      convert neg_lt_neg hdiv using 1 <;> ring
  rw [collinear_apply, collinear_apply]
  change (∑ j, T b j) < ∑ j, T a j
  obtain ⟨j, hj⟩ := hne
  refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ j, hstrict j hj⟩
  intro k _
  by_cases hk : w k = w a
  · simp [T, hk, ← he]
  · exact (hstrict k hk).le

private lemma eigenvalue_of_increasing_pair {N : ℕ}
    {m x u : Fin N → ℝ} {lam : ℝ}
    (hm : ∀ i, 0 < m i) (hx : StrictMono x)
    (hAx : (collinearMatrix m x).mulVec x = x)
    (hu : u ≠ 0) (hu1 : massInner m (fun _ => 1) u = 0)
    (hux : massInner m x u = 0)
    (heig : (collinearMatrix m x).mulVec u = lam • u)
    {i j : Fin N} (hij : i < j) (huij : u i < u j) :
    1 < lam := by
  classical
  let S := (Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2
  let r : Fin N × Fin N → ℝ :=
    fun p => (u p.2 - u p.1) / (x p.2 - x p.1)
  have hmem (k l : Fin N) (hkl : k < l) : (k, l) ∈ S := by
    simp [S, hkl]
  obtain ⟨⟨a, b⟩, habS, hmax⟩ :=
    S.exists_max_image r ⟨(i, j), hmem i j hij⟩
  have hab : a < b := (Finset.mem_filter.mp habS).2
  let c : ℝ := r (a, b)
  have hc : 0 < c := by
    have hp : 0 < r (i, j) :=
      div_pos (sub_pos.mpr huij) (sub_pos.mpr (hx hij))
    exact lt_of_lt_of_le hp (hmax (i, j) (hmem i j hij))
  have hgap : 0 < x b - x a := sub_pos.mpr (hx hab)
  have he : c * (x b - x a) = u b - u a := by
    change (u b - u a) / (x b - x a) * (x b - x a) = _
    exact div_mul_cancel₀ _ hgap.ne'
  let w : Fin N → ℝ := fun k => c * x k - u k
  have hw : Monotone w := by
    intro k l hkl
    rcases hkl.eq_or_lt with h | h
    · subst l
      exact le_rfl
    · have hr : (u l - u k) / (x l - x k) ≤ c :=
        hmax (k, l) (hmem k l h)
      have hle := (div_le_iff₀ (sub_pos.mpr (hx h))).mp hr
      dsimp [w]
      linarith only [hle]
  have hwab : w a = w b := by
    dsimp [w]
    linarith only [he]
  have hne : ∃ k, w k ≠ w a := by
    obtain ⟨k, hk⟩ := orthogonal_not_affine hm hu hu1 hux c (-w a)
    refine ⟨k, ?_⟩
    intro heq
    apply hk
    change c * x k - u k = w a at heq
    linarith only [heq]
  have hlt := flat_interval_strict hm hx hw hab hwab hne
  have hAw : (collinearMatrix m x).mulVec w = c • x - lam • u := by
    change (collinearMatrix m x).mulVec (c • x - u) = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAx, heig]
  rw [hAw] at hlt
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hlt
  have hup : 0 < u b - u a := by
    rw [← he]
    exact mul_pos hc hgap
  by_contra! hl
  have hnonneg := mul_nonneg (sub_nonneg.mpr hl) hup.le
  nlinarith only [hnonneg, hlt, he]

/-- Perron–Frobenius bound on the difference matrix (§2): every nontrivial eigenvalue `λ`
    of `collinearMatrix m x` on `{1, x}⊥` satisfies `1 < λ`. -/
theorem collinearMatrix_nontrivial_eigenvalue_gt_one {N : ℕ} (hN : 3 ≤ N)
    {m x : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hx : IsOrderedMinimizer m x)
    {lam : ℝ} {u : Fin N → ℝ} (hu_ne : u ≠ 0)
    (hu1 : massInner m (fun _ => 1) u = 0) (hux : massInner m x u = 0)
    (heig : (collinearMatrix m x).mulVec u = lam • u) :
    1 < lam := by
  have hAx := (collinearMinimizer_euler_lagrange (by omega) hm hx).1
  let k : Fin N := ⟨0, by omega⟩
  obtain ⟨l, hl⟩ := orthogonal_not_affine hm hu_ne hu1 hux 0 (u k)
  simp only [zero_mul, zero_add] at hl
  have hkl : k < l := by
    have hne : k ≠ l := by
      intro h
      exact hl (congrArg u h.symm)
    have hle : k ≤ l := by
      change 0 ≤ l.val
      exact Nat.zero_le _
    exact lt_of_le_of_ne hle hne
  rcases lt_or_gt_of_ne hl with h | h
  · have hn : -u ≠ 0 := neg_ne_zero.mpr hu_ne
    have hn1 : massInner m (fun _ => 1) (-u) = 0 := by
      unfold massInner at hu1 ⊢
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hu1, neg_zero]
    have hnx : massInner m x (-u) = 0 := by
      unfold massInner at hux ⊢
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hux, neg_zero]
    have hneg : (collinearMatrix m x).mulVec (-u) = lam • (-u) := by
      rw [Matrix.mulVec_neg, heig, smul_neg]
    exact eigenvalue_of_increasing_pair hm hx.1 hAx hn hn1 hnx hneg hkl
      (show (-u) k < (-u) l from neg_lt_neg h)
  · exact eigenvalue_of_increasing_pair hm hx.1 hAx hu_ne hu1 hux heig hkl h

private def massWeight {N : ℕ} (m : Fin N → ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun u := WithLp.toLp 2 (fun i => Real.sqrt (m i) * u i)
  map_add' u v := by
    ext i
    change Real.sqrt (m i) * (u i + v i) =
      Real.sqrt (m i) * u i + Real.sqrt (m i) * v i
    ring
  map_smul' c u := by
    ext i
    change Real.sqrt (m i) * (c * u i) = c * (Real.sqrt (m i) * u i)
    ring

private def massUnweight {N : ℕ} (m : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] (Fin N → ℝ) where
  toFun u i := u i / Real.sqrt (m i)
  map_add' u v := by
    funext i
    change (u i + v i) / Real.sqrt (m i) =
      u i / Real.sqrt (m i) + v i / Real.sqrt (m i)
    ring
  map_smul' c u := by
    funext i
    change (c * u i) / Real.sqrt (m i) = c * (u i / Real.sqrt (m i))
    ring

private lemma massUnweight_weight {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (u : Fin N → ℝ) :
    massUnweight m (massWeight m u) = u := by
  funext i
  change Real.sqrt (m i) * u i / Real.sqrt (m i) = u i
  have hp := Real.sqrt_pos.mpr (hm i)
  field_simp

private lemma massUnweight_inner {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (u v : EuclideanSpace ℝ (Fin N)) :
    massInner m (massUnweight m u) (massUnweight m v) = inner ℝ u v := by
  unfold massInner
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply]
  change m i * (u i / Real.sqrt (m i)) * (v i / Real.sqrt (m i)) = _
  have hp := Real.sqrt_pos.mpr (hm i)
  calc
    m i * (u i / Real.sqrt (m i)) * (v i / Real.sqrt (m i)) =
        Real.sqrt (m i) ^ 2 * (u i / Real.sqrt (m i)) *
          (v i / Real.sqrt (m i)) := by
      rw [Real.sq_sqrt (hm i).le]
    _ = _ := by field_simp

private def massMoment {N : ℕ} (m y : Fin N → ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun u := massInner m y u
  map_add' u v := by
    simp only [massInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [massInner, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private def weightedOperator {N : ℕ} (m x : Fin N → ℝ) :
    Module.End ℝ (EuclideanSpace ℝ (Fin N)) where
  toFun v := massWeight m ((collinearMatrix m x).mulVec (massUnweight m v))
  map_add' u v := by
    rw [map_add, Matrix.mulVec_add, map_add]
  map_smul' c u := by
    simp only [map_smul, Matrix.mulVec_smul, RingHom.id_apply]

private lemma weightedOperator_apply {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (x : Fin N → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    massUnweight m (weightedOperator m x v) =
      (collinearMatrix m x).mulVec (massUnweight m v) := by
  exact massUnweight_weight hm _

private lemma weightedOperator_symmetric {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (x : Fin N → ℝ) :
    (weightedOperator m x).IsSymmetric := by
  intro u v
  rw [← massUnweight_inner hm, ← massUnweight_inner hm,
    weightedOperator_apply hm, weightedOperator_apply hm]
  exact (collinearMatrix_selfAdjoint (m := m) (x := x)).1 _ _

private def massConstraints {N : ℕ} (m x : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ × ℝ :=
  ((massMoment m (fun _ => 1)).prod (massMoment m x)).comp (massUnweight m)

private lemma massConstraints_mem {N : ℕ} (m x : Fin N → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ LinearMap.ker (massConstraints m x) ↔
      massInner m (fun _ => 1) (massUnweight m v) = 0 ∧
        massInner m x (massUnweight m v) = 0 := by
  rw [LinearMap.mem_ker]
  change (massInner m (fun _ => 1) (massUnweight m v),
    massInner m x (massUnweight m v)) = ((0 : ℝ), (0 : ℝ)) ↔ _
  simp only [Prod.mk.injEq]

private lemma massConstraints_finrank {N : ℕ} (m x : Fin N → ℝ) :
    N - 2 ≤ Module.finrank ℝ (LinearMap.ker (massConstraints m x)) := by
  let C := massConstraints m x
  have hdim := C.finrank_range_add_finrank_ker
  have hr : Module.finrank ℝ (LinearMap.range C) ≤ 2 := by
    calc
      Module.finrank ℝ (LinearMap.range C) ≤ Module.finrank ℝ (ℝ × ℝ) :=
        (LinearMap.range C).finrank_le
      _ = 2 := by simp [Module.finrank_prod]
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
  rw [hE] at hdim
  change N - 2 ≤ Module.finrank ℝ (LinearMap.ker C)
  omega

private lemma massConstraints_invariant {N : ℕ} {m x : Fin N → ℝ}
    (hm : ∀ i, 0 < m i)
    (hAx : (collinearMatrix m x).mulVec x = x) :
    ∀ v ∈ LinearMap.ker (massConstraints m x),
      weightedOperator m x v ∈ LinearMap.ker (massConstraints m x) := by
  intro v hv
  obtain ⟨h₁, h₂⟩ := (massConstraints_mem m x v).mp hv
  obtain ⟨hsa, hzero⟩ := collinearMatrix_selfAdjoint (m := m) (x := x)
  rw [massConstraints_mem, weightedOperator_apply hm]
  constructor
  · rw [← hsa, hzero]
    simp [massInner]
  · rw [← hsa, hAx]
    exact h₂

/-- Existence of a mass-orthonormal eigenbasis of `{1, x}⊥` for `collinearMatrix m x`
    (Spectral Theorem applied to the real symmetric matrix `massSymMatrix m x`), with all
    `N - 2` nontrivial eigenvalues strictly greater than `1`. -/
theorem collinearMatrix_nontrivial_eigenbasis {N : ℕ} (hN : 3 ≤ N)
    {m x : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hx : IsOrderedMinimizer m x) :
    ∃ (lam : Fin (N - 2) → ℝ) (e : Fin (N - 2) → Fin N → ℝ),
      (∀ a, 1 < lam a) ∧
      (∀ a, (collinearMatrix m x).mulVec (e a) = lam a • e a) ∧
      (∀ a, massInner m (fun _ => 1) (e a) = 0 ∧ massInner m x (e a) = 0) ∧
      (∀ a b, massInner m (e a) (e b) = if a = b then 1 else 0) := by
  classical
  let W := LinearMap.ker (massConstraints m x)
  let T := weightedOperator m x
  have hAx := (collinearMinimizer_euler_lagrange (by omega) hm hx).1
  have hstable : ∀ v ∈ W, T v ∈ W := massConstraints_invariant hm hAx
  let L : Module.End ℝ W := T.restrict hstable
  have hsym : L.IsSymmetric := by
    intro u v
    change inner ℝ (T u.val) v.val = inner ℝ u.val (T v.val)
    exact weightedOperator_symmetric hm x u.val v.val
  have hdim : N - 2 ≤ Module.finrank ℝ W := massConstraints_finrank m x
  let f : Fin (N - 2) → Fin (Module.finrank ℝ W) := Fin.castLE hdim
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have he := congrArg Fin.val hab
    exact he
  have hn : Module.finrank ℝ W = Module.finrank ℝ W := rfl
  let B := hsym.eigenvectorBasis hn
  let lam : Fin (N - 2) → ℝ := fun a => hsym.eigenvalues hn (f a)
  let e : Fin (N - 2) → Fin N → ℝ :=
    fun a => massUnweight m (B (f a)).val
  have heig (a : Fin (N - 2)) :
      (collinearMatrix m x).mulVec (e a) = lam a • e a := by
    have hb : L (B (f a)) = lam a • B (f a) := by
      simp [B, lam]
    have hb' : T (B (f a)).val = lam a • (B (f a)).val := by
      exact congrArg (fun w : W => w.val) hb
    calc
      (collinearMatrix m x).mulVec (e a) =
          massUnweight m (T (B (f a)).val) :=
        (weightedOperator_apply hm x (B (f a)).val).symm
      _ = massUnweight m (lam a • (B (f a)).val) := by rw [hb']
      _ = lam a • e a := by rw [map_smul]
  have horth (a : Fin (N - 2)) :
      massInner m (fun _ => 1) (e a) = 0 ∧ massInner m x (e a) = 0 := by
    exact (massConstraints_mem m x (B (f a)).val).mp (B (f a)).property
  have hnormal (a b : Fin (N - 2)) :
      massInner m (e a) (e b) = if a = b then 1 else 0 := by
    change massInner m (massUnweight m (B (f a)).val)
      (massUnweight m (B (f b)).val) = _
    rw [massUnweight_inner hm]
    change inner ℝ (B (f a)) (B (f b)) = _
    simpa only [hf.eq_iff] using
      (orthonormal_iff_ite.mp B.orthonormal (f a) (f b))
  refine ⟨lam, e, ?_, heig, horth, hnormal⟩
  intro a
  have hne : e a ≠ 0 := by
    intro he
    have h := hnormal a a
    simp [he, massInner] at h
  exact collinearMatrix_nontrivial_eigenvalue_gt_one hN hm hx hne
    (horth a).1 (horth a).2 (heig a)

end NBodyMeromorphic
