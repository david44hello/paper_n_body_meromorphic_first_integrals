-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NBodyMeromorphic.Defs.Basic
public import NBodyMeromorphic.Proofs.CollinearMinimizer
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Section 6.1: Simplicity of the Nontrivial Collinear Spectrum for `N = 3, 4, 5`

Proves directly from the off-diagonal spectral resolution of `collinearMatrix m x` and
second divided differences of strictly convex inverse-cube functions that EVERY positive
mass vector `m : Fin N → ℝ` with `3 ≤ N ≤ 5` has simple nontrivial collinear spectrum.
-/

noncomputable section

open scoped BigOperators Matrix

namespace NBodyMeromorphic

private lemma totalMass_pos {N : ℕ} (hN : 1 ≤ N) {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) :
    0 < totalMass m := by
  unfold totalMass
  exact Finset.sum_pos (fun i _ => hm i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

private lemma massInner_comm {N : ℕ} (m u v : Fin N → ℝ) :
    massInner m u v = massInner m v u := by
  unfold massInner
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma massInner_one_one {N : ℕ} (m : Fin N → ℝ) :
    massInner m (fun _ => 1) (fun _ => 1) = totalMass m := by
  unfold massInner totalMass
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma massInner_neg_right_eq_zero {N : ℕ} {m u v : Fin N → ℝ}
    (h : massInner m u v = 0) :
    massInner m u (fun i => -v i) = 0 := by
  unfold massInner at h ⊢
  calc
    (∑ i : Fin N, m i * u i * (-v i))
        = ∑ i : Fin N, -(m i * u i * v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
    _ = -(∑ i : Fin N, m i * u i * v i) :=
          Finset.sum_neg_distrib (fun i : Fin N => m i * u i * v i)
    _ = 0 := by rw [h, neg_zero]

private lemma massInner_self_pos {N : ℕ} (hN : 2 ≤ N) {m x : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : StrictMono x) :
    0 < massInner m x x := by
  unfold massInner
  apply Finset.sum_pos'
  · intro i _
    calc
      (0 : ℝ) ≤ m i * (x i * x i) := mul_nonneg (le_of_lt (hm i)) (mul_self_nonneg (x i))
      _ = m i * x i * x i := by ring
  · let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    have hlt : x i0 < x i1 := hx (show (0 : ℕ) < 1 by omega)
    by_cases h0 : x i0 = 0
    · refine ⟨i1, Finset.mem_univ _, ?_⟩
      have hx1 : 0 < x i1 := by linarith
      have hm1 : 0 < m i1 := hm i1
      positivity
    · refine ⟨i0, Finset.mem_univ _, ?_⟩
      have hsq : 0 < x i0 * x i0 := mul_self_pos.mpr h0
      calc
        (0 : ℝ) < m i0 * (x i0 * x i0) := mul_pos (hm i0) hsq
        _ = m i0 * x i0 * x i0 := by ring

private def modeVec {N : ℕ} (x : Fin N → ℝ) (e : Fin (N - 2) → Fin N → ℝ) :
    Bool ⊕ Fin (N - 2) → Fin N → ℝ
  | Sum.inl false => fun _ => 1
  | Sum.inl true => x
  | Sum.inr a => e a

private def modeScale {N : ℕ} (m x : Fin N → ℝ) : Bool ⊕ Fin (N - 2) → ℝ
  | Sum.inl false => 1 / totalMass m
  | Sum.inl true => 1 / massInner m x x
  | Sum.inr _ => 1

private def modeEig {N : ℕ} (lam : Fin (N - 2) → ℝ) : Bool ⊕ Fin (N - 2) → ℝ
  | Sum.inl false => 0
  | Sum.inl true => 1
  | Sum.inr a => lam a

private lemma modeVec_mulVec {N : ℕ} (hN : 2 ≤ N) {m x : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : IsOrderedMinimizer m x)
    {lam : Fin (N - 2) → ℝ} {e : Fin (N - 2) → Fin N → ℝ}
    (heig : ∀ a, (collinearMatrix m x).mulVec (e a) = lam a • e a)
    (s : Bool ⊕ Fin (N - 2)) (i : Fin N) :
    ∑ k : Fin N, collinearMatrix m x i k * modeVec x e s k =
      modeEig lam s * modeVec x e s i := by
  have hmv : ((collinearMatrix m x).mulVec (modeVec x e s)) i =
      (modeEig lam s • modeVec x e s) i := by
    cases s with
    | inl b =>
      cases b with
      | false =>
        have h1 : (collinearMatrix m x).mulVec (fun _ => 1) = 0 :=
          (collinearMatrix_selfAdjoint (m := m) (x := x)).2
        simp [modeVec, modeEig, h1]
      | true =>
        have hx_eig : (collinearMatrix m x).mulVec x = x :=
          (collinearMinimizer_euler_lagrange hN hm hx).1
        simp [modeVec, modeEig, hx_eig]
    | inr a =>
      simp [modeVec, modeEig, heig a]
  simpa [Matrix.mulVec, dotProduct] using hmv

/-- Off-diagonal spectral resolution identity for `collinearMatrix m x` (§6.1):
    for any `μ : ℝ` and `i ≠ j`,
    `|x_i - x_j|⁻³ = μ / M₀ + (μ - 1) x_i x_j / K + ∑_a (μ - λ_a) e_a(i) e_a(j)`. -/
private lemma offDiag_spectral_identity {N : ℕ} (hN : 3 ≤ N) {m x : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hx : IsOrderedMinimizer m x)
    {lam : Fin (N - 2) → ℝ} {e : Fin (N - 2) → Fin N → ℝ}
    (heig : ∀ a, (collinearMatrix m x).mulVec (e a) = lam a • e a)
    (horth : ∀ a, massInner m (fun _ => 1) (e a) = 0 ∧ massInner m x (e a) = 0)
    (horthon : ∀ a b, massInner m (e a) (e b) = if a = b then 1 else 0)
    (μ : ℝ) {i j : Fin N} (hij : i ≠ j) :
    1 / |x i - x j| ^ 3 =
      μ / totalMass m + (μ - 1) * x i * x j / massInner m x x +
        ∑ a : Fin (N - 2), (μ - lam a) * e a i * e a j := by
  have hM₀_ne : totalMass m ≠ 0 := ne_of_gt (totalMass_pos (by omega) hm)
  have hK_ne : massInner m x x ≠ 0 := ne_of_gt (massInner_self_pos (by omega) hm hx.1)
  obtain ⟨_, hx_cm, _⟩ := collinearMinimizer_euler_lagrange (by omega) hm hx
  let P' : Matrix (Bool ⊕ Fin (N - 2)) (Fin N) ℝ :=
    Matrix.of fun r k => modeScale m x r * m k * modeVec x e r k
  let WT : Matrix (Fin N) (Bool ⊕ Fin (N - 2)) ℝ :=
    Matrix.of fun k s => modeVec x e s k
  have hcard : Fintype.card (Bool ⊕ Fin (N - 2)) = Fintype.card (Fin N) := by
    rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    omega
  have hPW : P' * WT = 1 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ k : Fin N, P' r k * WT k s) =
        modeScale m x r * massInner m (modeVec x e r) (modeVec x e s) := by
      simp only [P', WT, Matrix.of_apply, massInner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum]
    cases r with
    | inl b₁ =>
      cases b₁ with
      | false =>
        cases s with
        | inl b₂ =>
          cases b₂ with
          | false =>
            rw [ite_eq_left rfl]
            simp only [modeScale, modeVec, massInner_one_one]
            field
          | true =>
            have hne : (Sum.inl false : Bool ⊕ Fin (N - 2)) ≠ Sum.inl true := by rintro ⟨⟩
            rw [ite_eq_right hne]
            simp only [modeScale, modeVec, hx_cm, mul_zero]
        | inr b =>
          have hne : (Sum.inl false : Bool ⊕ Fin (N - 2)) ≠ Sum.inr b := by rintro ⟨⟩
          rw [ite_eq_right hne]
          simp only [modeScale, modeVec, (horth b).1, mul_zero]
      | true =>
        cases s with
        | inl b₂ =>
          cases b₂ with
          | false =>
            have hne : (Sum.inl true : Bool ⊕ Fin (N - 2)) ≠ Sum.inl false := by rintro ⟨⟩
            have hcm' : massInner m x (fun _ => 1) = 0 := by rw [massInner_comm, hx_cm]
            rw [ite_eq_right hne]
            simp only [modeScale, modeVec, hcm', mul_zero]
          | true =>
            rw [ite_eq_left rfl]
            simp only [modeScale, modeVec]
            field
        | inr b =>
          have hne : (Sum.inl true : Bool ⊕ Fin (N - 2)) ≠ Sum.inr b := by rintro ⟨⟩
          rw [ite_eq_right hne]
          simp only [modeScale, modeVec, (horth b).2, mul_zero]
    | inr a =>
      cases s with
      | inl b₂ =>
        cases b₂ with
        | false =>
          have hne : (Sum.inr a : Bool ⊕ Fin (N - 2)) ≠ Sum.inl false := by rintro ⟨⟩
          have horth' : massInner m (e a) (fun _ => 1) = 0 := by rw [massInner_comm, (horth a).1]
          rw [ite_eq_right hne]
          simp only [modeScale, modeVec, horth', mul_zero]
        | true =>
          have hne : (Sum.inr a : Bool ⊕ Fin (N - 2)) ≠ Sum.inl true := by rintro ⟨⟩
          have horth' : massInner m (e a) x = 0 := by rw [massInner_comm, (horth a).2]
          rw [ite_eq_right hne]
          simp only [modeScale, modeVec, horth', mul_zero]
      | inr b =>
        simp only [modeScale, modeVec, one_mul, horthon a b]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : (Sum.inr a : Bool ⊕ Fin (N - 2)) ≠ Sum.inr b := by
            intro h; exact hab (by cases h; rfl)
          rw [ite_eq_right hab, ite_eq_right hne]
  have hWP : WT * P' = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp hcard).some).mp hPW
  have hcomp_ij : (WT * P') i j = 0 := by
    rw [hWP, Matrix.one_apply, ite_eq_right hij]
  have hcomp_expand : (WT * P') i j =
      m j * (1 / totalMass m + x i * x j / massInner m x x +
        ∑ a : Fin (N - 2), e a i * e a j) := by
    rw [Matrix.mul_apply]
    simp only [WT, P', Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_bool,
      modeVec, modeScale]
    have hsub : (∑ a : Fin (N - 2), e a i * (1 * m j * e a j)) =
        m j * ∑ a : Fin (N - 2), e a i * e a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hsub]
    ring
  have hcomp : 1 / totalMass m + x i * x j / massInner m x x +
      ∑ a : Fin (N - 2), e a i * e a j = 0 := by
    have h0 : m j * (1 / totalMass m + x i * x j / massInner m x x +
        ∑ a : Fin (N - 2), e a i * e a j) = 0 := hcomp_expand.symm.trans hcomp_ij
    rcases mul_eq_zero.mp h0 with hmj | h
    · exfalso; exact ne_of_gt (hm j) hmj
    · exact h
  have hAWT : ∀ (i' : Fin N) (s : Bool ⊕ Fin (N - 2)),
      (collinearMatrix m x * WT) i' s = modeEig lam s * modeVec x e s i' := by
    intro i' s
    rw [Matrix.mul_apply]
    simpa only [WT, Matrix.of_apply] using modeVec_mulVec (by omega) hm hx heig s i'
  have hA_eq : collinearMatrix m x = (collinearMatrix m x * WT) * P' := by
    rw [Matrix.mul_assoc, hWP, Matrix.mul_one]
  have hA_ij : collinearMatrix m x i j = -(m j / |x i - x j| ^ 3) := by
    simp only [collinearMatrix, Matrix.of_apply, ite_eq_right hij]
  have hA_expand : ((collinearMatrix m x * WT) * P') i j =
      m j * (x i * x j / massInner m x x +
        ∑ a : Fin (N - 2), lam a * e a i * e a j) := by
    rw [Matrix.mul_apply]
    have hcongr : (∑ s : Bool ⊕ Fin (N - 2), (collinearMatrix m x * WT) i s * P' s j) =
        ∑ s : Bool ⊕ Fin (N - 2), (modeEig lam s * modeVec x e s i) * P' s j := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hAWT i s]
    rw [hcongr]
    simp only [P', Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_bool,
      modeEig, modeVec, modeScale]
    have hsub : (∑ a : Fin (N - 2), lam a * e a i * (1 * m j * e a j)) =
        m j * ∑ a : Fin (N - 2), lam a * e a i * e a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hsub]
    ring
  have hspec : -(1 / |x i - x j| ^ 3) =
      x i * x j / massInner m x x +
        ∑ a : Fin (N - 2), lam a * e a i * e a j := by
    have heq : m j * (-(1 / |x i - x j| ^ 3)) =
        m j * (x i * x j / massInner m x x +
          ∑ a : Fin (N - 2), lam a * e a i * e a j) := by
      calc
        m j * (-(1 / |x i - x j| ^ 3))
            = -(m j / |x i - x j| ^ 3) := by ring
        _ = collinearMatrix m x i j := hA_ij.symm
        _ = ((collinearMatrix m x * WT) * P') i j := by rw [← hA_eq]
        _ = m j * (x i * x j / massInner m x x +
              ∑ a : Fin (N - 2), lam a * e a i * e a j) := hA_expand
    have hdiff : m j * (-(1 / |x i - x j| ^ 3) -
        (x i * x j / massInner m x x +
          ∑ a : Fin (N - 2), lam a * e a i * e a j)) = 0 := by
      rw [mul_sub, heq, sub_self]
    rcases mul_eq_zero.mp hdiff with hmj | h
    · exfalso; exact ne_of_gt (hm j) hmj
    · linarith
  have hsum_comb :
      μ * (∑ a : Fin (N - 2), e a i * e a j) -
        (∑ a : Fin (N - 2), lam a * e a i * e a j) =
      ∑ a : Fin (N - 2), (μ - lam a) * e a i * e a j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hcomb :
      1 / |x i - x j| ^ 3 =
        μ * (1 / totalMass m + x i * x j / massInner m x x +
          ∑ a : Fin (N - 2), e a i * e a j) -
        (x i * x j / massInner m x x +
          ∑ a : Fin (N - 2), lam a * e a i * e a j) := by
    rw [hcomp, ← hspec]
    ring
  calc
    1 / |x i - x j| ^ 3
        = μ * (1 / totalMass m + x i * x j / massInner m x x +
            ∑ a : Fin (N - 2), e a i * e a j) -
          (x i * x j / massInner m x x +
            ∑ a : Fin (N - 2), lam a * e a i * e a j) := hcomb
    _ = μ / totalMass m + (μ - 1) * x i * x j / massInner m x x +
          (μ * (∑ a : Fin (N - 2), e a i * e a j) -
            (∑ a : Fin (N - 2), lam a * e a i * e a j)) := by ring
    _ = μ / totalMass m + (μ - 1) * x i * x j / massInner m x x +
          ∑ a : Fin (N - 2), (μ - lam a) * e a i * e a j := by rw [hsum_comb]

/-- Second divided difference of three values `(va, vb, vc)` at nodes `a < b < c`. -/
private def vecDivDiff2 (va vb vc a b c : ℝ) : ℝ :=
  ((vc - vb) / (c - b) - (vb - va) / (b - a)) / (c - a)

private lemma vecDivDiff2_affine_linear {L₁ L₂ L₃ v₁ v₂ v₃ α β γ a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (h₁ : L₁ = α + β * a + γ * v₁)
    (h₂ : L₂ = α + β * b + γ * v₂)
    (h₃ : L₃ = α + β * c + γ * v₃) :
    vecDivDiff2 L₁ L₂ L₃ a b c = γ * vecDivDiff2 v₁ v₂ v₃ a b c := by
  have hba : b - a ≠ 0 := by linarith
  have hcb : c - b ≠ 0 := by linarith
  have hca : c - a ≠ 0 := by linarith
  unfold vecDivDiff2
  rw [h₁, h₂, h₃]
  field

private lemma vecDivDiff2_sub (A₁ A₂ A₃ B₁ B₂ B₃ a b c : ℝ)
    (hab : a < b) (hbc : b < c) :
    vecDivDiff2 (A₁ - B₁) (A₂ - B₂) (A₃ - B₃) a b c =
      vecDivDiff2 A₁ A₂ A₃ a b c - vecDivDiff2 B₁ B₂ B₃ a b c := by
  have hba : b - a ≠ 0 := by linarith
  have hcb : c - b ≠ 0 := by linarith
  have hca : c - a ≠ 0 := by linarith
  unfold vecDivDiff2
  field

private lemma vecDivDiff2_inv_cube_right_eq {s a b c : ℝ}
    (hsa : s < a) (hab : a < b) (hbc : b < c) :
    vecDivDiff2 (1 / (a - s) ^ 3) (1 / (b - s) ^ 3) (1 / (c - s) ^ 3) a b c =
      1 / ((a - s) ^ 3 * (b - s) * (c - s)) +
      1 / ((a - s) ^ 2 * (b - s) ^ 2 * (c - s)) +
      1 / ((a - s) ^ 2 * (b - s) * (c - s) ^ 2) +
      1 / ((a - s) * (b - s) ^ 3 * (c - s)) +
      1 / ((a - s) * (b - s) ^ 2 * (c - s) ^ 2) +
      1 / ((a - s) * (b - s) * (c - s) ^ 3) := by
  have has : a - s ≠ 0 := by linarith
  have hbs : b - s ≠ 0 := by linarith
  have hcs : c - s ≠ 0 := by linarith
  have hba : b - a ≠ 0 := by linarith
  have hcb : c - b ≠ 0 := by linarith
  have hca : c - a ≠ 0 := by linarith
  unfold vecDivDiff2
  field

private lemma vecDivDiff2_inv_cube_right_pos {s a b c : ℝ}
    (hsa : s < a) (hab : a < b) (hbc : b < c) :
    0 < vecDivDiff2 (1 / |s - a| ^ 3) (1 / |s - b| ^ 3) (1 / |s - c| ^ 3) a b c := by
  have has : 0 < a - s := by linarith
  have hbs : 0 < b - s := by linarith
  have hcs : 0 < c - s := by linarith
  have ha_abs : |s - a| = a - s := by rw [abs_sub_comm s a, abs_of_pos has]
  have hb_abs : |s - b| = b - s := by rw [abs_sub_comm s b, abs_of_pos hbs]
  have hc_abs : |s - c| = c - s := by rw [abs_sub_comm s c, abs_of_pos hcs]
  rw [ha_abs, hb_abs, hc_abs, vecDivDiff2_inv_cube_right_eq hsa hab hbc]
  positivity

private lemma vecDivDiff2_inv_cube_left_eq {a b c s : ℝ}
    (hab : a < b) (hbc : b < c) (hcs : c < s) :
    vecDivDiff2 (1 / (s - a) ^ 3) (1 / (s - b) ^ 3) (1 / (s - c) ^ 3) a b c =
      1 / ((s - a) ^ 3 * (s - b) * (s - c)) +
      1 / ((s - a) ^ 2 * (s - b) ^ 2 * (s - c)) +
      1 / ((s - a) ^ 2 * (s - b) * (s - c) ^ 2) +
      1 / ((s - a) * (s - b) ^ 3 * (s - c)) +
      1 / ((s - a) * (s - b) ^ 2 * (s - c) ^ 2) +
      1 / ((s - a) * (s - b) * (s - c) ^ 3) := by
  have hsa : s - a ≠ 0 := by linarith
  have hsb : s - b ≠ 0 := by linarith
  have hsc : s - c ≠ 0 := by linarith
  have hba : b - a ≠ 0 := by linarith
  have hcb : c - b ≠ 0 := by linarith
  have hca : c - a ≠ 0 := by linarith
  unfold vecDivDiff2
  field

private lemma vecDivDiff2_inv_cube_left_pos {a b c s : ℝ}
    (hab : a < b) (hbc : b < c) (hcs : c < s) :
    0 < vecDivDiff2 (1 / |s - a| ^ 3) (1 / |s - b| ^ 3) (1 / |s - c| ^ 3) a b c := by
  have hsa : 0 < s - a := by linarith
  have hsb : 0 < s - b := by linarith
  have hsc : 0 < s - c := by linarith
  have ha_abs : |s - a| = s - a := abs_of_pos hsa
  have hb_abs : |s - b| = s - b := abs_of_pos hsb
  have hc_abs : |s - c| = s - c := abs_of_pos hsc
  rw [ha_abs, hb_abs, hc_abs, vecDivDiff2_inv_cube_left_eq hab hbc hcs]
  positivity

private lemma one_div_sub_one_div_pos {P Q : ℝ} (hP : 0 < P) (hPQ : P < Q) :
    0 < 1 / P - 1 / Q := by
  have hQ : 0 < Q := lt_trans hP hPQ
  have hdiff : 1 / P - 1 / Q = (Q - P) / (P * Q) := by field
  rw [hdiff]
  have hnum : 0 < Q - P := by linarith
  positivity

private lemma mul_lt_mul_pos {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 < x₁) (hx : x₁ < x₂) (hy₁ : 0 < y₁) (hy : y₁ < y₂) :
    x₁ * y₁ < x₂ * y₂ := by
  nlinarith

private lemma mul3_lt_mul3_pos {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ < a₂)
    (hb₁ : 0 < b₁) (hb : b₁ < b₂)
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    a₁ * b₁ * c₁ < a₂ * b₂ * c₂ :=
  mul_lt_mul_pos (mul_pos ha₁ hb₁) (mul_lt_mul_pos ha₁ ha hb₁ hb) hc₁ hc

private lemma sq_lt_sq_pos {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu : u₁ < u₂) :
    u₁ ^ 2 < u₂ ^ 2 := by
  nlinarith

private lemma cube_lt_cube_pos {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu : u₁ < u₂) :
    u₁ ^ 3 < u₂ ^ 3 := by
  have h2 : u₁ ^ 2 < u₂ ^ 2 := sq_lt_sq_pos hu₁ hu
  have h2_pos : 0 < u₁ ^ 2 := by positivity
  calc
    u₁ ^ 3 = u₁ ^ 2 * u₁ := by ring
    _ < u₂ ^ 2 * u₂ := mul_lt_mul_pos h2_pos h2 hu₁ hu
    _ = u₂ ^ 3 := by ring

private lemma vecDivDiff2_inv_cube_diff_pos {s₁ s₂ a b c : ℝ}
    (hs : s₁ < s₂) (hsa : s₂ < a) (hab : a < b) (hbc : b < c) :
    0 < vecDivDiff2
          (1 / |s₂ - a| ^ 3 - 1 / |s₁ - a| ^ 3)
          (1 / |s₂ - b| ^ 3 - 1 / |s₁ - b| ^ 3)
          (1 / |s₂ - c| ^ 3 - 1 / |s₁ - c| ^ 3) a b c := by
  have hu₁ : 0 < a - s₂ := by linarith
  have hv₁ : 0 < b - s₂ := by linarith
  have hw₁ : 0 < c - s₂ := by linarith
  have hu₂ : 0 < a - s₁ := by linarith
  have hv₂ : 0 < b - s₁ := by linarith
  have hw₂ : 0 < c - s₁ := by linarith
  have hu : a - s₂ < a - s₁ := by linarith
  have hv : b - s₂ < b - s₁ := by linarith
  have hw : c - s₂ < c - s₁ := by linarith
  have ha₂ : |s₂ - a| = a - s₂ := by rw [abs_sub_comm s₂ a, abs_of_pos hu₁]
  have hb₂ : |s₂ - b| = b - s₂ := by rw [abs_sub_comm s₂ b, abs_of_pos hv₁]
  have hc₂ : |s₂ - c| = c - s₂ := by rw [abs_sub_comm s₂ c, abs_of_pos hw₁]
  have ha₁ : |s₁ - a| = a - s₁ := by rw [abs_sub_comm s₁ a, abs_of_pos hu₂]
  have hb₁ : |s₁ - b| = b - s₁ := by rw [abs_sub_comm s₁ b, abs_of_pos hv₂]
  have hc₁ : |s₁ - c| = c - s₁ := by rw [abs_sub_comm s₁ c, abs_of_pos hw₂]
  rw [ha₂, hb₂, hc₂, ha₁, hb₁, hc₁,
    vecDivDiff2_sub _ _ _ _ _ _ a b c hab hbc,
    vecDivDiff2_inv_cube_right_eq hsa hab hbc,
    vecDivDiff2_inv_cube_right_eq (lt_trans hs hsa) hab hbc]
  have hu_sq : (a - s₂) ^ 2 < (a - s₁) ^ 2 := sq_lt_sq_pos hu₁ hu
  have hv_sq : (b - s₂) ^ 2 < (b - s₁) ^ 2 := sq_lt_sq_pos hv₁ hv
  have hw_sq : (c - s₂) ^ 2 < (c - s₁) ^ 2 := sq_lt_sq_pos hw₁ hw
  have hu_cb : (a - s₂) ^ 3 < (a - s₁) ^ 3 := cube_lt_cube_pos hu₁ hu
  have hv_cb : (b - s₂) ^ 3 < (b - s₁) ^ 3 := cube_lt_cube_pos hv₁ hv
  have hw_cb : (c - s₂) ^ 3 < (c - s₁) ^ 3 := cube_lt_cube_pos hw₁ hw
  have d1 : 0 < 1 / ((a - s₂) ^ 3 * (b - s₂) * (c - s₂)) -
      1 / ((a - s₁) ^ 3 * (b - s₁) * (c - s₁)) :=
    one_div_sub_one_div_pos (by positivity)
      (mul3_lt_mul3_pos (by positivity) hu_cb hv₁ hv hw₁ hw)
  have d2 : 0 < 1 / ((a - s₂) ^ 2 * (b - s₂) ^ 2 * (c - s₂)) -
      1 / ((a - s₁) ^ 2 * (b - s₁) ^ 2 * (c - s₁)) :=
    one_div_sub_one_div_pos (by positivity)
      (mul3_lt_mul3_pos (by positivity) hu_sq (by positivity) hv_sq hw₁ hw)
  have d3 : 0 < 1 / ((a - s₂) ^ 2 * (b - s₂) * (c - s₂) ^ 2) -
      1 / ((a - s₁) ^ 2 * (b - s₁) * (c - s₁) ^ 2) :=
    one_div_sub_one_div_pos (by positivity)
      (mul3_lt_mul3_pos (by positivity) hu_sq hv₁ hv (by positivity) hw_sq)
  have d4 : 0 < 1 / ((a - s₂) * (b - s₂) ^ 3 * (c - s₂)) -
      1 / ((a - s₁) * (b - s₁) ^ 3 * (c - s₁)) :=
    one_div_sub_one_div_pos (by positivity)
      (mul3_lt_mul3_pos hu₁ hu (by positivity) hv_cb hw₁ hw)
  have d5 : 0 < 1 / ((a - s₂) * (b - s₂) ^ 2 * (c - s₂) ^ 2) -
      1 / ((a - s₁) * (b - s₁) ^ 2 * (c - s₁) ^ 2) :=
    one_div_sub_one_div_pos (by positivity)
      (mul3_lt_mul3_pos hu₁ hu (by positivity) hv_sq (by positivity) hw_sq)
  have d6 : 0 < 1 / ((a - s₂) * (b - s₂) * (c - s₂) ^ 3) -
      1 / ((a - s₁) * (b - s₁) * (c - s₁) ^ 3) :=
    one_div_sub_one_div_pos (by positivity)
      (mul3_lt_mul3_pos hu₁ hu hv₁ hv (by positivity) hw_cb)
  linarith

private lemma pos_of_mul_pos_right {a b : ℝ} (hb : 0 < b) (hab : 0 < a * b) : 0 < a := by
  by_contra ha
  nlinarith

private lemma pos_of_mul_pos_left {a b : ℝ} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  by_contra hb
  nlinarith

private lemma pos_of_mul_pos_same {δ a b d : ℝ}
    (ha : 0 < a) (h1 : 0 < (δ * a) * d) (h2 : 0 < (δ * b) * d) :
    0 < b := by
  have hprod : 0 < ((δ * a) * d) * ((δ * b) * d) := mul_pos h1 h2
  have hfact : ((δ * a) * d) * ((δ * b) * d) = (a * b) * ((δ * d) * (δ * d)) := by ring
  rw [hfact] at hprod
  have hsq : 0 ≤ (δ * d) * (δ * d) := mul_self_nonneg (δ * d)
  by_contra hb
  have hab_nonpos : a * b ≤ 0 := by nlinarith
  nlinarith

private lemma five_body_contradiction_of_nonneg {m x v : Fin 5 → ℝ}
    (hm : ∀ i, 0 < m i) (hx : StrictMono x)
    (hv_cm : massInner m (fun _ => 1) v = 0)
    {μ η M₀ K : ℝ}
    (hoff : ∀ {i j : Fin 5}, i ≠ j →
      1 / |x i - x j| ^ 3 =
        (μ / M₀) + ((μ - 1) * x i / K) * x j + ((μ - η) * v i) * v j)
    (hv0_nn : 0 ≤ v 0) :
    False := by
  have hx01 : x 0 < x 1 := hx (by decide)
  have hx12 : x 1 < x 2 := hx (by decide)
  have hx23 : x 2 < x 3 := hx (by decide)
  have hx34 : x 3 < x 4 := hx (by decide)
  have hx02 : x 0 < x 2 := lt_trans hx01 hx12
  have hx24 : x 2 < x 4 := lt_trans hx23 hx34
  let D₀₁₂ : ℝ := vecDivDiff2 (v 0) (v 1) (v 2) (x 0) (x 1) (x 2)
  let D₁₂₃ : ℝ := vecDivDiff2 (v 1) (v 2) (v 3) (x 1) (x 2) (x 3)
  let D₂₃₄ : ℝ := vecDivDiff2 (v 2) (v 3) (v 4) (x 2) (x 3) (x 4)
  have hrow_right : ∀ (r a b c : Fin 5),
      r ≠ a → r ≠ b → r ≠ c → x r < x a → x a < x b → x b < x c →
      0 < ((μ - η) * v r) * vecDivDiff2 (v a) (v b) (v c) (x a) (x b) (x c) := by
    intro r a b c hra hrb hrc hrxa hxab hxbc
    have hdd := vecDivDiff2_affine_linear hxab hxbc (hoff hra) (hoff hrb) (hoff hrc)
    have hpos := vecDivDiff2_inv_cube_right_pos hrxa hxab hxbc
    rwa [hdd] at hpos
  have hrow_left : ∀ (r a b c : Fin 5),
      r ≠ a → r ≠ b → r ≠ c → x a < x b → x b < x c → x c < x r →
      0 < ((μ - η) * v r) * vecDivDiff2 (v a) (v b) (v c) (x a) (x b) (x c) := by
    intro r a b c hra hrb hrc hxab hxbc hxcr
    have hdd := vecDivDiff2_affine_linear hxab hxbc (hoff hra) (hoff hrb) (hoff hrc)
    have hpos := vecDivDiff2_inv_cube_left_pos hxab hxbc hxcr
    rwa [hdd] at hpos
  have h_0_123 : 0 < ((μ - η) * v 0) * D₁₂₃ :=
    hrow_right 0 1 2 3 (by decide) (by decide) (by decide) hx01 hx12 hx23
  have h_4_123 : 0 < ((μ - η) * v 4) * D₁₂₃ :=
    hrow_left 4 1 2 3 (by decide) (by decide) (by decide) hx12 hx23 hx34
  have h_0_234 : 0 < ((μ - η) * v 0) * D₂₃₄ :=
    hrow_right 0 2 3 4 (by decide) (by decide) (by decide) hx02 hx23 hx34
  have h_1_234 : 0 < ((μ - η) * v 1) * D₂₃₄ :=
    hrow_right 1 2 3 4 (by decide) (by decide) (by decide) hx12 hx23 hx34
  have h_3_012 : 0 < ((μ - η) * v 3) * D₀₁₂ :=
    hrow_left 3 0 1 2 (by decide) (by decide) (by decide) hx01 hx12 hx23
  have h_4_012 : 0 < ((μ - η) * v 4) * D₀₁₂ :=
    hrow_left 4 0 1 2 (by decide) (by decide) (by decide) hx01 hx12 hx24
  have hv0 : 0 < v 0 := by
    by_contra hnot
    have hv0_eq : v 0 = 0 := by linarith
    rw [hv0_eq] at h_0_123
    have hzero : ((μ - η) * (0 : ℝ)) * D₁₂₃ = 0 := by ring
    rw [hzero] at h_0_123
    exact lt_irrefl 0 h_0_123
  have hv4 : 0 < v 4 := pos_of_mul_pos_same hv0 h_0_123 h_4_123
  have hv1 : 0 < v 1 := pos_of_mul_pos_same hv0 h_0_234 h_1_234
  have hv3 : 0 < v 3 := pos_of_mul_pos_same hv4 h_4_012 h_3_012
  have hv2 : v 2 < 0 := by
    by_contra hnot
    have hv2_nn : 0 ≤ v 2 := by linarith
    have hsum_pos : 0 < massInner m (fun _ => 1) v := by
      unfold massInner
      apply Finset.sum_pos'
      · intro i _
        have hvi : 0 ≤ v i := by
          have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
            rcases i with ⟨iv, hiv⟩
            rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4) with
              rfl | rfl | rfl | rfl | rfl
            · left; exact Fin.ext rfl
            · right; left; exact Fin.ext rfl
            · right; right; left; exact Fin.ext rfl
            · right; right; right; left; exact Fin.ext rfl
            · right; right; right; right; exact Fin.ext rfl
          rcases hi_cases with rfl | rfl | rfl | rfl | rfl <;> linarith
        calc
          (0 : ℝ) ≤ m i * v i := mul_nonneg (le_of_lt (hm i)) hvi
          _ = m i * 1 * v i := by ring
      · refine ⟨0, Finset.mem_univ _, ?_⟩
        calc
          (0 : ℝ) < m 0 * v 0 := mul_pos (hm 0) hv0
          _ = m 0 * 1 * v 0 := by ring
    linarith
  have hD123 : 0 < D₁₂₃ := by
    have hv32 : 0 < v 3 - v 2 := by linarith
    have hv12 : 0 < v 1 - v 2 := by linarith
    have hx32 : 0 < x 3 - x 2 := by linarith
    have hx21 : 0 < x 2 - x 1 := by linarith
    have hx31 : 0 < x 3 - x 1 := by linarith
    have heq : D₁₂₃ =
        ((v 3 - v 2) / (x 3 - x 2) + (v 1 - v 2) / (x 2 - x 1)) / (x 3 - x 1) := by
      dsimp only [D₁₂₃, vecDivDiff2]
      field
    rw [heq]
    positivity
  have hμη_v0 : 0 < (μ - η) * v 0 := pos_of_mul_pos_right hD123 h_0_123
  have hμη : 0 < μ - η := pos_of_mul_pos_right hv0 hμη_v0
  have hD234 : 0 < D₂₃₄ := pos_of_mul_pos_left hμη_v0 h_0_234
  have hμη_v4 : 0 < (μ - η) * v 4 := mul_pos hμη hv4
  have hD012 : 0 < D₀₁₂ := pos_of_mul_pos_left hμη_v4 h_4_012
  have hv01_pos : 0 < v 0 - v 1 := by
    have hx10 : 0 < x 1 - x 0 := by linarith
    have hx21 : 0 < x 2 - x 1 := by linarith
    have hx20 : 0 < x 2 - x 0 := by linarith
    have hv12 : 0 < v 1 - v 2 := by linarith
    have hrel :
        v 0 - v 1 =
          (x 1 - x 0) * ((x 2 - x 0) * D₀₁₂ + (v 1 - v 2) / (x 2 - x 1)) := by
      dsimp only [D₀₁₂, vecDivDiff2]
      field
    rw [hrel]
    positivity
  have hdiff_row : ∀ (j : Fin 5), (1 : Fin 5) ≠ j → (0 : Fin 5) ≠ j →
      1 / |x 1 - x j| ^ 3 - 1 / |x 0 - x j| ^ 3 =
        0 + (((μ - 1) * (x 1 - x 0)) / K) * x j + ((μ - η) * (v 1 - v 0)) * v j := by
    intro j h1j h0j
    rw [hoff h1j, hoff h0j]
    ring
  have hdiff_dd :=
    vecDivDiff2_affine_linear hx23 hx34
      (hdiff_row 2 (by decide) (by decide))
      (hdiff_row 3 (by decide) (by decide))
      (hdiff_row 4 (by decide) (by decide))
  have hdiff_pos : 0 < ((μ - η) * (v 1 - v 0)) * D₂₃₄ := by
    have hp := vecDivDiff2_inv_cube_diff_pos hx01 hx12 hx23 hx34
    rwa [hdiff_dd] at hp
  have hprod_pos : 0 < ((μ - η) * (v 0 - v 1)) * D₂₃₄ :=
    mul_pos (mul_pos hμη hv01_pos) hD234
  have hneg_eq :
      ((μ - η) * (v 1 - v 0)) * D₂₃₄ = -(((μ - η) * (v 0 - v 1)) * D₂₃₄) := by
    ring
  rw [hneg_eq] at hdiff_pos
  linarith

/-- For `N = 3`, every positive mass vector has simple nontrivial collinear spectrum
    (there is only `N - 2 = 1` nontrivial eigenvalue). -/
theorem simple_spectrum_three_bodies {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    HasSimpleCollinearOrdering m := by
  obtain ⟨x, hx, _⟩ := collinearPotential_exists_unique_minimizer (by omega) hm
  obtain ⟨lam, e, _, heig, horth, horthon⟩ :=
    collinearMatrix_nontrivial_eigenbasis (by omega) hm hx
  refine ⟨Equiv.refl (Fin 3), x, ?_⟩
  have hcomp : m ∘ ⇑(Equiv.refl (Fin 3)) = m := rfl
  rw [hcomp]
  refine ⟨hx, lam, e, ?_, heig, horth, horthon⟩
  intro a b _
  exact Fin.ext (by omega)

/-- For `N = 4`, every positive mass vector has simple nontrivial collinear spectrum (§6.1):
    equal nontrivial eigenvalues would force row 1 of `|x_i - x_j|⁻³` to be affine at
    `x₂ < x₃ < x₄`, contradicting strict convexity of `t ↦ (t - x₁)⁻³`. -/
theorem simple_spectrum_four_bodies {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) :
    HasSimpleCollinearOrdering m := by
  obtain ⟨x, hx, _⟩ := collinearPotential_exists_unique_minimizer (by omega) hm
  obtain ⟨lam, e, _, heig, horth, horthon⟩ :=
    collinearMatrix_nontrivial_eigenbasis (by omega) hm hx
  refine ⟨Equiv.refl (Fin 4), x, ?_⟩
  have hcomp : m ∘ ⇑(Equiv.refl (Fin 4)) = m := rfl
  rw [hcomp]
  refine ⟨hx, lam, e, ?_, heig, horth, horthon⟩
  intro a b hab
  by_contra hne
  have ha_lt : a.val < 2 := a.isLt
  have hb_lt : b.val < 2 := b.isLt
  have hab_val : a.val ≠ b.val := fun h => hne (Fin.ext h)
  have hsum_zero : ∀ j : Fin 4,
      (∑ c : Fin (4 - 2), (lam a - lam c) * e c 0 * e c j) = 0 := by
    intro j
    apply Finset.sum_eq_zero
    intro c _
    have hc_lt : c.val < 2 := c.isLt
    have hc_cases : c.val = a.val ∨ c.val = b.val := by omega
    have hlam_c : lam c = lam a := by
      rcases hc_cases with hca | hcb
      · exact congrArg lam (Fin.ext hca)
      · rw [congrArg lam (Fin.ext hcb), ← hab]
    rw [hlam_c, sub_self, zero_mul, zero_mul]
  have hrow0 : ∀ (j : Fin 4), (0 : Fin 4) ≠ j →
      1 / |x 0 - x j| ^ 3 =
        (lam a / totalMass m) + ((lam a - 1) * x 0 / massInner m x x) * x j +
          (0 : ℝ) * 0 := by
    intro j h0j
    calc
      1 / |x 0 - x j| ^ 3
          = lam a / totalMass m + (lam a - 1) * x 0 * x j / massInner m x x +
              ∑ c : Fin (4 - 2), (lam a - lam c) * e c 0 * e c j :=
            offDiag_spectral_identity (by omega) hm hx heig horth horthon (lam a) h0j
      _ = lam a / totalMass m + (lam a - 1) * x 0 * x j / massInner m x x + 0 := by
            rw [hsum_zero j]
      _ = (lam a / totalMass m) + ((lam a - 1) * x 0 / massInner m x x) * x j +
            (0 : ℝ) * 0 := by ring
  have hx01 : x 0 < x 1 := hx.1 (by decide)
  have hx12 : x 1 < x 2 := hx.1 (by decide)
  have hx23 : x 2 < x 3 := hx.1 (by decide)
  have hdd :=
    vecDivDiff2_affine_linear hx12 hx23
      (hrow0 1 (by decide))
      (hrow0 2 (by decide))
      (hrow0 3 (by decide))
  have hpos := vecDivDiff2_inv_cube_right_pos hx01 hx12 hx23
  rw [hdd, zero_mul] at hpos
  exact lt_irrefl 0 hpos

/-- For `N = 5`, every positive mass vector has simple nontrivial collinear spectrum (§6.1):
    neither a triple nor a double nontrivial eigenvalue can occur by second divided differences
    of `|x_i - x_j|⁻³` and `((t - x₂)⁻³ - (t - x₁)⁻³)'' > 0`. -/
theorem simple_spectrum_five_bodies {m : Fin 5 → ℝ} (hm : ∀ i, 0 < m i) :
    HasSimpleCollinearOrdering m := by
  obtain ⟨x, hx, _⟩ := collinearPotential_exists_unique_minimizer (by omega) hm
  obtain ⟨lam, e, _, heig, horth, horthon⟩ :=
    collinearMatrix_nontrivial_eigenbasis (by omega) hm hx
  refine ⟨Equiv.refl (Fin 5), x, ?_⟩
  have hcomp : m ∘ ⇑(Equiv.refl (Fin 5)) = m := rfl
  rw [hcomp]
  refine ⟨hx, lam, e, ?_, heig, horth, horthon⟩
  intro a b hab
  by_contra hne
  have ha_lt : a.val < 3 := a.isLt
  have hb_lt : b.val < 3 := b.isLt
  have hab_val : a.val ≠ b.val := fun h => hne (Fin.ext h)
  let c : Fin (5 - 2) := ⟨3 - a.val - b.val, by omega⟩
  have hc_val : c.val = 3 - a.val - b.val := rfl
  have hsum_single : ∀ i j : Fin 5,
      (∑ d : Fin (5 - 2), (lam a - lam d) * e d i * e d j) =
        (lam a - lam c) * e c i * e c j := by
    intro i j
    apply Fintype.sum_eq_single c
    intro d hdc
    have hd_lt : d.val < 3 := d.isLt
    have hdc_val : d.val ≠ c.val := fun h => hdc (Fin.ext h)
    have hd_cases : d.val = a.val ∨ d.val = b.val := by omega
    have hlam_d : lam d = lam a := by
      rcases hd_cases with hda | hdb
      · exact congrArg lam (Fin.ext hda)
      · rw [congrArg lam (Fin.ext hdb), ← hab]
    rw [hlam_d, sub_self, zero_mul, zero_mul]
  have hoff : ∀ {i j : Fin 5}, i ≠ j →
      1 / |x i - x j| ^ 3 =
        (lam a / totalMass m) + ((lam a - 1) * x i / massInner m x x) * x j +
          ((lam a - lam c) * e c i) * e c j := by
    intro i j hij
    calc
      1 / |x i - x j| ^ 3
          = lam a / totalMass m + (lam a - 1) * x i * x j / massInner m x x +
              ∑ d : Fin (5 - 2), (lam a - lam d) * e d i * e d j :=
            offDiag_spectral_identity (by omega) hm hx heig horth horthon (lam a) hij
      _ = lam a / totalMass m + (lam a - 1) * x i * x j / massInner m x x +
            (lam a - lam c) * e c i * e c j := by rw [hsum_single i j]
      _ = (lam a / totalMass m) + ((lam a - 1) * x i / massInner m x x) * x j +
            ((lam a - lam c) * e c i) * e c j := by ring
  by_cases h0 : 0 ≤ e c 0
  · exact five_body_contradiction_of_nonneg hm hx.1 (horth c).1 hoff h0
  · let v : Fin 5 → ℝ := fun k => -e c k
    have hv_cm : massInner m (fun _ => 1) v = 0 :=
      massInner_neg_right_eq_zero (horth c).1
    have hoff_v : ∀ {i j : Fin 5}, i ≠ j →
        1 / |x i - x j| ^ 3 =
          (lam a / totalMass m) + ((lam a - 1) * x i / massInner m x x) * x j +
            ((lam a - lam c) * v i) * v j := by
      intro i j hij
      rw [hoff hij]
      dsimp only [v]
      ring
    have hv0_nn : 0 ≤ v 0 := by
      dsimp only [v]
      linarith
    exact five_body_contradiction_of_nonneg hm hx.1 hv_cm hoff_v hv0_nn

/-- Unified mass-simplicity theorem for `3 ≤ N ≤ 5` (Theorem 1 mass part for small `N`). -/
theorem simple_spectrum_low_N {N : ℕ} (hN3 : 3 ≤ N) (hN5 : N ≤ 5)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) :
    HasSimpleCollinearOrdering m := by
  have hN : N = 3 ∨ N = 4 ∨ N = 5 := by omega
  rcases hN with rfl | rfl | rfl
  · exact simple_spectrum_three_bodies hm
  · exact simple_spectrum_four_bodies hm
  · exact simple_spectrum_five_bodies hm

end NBodyMeromorphic
