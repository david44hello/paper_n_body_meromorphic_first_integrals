-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NBodyMeromorphic.Defs.Basic
public import NBodyMeromorphic.Proofs.PeriodVariation

@[expose] public section

/-!
# Sections 5.1 and 5.2: Laurent Non-Fixity Test and Alternating Tensor Splitting

Proves purely in Mathlib:
1. Planar (`|j| ≤ 2`) and vertical (`|j| ≤ 1`) Laurent polynomial recurrences (§5.1) have only
   the zero solution for all `λ > 1` and `0 < e < 1`.
2. Alternating tensor differential identities underlying `Y'(f) = M(f) Y(f) + Y(f) M(f)ᵀ` (§5.2).
3. Apoapsis endomorphism `C` (§5.2): traceless, `Ω₄`-self-adjoint, and `C² = s · I₄` with
   explicit strictly positive scalar `s = (9λ² - 8λ)/16 + (ρ²/4)(λ(λ+3)e² + e⁴) > 0`.
4. Endpoint identifications (§5.2): at `e = 0`, `3λ/4 + 1 - σ k = √(9λ² - 8λ)/4 > 0`;
   at `e = 1`, `x_*(π) = 3λ/4 - (2λ + 1)/(2(3λ + 1)) > 0`.
-/

noncomputable section

open scoped BigOperators Matrix

namespace NBodyMeromorphic

/-- Planar Laurent non-fixity test (§5.1): if `w : ℤ → Fin 2 → ℂ` is supported on `|j| ≤ 2`
    and satisfies `(P_j - D_λ) w_j + (e/2)(P_{j-1} w_{j-1} + P_{j+1} w_{j+1}) = 0` for all `j`,
    with `λ > 1` and `0 < e < 1`, then `w = 0`. -/
theorem planar_laurent_recurrence_zero {lam e : ℝ} (hlam : 1 < lam) (he0 : 0 < e) (_he1 : e < 1)
    {w : ℤ → Fin 2 → ℂ} (hsupp : ∀ j : ℤ, 2 < |j| → w j = 0)
    (hrec : ∀ j : ℤ,
      (planarLaurentP j - (matD lam).map Complex.ofReal).mulVec (w j) +
        ((e / 2 : ℝ) : ℂ) •
          ((planarLaurentP (j - 1)).mulVec (w (j - 1)) +
            (planarLaurentP (j + 1)).mulVec (w (j + 1))) = 0) :
    ∀ j : ℤ, w j = 0 := by
  have he_ne : ((e / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show e / 2 ≠ 0 by linarith)
  have h12 : ((1 + 2 * lam : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 1 + 2 * lam ≠ 0 by linarith)
  have h1l : ((1 - lam : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 1 - lam ≠ 0 by linarith)
  have hlam_ne : (lam : ℂ) ≠ 0 := by exact_mod_cast (show lam ≠ 0 by linarith)
  have hP0 : planarLaurentP 0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [planarLaurentP]
  have hD_inj : ∀ v : Fin 2 → ℂ, ((matD lam).map Complex.ofReal).mulVec v = 0 → v = 0 := by
    intro v hv
    have h0 := congr_fun hv 0
    have h1 := congr_fun hv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matD, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, zero_mul, add_zero, zero_add, Pi.zero_apply] at h0 h1
    ext i; fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_left h12
    · exact (mul_eq_zero.mp h1).resolve_left h1l
  have hP2w2 : (planarLaurentP 2).mulVec (w 2) = 0 := by
    have h3 := hrec 3
    rw [show (3 : ℤ) - 1 = 2 by rfl, show (3 : ℤ) + 1 = 4 by rfl,
      hsupp 3 (by decide), hsupp 4 (by decide)] at h3
    simp only [Matrix.mulVec_zero, add_zero, zero_add] at h3
    exact (smul_eq_zero.mp h3).resolve_left he_ne
  have hPm2wm2 : (planarLaurentP (-2)).mulVec (w (-2)) = 0 := by
    have hm3 := hrec (-3)
    rw [show (-3 : ℤ) - 1 = -4 by rfl, show (-3 : ℤ) + 1 = -2 by rfl,
      hsupp (-3) (by decide), hsupp (-4) (by decide)] at hm3
    simp only [Matrix.mulVec_zero, zero_add] at hm3
    exact (smul_eq_zero.mp hm3).resolve_left he_ne
  have hpm1_inj : ∀ (s : ℤ), (s = 1 ∨ s = -1) →
      ∀ v : Fin 2 → ℂ, (planarLaurentP s - (matD lam).map Complex.ofReal).mulVec v = 0 → v = 0 := by
    intro s hs v hv
    have h0 := congr_fun hv 0
    have h1 := congr_fun hv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, planarLaurentP, matD,
      Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_zero, sub_zero, Pi.zero_apply] at h0 h1
    have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hdet_ne : ((2 : ℂ) * (lam : ℂ) * (1 - (lam : ℂ))) ≠ 0 := by
      have : (1 - (lam : ℂ)) ≠ 0 := by exact_mod_cast (show 1 - lam ≠ 0 by linarith)
      exact mul_ne_zero (mul_ne_zero two_ne_zero hlam_ne) this
    have hv0' : (2 * (lam : ℂ) * (1 - (lam : ℂ))) * v 0 = 0 := by
      push_cast at h0 h1
      rw [hs2] at h0 h1
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (-(2 : ℂ) + (lam : ℂ)) * h0 + (2 * Complex.I * (s : ℂ)) * h1 +
        4 * v 0 * hs2 - 4 * v 0 * (s : ℂ) ^ 2 * hI
    have hv0_eq : v 0 = 0 := (mul_eq_zero.mp hv0').resolve_left hdet_ne
    have hv1' : (2 * (lam : ℂ) * (1 - (lam : ℂ))) * v 1 = 0 := by
      push_cast at h0 h1
      rw [hs2] at h0 h1
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (-2 * Complex.I * (s : ℂ)) * h0 + (-(2 : ℂ) - 2 * (lam : ℂ)) * h1 +
        4 * v 1 * hs2 - 4 * v 1 * (s : ℂ) ^ 2 * hI
    have hv1_eq : v 1 = 0 := (mul_eq_zero.mp hv1').resolve_left hdet_ne
    ext i; fin_cases i <;> assumption
  have hw1 : w 1 = 0 := by
    have h1 := hrec 1
    simp only [show (1 : ℤ) - 1 = 0 by rfl, show (1 : ℤ) + 1 = 2 by rfl, hP0,
      Matrix.zero_mulVec, hP2w2, add_zero, smul_zero] at h1
    exact hpm1_inj 1 (Or.inl rfl) (w 1) h1
  have hwm1 : w (-1) = 0 := by
    have hm1 := hrec (-1)
    simp only [show (-1 : ℤ) - 1 = -2 by rfl, show (-1 : ℤ) + 1 = 0 by rfl, hP0,
      Matrix.zero_mulVec, hPm2wm2, add_zero, smul_zero] at hm1
    exact hpm1_inj (-1) (Or.inr rfl) (w (-1)) hm1
  have hw0 : w 0 = 0 := by
    have h0 := hrec 0
    simp only [show (0 : ℤ) - 1 = -1 by rfl, show (0 : ℤ) + 1 = 1 by rfl,
      hw1, hwm1, hP0, zero_sub, Matrix.neg_mulVec, Matrix.mulVec_zero, add_zero, smul_zero,
      neg_eq_zero] at h0
    exact hD_inj (w 0) h0
  have hw2 : w 2 = 0 := by
    have h2 := hrec 2
    rw [show (2 : ℤ) - 1 = 1 by rfl, show (2 : ℤ) + 1 = 3 by rfl, hw1, hsupp 3 (by decide)] at h2
    simp only [Matrix.sub_mulVec, hP2w2, zero_sub, Matrix.mulVec_zero, add_zero, smul_zero,
      neg_eq_zero] at h2
    exact hD_inj (w 2) h2
  have hwm2 : w (-2) = 0 := by
    have hm2 := hrec (-2)
    rw [show (-2 : ℤ) - 1 = -3 by rfl, show (-2 : ℤ) + 1 = -1 by rfl,
      hwm1, hsupp (-3) (by decide)] at hm2
    simp only [Matrix.sub_mulVec, hPm2wm2, zero_sub, Matrix.mulVec_zero, add_zero, smul_zero,
      neg_eq_zero] at hm2
    exact hD_inj (w (-2)) hm2
  intro j
  by_cases hgt : 2 < |j|
  · exact hsupp j hgt
  · have hle : |j| ≤ 2 := not_lt.mp hgt
    rw [abs_le] at hle
    have hj : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Vertical Laurent non-fixity test (§5.1): if `w : ℤ → ℂ` is supported on `|j| ≤ 1`
    and satisfies `((1 - j²) - (1 - λ)) w_j + (e/2)((1 - (j-1)²) w_{j-1} + (1 - (j+1)²) w_{j+1}) = 0`
    for all `j`, with `λ > 1` and `0 < e < 1`, then `w = 0`. -/
theorem vertical_laurent_recurrence_zero {lam e : ℝ} (hlam : 1 < lam) (_he0 : 0 < e) (_he1 : e < 1)
    {w : ℤ → ℂ} (hsupp : ∀ j : ℤ, 1 < |j| → w j = 0)
    (hrec : ∀ j : ℤ,
      (((1 - (j : ℂ) ^ 2) - ((1 - lam : ℝ) : ℂ)) * w j) +
        ((e / 2 : ℝ) : ℂ) *
          ((1 - ((j - 1 : ℤ) : ℂ) ^ 2) * w (j - 1) +
            (1 - ((j + 1 : ℤ) : ℂ) ^ 2) * w (j + 1)) = 0) :
    ∀ j : ℤ, w j = 0 := by
  have hlam_ne : (lam : ℂ) ≠ 0 := by exact_mod_cast (show lam ≠ 0 by linarith)
  have hlm1_ne : ((lam : ℂ) - 1) ≠ 0 := by exact_mod_cast (show lam - 1 ≠ 0 by linarith)
  have hw0 : w 0 = 0 := by
    have h0 := hrec 0
    push_cast at h0
    have : (lam : ℂ) * w 0 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp this).resolve_left hlam_ne
  have hw1 : w 1 = 0 := by
    have h1 := hrec 1
    rw [show (1 : ℤ) - 1 = 0 by rfl, show (1 : ℤ) + 1 = 2 by rfl, hw0, hsupp 2 (by decide)] at h1
    push_cast at h1
    have : ((lam : ℂ) - 1) * w 1 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left hlm1_ne
  have hwm1 : w (-1) = 0 := by
    have hm1 := hrec (-1)
    rw [show (-1 : ℤ) - 1 = -2 by rfl, show (-1 : ℤ) + 1 = 0 by rfl,
      hw0, hsupp (-2) (by decide)] at hm1
    push_cast at hm1
    have : ((lam : ℂ) - 1) * w (-1) = 0 := by linear_combination hm1
    exact (mul_eq_zero.mp this).resolve_left hlm1_ne
  intro j
  by_cases hgt : 1 < |j|
  · exact hsupp j hgt
  · have hle : |j| ≤ 1 := not_lt.mp hgt
    rw [abs_le] at hle
    have hj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl | rfl <;> assumption

/-- Scalar differential identities underlying the alternating tensor transport `Y' = M Y + Y Mᵀ`
    (§5.2): `x_*'' + 4 x_* = 3λ (1 + ρ E)`, `b = a''/2 + 2a - (1 + λ/2)(1 + ρ E)`, and
    `(1 + E) b' = (1 + λ/2) a' - (3λ/2) x_*'`. -/
theorem alternating_tensor_scalar_identities (lam e f : ℝ) (hlam : 1 < lam) :
    let ρ := tensorRho lam
    let E := e * Real.cos f
    let a := tensorA lam e f
    let a' := -e * Real.sin f * (1 + ρ + 2 * ρ * E)
    let a'' := -e * Real.cos f * (1 + ρ) - 2 * ρ * e ^ 2 * Real.cos (2 * f)
    let x := tensorXStar lam e f
    let x' := -lam * ρ * e * Real.sin f + ρ * e ^ 2 * Real.sin (2 * f)
    let x'' := -lam * ρ * e * Real.cos f + 2 * ρ * e ^ 2 * Real.cos (2 * f)
    let b := tensorB lam e f
    let b' := -(4 * lam + 2) * ρ * e * Real.sin f
    x'' + 4 * x = 3 * lam * (1 + ρ * E) ∧
    b = a'' / 2 + 2 * a - (1 + lam / 2) * (1 + ρ * E) ∧
    (1 + E) * b' = (1 + lam / 2) * a' - (3 * lam / 2) * x' := by
  have h3l1 : 3 * lam + 1 ≠ 0 := by linarith
  have hcos2 : Real.cos (2 * f) = 2 * (Real.cos f) ^ 2 - 1 := Real.cos_two_mul f
  have hsin2 : Real.sin (2 * f) = 2 * Real.sin f * Real.cos f := Real.sin_two_mul f
  dsimp only
  simp only [tensorA, tensorXStar, tensorB, tensorRho]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h3l1]; ring
  · rw [hcos2]; field_simp [h3l1]; ring
  · rw [hsin2]; field_simp [h3l1]; ring

/-- Apoapsis commuting endomorphism `C` (§5.2): `tr C = 0`, `Cᵀ Ω₄ = Ω₄ C` (`Ω₄`-self-adjoint),
    and `C² = s · I₄` with explicit strictly positive scalar `s > 0` for `λ > 1, 0 ≤ e < 1`. -/
theorem apoapsisC_properties {lam e : ℝ} (hlam : 1 < lam) (_he0 : 0 ≤ e) (_he1 : e < 1) :
    Matrix.trace (apoapsisC lam e) = 0 ∧
    (apoapsisC lam e)ᵀ * matOmega4 = matOmega4 * apoapsisC lam e ∧
    let s : ℝ := (9 * lam ^ 2 - 8 * lam) / 16 +
      (tensorRho lam) ^ 2 / 4 * (lam * (lam + 3) * e ^ 2 + e ^ 4)
    0 < s ∧ apoapsisC lam e * apoapsisC lam e = s • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have h3l1 : 3 * lam + 1 ≠ 0 := by linarith
  have htr : Matrix.trace (apoapsisC lam e) = 0 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, apoapsisC]
  have hsymp : (apoapsisC lam e)ᵀ * matOmega4 = matOmega4 * apoapsisC lam e := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Function.swap, Fin.sum_univ_four, apoapsisC, matOmega4]
  have hs_pos : 0 < (9 * lam ^ 2 - 8 * lam) / 16 +
      (tensorRho lam) ^ 2 / 4 * (lam * (lam + 3) * e ^ 2 + e ^ 4) := by
    have h1 : 0 < (9 * lam ^ 2 - 8 * lam) / 16 := by nlinarith
    have h2 : 0 ≤ (tensorRho lam) ^ 2 / 4 * (lam * (lam + 3) * e ^ 2 + e ^ 4) := by
      have hlam0 : 0 ≤ lam := by linarith
      positivity
    linarith
  have hscalar : (tensorXStar lam e Real.pi) ^ 2 +
      tensorA lam e Real.pi * (tensorB lam e Real.pi - tensorA lam e Real.pi) =
      (9 * lam ^ 2 - 8 * lam) / 16 +
        (tensorRho lam) ^ 2 / 4 * (lam * (lam + 3) * e ^ 2 + e ^ 4) := by
    unfold tensorXStar tensorA tensorB tensorRho
    rw [Real.cos_pi, show 2 * Real.pi = Real.pi + Real.pi by ring, Real.cos_add,
      Real.cos_pi, Real.sin_pi]
    field_simp [h3l1]
    ring
  have hsq : apoapsisC lam e * apoapsisC lam e =
      ((9 * lam ^ 2 - 8 * lam) / 16 +
        (tensorRho lam) ^ 2 / 4 * (lam * (lam + 3) * e ^ 2 + e ^ 4)) •
        (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, apoapsisC] <;>
      linarith [hscalar]
  exact ⟨htr, hsymp, hs_pos, hsq⟩

/-- Circular (`e = 0`) and radial (`e → 1⁻`) endpoint sign identifications for `C` (§5.2):
    at `e = 0`, `3λ/4 + 1 - σ k = √(9λ² - 8λ)/4 > 0`; at `e = 1`, `x_*(π) = 3λ/4 - (2λ+1)/(2(3λ+1)) > 0`. -/
theorem apoapsisC_endpoint_signs {lam : ℝ} (hlam : 1 < lam) :
    let d := dStar lam
    let S := sigmaSq lam
    let σ := sigmaExp lam
    let k := 2 * σ / (S - (1 - lam))
    (3 * lam / 4 + 1 - σ * k = d / 4) ∧
    (0 < d / 4) ∧
    (tensorXStar lam 1 Real.pi = 3 * lam / 4 - (2 * lam + 1) / (2 * (3 * lam + 1))) ∧
    (0 < tensorXStar lam 1 Real.pi) := by
  have hroots := planarCharPoly_roots hlam
  have hS_pos : 0 < sigmaSq lam := hroots.2.1
  have hσ_sq : (sigmaExp lam) ^ 2 = sigmaSq lam := Real.sq_sqrt hS_pos.le
  have hA0_ne : sigmaSq lam - (1 - lam) ≠ 0 := by linarith
  have hd_sq : (dStar lam) ^ 2 = 9 * lam ^ 2 - 8 * lam := by
    unfold dStar; exact Real.sq_sqrt (by nlinarith)
  have h3l1 : 3 * lam + 1 ≠ 0 := by linarith
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hA0_ne]
    have h2S : 2 * sigmaSq lam = lam - 2 + dStar lam := by unfold sigmaSq; ring
    nlinarith [hσ_sq, hd_sq, h2S]
  · linarith [hroots.1]
  · unfold tensorXStar tensorRho
    rw [Real.cos_pi, show 2 * Real.pi = Real.pi + Real.pi by ring, Real.cos_add,
      Real.cos_pi, Real.sin_pi]
    field_simp [h3l1]; ring
  · have heq : tensorXStar lam 1 Real.pi =
        (9 * lam ^ 2 - lam - 2) / (4 * (3 * lam + 1)) := by
      unfold tensorXStar tensorRho
      rw [Real.cos_pi, show 2 * Real.pi = Real.pi + Real.pi by ring, Real.cos_add,
        Real.cos_pi, Real.sin_pi]
      field_simp [h3l1]; ring
    rw [heq]
    apply div_pos <;> nlinarith

end NBodyMeromorphic
