-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NBodyMeromorphic.Defs.Basic

@[expose] public section

/-!
# Sections 3.2 and 4: Circular Limit Quartic and Variation of the Real Period Multiplier

Proves purely in Mathlib:
1. For `λ > 1`, `σ² > 0`, `ω² > 1`, `d_* > λ > 1`, `0 < σ² < d_* - 1`, and `±σ, ±iω` are roots
   of the circular planar characteristic polynomial `p(z) = z⁴ + (2 - λ) z² + (1 + 2λ)(1 - λ)`.
2. Exact 2×2 matrix inverse and secular perturbation identity for `κ(λ)` (§4).
3. Strict positivity `0 < kappaReal lam` for every `λ > 1` (§4).
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate

namespace NBodyMeromorphic

private lemma dStar_sq {lam : ℝ} (hlam : 1 < lam) :
    (dStar lam) ^ 2 = 9 * lam ^ 2 - 8 * lam := by
  unfold dStar
  exact Real.sq_sqrt (by nlinarith)

private lemma dStar_gt_lam {lam : ℝ} (hlam : 1 < lam) :
    lam < dStar lam := by
  have hsq := dStar_sq hlam
  have hd0 : 0 ≤ dStar lam := Real.sqrt_nonneg _
  nlinarith

/-- Circular limit quartic properties (§3.2): for every `λ > 1`, `d_* > λ > 1`,
    `0 < σ² < d_* - 1`, `1 < ω²`, and `σ` and `iω` are roots of `planarCharPoly lam`. -/
theorem planarCharPoly_roots {lam : ℝ} (hlam : 1 < lam) :
    lam < dStar lam ∧
    0 < sigmaSq lam ∧ sigmaSq lam < dStar lam - 1 ∧
    1 < omegaSq lam ∧
    planarCharPoly lam (sigmaExp lam : ℂ) = 0 ∧
    planarCharPoly lam (Complex.I * (omegaFreq lam : ℂ)) = 0 := by
  have hd_sq : (dStar lam) ^ 2 = 9 * lam ^ 2 - 8 * lam := dStar_sq hlam
  have hd_gt : lam < dStar lam := dStar_gt_lam hlam
  have hS_pos : 0 < sigmaSq lam := by
    unfold sigmaSq
    have hgt : 2 - lam < dStar lam := by
      have hd0 : 0 ≤ dStar lam := Real.sqrt_nonneg _
      by_cases h2 : 2 - lam ≤ 0
      · linarith
      · push Not at h2
        nlinarith
    linarith
  have hS_lt : sigmaSq lam < dStar lam - 1 := by
    unfold sigmaSq; linarith
  have hω_gt : 1 < omegaSq lam := by
    unfold omegaSq; linarith
  have hσ_sq : ((sigmaExp lam : ℂ)) ^ 2 = (sigmaSq lam : ℂ) := by
    unfold sigmaExp
    norm_cast
    exact Real.sq_sqrt hS_pos.le
  have hω_sq : ((omegaFreq lam : ℂ)) ^ 2 = (omegaSq lam : ℂ) := by
    unfold omegaFreq
    norm_cast
    exact Real.sq_sqrt (by linarith)
  have hroot_σ : planarCharPoly lam (sigmaExp lam : ℂ) = 0 := by
    unfold planarCharPoly
    have h4 : (sigmaExp lam : ℂ) ^ 4 = ((sigmaSq lam : ℝ) : ℂ) ^ 2 := by
      calc (sigmaExp lam : ℂ) ^ 4 = ((sigmaExp lam : ℂ) ^ 2) ^ 2 := by ring
      _ = ((sigmaSq lam : ℝ) : ℂ) ^ 2 := by rw [hσ_sq]
    rw [h4, hσ_sq]
    norm_cast
    unfold sigmaSq
    nlinarith
  have hroot_ω : planarCharPoly lam (Complex.I * (omegaFreq lam : ℂ)) = 0 := by
    unfold planarCharPoly
    have h2 : (Complex.I * (omegaFreq lam : ℂ)) ^ 2 = -((omegaSq lam : ℝ) : ℂ) := by
      calc (Complex.I * (omegaFreq lam : ℂ)) ^ 2
          = Complex.I ^ 2 * (omegaFreq lam : ℂ) ^ 2 := by ring
        _ = (-1) * (omegaSq lam : ℂ) := by rw [Complex.I_sq, hω_sq]
        _ = -(omegaSq lam : ℂ) := by ring
    have h4 : (Complex.I * (omegaFreq lam : ℂ)) ^ 4 = ((omegaSq lam : ℝ) : ℂ) ^ 2 := by
      calc (Complex.I * (omegaFreq lam : ℂ)) ^ 4
          = ((Complex.I * (omegaFreq lam : ℂ)) ^ 2) ^ 2 := by ring
        _ = (-(omegaSq lam : ℂ)) ^ 2 := by rw [h2]
        _ = (omegaSq lam : ℂ) ^ 2 := by ring
    rw [h4, h2]
    norm_cast
    unfold omegaSq
    nlinarith
  exact ⟨hd_gt, hS_pos, hS_lt, hω_gt, hroot_σ, hroot_ω⟩

/-- Exact secular identity of §4: with `z = σ + i`, `A₀ = σ² - (1 - λ)`, `k = 2σ / A₀`,
    `v = (1, -k)`, `w = (1, k)`, we have `det M(z) = p(z)`, `A₀ wᵀ M'(σ) v = 2 σ d_*`,
    `A₀ wᵀ D_λ v = σ² (d_* + 4)`, `a b = σ² (σ² - d_*)`, and `|p(σ + i)|² > 0`. -/
theorem kappaReal_secular_identity {lam : ℝ} (hlam : 1 < lam) :
    let d := dStar lam
    let S := sigmaSq lam
    let σ := sigmaExp lam
    let A₀ := S - (1 - lam)
    let k := 2 * σ / A₀
    let z : ℂ := (σ : ℂ) + Complex.I
    (matM lam z).det = planarCharPoly lam z ∧
    A₀ * (2 * σ * (1 - k ^ 2) + 4 * k) = 2 * σ * d ∧
    A₀ * ((1 + 2 * lam) - (1 - lam) * k ^ 2) = S * (d + 4) ∧
    (1 + 2 * lam) * (1 - lam) = S * (S - d) ∧
    Complex.normSq (planarCharPoly lam z) > 0 := by
  have hroots := planarCharPoly_roots hlam
  have hd_sq : (dStar lam) ^ 2 = 9 * lam ^ 2 - 8 * lam := dStar_sq hlam
  have hS_pos : 0 < sigmaSq lam := hroots.2.1
  have hω_gt : 1 < omegaSq lam := hroots.2.2.2.1
  have hσ_pos : 0 < sigmaExp lam := Real.sqrt_pos.mpr hS_pos
  have hσ_sq : (sigmaExp lam) ^ 2 = sigmaSq lam := Real.sq_sqrt hS_pos.le
  have hA0_pos : 0 < sigmaSq lam - (1 - lam) := by linarith
  have hA0_ne : sigmaSq lam - (1 - lam) ≠ 0 := hA0_pos.ne'
  have hS_quad : (sigmaSq lam) ^ 2 + (2 - lam) * sigmaSq lam + (1 + 2 * lam) * (1 - lam) = 0 := by
    unfold sigmaSq; nlinarith
  have h2S : 2 * sigmaSq lam = lam - 2 + dStar lam := by
    unfold sigmaSq; ring
  have hdet : (matM lam ((sigmaExp lam : ℂ) + Complex.I)).det =
      planarCharPoly lam ((sigmaExp lam : ℂ) + Complex.I) := by
    unfold matM planarCharPoly
    simp only [Matrix.det_fin_two_of]
    push_cast
    ring
  have hM' : (sigmaSq lam - (1 - lam)) *
      (2 * sigmaExp lam * (1 - (2 * sigmaExp lam / (sigmaSq lam - (1 - lam))) ^ 2) +
        4 * (2 * sigmaExp lam / (sigmaSq lam - (1 - lam)))) =
      2 * sigmaExp lam * dStar lam := by
    have hAB : (sigmaSq lam - (1 - lam)) * ((1 + 2 * lam) - sigmaSq lam) = 4 * sigmaSq lam := by
      nlinarith
    field_simp [hA0_ne]
    nlinarith [hσ_sq, hAB, h2S]
  have hD : (sigmaSq lam - (1 - lam)) *
      ((1 + 2 * lam) - (1 - lam) * (2 * sigmaExp lam / (sigmaSq lam - (1 - lam))) ^ 2) =
      sigmaSq lam * (dStar lam + 4) := by
    have hAB : (sigmaSq lam - (1 - lam)) * ((1 + 2 * lam) - sigmaSq lam) = 4 * sigmaSq lam := by
      nlinarith
    field_simp [hA0_ne]
    nlinarith [hσ_sq, hAB, h2S, hS_quad]
  have hab : (1 + 2 * lam) * (1 - lam) = sigmaSq lam * (sigmaSq lam - dStar lam) := by
    nlinarith [hS_quad, h2S]
  have hp_ne : planarCharPoly lam ((sigmaExp lam : ℂ) + Complex.I) ≠ 0 := by
    have hfac : ∀ z : ℂ, planarCharPoly lam z =
        (z ^ 2 - (sigmaSq lam : ℂ)) * (z ^ 2 + (omegaSq lam : ℂ)) := by
      intro z
      unfold planarCharPoly
      have hsum : (omegaSq lam : ℝ) - sigmaSq lam = 2 - lam := by
        unfold omegaSq sigmaSq; ring
      have hprod : -(sigmaSq lam * omegaSq lam) = (1 + 2 * lam) * (1 - lam) := by
        unfold omegaSq sigmaSq; nlinarith [hd_sq]
      have h1 : ((2 - lam : ℝ) : ℂ) = (omegaSq lam : ℂ) - (sigmaSq lam : ℂ) := by
        exact_mod_cast hsum.symm
      have h2 : (((1 + 2 * lam) * (1 - lam) : ℝ) : ℂ) =
          -((sigmaSq lam : ℂ) * (omegaSq lam : ℂ)) := by
        exact_mod_cast hprod.symm
      rw [h1, h2]; ring
    rw [hfac]
    apply mul_ne_zero
    · intro h
      have hre := congr_arg Complex.re h
      simp only [Complex.sub_re, sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.I_re, add_zero, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add,
        mul_one, Complex.zero_re] at hre
      linarith [hσ_sq]
    · intro h
      have him := congr_arg Complex.im h
      simp only [Complex.add_im, sq, Complex.mul_im, Complex.add_re, Complex.ofReal_re,
        Complex.I_re, add_zero, Complex.ofReal_im, Complex.I_im, zero_add, mul_one, one_mul,
        Complex.zero_im] at him
      linarith
  have hnorm_pos : Complex.normSq (planarCharPoly lam ((sigmaExp lam : ℂ) + Complex.I)) > 0 :=
    Complex.normSq_pos.mpr hp_ne
  exact ⟨hdet, hM', hD, hab, hnorm_pos⟩

/-- Strict positivity of the quadratic period-multiplier variation (§4):
    for every `λ > 1`, `0 < kappaReal lam`. -/
theorem kappaReal_pos {lam : ℝ} (hlam : 1 < lam) :
    0 < kappaReal lam := by
  have hroots := planarCharPoly_roots hlam
  have hsec := kappaReal_secular_identity hlam
  have hd_gt : 1 < dStar lam := lt_trans hlam hroots.1
  have hS_pos : 0 < sigmaSq lam := hroots.2.1
  have hS_lt : sigmaSq lam < dStar lam - 1 := hroots.2.2.1
  have hσ_pos : 0 < sigmaExp lam := Real.sqrt_pos.mpr hS_pos
  have hnorm_pos : 0 < Complex.normSq (planarCharPoly lam ((sigmaExp lam : ℂ) + Complex.I)) :=
    hsec.2.2.2.2
  unfold kappaReal
  dsimp only
  apply mul_pos
  · apply div_pos hσ_pos
    positivity
  · set d := dStar lam
    set S := sigmaSq lam
    have h1 : -4 * (d - 1) * S ≤ (12 * d - 16) * S ^ 2 := by
      have hcoeff : -4 ≤ 12 * d - 16 := by linarith
      have hstep1 : -4 * S ^ 2 ≤ (12 * d - 16) * S ^ 2 := by nlinarith
      have hstep2 : -4 * (d - 1) * S ≤ -4 * S ^ 2 := by nlinarith
      linarith
    have h2 : 0 < (3 * d ^ 3 + 2 * d ^ 2 + 23 * d - 24) * S := by
      have hpoly : 0 < 3 * d ^ 3 + 2 * d ^ 2 + 23 * d - 24 := by
        have : 3 * d ^ 3 + 2 * d ^ 2 + 23 * d - 24 =
            3 * (d - 1) ^ 3 + 11 * (d - 1) ^ 2 + 36 * (d - 1) + 4 := by ring
        rw [this]
        have hd1 : 0 < d - 1 := by linarith
        positivity
      exact mul_pos hpoly hS_pos
    have h3 : 0 < (d - 1) * (d ^ 2 - d + 12) := by
      have hq : 0 < d ^ 2 - d + 12 := by nlinarith
      have hd1 : 0 < d - 1 := by linarith
      exact mul_pos hd1 hq
    linarith

end NBodyMeromorphic
