-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import NBodyMeromorphic.Defs.Basic
public import NBodyMeromorphic.Proofs.PeriodVariation

@[expose] public section

/-!
# Section 5.3: Separating the Monodromy Representations (`𝔤_* = ⊕ 𝔰𝔩₂`)

Proves purely in Mathlib:
1. Two nonzero nilpotent `2 × 2` complex matrices with distinct kernel lines generate `𝔰𝔩₂(ℂ)`.
2. Simplicity (`LieAlgebra.IsSimple ℂ sl2C`), trivial center, and perfection (`[sl2C, sl2C] = sl2C`).
3. Goursat / subdirect product lemma for `∏_{i : Fin k} L_i`: a Lie subalgebra projecting onto
   every simple factor equals the full direct sum unless two distinct factors are linked by
   a Lie algebra isomorphism.
4. Trace separations:
   - Circular trace on `H_λ`: `2 cosh(2π σ(λ)) > 2` and strictly increasing in `λ > 1`.
   - Radial-limit trace on `E_λ, V_λ`: strictly decreasing in `λ > 1`.
   - Same-`λ` resonant separation of `E_λ` and `V_λ`: `0 < ω - ν < 1/4`, `κ_V > 0`, and whenever
     `ω > 3/2`, `d_* > 7/2` and `κ_E > 0` via the concave quadratic `B_d(u)` endpoint bounds.
-/

noncomputable section

open scoped BigOperators Matrix

namespace NBodyMeromorphic

/-- Two nonzero nilpotent `2 × 2` complex matrices with distinct kernel lines generate
    all of `𝔰𝔩₂(ℂ)` (§5.3). -/
theorem two_nilpotents_generate_sl2 {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hX_tr : Matrix.trace X = 0) (hX_sq : X * X = 0) (hX_ne : X ≠ 0)
    (hY_tr : Matrix.trace Y = 0) (hY_sq : Y * Y = 0) (_hY_ne : Y ≠ 0)
    (hker : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ X.mulVec v = 0 ∧ Y.mulVec v = 0) :
    ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace Z = 0 →
      ∃ a b c : ℂ, Z = a • X + b • Y + c • (X * Y - Y * X) := by
  have hX11 : X 1 1 = -X 0 0 := by
    have h := hX_tr; simp [Matrix.trace, Fin.sum_univ_two] at h; linear_combination h
  have hY11 : Y 1 1 = -Y 0 0 := by
    have h := hY_tr; simp [Matrix.trace, Fin.sum_univ_two] at h; linear_combination h
  have hXsq00 : X 0 0 ^ 2 + X 0 1 * X 1 0 = 0 := by
    have h := congr_fun (congr_fun hX_sq 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linear_combination h
  have hYsq00 : Y 0 0 ^ 2 + Y 0 1 * Y 1 0 = 0 := by
    have h := congr_fun (congr_fun hY_sq 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linear_combination h
  set T : ℂ := Matrix.trace (X * Y)
  have hT_eq : T = 2 * X 0 0 * Y 0 0 + X 0 1 * Y 1 0 + X 1 0 * Y 0 1 := by
    simp only [T, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, hX11, hY11]
    ring
  have hT_ne : T ≠ 0 := by
    intro hT0
    have hT0' : 2 * X 0 0 * Y 0 0 + X 0 1 * Y 1 0 + X 1 0 * Y 0 1 = 0 := hT_eq.symm.trans hT0
    by_cases hX01 : X 0 1 ≠ 0
    · apply hker
      refine ⟨![-X 0 1, X 0 0], ?_, ?_, ?_⟩
      · intro hv; exact hX01 (by have := congr_fun hv 0; simp at this; exact this)
      · ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hX11]; linear_combination -hXsq00
      · ext i; fin_cases i
        · have h0 : (-X 0 1 * Y 0 0 + X 0 0 * Y 0 1) ^ 2 = 0 := by
            linear_combination -X 0 1 * Y 0 1 * hT0' + Y 0 1 ^ 2 * hXsq00 + X 0 1 ^ 2 * hYsq00
          have h0' : -X 0 1 * Y 0 0 + X 0 0 * Y 0 1 = 0 := by
            simpa [sq] using h0
          show (Y *ᵥ ![-X 0 1, X 0 0]) 0 = 0
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          linear_combination h0'
        · have h1 : (-X 0 1 * Y 1 0 - X 0 0 * Y 0 0) ^ 2 = 0 := by
            linear_combination X 0 1 * Y 1 0 * hT0' + Y 0 0 ^ 2 * hXsq00 -
              (X 0 1 * X 1 0) * hYsq00
          have h1' : -X 0 1 * Y 1 0 - X 0 0 * Y 0 0 = 0 := by
            simpa [sq] using h1
          show (Y *ᵥ ![-X 0 1, X 0 0]) 1 = 0
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, hY11]
          linear_combination h1'
    · push Not at hX01
      have hX00 : X 0 0 = 0 := by
        rw [hX01, zero_mul, add_zero] at hXsq00
        simpa [sq] using hXsq00
      have hX10 : X 1 0 ≠ 0 := by
        intro h10; apply hX_ne; ext i j; fin_cases i <;> fin_cases j <;> simp [hX00, hX01, h10, hX11]
      have hY01 : Y 0 1 = 0 := by
        rw [hX00, hX01] at hT0'
        have : X 1 0 * Y 0 1 = 0 := by linear_combination hT0'
        exact (mul_eq_zero.mp this).resolve_left hX10
      have hY00 : Y 0 0 = 0 := by
        rw [hY01, zero_mul, add_zero] at hYsq00
        simpa [sq] using hYsq00
      apply hker
      refine ⟨![0, 1], ?_, ?_, ?_⟩
      · intro hv; have := congr_fun hv 1; simp at this
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hX00, hX01, hX11]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hY00, hY01, hY11]
  intro Z hZ_tr
  set H : Matrix (Fin 2) (Fin 2) ℂ := X * Y - Y * X
  have h2T : (2 * T ^ 2 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hT_ne)
  have htrXX : Matrix.trace (X * X) = 0 := by rw [hX_sq]; simp
  have htrYY : Matrix.trace (Y * Y) = 0 := by rw [hY_sq]; simp
  have htrXH : Matrix.trace (X * H) = 0 := by
    simp only [H, mul_sub, ← Matrix.mul_assoc, hX_sq, Matrix.zero_mul, zero_sub]
    rw [Matrix.trace_neg, neg_eq_zero, Matrix.trace_mul_comm (X * Y) X, ← Matrix.mul_assoc,
      hX_sq, Matrix.zero_mul, Matrix.trace_zero]
  have htrYH : Matrix.trace (Y * H) = 0 := by
    simp only [H, mul_sub, Matrix.trace_sub]
    have h1 : Matrix.trace (Y * (X * Y)) = 0 := by
      rw [Matrix.trace_mul_comm Y (X * Y), Matrix.mul_assoc, hY_sq, Matrix.mul_zero,
        Matrix.trace_zero]
    have h2 : Matrix.trace (Y * (Y * X)) = 0 := by
      rw [← Matrix.mul_assoc, hY_sq, Matrix.zero_mul, Matrix.trace_zero]
    rw [h1, h2, sub_self]
  have htrHH : Matrix.trace (H * H) = 2 * T ^ 2 := by
    simp only [H, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply,
      Fin.sum_univ_two, hX11, hY11]
    rw [hT_eq]
    linear_combination
      (-4 * Y 0 0 ^ 2 - 4 * Y 0 1 * Y 1 0) * hXsq00 -
      4 * (X 0 0 ^ 2 + X 0 1 * X 1 0) * hYsq00
  let toCoord : Matrix (Fin 2) (Fin 2) ℂ → Fin 3 → ℂ := fun M => ![M 0 0, M 0 1, M 1 0]
  let f : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := {
    toFun := fun v => toCoord (v 0 • X + v 1 • Y + v 2 • H)
    map_add' := fun u v => by
      ext i; fin_cases i <;> simp [toCoord, add_smul] <;> ring
    map_smul' := fun r v => by
      ext i; fin_cases i <;> simp [toCoord, mul_smul] <;> ring
  }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    set M := v 0 • X + v 1 • Y + v 2 • H
    have hM_tr : Matrix.trace M = 0 := by
      simp only [M, H, Matrix.trace_add, Matrix.trace_smul, hX_tr, hY_tr,
        Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self, smul_zero, add_zero]
    have hM00 : M 0 0 = 0 := congr_fun hv 0
    have hM01 : M 0 1 = 0 := congr_fun hv 1
    have hM10 : M 1 0 = 0 := congr_fun hv 2
    have hM11 : M 1 1 = 0 := by
      have h := hM_tr; simp [Matrix.trace, Fin.sum_univ_two, hM00] at h; exact h
    have hM0 : M = 0 := by ext i j; fin_cases i <;> fin_cases j <;> assumption
    have hv0 : v 0 = 0 := by
      have h := congr_arg (fun A => Matrix.trace (A * Y)) hM0
      simp only [M, add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, htrYY, mul_zero, add_zero, Matrix.zero_mul, Matrix.trace_zero] at h
      rw [Matrix.trace_mul_comm H Y, htrYH, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hT_ne
    have hv1 : v 1 = 0 := by
      have h := congr_arg (fun A => Matrix.trace (A * X)) hM0
      simp only [M, add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, htrXX, mul_zero, zero_add, Matrix.zero_mul, Matrix.trace_zero] at h
      rw [Matrix.trace_mul_comm Y X, Matrix.trace_mul_comm H X, htrXH, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hT_ne
    have hv2 : v 2 = 0 := by
      have h := congr_arg (fun A => Matrix.trace (A * H)) hM0
      simp only [M, add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, htrXH, htrYH, mul_zero, zero_add, htrHH, Matrix.zero_mul, Matrix.trace_zero] at h
      exact (mul_eq_zero.mp h).resolve_right h2T
    ext i; fin_cases i <;> assumption
  have hf_surj : Function.Surjective f :=
    LinearMap.surjective_of_injective hf_inj
  obtain ⟨v, hv⟩ := hf_surj (toCoord Z)
  refine ⟨v 0, v 1, v 2, ?_⟩
  set M := v 0 • X + v 1 • Y + v 2 • H
  have hM_tr : Matrix.trace M = 0 := by
    simp only [M, H, Matrix.trace_add, Matrix.trace_smul, hX_tr, hY_tr,
      Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self, smul_zero, add_zero]
  have h00 : M 0 0 = Z 0 0 := congr_fun hv 0
  have h01 : M 0 1 = Z 0 1 := congr_fun hv 1
  have h10 : M 1 0 = Z 1 0 := congr_fun hv 2
  have h11 : M 1 1 = Z 1 1 := by
    have hM := hM_tr; have hZ := hZ_tr
    simp [Matrix.trace, Fin.sum_univ_two] at hM hZ
    linear_combination hM - hZ - h00
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- Standard `𝔰𝔩₂(ℂ)` basis elements `e, f, h`. -/
private def sl2E : sl2C :=
  ⟨!![0, 1; 0, 0], by
    change Matrix.trace (!![(0 : ℂ), 1; 0, 0]) = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

private def sl2F : sl2C :=
  ⟨!![0, 0; 1, 0], by
    change Matrix.trace (!![(0 : ℂ), 0; 1, 0]) = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

private def sl2H : sl2C :=
  ⟨!![1, 0; 0, -1], by
    change Matrix.trace (!![(1 : ℂ), 0; 0, -1]) = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

private lemma sl2_brackets :
    ⁅sl2H, sl2E⁆ = (2 : ℂ) • sl2E ∧
    ⁅sl2H, sl2F⁆ = (-2 : ℂ) • sl2F ∧
    ⁅sl2E, sl2F⁆ = sl2H := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext; rw [LieAlgebra.SpecialLinear.sl_bracket]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2H, sl2E]; norm_num
  · apply Subtype.ext; rw [LieAlgebra.SpecialLinear.sl_bracket]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2H, sl2F]; norm_num
  · apply Subtype.ext; rw [LieAlgebra.SpecialLinear.sl_bracket]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2H, sl2E, sl2F]

private lemma sl2_decomp (x : sl2C) :
    x = (x.1 0 0) • sl2H + (x.1 0 1) • sl2E + (x.1 1 0) • sl2F := by
  have hx11 : x.1 1 1 = -x.1 0 0 := by
    have h : Matrix.trace x.1 = 0 := LinearMap.mem_ker.mp x.2
    simp [Matrix.trace, Fin.sum_univ_two] at h
    linear_combination h
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2H, sl2E, sl2F, hx11]

/-- `sl2C` (`𝔰𝔩₂(ℂ)`) is a simple complex Lie algebra. -/
instance instIsSimpleSl2C : LieAlgebra.IsSimple ℂ sl2C where
  non_abelian := by
    intro hab
    have h0 : ⁅sl2E, sl2F⁆ = 0 := hab.trivial sl2E sl2F
    rw [sl2_brackets.2.2] at h0
    have h1 := congr_fun (congr_fun (congr_arg Subtype.val h0) 0) 0
    simp [sl2H] at h1
  eq_bot_or_eq_top := by
    intro I
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      have hne : ∃ x ∈ I, x ≠ 0 := by
        by_contra hall; push Not at hall
        apply hI; ext x; simp only [LieSubmodule.mem_bot]
        exact ⟨fun hx => hall x hx, fun hx => hx ▸ I.zero_mem⟩
      obtain ⟨x, hxI, hx_ne⟩ := hne
      have hEFH : sl2E ∈ I → sl2F ∈ I → sl2H ∈ I → I = ⊤ := by
        intro hE hF hH
        rw [eq_top_iff]
        intro y _
        rw [sl2_decomp y]
        exact I.add_mem (I.add_mem (I.smul_mem _ hH) (I.smul_mem _ hE)) (I.smul_mem _ hF)
      have hFromH : sl2H ∈ I → I = ⊤ := by
        intro hH
        have hE : sl2E ∈ I := by
          have h2E : (2 : ℂ) • sl2E ∈ I := by
            rw [← sl2_brackets.1, ← lie_skew]
            exact I.neg_mem (I.lie_mem hH)
          simpa using I.smul_mem (2 : ℂ)⁻¹ h2E
        have hF : sl2F ∈ I := by
          have h2F : (-2 : ℂ) • sl2F ∈ I := by
            rw [← sl2_brackets.2.1, ← lie_skew]
            exact I.neg_mem (I.lie_mem hH)
          simpa using I.smul_mem (-2 : ℂ)⁻¹ h2F
        exact hEFH hE hF hH
      have hFromE : sl2E ∈ I → I = ⊤ := by
        intro hE
        have hH : sl2H ∈ I := by
          rw [← sl2_brackets.2.2, ← lie_skew]
          exact I.neg_mem (I.lie_mem hE)
        exact hFromH hH
      have hFromF : sl2F ∈ I → I = ⊤ := by
        intro hF
        have hH : sl2H ∈ I := by
          rw [← sl2_brackets.2.2]
          exact I.lie_mem hF
        exact hFromH hH
      have hEE : ⁅sl2E, ⁅sl2E, x⁆⁆ = (-2 * x.1 1 0) • sl2E := by
        apply Subtype.ext
        rw [LieAlgebra.SpecialLinear.sl_bracket, LieAlgebra.SpecialLinear.sl_bracket]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sl2E, Matrix.mul_apply, Matrix.sub_apply, Matrix.vecMul, dotProduct,
            Fin.sum_univ_two]
        ring
      have hFF : ⁅sl2F, ⁅sl2F, x⁆⁆ = (-2 * x.1 0 1) • sl2F := by
        apply Subtype.ext
        rw [LieAlgebra.SpecialLinear.sl_bracket, LieAlgebra.SpecialLinear.sl_bracket]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sl2F, Matrix.mul_apply, Matrix.sub_apply, Matrix.vecMul, dotProduct,
            Fin.sum_univ_two]
        ring
      by_cases hc : x.1 1 0 ≠ 0
      · have hmem : (-2 * x.1 1 0) • sl2E ∈ I := by
          rw [← hEE]; exact I.lie_mem (I.lie_mem hxI)
        have hne' : (-2 * x.1 1 0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hc
        have hE : sl2E ∈ I := by
          have := I.smul_mem (-2 * x.1 1 0)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hne', one_smul] at this
        exact hFromE hE
      · push Not at hc
        by_cases hb : x.1 0 1 ≠ 0
        · have hmem : (-2 * x.1 0 1) • sl2F ∈ I := by
            rw [← hFF]; exact I.lie_mem (I.lie_mem hxI)
          have hne' : (-2 * x.1 0 1 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hb
          have hF : sl2F ∈ I := by
            have := I.smul_mem (-2 * x.1 0 1)⁻¹ hmem
            rwa [smul_smul, inv_mul_cancel₀ hne', one_smul] at this
          exact hFromF hF
        · push Not at hb
          have ha : x.1 0 0 ≠ 0 := by
            intro ha0; apply hx_ne
            rw [sl2_decomp x, ha0, hb, hc]; simp
          have hxH : x = (x.1 0 0) • sl2H := by
            conv_lhs => rw [sl2_decomp x]
            simp [hb, hc]
          rw [hxH] at hxI
          have hH : sl2H ∈ I := by
            have := I.smul_mem (x.1 0 0)⁻¹ hxI
            rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
          exact hFromH hH

/-- `sl2C` is perfect (`[⊤, ⊤] = ⊤`). -/
theorem sl2C_perfect :
    (⊤ : LieIdeal ℂ sl2C) = ⁅(⊤ : LieIdeal ℂ sl2C), (⊤ : LieIdeal ℂ sl2C)⁆ := by
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℂ) (L := sl2C)
      ⁅(⊤ : LieIdeal ℂ sl2C), (⊤ : LieIdeal ℂ sl2C)⁆ with hbot | htop
  · exfalso
    have hmem : sl2H ∈ ⁅(⊤ : LieIdeal ℂ sl2C), (⊤ : LieIdeal ℂ sl2C)⁆ := by
      rw [← sl2_brackets.2.2]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top sl2E) (LieSubmodule.mem_top sl2F)
    rw [hbot, LieSubmodule.mem_bot] at hmem
    have h0 := congr_fun (congr_fun (congr_arg Subtype.val hmem) 0) 0
    simp [sl2H] at h0
  · exact htop.symm

/-- A traceless `2 × 2` complex matrix commuting with all of `sl2C` is zero. -/
theorem sl2C_center_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM_tr : Matrix.trace M = 0)
    (hcomm : ∀ X : sl2C, X.1 * M - M * X.1 = 0) : M = 0 := by
  have hM11 : M 1 1 = -M 0 0 := by
    have h := hM_tr; simp [Matrix.trace, Fin.sum_univ_two] at h; linear_combination h
  have hH := hcomm sl2H
  have hE := hcomm sl2E
  have h01 : M 0 1 = 0 := by
    have h := congr_fun (congr_fun hH 0) 1
    simp [sl2H, Matrix.mul_apply, Matrix.sub_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two] at h
    exact h
  have h10 : M 1 0 = 0 := by
    have h := congr_fun (congr_fun hH 1) 0
    simp [sl2H, Matrix.mul_apply, Matrix.sub_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two] at h
    linear_combination -h / 2
  have h00 : M 0 0 = 0 := by
    have h := congr_fun (congr_fun hE 0) 1
    simp [sl2E, Matrix.mul_apply, Matrix.sub_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, hM11] at h
    linear_combination -h / 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, hM11]

/-- Pointwise Lie ring on a dependent product of Lie rings. -/
local instance instPiLieRing {ι : Type*} {A : ι → Type*} [∀ i, LieRing (A i)] :
    LieRing (∀ i, A i) where
  bracket x y i := ⁅x i, y i⁆
  add_lie x y z := by ext i; exact add_lie _ _ _
  lie_add x y z := by ext i; exact lie_add _ _ _
  lie_self x := by ext i; exact lie_self _
  leibniz_lie x y z := by ext i; exact leibniz_lie _ _ _

/-- Pointwise Lie algebra on a dependent product of Lie algebras. -/
local instance instPiLieAlgebra {R : Type*} [CommRing R] {ι : Type*} {A : ι → Type*}
    [∀ i, LieRing (A i)] [∀ i, LieAlgebra R (A i)] :
    LieAlgebra R (∀ i, A i) where
  lie_smul c x y := by ext i; exact lie_smul c _ _

/-- Subdirect product (Goursat) lemma for finite products of simple Lie algebras (§5.3):
    if a Lie subalgebra `L ≤ ∀ i : Fin k, L_i` of a finite product of simple Lie algebras
    projects surjectively onto every factor `L_i`, then either `L = ⊤` or two distinct
    factors `i ≠ j` are linked by a Lie algebra isomorphism `φ : L_i ≃ₗ⁅ℂ⁆ L_j` satisfied by
    every element of `L`. -/
theorem subdirect_simple_lie_eq_top_or_linked {k : ℕ}
    {A : Fin k → Type*} [∀ i, LieRing (A i)] [∀ i, LieAlgebra ℂ (A i)]
    [∀ i, LieAlgebra.IsSimple ℂ (A i)]
    (S : LieSubalgebra ℂ (∀ i : Fin k, A i))
    (hsurj : ∀ i : Fin k, ∀ x : A i, ∃ s ∈ S, s i = x) :
    S = ⊤ ∨
    ∃ (i j : Fin k) (_ : i ≠ j) (φ : A i ≃ₗ⁅ℂ⁆ A j), ∀ s ∈ S, φ (s i) = s j := by
  induction k with
  | zero =>
    left
    rw [eq_top_iff]
    intro x _
    have hx0 : x = 0 := by ext i; exact Fin.elim0 i
    rw [hx0]; exact S.zero_mem
  | succ k ih =>
    let projInit : (∀ i : Fin (k + 1), A i) →ₗ⁅ℂ⁆ (∀ i : Fin k, A i.castSucc) := {
      toFun := fun s i => s i.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl
    }
    let SInit : LieSubalgebra ℂ (∀ i : Fin k, A i.castSucc) := S.map projInit
    have hsurjInit : ∀ i : Fin k, ∀ x : A i.castSucc, ∃ s ∈ SInit, s i = x := by
      intro i x
      obtain ⟨s, hs, hsi⟩ := hsurj i.castSucc x
      exact ⟨projInit s, ⟨s, hs, rfl⟩, hsi⟩
    rcases ih SInit hsurjInit with htopInit | ⟨i, j, hij, φ, hφ⟩
    · let I : LieIdeal ℂ (A (Fin.last k)) := {
        carrier := {y | ∃ s ∈ S, (∀ i : Fin k, s i.castSucc = 0) ∧ s (Fin.last k) = y}
        add_mem' := by
          rintro a b ⟨sa, hsa, ha0, ha⟩ ⟨sb, hsb, hb0, hb⟩
          exact ⟨sa + sb, S.add_mem hsa hsb, fun i => by simp [ha0 i, hb0 i], by simp [ha, hb]⟩
        zero_mem' := ⟨0, S.zero_mem, fun _ => rfl, rfl⟩
        smul_mem' := by
          rintro c a ⟨sa, hsa, ha0, ha⟩
          exact ⟨c • sa, S.smul_mem c hsa, fun i => by simp [ha0 i], by simp [ha]⟩
        lie_mem := by
          rintro x y ⟨sy, hsy, hy0, hy⟩
          obtain ⟨sx, hsx, hsx_last⟩ := hsurj (Fin.last k) x
          refine ⟨⁅sx, sy⁆, S.lie_mem hsx hsy, fun i => ?_, ?_⟩
          · change ⁅sx i.castSucc, sy i.castSucc⁆ = 0
            rw [hy0 i, lie_zero]
          · change ⁅sx (Fin.last k), sy (Fin.last k)⁆ = ⁅x, y⁆
            rw [hsx_last, hy]
      }
      rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℂ) (L := A (Fin.last k)) I with hIbot | hItop
      · have hex : ∀ u : (∀ i : Fin k, A i.castSucc),
            ∃ y : A (Fin.last k), ∃ s ∈ S, projInit s = u ∧ s (Fin.last k) = y := by
          intro u
          have hu : u ∈ SInit := by rw [htopInit]; exact LieSubalgebra.mem_top u
          obtain ⟨s, hs, hsu⟩ := hu
          exact ⟨s (Fin.last k), s, hs, hsu, rfl⟩
        have huniq : ∀ (s₁ s₂ : ∀ i : Fin (k + 1), A i), s₁ ∈ S → s₂ ∈ S →
            projInit s₁ = projInit s₂ → s₁ (Fin.last k) = s₂ (Fin.last k) := by
          intro s₁ s₂ hs₁ hs₂ hproj
          have hmem : s₁ (Fin.last k) - s₂ (Fin.last k) ∈ I := by
            refine ⟨s₁ - s₂, S.sub_mem hs₁ hs₂, fun i => ?_, rfl⟩
            have hi := congr_fun hproj i
            change s₁ i.castSucc - s₂ i.castSucc = 0
            exact sub_eq_zero.mpr hi
          rw [hIbot, LieSubmodule.mem_bot] at hmem
          exact sub_eq_zero.mp hmem
        choose f hf_spec using hex
        have hf_eq : ∀ s ∈ S, f (projInit s) = s (Fin.last k) := by
          intro s hs
          obtain ⟨s', hs', hproj', hlast'⟩ := hf_spec (projInit s)
          rw [← hlast']
          exact huniq s' s hs' hs hproj'
        let fHom : (∀ i : Fin k, A i.castSucc) →ₗ⁅ℂ⁆ A (Fin.last k) := {
          toFun := f
          map_add' := fun u v => by
            obtain ⟨su, hsu, hpu, hlu⟩ := hf_spec u
            obtain ⟨sv, hsv, hpv, hlv⟩ := hf_spec v
            have := hf_eq (su + sv) (S.add_mem hsu hsv)
            rw [map_add, hpu, hpv] at this
            simpa [hlu, hlv] using this
          map_smul' := fun c u => by
            obtain ⟨su, hsu, hpu, hlu⟩ := hf_spec u
            have := hf_eq (c • su) (S.smul_mem c hsu)
            rw [map_smul, hpu] at this
            simpa [hlu] using this
          map_lie' := fun {u v} => by
            obtain ⟨su, hsu, hpu, hlu⟩ := hf_spec u
            obtain ⟨sv, hsv, hpv, hlv⟩ := hf_spec v
            have := hf_eq ⁅su, sv⁆ (S.lie_mem hsu hsv)
            rw [LieHom.map_lie, hpu, hpv] at this
            change f ⁅u, v⁆ = ⁅f u, f v⁆
            rw [this]
            change ⁅su (Fin.last k), sv (Fin.last k)⁆ = ⁅f u, f v⁆
            rw [hlu, hlv]
        }
        have hf_surj : Function.Surjective fHom := by
          intro y
          obtain ⟨s, hs, hsy⟩ := hsurj (Fin.last k) y
          exact ⟨projInit s, (hf_eq s hs).trans hsy⟩
        let incl : ∀ i : Fin k, A i.castSucc →ₗ⁅ℂ⁆ (∀ j : Fin k, A j.castSucc) := fun i => {
          toFun := fun x j => if h : j = i then h ▸ x else 0
          map_add' := fun x y => by
            ext j; by_cases h : j = i
            · subst h; simp
            · simp [h]
          map_smul' := fun c x => by
            ext j; by_cases h : j = i
            · subst h; simp
            · simp [h]
          map_lie' := fun {x y} => by
            ext j; by_cases h : j = i
            · subst h; change (if h : j = j then h ▸ ⁅x, y⁆ else 0) =
                ⁅if h : j = j then h ▸ x else 0, if h : j = j then h ▸ y else 0⁆
              simp
            · change (if h' : j = i then h' ▸ ⁅x, y⁆ else 0) =
                ⁅if h' : j = i then h' ▸ x else 0, if h' : j = i then h' ▸ y else 0⁆
              simp [h]
        }
        have hdecomp : ∀ u : (∀ j : Fin k, A j.castSucc), u = ∑ i : Fin k, incl i (u i) := by
          intro u; ext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp [incl]
          · intro i _ hij; simp [incl, Ne.symm hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hne_all : ∃ i₀ : Fin k, fHom.comp (incl i₀) ≠ 0 := by
          by_contra hall; push Not at hall
          have hf0 : ∀ u, fHom u = 0 := by
            intro u
            rw [hdecomp u, map_sum]
            refine Finset.sum_eq_zero fun i _ => ?_
            have := congr_arg (fun g => g (u i)) (hall i)
            simpa using this
          apply (LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := A (Fin.last k)))
          refine ⟨fun x y => ?_⟩
          obtain ⟨ux, hux⟩ := hf_surj x
          obtain ⟨uy, huy⟩ := hf_surj y
          rw [← hux, ← huy, hf0 ux, zero_lie]
        obtain ⟨i₀, hi₀_ne⟩ := hne_all
        let g : A i₀.castSucc →ₗ⁅ℂ⁆ A (Fin.last k) := fHom.comp (incl i₀)
        have hg_inj : Function.Injective g := by
          rw [← LieHom.ker_eq_bot]
          rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℂ) (L := A i₀.castSucc) g.ker with h | h
          · exact h
          · exfalso; apply hi₀_ne
            ext x
            have hx : x ∈ g.ker := by rw [h]; exact LieSubmodule.mem_top x
            exact LieHom.mem_ker.mp hx
        let Rg : LieIdeal ℂ (A (Fin.last k)) := {
          carrier := Set.range g
          add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add g a b⟩
          zero_mem' := ⟨0, map_zero g⟩
          smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨c • a, map_smul g c a⟩
          lie_mem := by
            rintro y _ ⟨a, rfl⟩
            obtain ⟨u, rfl⟩ := hf_surj y
            refine ⟨⁅u i₀, a⁆, ?_⟩
            have hbr : ⁅u, incl i₀ a⁆ = incl i₀ ⁅u i₀, a⁆ := by
              ext j; by_cases h : j = i₀
              · subst h; change ⁅u j, if h' : j = j then h' ▸ a else 0⁆ =
                  if h' : j = j then h' ▸ ⁅u j, a⁆ else 0
                simp
              · change ⁅u j, if h' : j = i₀ then h' ▸ a else 0⁆ =
                  if h' : j = i₀ then h' ▸ ⁅u i₀, a⁆ else 0
                simp [h]
            change fHom (incl i₀ ⁅u i₀, a⁆) = ⁅fHom u, fHom (incl i₀ a)⁆
            rw [← hbr, LieHom.map_lie]
        }
        have hg_surj : Function.Surjective g := by
          rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℂ) (L := A (Fin.last k)) Rg with hbot | htop
          · exfalso; apply hi₀_ne; ext x
            have hx : g x ∈ Rg := ⟨x, rfl⟩
            rw [hbot, LieSubmodule.mem_bot] at hx
            exact hx
          · intro y
            have hy : y ∈ Rg := by rw [htop]; exact LieSubmodule.mem_top y
            exact hy
        let φ : A i₀.castSucc ≃ₗ⁅ℂ⁆ A (Fin.last k) :=
          LieEquiv.ofBijective g ⟨hg_inj, hg_surj⟩
        have hother : ∀ j : Fin k, j ≠ i₀ → ∀ z : A j.castSucc, fHom (incl j z) = 0 := by
          intro j hji z
          let Z : LieIdeal ℂ (A (Fin.last k)) := LieAlgebra.center ℂ (A (Fin.last k))
          have hZ_bot : Z = ⊥ := by
            rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℂ) (L := A (Fin.last k)) Z with h | h
            · exact h
            · exfalso
              apply (LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := A (Fin.last k)))
              refine ⟨fun x y => ?_⟩
              have hy : y ∈ Z := by rw [h]; exact LieSubmodule.mem_top y
              exact hy x
          have hmemZ : fHom (incl j z) ∈ Z := by
            intro y
            obtain ⟨a, rfl⟩ := hg_surj y
            have hcomm : ⁅incl i₀ a, incl j z⁆ = 0 := by
              ext l
              by_cases h1 : l = i₀
              · subst h1
                change ⁅if h' : l = l then h' ▸ a else 0, if h' : l = j then h' ▸ z else 0⁆ = 0
                simp [Ne.symm hji]
              · change ⁅if h' : l = i₀ then h' ▸ a else 0, if h' : l = j then h' ▸ z else 0⁆ = 0
                simp [h1]
            change ⁅fHom (incl i₀ a), fHom (incl j z)⁆ = 0
            rw [← LieHom.map_lie, hcomm, map_zero]
          rw [hZ_bot, LieSubmodule.mem_bot] at hmemZ
          exact hmemZ
        right
        refine ⟨i₀.castSucc, Fin.last k, Fin.castSucc_ne_last i₀, φ, fun s hs => ?_⟩
        rw [← hf_eq s hs]
        change fHom (incl i₀ (s i₀.castSucc)) = fHom (projInit s)
        conv_rhs => rw [hdecomp (projInit s), map_sum]
        rw [Finset.sum_eq_single i₀]
        · rfl
        · intro j _ hji; exact hother j hji (s j.castSucc)
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      · left
        rw [eq_top_iff]
        intro x _
        have hinit : projInit x ∈ SInit := by rw [htopInit]; exact LieSubalgebra.mem_top _
        obtain ⟨s, hs, hps⟩ := hinit
        have hlast : x (Fin.last k) - s (Fin.last k) ∈ I := by
          rw [hItop]; exact LieSubmodule.mem_top _
        obtain ⟨t, ht, ht0, htlast⟩ := hlast
        have hxeq : x = s + t := by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · change x (Fin.last k) = s (Fin.last k) + t (Fin.last k)
            rw [htlast]; abel
          · change x j.castSucc = s j.castSucc + t j.castSucc
            have hj := congr_fun hps j
            change s j.castSucc = x j.castSucc at hj
            rw [hj, ht0 j, add_zero]
        rw [hxeq]
        exact S.add_mem hs ht
    · right
      refine ⟨i.castSucc, j.castSucc, fun h => hij (Fin.castSucc_inj.mp h), φ, fun s hs => ?_⟩
      exact hφ (projInit s) ⟨s, hs, rfl⟩

private lemma strictMonoOn_cosh_Ici : StrictMonoOn Real.cosh (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hxy_pos : 0 < x + y := by linarith
  have hexp1 : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  have hexp2 : Real.exp (-(x + y)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hid : Real.cosh y - Real.cosh x =
      (Real.exp y - Real.exp x) * (1 - Real.exp (-(x + y))) / 2 := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have hmul1 : Real.exp y * Real.exp (-(x + y)) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul2 : Real.exp x * Real.exp (-(x + y)) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show (Real.exp y - Real.exp x) * (1 - Real.exp (-(x + y))) =
      Real.exp y - Real.exp x - Real.exp y * Real.exp (-(x + y)) +
        Real.exp x * Real.exp (-(x + y)) by ring]
  have hpos : 0 < Real.cosh y - Real.cosh x := by
    rw [hid]
    exact div_pos (mul_pos (by linarith) (by linarith)) two_pos
  linarith

/-- Circular hyperbolic trace `2 cosh(2π σ(λ))` is strictly greater than `2` and strictly
    increasing for `λ > 1` (§5.3). -/
theorem circular_hyperbolic_trace_strictMono :
    (∀ lam : ℝ, 1 < lam → 2 < 2 * Real.cosh (2 * Real.pi * sigmaExp lam)) ∧
    StrictMonoOn (fun lam => 2 * Real.cosh (2 * Real.pi * sigmaExp lam)) (Set.Ioi 1) := by
  have hcosh_strict : StrictMonoOn Real.cosh (Set.Ici 0) := strictMonoOn_cosh_Ici
  have hσ_strict : StrictMonoOn sigmaExp (Set.Ioi 1) := by
    intro a ha b hb hab
    have ha1 : 1 < a := ha
    have hb1 : 1 < b := hb
    have hd_lt : dStar a < dStar b := by
      unfold dStar
      apply Real.sqrt_lt_sqrt (by nlinarith)
      nlinarith
    have hS_lt : sigmaSq a < sigmaSq b := by
      unfold sigmaSq; linarith
    have hSa_pos : 0 < sigmaSq a := (planarCharPoly_roots ha1).2.1
    exact Real.sqrt_lt_sqrt hSa_pos.le hS_lt
  constructor
  · intro lam hlam
    have hσ_pos : 0 < sigmaExp lam := Real.sqrt_pos.mpr (planarCharPoly_roots hlam).2.1
    have harg_pos : 0 < 2 * Real.pi * sigmaExp lam := by positivity
    have h1 : Real.cosh 0 < Real.cosh (2 * Real.pi * sigmaExp lam) :=
      hcosh_strict (le_rfl : (0 : ℝ) ≤ 0) harg_pos.le harg_pos
    rw [Real.cosh_zero] at h1
    linarith
  · intro a ha b hb hab
    have hσ_lt : sigmaExp a < sigmaExp b := hσ_strict ha hb hab
    have hσa_pos : 0 < sigmaExp a := Real.sqrt_pos.mpr (planarCharPoly_roots ha).2.1
    have hσb_pos : 0 < sigmaExp b := Real.sqrt_pos.mpr (planarCharPoly_roots hb).2.1
    have harg_lt : 2 * Real.pi * sigmaExp a < 2 * Real.pi * sigmaExp b :=
      mul_lt_mul_of_pos_left hσ_lt (by positivity)
    have harg_a : (0 : ℝ) ≤ 2 * Real.pi * sigmaExp a := by positivity
    have harg_b : (0 : ℝ) ≤ 2 * Real.pi * sigmaExp b := by positivity
    have hcosh_lt := hcosh_strict harg_a harg_b harg_lt
    linarith

/-- Radial-limit trace `-2 cos(π √(9 - 8λ))` (continued by `-2 cosh(π √(8λ - 9))` for `λ ≥ 9/8`)
    is strictly decreasing on `(1, ∞)` (§5.3). -/
def radialLimitTrace (lam : ℝ) : ℝ :=
  if lam ≤ 9 / 8 then
    -2 * Real.cos (Real.pi * Real.sqrt (9 - 8 * lam))
  else
    -2 * Real.cosh (Real.pi * Real.sqrt (8 * lam - 9))

theorem radialLimitTrace_strictAnti :
    StrictAntiOn radialLimitTrace (Set.Ioi 1) := by
  have hcosh_strict : StrictMonoOn Real.cosh (Set.Ici 0) := strictMonoOn_cosh_Ici
  intro a ha b hb hab
  have ha1 : 1 < a := ha
  have hb1 : 1 < b := hb
  by_cases ha9 : a ≤ 9 / 8
  · by_cases hb9 : b ≤ 9 / 8
    · simp only [radialLimitTrace, ha9, hb9, ↓reduceIte]
      have hsq_lt : Real.sqrt (9 - 8 * b) < Real.sqrt (9 - 8 * a) :=
        Real.sqrt_lt_sqrt (by linarith) (by linarith)
      have harg_lt : Real.pi * Real.sqrt (9 - 8 * b) < Real.pi * Real.sqrt (9 - 8 * a) :=
        mul_lt_mul_of_pos_left hsq_lt Real.pi_pos
      have hsq_a_le : Real.sqrt (9 - 8 * a) ≤ 1 := by
        rw [Real.sqrt_le_one]; linarith
      have harg_a_le : Real.pi * Real.sqrt (9 - 8 * a) ≤ Real.pi := by
        nlinarith [Real.pi_pos]
      have hcos_lt : Real.cos (Real.pi * Real.sqrt (9 - 8 * a)) <
          Real.cos (Real.pi * Real.sqrt (9 - 8 * b)) :=
        Real.strictAntiOn_cos ⟨by positivity, le_trans harg_lt.le harg_a_le⟩
          ⟨by positivity, harg_a_le⟩ harg_lt
      linarith
    · simp only [radialLimitTrace, ha9, hb9, ↓reduceIte]
      have hcos_le : Real.cos (Real.pi * Real.sqrt (9 - 8 * a)) ≤ 1 := Real.cos_le_one _
      have hb_pos : 0 < 8 * b - 9 := by linarith
      have harg_pos : 0 < Real.pi * Real.sqrt (8 * b - 9) :=
        mul_pos Real.pi_pos (Real.sqrt_pos.mpr hb_pos)
      have hcosh_gt : 1 < Real.cosh (Real.pi * Real.sqrt (8 * b - 9)) := by
        have := hcosh_strict (le_rfl : (0 : ℝ) ≤ 0) harg_pos.le harg_pos
        rwa [Real.cosh_zero] at this
      linarith
  · have hb9 : ¬ b ≤ 9 / 8 := by linarith
    simp only [radialLimitTrace, ha9, hb9, ↓reduceIte]
    have hsq_lt : Real.sqrt (8 * a - 9) < Real.sqrt (8 * b - 9) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have harg_lt : Real.pi * Real.sqrt (8 * a - 9) < Real.pi * Real.sqrt (8 * b - 9) :=
      mul_lt_mul_of_pos_left hsq_lt Real.pi_pos
    have harg_a : (0 : ℝ) ≤ Real.pi * Real.sqrt (8 * a - 9) := by positivity
    have harg_b : (0 : ℝ) ≤ Real.pi * Real.sqrt (8 * b - 9) := by positivity
    have hcosh_lt := hcosh_strict harg_a harg_b harg_lt
    linarith

/-- Same-`λ` resonant frequency separation between `E_λ` and `V_λ` (§5.3):
    for every `λ > 1`:
    1. `0 < ω² - λ < 1/2` and `0 < ω - ν < 1/4`;
    2. `0 < kappaVert lam`;
    3. if `3/2 < ω` (the resonant case `ω + ν ∈ ℤ_{≥ 3}`), then `7/2 < d_*`,
       `quadB d_* 1 > 0`, `quadB d_* ((d_* + 1)/2) > 0`, and `0 < kappaPlanar lam`. -/
theorem same_lambda_frequency_separation {lam : ℝ} (hlam : 1 < lam) :
    (0 < omegaSq lam - lam ∧ omegaSq lam - lam < 1 / 2) ∧
    (0 < omegaFreq lam - nuFreq lam ∧ omegaFreq lam - nuFreq lam < 1 / 4) ∧
    0 < kappaVert lam ∧
    (3 / 2 < omegaFreq lam →
      7 / 2 < dStar lam ∧
      0 < quadB (dStar lam) 1 ∧
      0 < quadB (dStar lam) ((dStar lam + 1) / 2) ∧
      0 < kappaPlanar lam) := by
  have hroots := planarCharPoly_roots hlam
  have hd_gt : lam < dStar lam := hroots.1
  have hd_sq : (dStar lam) ^ 2 = 9 * lam ^ 2 - 8 * lam := by
    unfold dStar; exact Real.sq_sqrt (by nlinarith)
  have hS_pos : 0 < sigmaSq lam := hroots.2.1
  have hω_sq_gt : 1 < omegaSq lam := hroots.2.2.2.1
  have hω_gt1 : 1 < omegaFreq lam := by
    unfold omegaFreq; rw [Real.lt_sqrt (by norm_num)]; linarith
  have hν_gt1 : 1 < nuFreq lam := by
    unfold nuFreq; rw [Real.lt_sqrt (by norm_num)]; linarith
  have hω_sq_eq : (omegaFreq lam) ^ 2 = omegaSq lam := Real.sq_sqrt (by linarith)
  have hν_sq_eq : (nuFreq lam) ^ 2 = lam := Real.sq_sqrt (by linarith)
  have hdiff_id : (omegaSq lam - lam) * (dStar lam + 3 * lam - 2) = 2 * (lam - 1) := by
    unfold omegaSq
    nlinarith [hd_sq]
  have hden_pos : 0 < dStar lam + 3 * lam - 2 := by linarith
  have hω2_pos : 0 < omegaSq lam - lam := by nlinarith
  have hω2_lt : omegaSq lam - lam < 1 / 2 := by nlinarith
  have hων_diff : (omegaFreq lam - nuFreq lam) * (omegaFreq lam + nuFreq lam) =
      omegaSq lam - lam := by
    nlinarith [hω_sq_eq, hν_sq_eq]
  have hων_pos : 0 < omegaFreq lam - nuFreq lam := by nlinarith
  have hων_lt : omegaFreq lam - nuFreq lam < 1 / 4 := by nlinarith
  have hκV : 0 < kappaVert lam := by
    unfold kappaVert
    apply div_pos
    · have hν0 : 0 < nuFreq lam := by linarith
      have hl1 : 0 < lam - 1 := by linarith
      positivity
    · linarith
  refine ⟨⟨hω2_pos, hω2_lt⟩, ⟨hων_pos, hων_lt⟩, hκV, fun hω32 => ?_⟩
  set d := dStar lam
  set u := omegaSq lam
  set ω := omegaFreq lam
  have hu_gt : 9 / 4 < u := by nlinarith [hω_sq_eq]
  have hd_gt72 : 7 / 2 < d := by
    have : 2 * u = 2 - lam + d := by unfold u omegaSq; ring
    linarith
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have hB1 : 0 < quadB d 1 := by
    have heq : quadB d 1 = 2 * d * (d - 1) ^ 2 := by unfold quadB; ring
    rw [heq]; positivity
  have hB2 : 0 < quadB d ((d + 1) / 2) := by
    have heq : quadB d ((d + 1) / 2) = (d + 1) * (d - 1) ^ 2 * (3 * d - 4) / 2 := by
      unfold quadB; ring
    rw [heq]
    have h3d : 0 < 3 * d - 4 := by linarith
    positivity
  have hu_lt : u < (d + 1) / 2 := by
    unfold u omegaSq; linarith
  have hBu : 0 < quadB d u := by
    have hL_pos : 0 < (d - 1) / 2 := by linarith
    set L : ℝ := (d - 1) / 2
    set t : ℝ := (u - 1) / L
    have ht0 : 0 < t := div_pos (by linarith) hL_pos
    have ht1 : t < 1 := (div_lt_one hL_pos).mpr (show u - 1 < (d - 1) / 2 by linarith)
    have hu_repr : u = (1 - t) * 1 + t * ((d + 1) / 2) := by
      have hL_ne : (d - 1) / 2 ≠ 0 := hL_pos.ne'
      simp only [t, L]
      field_simp [hL_ne]
      ring
    have hconc : quadB d u = (1 - t) * quadB d 1 + t * quadB d ((d + 1) / 2) +
        (12 * d + 16) * t * (1 - t) * L ^ 2 := by
      rw [hu_repr]; unfold quadB; simp only [L]; ring
    rw [hconc]
    have h1 : 0 < (1 - t) * quadB d 1 := mul_pos (by linarith) hB1
    have h2 : 0 < t * quadB d ((d + 1) / 2) := mul_pos ht0 hB2
    have h3 : 0 < (12 * d + 16) * t * (1 - t) * L ^ 2 := by
      have h12 : 0 < 12 * d + 16 := by linarith
      have h1t : 0 < 1 - t := by linarith
      positivity
    linarith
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
  have hp_plus : planarCharPoly lam (Complex.I * (ω : ℂ) + Complex.I) =
      ((((ω + 1) ^ 2 + sigmaSq lam) * (2 * ω + 1) : ℝ) : ℂ) := by
    rw [hfac]
    have hz2 : (Complex.I * (ω : ℂ) + Complex.I) ^ 2 = -(((ω + 1) ^ 2 : ℝ) : ℂ) := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast; linear_combination ((ω : ℂ) + 1) ^ 2 * hI
    rw [hz2]
    have hu_eq : (omegaSq lam : ℂ) = (ω : ℂ) ^ 2 := by exact_mod_cast hω_sq_eq.symm
    rw [hu_eq]; push_cast; ring
  have hp_minus : planarCharPoly lam (Complex.I * (ω : ℂ) - Complex.I) =
      ((-(((ω - 1) ^ 2 + sigmaSq lam) * (2 * ω - 1)) : ℝ) : ℂ) := by
    rw [hfac]
    have hz2 : (Complex.I * (ω : ℂ) - Complex.I) ^ 2 = -(((ω - 1) ^ 2 : ℝ) : ℂ) := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast; linear_combination ((ω : ℂ) - 1) ^ 2 * hI
    rw [hz2]
    have hu_eq : (omegaSq lam : ℂ) = (ω : ℂ) ^ 2 := by exact_mod_cast hω_sq_eq.symm
    rw [hu_eq]; push_cast; ring
  have hpProd_neg :
      (planarCharPoly lam (Complex.I * (ω : ℂ) + Complex.I) *
        planarCharPoly lam (Complex.I * (ω : ℂ) - Complex.I)).re < 0 := by
    rw [hp_plus, hp_minus, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hω0 : 0 < ω := by linarith
    have hA : 0 < ((ω + 1) ^ 2 + sigmaSq lam) * (2 * ω + 1) := by positivity
    have hB : 0 < ((ω - 1) ^ 2 + sigmaSq lam) * (2 * ω - 1) := by
      have h2ω : 0 < 2 * ω - 1 := by linarith
      have hsq : 0 < (ω - 1) ^ 2 + sigmaSq lam := by positivity
      exact mul_pos hsq h2ω
    have hAB : 0 < (((ω + 1) ^ 2 + sigmaSq lam) * (2 * ω + 1)) *
        (((ω - 1) ^ 2 + sigmaSq lam) * (2 * ω - 1)) := mul_pos hA hB
    linarith
  have hκE : 0 < kappaPlanar lam := by
    unfold kappaPlanar
    dsimp only
    apply div_pos
    · exact mul_pos (by linarith) hBu
    · have h4d : -4 * d < 0 := by linarith
      exact mul_pos_of_neg_of_neg h4d hpProd_neg
  exact ⟨hd_gt72, hB1, hB2, hκE⟩

end NBodyMeromorphic
