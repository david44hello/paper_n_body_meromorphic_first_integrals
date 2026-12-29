-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NBodyMeromorphic.Defs.Basic

@[expose] public section

/-!
# Concrete Non-Vacuous Witnesses for Core Definitions

Verifies that our core structures (`CenteredPhaseSpace`, `CenteredPosSpace`, `nondegPosSet`,
`ProperRealAlgebraicSubset`) have concrete non-degenerate witnesses matching the Newtonian
3-body problem in `ℝ²`.
-/

noncomputable section

open scoped BigOperators Matrix

namespace NBodyMeromorphic

/-- Explicit centered noncollinear 3-body configuration in `ℂ²` with equal unit masses
    `m = (1, 1, 1)` and rational mutual distances `5, 5, 6`:
    `q₀ = (0, 8/3)`, `q₁ = (3, -4/3)`, `q₂ = (-3, -4/3)`. -/
def witness3BodyPos : CenteredPosSpace 3 2 (fun _ => 1) where
  q := ![![(0 : ℂ), 8 / 3], ![3, -4 / 3], ![-3, -4 / 3]]
  r := ![![0, 5, 5], ![5, 0, 6], ![5, 6, 0]]
  r_diag i := by fin_cases i <;> simp
  r_symm i j := by fin_cases i <;> fin_cases j <;> simp
  r_ne i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  r_sq i j := by fin_cases i <;> fin_cases j <;> simp [cdot, Fin.sum_univ_two] <;> norm_num
  cm_q k := by fin_cases k; · simp [Fin.sum_univ_three]
               · simp [Fin.sum_univ_three]; norm_num

/-- The concrete 3-body configuration `witness3BodyPos` lies in `nondegPosSet` (`det(B_q B_q^*) ≠ 0`). -/
theorem witness3BodyPos_mem_nondegPosSet :
    witness3BodyPos ∈ nondegPosSet (N := 3) (d := 2) (fun _ => 1) := by
  show (angMomGram (fun _ => 1) witness3BodyPos.q).det ≠ 0
  let p0 : BivectorIdx 2 := ⟨(0, 1), by decide⟩
  have heq_p0 : ∀ x : BivectorIdx 2, x = p0 := by
    rintro ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact rfl | (exfalso; exact absurd hab (by decide))
  have huniv : (Finset.univ : Finset (BivectorIdx 2)) = {p0} := by
    ext x; simp [heq_p0 x]
  have hdet : (angMomGram (fun _ => 1) witness3BodyPos.q).det =
      angMomGram (fun _ => 1) witness3BodyPos.q p0 p0 := by
    rw [Matrix.det_apply]
    have hperm : ∀ σ : Equiv.Perm (BivectorIdx 2), σ = 1 := fun σ =>
      Equiv.ext fun x => (heq_p0 (σ x)).trans (heq_p0 x).symm
    have hpuniv : (Finset.univ : Finset (Equiv.Perm (BivectorIdx 2))) = {1} := by
      ext σ; simp [hperm σ]
    rw [hpuniv, Finset.sum_singleton]
    simp [huniv]
  rw [hdet]
  simp only [angMomGram, Matrix.of_apply, Fin.sum_univ_three, witness3BodyPos,
    wedgeComp, angMomAdjVec, huniv, Finset.sum_singleton, p0]
  norm_num

/-- Concrete non-vacuous element of `CenteredPhaseSpace 3 2 (fun _ => 1)` with nonzero velocity. -/
def witness3BodyPhase : CenteredPhaseSpace 3 2 (fun _ => 1) where
  q := witness3BodyPos.q
  v := ![![(0 : ℂ), 1], ![0, -1 / 2], ![0, -1 / 2]]
  r := witness3BodyPos.r
  r_diag := witness3BodyPos.r_diag
  r_symm := witness3BodyPos.r_symm
  r_ne := witness3BodyPos.r_ne
  r_sq := witness3BodyPos.r_sq
  cm_q := witness3BodyPos.cm_q
  cm_v k := by fin_cases k; · simp [Fin.sum_univ_three]
               · simp [Fin.sum_univ_three]; norm_num

/-- Non-vacuity of `ProperRealAlgebraicSubset`: `{m | m 0 = m 1}` is a proper real algebraic
    subset of `ℝ³`. -/
theorem witness_properRealAlgebraicSubset :
    ProperRealAlgebraicSubset 3 {m : Fin 3 → ℝ | m 0 = m 1} := by
  refine ⟨MvPolynomial.X 0 - MvPolynomial.X 1, ?_, ?_⟩
  · intro h
    have hev := congr_arg (MvPolynomial.eval (![(1 : ℝ), 0, 0])) h
    simp at hev
  · intro m hm
    simpa [sub_eq_zero] using hm

end NBodyMeromorphic
