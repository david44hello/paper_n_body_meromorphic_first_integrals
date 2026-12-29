-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NBodyMeromorphic.Defs.Basic
public import NBodyMeromorphic.Proofs.TimeElimination
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Section 8: Global Meromorphic, Entire, and Rational Descent (`thm:descent`)
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate

namespace NBodyMeromorphic

set_option maxHeartbeats 1200000

private def massB {N : ℕ} (m : Fin N → ℝ) (d : ℕ) :
    centeredSubspace N d m →ₗ[ℂ] centeredSubspace N d m →ₗ[ℂ] ℂ where
  toFun u :=
    { toFun := fun v => complexMassForm m u.1 v.1
      map_add' := by
        intro v w
        simp only [complexMassForm, cdot, Submodule.coe_add, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a v
        simp only [complexMassForm, cdot, Submodule.coe_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        ring }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    change complexMassForm m (u + v).1 w.1 =
      complexMassForm m u.1 w.1 + complexMassForm m v.1 w.1
    simp only [complexMassForm, cdot, Submodule.coe_add, Pi.add_apply,
      add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a u
    apply LinearMap.ext
    intro v
    change complexMassForm m (a • u).1 v.1 = a * complexMassForm m u.1 v.1
    simp only [complexMassForm, cdot, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

private lemma massB_apply {N d : ℕ} {m : Fin N → ℝ}
    (u v : centeredSubspace N d m) :
    massB m d u v = complexMassForm m u.1 v.1 := rfl

private lemma massB_symm {N d : ℕ} {m : Fin N → ℝ}
    (u v : centeredSubspace N d m) :
    massB m d u v = massB m d v u := by
  change complexMassForm m u.1 v.1 = complexMassForm m v.1 u.1
  unfold complexMassForm cdot
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact mul_comm _ _

private lemma mass_conj_zero {N d : ℕ} {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i)
    (u v : Fin N → Fin d → ℂ)
    (hv : ∀ i k, v i k = conj (u i k))
    (h : complexMassForm m u v = 0) :
    u = 0 := by
  have hr :
      (∑ i, m i * ∑ k, ((u i k).re ^ 2 + (u i k).im ^ 2)) = 0 := by
    have hh := congrArg Complex.re h
    simpa [complexMassForm, cdot, Complex.re_sum, Complex.mul_re,
      hv, pow_two] using hh
  have hnon (i : Fin N) :
      0 ≤ ∑ k, ((u i k).re ^ 2 + (u i k).im ^ 2) := by
    exact Finset.sum_nonneg fun k _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hm i).le (hnon i))).mp hr
  funext i k
  have hi : (∑ j, ((u i j).re ^ 2 + (u i j).im ^ 2)) = 0 :=
    (mul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_left (hm i).ne'
  have hk := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => add_nonneg (sq_nonneg (u i j).re)
      (sq_nonneg (u i j).im))).mp hi k (Finset.mem_univ k)
  change u i k = 0
  apply Complex.ext
  · simp only [Complex.zero_re]
    nlinarith [sq_nonneg (u i k).im]
  · simp only [Complex.zero_im]
    nlinarith [sq_nonneg (u i k).re]

private lemma massB_nondegenerate {N d : ℕ} {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (u : centeredSubspace N d m)
    (h : ∀ v, massB m d u v = 0) :
    u = 0 := by
  let v : centeredSubspace N d m :=
    ⟨fun i k => conj (u.1 i k), by
      intro k
      have hu : ∑ i, (m i : ℂ) * u.1 i k = 0 := u.2 k
      simpa using congrArg (fun z : ℂ => conj z) hu⟩
  apply Subtype.ext
  exact mass_conj_zero hm u.1 v.1 (fun _ _ => rfl) (h v)

private def angularColumn {N d : ℕ} {m : Fin N → ℝ}
    (x : CenteredPosSpace N d m) (p : BivectorIdx d) :
    centeredSubspace N d m :=
  ⟨fun i k =>
    (if k = p.1.2 then x.q i p.1.1 else 0) -
      (if k = p.1.1 then x.q i p.1.2 else 0), by
    intro k
    by_cases h₁ : k = p.1.2 <;> by_cases h₂ : k = p.1.1 <;>
      simp [h₁, h₂, mul_sub, Finset.sum_sub_distrib, x.cm_q]⟩

private def angularLift {N d : ℕ} {m : Fin N → ℝ}
    (x : CenteredPosSpace N d m) (l : BivectorIdx d → ℂ) :
    centeredSubspace N d m :=
  ∑ p, l p • angularColumn x p

private lemma angularLift_apply {N d : ℕ} {m : Fin N → ℝ}
    (x : CenteredPosSpace N d m) (l : BivectorIdx d → ℂ)
    (i : Fin N) (k : Fin d) :
    (angularLift x l).1 i k = angMomAdjVec x.q l i k := by
  change ((centeredSubspace N d m).subtype (angularLift x l)) i k = _
  unfold angularLift
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rfl

private lemma angularColumn_pair {N d : ℕ} {m : Fin N → ℝ}
    (x : CenteredPosSpace N d m) (v : centeredSubspace N d m)
    (p : BivectorIdx d) :
    massB m d v (angularColumn x p) = angMomOp m x.q v p := by
  change (∑ i, (m i : ℂ) * cdot (v.1 i) ((angularColumn x p).1 i)) =
    ∑ i, (m i : ℂ) * wedgeComp (x.q i) (v.1 i) p.1.1 p.1.2
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [cdot, angularColumn, wedgeComp, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private lemma angularLift_orthogonal {N d : ℕ} {m : Fin N → ℝ}
    (x : CenteredPosSpace N d m) (v : centeredSubspace N d m)
    (hv : angMomOp m x.q v = 0) (l : BivectorIdx d → ℂ) :
    massB m d v (angularLift x l) = 0 := by
  simp only [angularLift, map_sum, map_smul, smul_eq_mul,
    angularColumn_pair, hv, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private lemma gram_column {N d : ℕ} {m : Fin N → ℝ}
    (x : CenteredPosSpace N d m) (p t : BivectorIdx d) :
    angMomGram m x.q p t = angMomOp m x.q (angularColumn x t) p := by
  have ht : angMomAdjVec x.q (fun s => if s = t then 1 else 0) =
      (angularColumn x t).1 := by
    funext i k
    simp [angMomAdjVec, angularColumn, ite_mul]
  unfold angMomGram
  rw [Matrix.of_apply, ht]
  rfl

private lemma angularLift_gram {N d : ℕ} {m : Fin N → ℝ}
    (x : CenteredPosSpace N d m) (l : BivectorIdx d → ℂ) :
    angMomOp m x.q (angularLift x l) = (angMomGram m x.q).mulVec l := by
  funext p
  simp only [angularLift, map_sum, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, gram_column]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

private lemma adj_detects_axes {N d : ℕ}
    (hd : d = 2 ∨ d = 3) (q : Fin N → Fin d → ℂ)
    (haxes : ∀ a : Fin d, a.val < 2 →
      ∃ i j : Fin N, ∀ k, q i k - q j k = if k = a then 1 else 0)
    (l : BivectorIdx d → ℂ) (h : angMomAdjVec q l = 0) :
    l = 0 := by
  funext p
  obtain ⟨⟨a, b⟩, hab⟩ := p
  change a < b at hab
  obtain ⟨i, j, hij⟩ := haxes a (by omega)
  let p : BivectorIdx d := ⟨(a, b), hab⟩
  have he :
      (∑ t : BivectorIdx d, l t *
        ((if b = t.1.2 then q i t.1.1 - q j t.1.1 else 0) -
          (if b = t.1.1 then q i t.1.2 - q j t.1.2 else 0))) = 0 := by
    calc
      _ = angMomAdjVec q l i b - angMomAdjVec q l j b := by
        unfold angMomAdjVec
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> ring
      _ = 0 := by simp [h]
  simp only [hij] at he
  rw [Finset.sum_eq_single p] at he
  · simpa [p, ne_of_gt hab] using he
  · intro t _ htp
    have ht := t.2
    have hn : ¬ (t.1.1 = a ∧ b = t.1.2) := by
      rintro ⟨ha, hb⟩
      apply htp
      exact Subtype.ext (Prod.ext ha hb.symm)
    split_ifs <;> first | ring1 | omega
  · simp

private lemma gram_ne_of_real_axes {N d : ℕ}
    (hd : d = 2 ∨ d = 3) {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (x : CenteredPosSpace N d m)
    (hreal : ∀ i k, conj (x.q i k) = x.q i k)
    (haxes : ∀ a : Fin d, a.val < 2 →
      ∃ i j : Fin N, ∀ k, x.q i k - x.q j k = if k = a then 1 else 0) :
    (angMomGram m x.q).det ≠ 0 := by
  intro hdet
  have hex : ∃ l : BivectorIdx d → ℂ,
      l ≠ 0 ∧ (angMomGram m x.q).mulVec l = 0 := by
    rw [Matrix.exists_mulVec_eq_zero_iff]
    exact hdet
  obtain ⟨l, hl, hgl⟩ := hex
  have hk : angMomOp m x.q (angularLift x l) = 0 := by
    rw [angularLift_gram, hgl]
  have hp := angularLift_orthogonal x (angularLift x l) hk
    (fun p => conj (l p))
  have hc : ∀ i k,
      (angularLift x (fun p => conj (l p))).1 i k =
        conj ((angularLift x l).1 i k) := by
    intro i k
    rw [angularLift_apply, angularLift_apply]
    unfold angMomAdjVec
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, map_sub]
    congr 1
    split_ifs <;> simp [hreal]
  have hz := mass_conj_zero hm (angularLift x l).1
    (angularLift x (fun p => conj (l p))).1 hc hp
  apply hl
  apply adj_detects_axes hd x.q haxes l
  funext i k
  rw [← angularLift_apply, hz]

private def rawPosition {N d : ℕ} (i : Fin N) (k : Fin d) : ℕ :=
  if i.val ≤ 2 then (if k.val + 1 = i.val then 1 else 0) else i.val

private lemma rawPosition_injective {N d : ℕ} (hd : d = 2 ∨ d = 3) :
    Function.Injective (rawPosition (N := N) (d := d)) := by
  intro i j h
  have h₀ := congrFun h (⟨0, by omega⟩ : Fin d)
  have h₁ := congrFun h (⟨1, by omega⟩ : Fin d)
  simp only [rawPosition] at h₀ h₁
  apply Fin.ext
  split_ifs at h₀ h₁ <;> omega

/-- For all `N ≥ 3`, `d ∈ {2, 3}`, and positive masses `m`, there exists a centered real
    noncollinear configuration in `nondegPosSet m` (`det(B_q B_q^*) ≠ 0`) (§8). -/
theorem nondegPosSet_nonempty {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) :
    (nondegPosSet (N := N) (d := d) m).Nonempty := by
  classical
  let p : Fin N → Fin d → ℕ := rawPosition
  let a : Fin d → ℝ := fun k =>
    (∑ i, m i * (p i k : ℝ)) / (∑ i, m i)
  let u : Fin N → Fin d → ℝ := fun i k => (p i k : ℝ) - a k
  let s : Fin N → Fin N → ℝ := fun i j =>
    ∑ k, (u i k - u j k) ^ 2
  have hM : (∑ i, m i) ≠ 0 := by
    have hpos : 0 < ∑ i, m i :=
      Finset.sum_pos (fun i _ => hm i)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact hpos.ne'
  have hcm (k : Fin d) : ∑ i, m i * u i k = 0 := by
    simp only [u, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul]
    unfold a
    field_simp
    ring
  have hs (i j : Fin N) : 0 ≤ s i j :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hspos (i j : Fin N) (hij : i ≠ j) : 0 < s i j := by
    have hdif : ∃ k, u i k ≠ u j k := by
      by_contra! he
      apply hij
      apply rawPosition_injective hd
      funext k
      have hk := he k
      change (p i k : ℝ) - a k = (p j k : ℝ) - a k at hk
      have hc : (p i k : ℝ) = (p j k : ℝ) := by linarith
      exact_mod_cast hc
    obtain ⟨k, hk⟩ := hdif
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hk)⟩
  let x : CenteredPosSpace N d m :=
    { q := fun i k => (u i k : ℂ)
      r := fun i j => (Real.sqrt (s i j) : ℂ)
      r_diag := by
        intro i
        simp [s]
      r_symm := by
        intro i j
        have he : s i j = s j i := by
          unfold s
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [he]
      r_ne := by
        intro i j hij
        exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hspos i j hij)).ne'
      r_sq := by
        intro i j
        rw [← Complex.ofReal_pow, Real.sq_sqrt (hs i j)]
        simp [s, cdot, pow_two, Complex.ofReal_sum]
      cm_q := by
        intro k
        simpa [Complex.ofReal_sum] using
          congrArg (fun r : ℝ => (r : ℂ)) (hcm k) }
  refine ⟨x, gram_ne_of_real_axes hd hm x ?_ ?_⟩
  · intro i k
    change conj (u i k : ℂ) = (u i k : ℂ)
    simp
  · intro b hb
    let i : Fin N := ⟨b.val + 1, by omega⟩
    let j : Fin N := ⟨0, by omega⟩
    refine ⟨i, j, ?_⟩
    intro k
    have hi : p i k = if k = b then 1 else 0 := by
      have hle : b.val + 1 ≤ 2 := by omega
      simp [p, rawPosition, i, hle, Fin.ext_iff]
    have hj : p j k = 0 := by
      simp [p, rawPosition, j]
    change (u i k : ℂ) - (u j k : ℂ) = _
    simp only [u, hi, hj]
    split_ifs <;> push_cast <;> ring

private def centerMap {N : ℕ} (m : Fin N → ℝ) (d : ℕ) :
    (Fin N → Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) where
  toFun v k := ∑ i, (m i : ℂ) * v i k
  map_add' := by
    intro u v
    funext k
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a v
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private lemma centerMap_ker {N : ℕ} (m : Fin N → ℝ) (d : ℕ) :
    LinearMap.ker (centerMap m d) = centeredSubspace N d m := by
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · intro h k
    exact congrFun h k
  · intro h
    funext k
    exact h k

private lemma angular_ker_dim {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    (m : Fin N → ℝ) (q : Fin N → Fin d → ℂ) :
    3 ≤ Module.finrank ℂ (LinearMap.ker (angMomOp m q)) := by
  have h₁ := (centerMap m d).finrank_range_add_finrank_ker
  have h₂ := (LinearMap.range (centerMap m d)).finrank_le
  have h₃ := (angMomOp m q).finrank_range_add_finrank_ker
  have h₄ := (LinearMap.range (angMomOp m q)).finrank_le
  rw [centerMap_ker] at h₁
  have hdim : Module.finrank ℂ (Fin N → Fin d → ℂ) = N * d := by
    simp [Module.finrank_pi_fintype]
  rw [hdim] at h₁
  have hd₁ : Module.finrank ℂ (Fin d → ℂ) = d := by simp
  have hd₂ : Module.finrank ℂ (BivectorIdx d → ℂ) =
      Fintype.card (BivectorIdx d) := by simp
  rw [hd₁] at h₂
  rw [hd₂] at h₄
  rcases hd with rfl | rfl
  · have hc : Fintype.card (BivectorIdx 2) = 1 := by decide
    rw [hc] at h₄
    omega
  · have hc : Fintype.card (BivectorIdx 3) = 3 := by decide
    rw [hc] at h₄
    omega

private def restrictedB {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (W : Submodule ℂ E) :
    W →ₗ[ℂ] W →ₗ[ℂ] ℂ where
  toFun u := (B u.1).comp W.subtype
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    change B (u.1 + v.1) w.1 = B u.1 w.1 + B v.1 w.1
    rw [map_add, LinearMap.add_apply]
  map_smul' := by
    intro a u
    apply LinearMap.ext
    intro w
    change B (a • u.1) w.1 = a • B u.1 w.1
    rw [map_smul, LinearMap.smul_apply]

private lemma angular_ker_nondegenerate {N d : ℕ} {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (x : CenteredPosSpace N d m)
    (hx : x ∈ nondegPosSet m)
    (u : LinearMap.ker (angMomOp m x.q))
    (hu : ∀ v, restrictedB (massB m d) (LinearMap.ker (angMomOp m x.q)) u v = 0) :
    u = 0 := by
  have hdet : (angMomGram m x.q).det ≠ 0 := hx
  apply Subtype.ext
  change u.1 = 0
  apply massB_nondegenerate hm
  intro y
  let G := angMomGram m x.q
  let l := G⁻¹.mulVec (angMomOp m x.q y)
  have hG : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hdet)
  have hl : angMomOp m x.q (angularLift x l) = angMomOp m x.q y := by
    rw [angularLift_gram]
    change G.mulVec (G⁻¹.mulVec (angMomOp m x.q y)) = _
    rw [Matrix.mulVec_mulVec, hG, Matrix.one_mulVec]
  have hy : y - angularLift x l ∈ LinearMap.ker (angMomOp m x.q) := by
    rw [LinearMap.mem_ker, map_sub, hl, sub_self]
  have h := hu ⟨y - angularLift x l, hy⟩
  change massB m d u.1 (y - angularLift x l) = 0 at h
  rw [map_sub, angularLift_orthogonal x u.1 u.2 l, sub_zero] at h
  exact h

private lemma complex_square_root (z : ℂ) : ∃ a : ℂ, a ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [pow_two, ← Complex.exp_add,
      show Complex.log z / 2 + Complex.log z / 2 = Complex.log z by ring,
      Complex.exp_log hz]

private lemma orthogonal_anisotropic
    {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ)
    (hs : ∀ x y, B x y = B y x)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hdim : 3 ≤ Module.finrank ℂ E)
    (a b : E)
    (hproj : ∀ y, ∃ r s : ℂ,
      B a (y - r • a - s • b) = 0 ∧
      B b (y - r • a - s • b) = 0) :
    ∃ z, B a z = 0 ∧ B b z = 0 ∧ B z z ≠ 0 := by
  by_contra! hzero
  have hinj : Function.Injective ((B a).prod (B b)) := by
    intro x y hxy
    have hax : B a x = B a y := congrArg Prod.fst hxy
    have hbx : B b x = B b y := congrArg Prod.snd hxy
    let z := x - y
    have haz : B a z = 0 := by
      simp only [z, map_sub, hax, sub_self]
    have hbz : B b z = 0 := by
      simp only [z, map_sub, hbx, sub_self]
    have hza : B z a = 0 := (hs z a).trans haz
    have hzb : B z b = 0 := (hs z b).trans hbz
    have hzz := hzero z haz hbz
    apply sub_eq_zero.mp
    apply hn z
    intro w
    obtain ⟨r, s, hat, hbt⟩ := hproj w
    let t := w - r • a - s • b
    have htt : B t t = 0 := hzero t hat hbt
    have hat' : B a (z + t) = 0 := by
      rw [map_add, haz, show B a t = 0 from hat, add_zero]
    have hbt' : B b (z + t) = 0 := by
      rw [map_add, hbz, show B b t = 0 from hbt, add_zero]
    have hsum := hzero (z + t) hat' hbt'
    have hzt : B z t = 0 := by
      simp only [map_add, LinearMap.add_apply, hzz, htt, hs t z,
        zero_add, add_zero] at hsum
      linear_combination hsum / 2
    change B z (w - r • a - s • b) = 0 at hzt
    simpa only [map_sub, map_smul, hza, hzb, smul_zero, sub_zero] using hzt
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hc : Module.finrank ℂ (ℂ × ℂ) = 2 := by
    simp [Module.finrank_prod]
  rw [hc] at hle
  omega

private lemma isotropic_dual
    {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ)
    (hs : ∀ x y, B x y = B y x)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hdim : 3 ≤ Module.finrank ℂ E)
    (w : E) (hw : w ≠ 0) :
    ∃ u, B u u = 0 ∧ B w u = 1 := by
  by_cases hww : B w w = 0
  · have hex : ∃ z, B w z ≠ 0 := by
      by_contra! h
      exact hw (hn w h)
    obtain ⟨z, hz⟩ := hex
    let y := (B w z)⁻¹ • z
    have hwy : B w y = 1 := by
      simp only [y, map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
    have hyw : B y w = 1 := (hs y w).trans hwy
    refine ⟨y + (-(B y y / 2)) • w, ?_, ?_⟩
    · simp only [map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, hww, hwy, hyw]
      ring
    · simp only [map_add, map_smul, smul_eq_mul, hww, hwy]
      ring
  · have hproj : ∀ y, ∃ r s : ℂ,
        B w (y - r • w - s • (0 : E)) = 0 ∧
        B (0 : E) (y - r • w - s • (0 : E)) = 0 := by
      intro y
      refine ⟨B w y / B w w, 0, ?_, ?_⟩
      · simp only [smul_zero, sub_zero, map_sub, map_smul, smul_eq_mul,
          div_mul_cancel₀ _ hww, sub_self]
      · simp
    obtain ⟨t, hwt, _, htt⟩ :=
      orthogonal_anisotropic B hs hn hdim w 0 hproj
    have htw : B t w = 0 := (hs t w).trans hwt
    obtain ⟨r, hr⟩ := complex_square_root (-B w w / B t t)
    let y := w + r • t
    have hyy : B y y = 0 := by
      calc
        B y y = B w w + r ^ 2 * B t t := by
          simp only [y, map_add, LinearMap.add_apply, map_smul,
            LinearMap.smul_apply, smul_eq_mul, hwt, htw]
          ring
        _ = 0 := by
          rw [hr, div_mul_cancel₀ _ htt]
          ring
    have hwy : B w y = B w w := by
      simp [y, hwt]
    refine ⟨(B w w)⁻¹ • y, ?_, ?_⟩
    · simp only [map_smul, LinearMap.smul_apply, hyy, smul_zero]
    · rw [map_smul, smul_eq_mul, hwy, inv_mul_cancel₀ hww]

private lemma complex_space_preconnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsPreconnected (Set.univ : Set E) := by
  intro U V hU hV hcov hu hv
  obtain ⟨x, _, hx⟩ := hu
  obtain ⟨y, _, hy⟩ := hv
  let f : ℂ → E := fun t => x + t • (y - x)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hc : IsPreconnected (f '' Set.univ) :=
    isPreconnected_univ.image f hf.continuousOn
  have hx' : x ∈ f '' Set.univ := by
    exact ⟨0, Set.mem_univ _, by simp [f]⟩
  have hy' : y ∈ f '' Set.univ := by
    exact ⟨1, Set.mem_univ _, by simp [f]⟩
  obtain ⟨z, _, hz⟩ := hc U V hU hV
    (fun _ _ => hcov (Set.mem_univ _)) ⟨x, hx', hx⟩ ⟨y, hy', hy⟩
  exact ⟨z, Set.mem_univ _, hz⟩

private lemma preconnected_attach
    {E : Type*} [TopologicalSpace E] {S A : Set E}
    (ha : IsPreconnected A) (has : A ⊆ S)
    (hattach : ∀ x ∈ S, ∃ T : Set E,
      IsPreconnected T ∧ T ⊆ S ∧ x ∈ T ∧ (T ∩ A).Nonempty) :
    IsPreconnected S := by
  intro U V hU hV hcov hu hv
  by_contra hno
  have hit (P Q : Set E) (hp : IsOpen P) (hq : IsOpen Q)
      (hc : S ⊆ P ∪ Q) (hne : (S ∩ P).Nonempty)
      (hem : ¬ (S ∩ (P ∩ Q)).Nonempty) :
      (A ∩ P).Nonempty := by
    obtain ⟨x, hxs, hxp⟩ := hne
    obtain ⟨T, ht, hts, hxt, z, hzt, hza⟩ := hattach x hxs
    rcases hc (hts hzt) with hzp | hzq
    · exact ⟨z, hza, hzp⟩
    · obtain ⟨w, hwt, hw⟩ :=
        ht P Q hp hq (fun _ h => hc (hts h)) ⟨x, hxt, hxp⟩ ⟨z, hzt, hzq⟩
      exact (hem ⟨w, hts hwt, hw⟩).elim
  have hau := hit U V hU hV hcov hu hno
  have hav : (A ∩ V).Nonempty := by
    apply hit V U hV hU _ hv
    · rintro ⟨x, hx, hxv, hxu⟩
      exact hno ⟨x, hx, hxu, hxv⟩
    · intro x hx
      rcases hcov hx with h | h
      · exact Or.inr h
      · exact Or.inl h
  obtain ⟨z, hza, hz⟩ :=
    ha U V hU hV (fun _ h => hcov (has h)) hau hav
  exact hno ⟨z, has hza, hz⟩

private def quadricSet {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (C : ℂ) : Set E :=
  {z | z ≠ 0 ∧ B z z = C}

private def quadricPatch {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (C : ℂ) (u : E) : Set E :=
  {z | B u z ≠ 0 ∧ B z z = C}

private lemma quadricPatch_subset
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (C : ℂ) (u : E) :
    quadricPatch B C u ⊆ quadricSet B C := by
  intro z hz
  refine ⟨?_, hz.2⟩
  intro he
  exact hz.1 (by rw [he, map_zero])

private lemma quadricPatch_preconnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ)
    (hs : ∀ x y, B x y = B y x)
    (hc : Continuous (fun z => B z z))
    (C : ℂ) (u v : E) (hu : B u u = 0) (huv : B u v = 1) :
    IsPreconnected (quadricPatch B C u) := by
  let F : ℂ × E → E := fun p =>
    p.2 + (Complex.exp p.1 - B u p.2) • v
  let G : ℂ × E → E := fun p =>
    F p + ((C - B (F p) (F p)) / (2 * Complex.exp p.1)) • u
  have hlin : Continuous (fun z => B u z) :=
    (B u).continuous_of_finiteDimensional
  have hf : Continuous F := by
    exact continuous_snd.add
      (((Complex.continuous_exp.comp continuous_fst).sub
        (hlin.comp continuous_snd)).smul continuous_const)
  have hden (p : ℂ × E) : 2 * Complex.exp p.1 ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hg : Continuous G := by
    exact hf.add (((continuous_const.sub (hc.comp hf)).div
      (continuous_const.mul (Complex.continuous_exp.comp continuous_fst))
      hden).smul continuous_const)
  have huf (p : ℂ × E) : B u (F p) = Complex.exp p.1 := by
    simp only [F, map_add, map_smul, smul_eq_mul, huv]
    ring
  have hfu (p : ℂ × E) : B (F p) u = Complex.exp p.1 :=
    (hs (F p) u).trans (huf p)
  have him : G '' Set.univ = quadricPatch B C u := by
    apply Set.Subset.antisymm
    · rintro _ ⟨p, _, rfl⟩
      constructor
      · simp only [G, map_add, map_smul, smul_eq_mul, hu, mul_zero,
          add_zero, huf]
        exact Complex.exp_ne_zero _
      · let a := (C - B (F p) (F p)) / (2 * Complex.exp p.1)
        calc
          B (G p) (G p) = B (F p) (F p) + a * (2 * Complex.exp p.1) := by
            change B (F p + a • u) (F p + a • u) = _
            simp only [map_add, LinearMap.add_apply, map_smul,
              LinearMap.smul_apply, smul_eq_mul, hu, huf, hfu]
            ring
          _ = C := by
            unfold a
            rw [div_mul_cancel₀ _ (hden p)]
            ring
    · intro z hz
      have hz₁ : B u z ≠ 0 := hz.1
      have hz₂ : B z z = C := hz.2
      let p : ℂ × E := (Complex.log (B u z), z)
      have hfp : F p = z := by
        simp [F, p, Complex.exp_log hz₁]
      refine ⟨p, Set.mem_univ _, ?_⟩
      simp [G, hfp, hz₂]
  rw [← him]
  exact complex_space_preconnected.image G hg.continuousOn

private lemma quadric_nonempty_preconnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    (B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ)
    (hs : ∀ x y, B x y = B y x)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hdim : 3 ≤ Module.finrank ℂ E)
    (hc : Continuous (fun z => B z z))
    (C : ℂ) :
    (quadricSet B C).Nonempty ∧ IsPreconnected (quadricSet B C) := by
  obtain ⟨w, _, _, hww⟩ :=
    orthogonal_anisotropic B hs hn hdim 0 0
      (fun y => ⟨0, 0, by simp⟩)
  have hw : w ≠ 0 := by
    intro h
    exact hww (by simp [h])
  obtain ⟨u, huu, hwu⟩ := isotropic_dual B hs hn hdim w hw
  have hu : u ≠ 0 := by
    intro h
    simp [h] at hwu
  obtain ⟨v, hvv, huv⟩ := isotropic_dual B hs hn hdim u hu
  have hvu : B v u = 1 := (hs v u).trans huv
  let A := quadricPatch B C u
  let D := quadricPatch B C v
  let S := quadricSet B C
  have ha : IsPreconnected A :=
    quadricPatch_preconnected B hs hc C u v huu huv
  have hd : IsPreconnected D :=
    quadricPatch_preconnected B hs hc C v u hvv hvu
  have has : A ⊆ S := quadricPatch_subset B C u
  have hds : D ⊆ S := quadricPatch_subset B C v
  have hproj : ∀ y, ∃ r s : ℂ,
      B u (y - r • u - s • v) = 0 ∧
      B v (y - r • u - s • v) = 0 := by
    intro y
    refine ⟨B v y, B u y, ?_, ?_⟩
    · simp only [map_sub, map_smul, smul_eq_mul, huu, huv]
      ring
    · simp only [map_sub, map_smul, smul_eq_mul, hvu, hvv]
      ring
  have hchoice : ∃ t, B u t = 0 ∧ B v t = 0 ∧ B t t ≠ C := by
    by_cases hC : C = 0
    · rw [hC]
      exact orthogonal_anisotropic B hs hn hdim u v hproj
    · exact ⟨0, by simp, by simp, by simpa using Ne.symm hC⟩
  obtain ⟨t, hut, hvt, htt⟩ := hchoice
  have htu : B t u = 0 := (hs t u).trans hut
  have htv : B t v = 0 := (hs t v).trans hvt
  let a := (C - B t t) / 2
  have ha₀ : a ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (Ne.symm htt)) (by norm_num)
  let z := v + t + a • u
  have huz : B u z = 1 := by
    simp [z, huv, hut, huu]
  have hvz : B v z = a := by
    simp [z, hvv, hvt, hvu]
  have hzz : B z z = C := by
    simp only [z, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, huu, hvv, huv, hvu,
      hut, htu, hvt, htv, a]
    ring
  have hza : z ∈ A := ⟨by rw [huz]; exact one_ne_zero, hzz⟩
  have hzd : z ∈ D := ⟨by rw [hvz]; exact ha₀, hzz⟩
  refine ⟨⟨z, has hza⟩, ?_⟩
  apply preconnected_attach ha has
  intro y hy
  by_cases huy : B u y = 0
  · by_cases hvy : B v y = 0
    · let f : ℂ → E := fun r => y + r • v
      have hf : Continuous f := by
        unfold f
        fun_prop
      have hfconn : IsPreconnected (f '' Set.univ) :=
        isPreconnected_univ.image f hf.continuousOn
      have huf (r : ℂ) : B u (f r) = r := by
        simp [f, huy, huv]
      have hy₀ : y ≠ 0 := hy.1
      have hyy : B y y = C := hy.2
      have hyv : B y v = 0 := (hs y v).trans hvy
      have hff (r : ℂ) : B (f r) (f r) = C := by
        simp only [f, map_add, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul, hyy, hyv, hvy, hvv]
        ring
      refine ⟨f '' Set.univ, hfconn, ?_, ?_, ?_⟩
      · rintro _ ⟨r, _, rfl⟩
        refine ⟨?_, hff r⟩
        intro he
        have hr : r = 0 := by
          rw [← huf r, he, map_zero]
        exact hy₀ (by simpa [f, hr] using he)
      · exact ⟨0, Set.mem_univ _, by simp [f]⟩
      · refine ⟨f 1, ⟨1, Set.mem_univ _, rfl⟩, ?_⟩
        exact ⟨by rw [huf]; exact one_ne_zero, hff 1⟩
    · exact ⟨D, hd, hds, ⟨hvy, hy.2⟩, ⟨z, hzd, hza⟩⟩
  · exact ⟨A, ha, has, ⟨huy, hy.2⟩, ⟨z, hza, hza⟩⟩

/-- For every `x ∈ nondegPosSet m` and every `c : ℂ` (including `c = 0`), the punctured
    nondegenerate complex quadric velocity fiber `{w ∈ ker B_q \ {0} | (1/2) ⟨w, w⟩_m = c}`
    has `dim(ker B_q) = d(N - 1) - C(d, 2) ≥ 3` and is nonempty and connected (§8). -/
theorem puncturedQuadricFiber_nonempty_and_connected {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (x : CenteredPosSpace N d m) (hx : x ∈ nondegPosSet m) (c : ℂ) :
    (puncturedQuadricFiber m x.q c).Nonempty ∧
      IsPreconnected (puncturedQuadricFiber m x.q c) := by
  let W := LinearMap.ker (angMomOp m x.q)
  let B := restrictedB (massB m d) W
  have hs : ∀ u v : W, B u v = B v u :=
    fun u v => massB_symm u.1 v.1
  have hn : ∀ u : W, (∀ v, B u v = 0) → u = 0 :=
    angular_ker_nondegenerate hm x hx
  have hdim : 3 ≤ Module.finrank ℂ W := angular_ker_dim hN hd m x.q
  have hc : Continuous (fun u : W => B u u) := by
    have hsum_cont : ∀ {ι : Type} [DecidableEq ι]
        (s : Finset ι) (f : ι → W → ℂ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun a => ∑ i ∈ s, f i a) := by
      intro ι _ s
      refine Finset.induction_on s (fun _ _ => by simpa using continuous_const) ?_
      intro a s ha ih f hf
      have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
        ih f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have h12 : Continuous (fun x => f a x + ∑ i ∈ s, f i x) := Continuous.add h1 h2
      exact h12.congr (fun x => (Finset.sum_insert (f := fun i => f i x) ha).symm)
    change Continuous (fun u : W => complexMassForm m u.1.1 u.1.1)
    unfold complexMassForm cdot
    refine hsum_cont Finset.univ (fun i (u : W) => (m i : ℂ) * ∑ k : Fin d, u.1.1 i k * u.1.1 i k)
      fun i _ => ?_
    have hinner : Continuous (fun u : W => ∑ k : Fin d, u.1.1 i k * u.1.1 i k) := by
      refine hsum_cont Finset.univ (fun k (u : W) => u.1.1 i k * u.1.1 i k) fun k _ => ?_
      have hcoord : Continuous (fun u : W => u.1.1 i k) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k).comp
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => Fin d → ℂ) i).comp
            ((centeredSubspace N d m).subtypeL.comp W.subtypeL))).continuous
      exact hcoord.mul hcoord
    exact Continuous.mul continuous_const hinner
  obtain ⟨hne, hconn⟩ :=
    quadric_nonempty_preconnected (E := W) B hs hn hdim hc (2 * c)
  have him :
      W.subtype '' quadricSet B (2 * c) = puncturedQuadricFiber m x.q c := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      have h₁ : u ≠ 0 := hu.1
      have h₂ : complexMassForm m u.1.1 u.1.1 = 2 * c := hu.2
      refine ⟨?_, u.2, ?_⟩
      · intro h
        apply h₁
        exact Subtype.ext h
      · change (1 / 2 : ℂ) * complexMassForm m u.1.1 u.1.1 = c
        rw [h₂]
        ring
    · intro u hu
      obtain ⟨hu₀, huk, huq⟩ := hu
      let w : W := ⟨u, huk⟩
      refine ⟨w, ⟨?_, ?_⟩, rfl⟩
      · intro hw
        apply hu₀
        exact congrArg Subtype.val hw
      · change complexMassForm m u.1 u.1 = 2 * c
        linear_combination 2 * huq
  rw [← him]
  refine ⟨hne.image W.subtype, hconn.image W.subtype ?_⟩
  exact W.subtypeL.continuous.continuousOn

/-- Open surjective map with connected fibers onto a connected base has connected total space (§8). -/
theorem isPreconnected_of_isOpenMap_connected_fibers {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B]
    {f : E → B} {S : Set E} {T : Set B}
    (hT : IsPreconnected T) (hsub : ∀ x ∈ S, f x ∈ T)
    (hsurj : ∀ y ∈ T, (S ∩ f ⁻¹' {y}).Nonempty)
    (hfiber : ∀ y ∈ T, IsPreconnected (S ∩ f ⁻¹' {y}))
    (hopen : ∀ U : Set E, IsOpen U → IsOpen (f '' (S ∩ U))) :
    IsPreconnected S := by
  intro U V hU hV hcov hu hv
  obtain ⟨u, hus, huu⟩ := hu
  obtain ⟨v, hvs, hvv⟩ := hv
  have hcov' : T ⊆ f '' (S ∩ U) ∪ f '' (S ∩ V) := by
    intro y hy
    obtain ⟨x, hxs, hxy⟩ := hsurj y hy
    have he : f x = y := hxy
    rcases hcov hxs with hx | hx
    · exact Or.inl ⟨x, ⟨hxs, hx⟩, he⟩
    · exact Or.inr ⟨x, ⟨hxs, hx⟩, he⟩
  have hu' : (T ∩ f '' (S ∩ U)).Nonempty :=
    ⟨f u, hsub u hus, u, ⟨hus, huu⟩, rfl⟩
  have hv' : (T ∩ f '' (S ∩ V)).Nonempty :=
    ⟨f v, hsub v hvs, v, ⟨hvs, hvv⟩, rfl⟩
  obtain ⟨y, hyt, hyu, hyv⟩ :=
    hT _ _ (hopen U hU) (hopen V hV) hcov' hu' hv'
  obtain ⟨a, ⟨has, hau⟩, hay⟩ := hyu
  obtain ⟨b, ⟨hbs, hbv⟩, hby⟩ := hyv
  obtain ⟨z, hz, hzuv⟩ :=
    hfiber y hyt U V hU hV
      (fun _ h => hcov h.1)
      ⟨a, ⟨has, hay⟩, hau⟩
      ⟨b, ⟨hbs, hby⟩, hbv⟩
  exact ⟨z, hz.1, hzuv⟩

/-- Existence of an isotropic dual vector `u ∈ ker B_q` (`⟨u, u⟩_m = 0`, `⟨w₀, u⟩_m = 1`) for
    every nonzero `w₀ ∈ ker B_q` at a nondegenerate position `x ∈ nondegPosSet m` (§8).
    This gives the explicit polynomial section
    `w(E) = w₀ + (E - H(q, v_ℓ(q)) - (1/2) ⟨w₀, w₀⟩_m) u` proving rationality descent. -/
theorem exists_isotropic_dual_in_ker {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (x : CenteredPosSpace N d m) (hx : x ∈ nondegPosSet m)
    (w₀ : centeredSubspace N d m) (hw₀ : w₀ ≠ 0) (hker : angMomOp m x.q w₀ = 0) :
    ∃ u : centeredSubspace N d m,
      angMomOp m x.q u = 0 ∧
      complexMassForm m u.1 u.1 = 0 ∧
      complexMassForm m w₀.1 u.1 = 1 := by
  let W := LinearMap.ker (angMomOp m x.q)
  let B := restrictedB (massB m d) W
  let w : W := ⟨w₀, hker⟩
  have hw : w ≠ 0 := by
    intro h
    exact hw₀ (congrArg Subtype.val h)
  have hs : ∀ u v : W, B u v = B v u :=
    fun u v => massB_symm u.1 v.1
  have hn : ∀ u : W, (∀ v, B u v = 0) → u = 0 :=
    angular_ker_nondegenerate hm x hx
  have hdim : 3 ≤ Module.finrank ℂ W := angular_ker_dim hN hd m x.q
  obtain ⟨u, huu, hwu⟩ := isotropic_dual B hs hn hdim w hw
  exact ⟨u.1, u.2, huu, hwu⟩

/-- Verification of the explicit polynomial section identity (§8): if `u ∈ ker B_q` is isotropic
    with `⟨w₀, u⟩_m = 1`, then `w(Δ) = w₀ + (Δ - (1/2) ⟨w₀, w₀⟩_m) u` stays in `ker B_q`,
    satisfies `⟨w(Δ), u⟩_m = 1` (hence `w(Δ) ≠ 0`), and `(1/2) ⟨w(Δ), w(Δ)⟩_m = Δ`. -/
theorem isotropic_polynomial_section_identity {N d : ℕ} {m : Fin N → ℝ}
    {q : Fin N → Fin d → ℂ} {w₀ u : centeredSubspace N d m}
    (hw₀_ker : angMomOp m q w₀ = 0) (hu_ker : angMomOp m q u = 0)
    (hu_iso : complexMassForm m u.1 u.1 = 0) (hpair : complexMassForm m w₀.1 u.1 = 1)
    (Δ : ℂ) :
    let w : centeredSubspace N d m :=
      w₀ + (Δ - (1 / 2 : ℂ) * complexMassForm m w₀.1 w₀.1) • u
    angMomOp m q w = 0 ∧
    complexMassForm m w.1 u.1 = 1 ∧
    w ≠ 0 ∧
    (1 / 2 : ℂ) * complexMassForm m w.1 w.1 = Δ := by
  intro w
  let a := Δ - (1 / 2 : ℂ) * massB m d w₀ w₀
  have hw : w = w₀ + a • u := rfl
  have huu : massB m d u u = 0 := hu_iso
  have hwu : massB m d w₀ u = 1 := hpair
  have huw : massB m d u w₀ = 1 := (massB_symm u w₀).trans hwu
  have hpair' : massB m d w u = 1 := by
    rw [hw, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, huu, hwu, smul_zero, add_zero]
  refine ⟨?_, hpair', ?_, ?_⟩
  · rw [hw, map_add, map_smul, hw₀_ker, hu_ker, smul_zero, add_zero]
  · intro hz
    rw [hz, map_zero, LinearMap.zero_apply] at hpair'
    exact zero_ne_one hpair'
  · change (1 / 2 : ℂ) * massB m d w w = Δ
    rw [hw]
    simp only [map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, huu, hwu, huw, a]
    ring

private lemma weighted_shift_product {N : ℕ} (m : Fin N → ℝ)
    (u v : Fin N → ℂ) (a b : ℂ) :
    (∑ i, (m i : ℂ) * ((u i - a) * (v i - b))) =
      (∑ i, (m i : ℂ) * (u i * v i)) -
      (∑ i, (m i : ℂ) * u i) * b -
      (∑ i, (m i : ℂ) * v i) * a +
      (∑ i, (m i : ℂ)) * (a * b) := by
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma weighted_cdot_swap {N d : ℕ} (m : Fin N → ℝ)
    (v : Fin N → Fin d → ℂ) :
    (∑ i, (m i : ℂ) * cdot (v i) (v i)) =
      ∑ k, ∑ i, (m i : ℂ) * (v i k * v i k) := by
  simp only [cdot, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma weighted_wedge_split {N d : ℕ} (m : Fin N → ℝ)
    (q v : Fin N → Fin d → ℂ) (a b : Fin d) :
    (∑ i, (m i : ℂ) * wedgeComp (q i) (v i) a b) =
      (∑ i, (m i : ℂ) * (q i a * v i b)) -
      (∑ i, (m i : ℂ) * (q i b * v i a)) := by
  simp only [wedgeComp, mul_sub, Finset.sum_sub_distrib]

/-- Polynomial base change between relative and full classical integrals (§8):
    `H_full = H_rel + (𝒫 · 𝒫)/(2 M₀)` and `L_full = L_rel + A ∧ 𝒫` form a polynomial
    bijection on `FullBase d` with explicit polynomial inverse. -/
theorem full_frame_polynomial_base_change {N d : ℕ} {m : Fin N → ℝ} (hM : totalMass m ≠ 0)
    (τ : ℂ) (x : FullPhaseSpace N d) :
    let M0 : ℂ := (totalMass m : ℂ)
    let P := totalMomentum m x
    let A := centerAtZero m τ x
    let qRel : Fin N → Fin d → ℂ := fun i k => x.q i k - (A k + τ * P k / M0)
    let vRel : Fin N → Fin d → ℂ := fun i k => x.v i k - P k / M0
    (∀ k : Fin d, ∑ i : Fin N, (m i : ℂ) * qRel i k = 0) ∧
    (∀ k : Fin d, ∑ i : Fin N, (m i : ℂ) * vRel i k = 0) ∧
    ((1 / 2 : ℂ) * (∑ i : Fin N, (m i : ℂ) * cdot (x.v i) (x.v i)) =
      (1 / 2 : ℂ) * (∑ i : Fin N, (m i : ℂ) * cdot (vRel i) (vRel i)) +
        cdot P P / (2 * M0)) ∧
    (∀ p : BivectorIdx d,
      angMomL m x p =
        (∑ i : Fin N, (m i : ℂ) * wedgeComp (qRel i) (vRel i) p.1.1 p.1.2) +
          wedgeComp A P p.1.1 p.1.2) := by
  intro M0 P A qRel vRel
  have hM₀ : M0 ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  have hsum : (∑ i, (m i : ℂ)) = M0 := by
    simp [M0, totalMass, Complex.ofReal_sum]
  have hP (k : Fin d) : (∑ i, (m i : ℂ) * x.v i k) = P k := rfl
  have hQ (k : Fin d) :
      (∑ i, (m i : ℂ) * x.q i k) = M0 * (A k + τ * P k / M0) := by
    have hA : A k = M0⁻¹ * (∑ i, (m i : ℂ) * x.q i k) - τ * P k / M0 :=
      rfl
    rw [hA, sub_add_cancel]
    field_simp
  have hvprod (k : Fin d) :
      (∑ i, (m i : ℂ) * (vRel i k * vRel i k)) =
        (∑ i, (m i : ℂ) * (x.v i k * x.v i k)) -
          P k * (P k / M0) - P k * (P k / M0) +
          M0 * (P k / M0 * (P k / M0)) := by
    have h := weighted_shift_product m (fun i => x.v i k)
      (fun i => x.v i k) (P k / M0) (P k / M0)
    rw [hP, hsum] at h
    exact h
  have hqvprod (a b : Fin d) :
      (∑ i, (m i : ℂ) * (qRel i a * vRel i b)) =
        (∑ i, (m i : ℂ) * (x.q i a * x.v i b)) -
          (A a + τ * P a / M0) * P b := by
    have h := weighted_shift_product m (fun i => x.q i a)
      (fun i => x.v i b) (A a + τ * P a / M0) (P b / M0)
    rw [hQ, hP, hsum] at h
    calc
      _ = _ := h
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    change (∑ i, (m i : ℂ) * (x.q i k - (A k + τ * P k / M0))) = 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hsum, hQ, sub_self]
  · intro k
    change (∑ i, (m i : ℂ) * (x.v i k - P k / M0)) = 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hsum, hP]
    field_simp
    ring
  · rw [weighted_cdot_swap m x.v, weighted_cdot_swap m vRel]
    unfold cdot
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hvprod]
    field_simp
    ring
  · intro p
    unfold angMomL
    rw [weighted_wedge_split m x.q x.v,
      weighted_wedge_split m qRel vRel, hqvprod, hqvprod]
    unfold wedgeComp
    ring

/-! ### Pure-Mathlib Clopen Identity Theorem, Rationality Descent, and Full-Frame Base Change -/

private lemma continuous_sum_complex {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h12 : Continuous (fun x => f a x + ∑ i ∈ s, f i x) := Continuous.add h1 h2
    exact h12.congr (fun x => (Finset.sum_insert (f := fun i => f i x) ha).symm)

private lemma fullPhaseSpace_ext {N d : ℕ} {x y : FullPhaseSpace N d}
    (hq : x.q = y.q) (hv : x.v = y.v) (hr : x.r = y.r) : x = y := by
  cases x; cases y; cases hq; cases hv; cases hr; rfl

private lemma centeredPhaseSpace_ext {N d : ℕ} {m : Fin N → ℝ}
    {x y : CenteredPhaseSpace N d m}
    (hq : x.q = y.q) (hv : x.v = y.v) (hr : x.r = y.r) : x = y := by
  cases x with | mk xf _ _ =>
  cases y with | mk yf _ _ =>
  have hxy : xf = yf := fullPhaseSpace_ext hq hv hr
  cases hxy; rfl

private lemma centeredPosSpace_ext {N d : ℕ} {m : Fin N → ℝ}
    {x y : CenteredPosSpace N d m}
    (hq : x.q = y.q) (hr : x.r = y.r) : x = y := by
  cases x; cases y; cases hq; cases hr; rfl

private lemma analyticOnNhd_mvPolynomial_eval {B ι : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (coords : ι → B → ℂ) (hcoords : ∀ i, AnalyticOnNhd ℂ (coords i) Set.univ)
    (P : MvPolynomial ι ℂ) :
    AnalyticOnNhd ℂ (fun b => MvPolynomial.eval (fun i => coords i b) P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.eval_C] using
      (analyticOnNhd_const (𝕜 := ℂ) (v := a) (s := (Set.univ : Set B)))
  | add p q hp hq =>
    intro b hb
    exact ((hp b hb).add (hq b hb)).congr (Filter.Eventually.of_forall fun x => by
      simp [MvPolynomial.eval_add])
  | mul_X p i hp =>
    intro b hb
    exact ((hp b hb).mul (hcoords i b hb)).congr (Filter.Eventually.of_forall fun x => by
      simp [MvPolynomial.eval_mul, MvPolynomial.eval_X])

private lemma analyticOnNhd_evalCenteredBasePoly {d : ℕ}
    (P : MvPolynomial (Option (BivectorIdx d)) ℂ) :
    AnalyticOnNhd ℂ (evalCenteredBasePoly P) Set.univ := by
  refine analyticOnNhd_mvPolynomial_eval
    (fun idx (b : CenteredBase d) => match idx with | none => b.1 | some p => b.2 p) ?_ P
  intro idx
  cases idx with
  | none =>
    exact (ContinuousLinearMap.fst ℂ ℂ (BivectorIdx d → ℂ)).analyticOnNhd Set.univ
  | some p =>
    exact ((ContinuousLinearMap.proj (R := ℂ) p).comp
      (ContinuousLinearMap.snd ℂ ℂ (BivectorIdx d → ℂ))).analyticOnNhd Set.univ

private lemma analyticOnNhd_evalFullBasePoly {d : ℕ}
    (P : MvPolynomial (FullBaseIdx d) ℂ) :
    AnalyticOnNhd ℂ (evalFullBasePoly P) Set.univ := by
  refine analyticOnNhd_mvPolynomial_eval
    (fun idx (b : FullBase d) => match idx with
      | none => b.1
      | some (Sum.inl p) => b.2.1 p
      | some (Sum.inr (Sum.inl k)) => b.2.2.1 k
      | some (Sum.inr (Sum.inr k)) => b.2.2.2 k) ?_ P
  intro idx
  cases idx with
  | none =>
    exact (ContinuousLinearMap.fst ℂ ℂ
      ((BivectorIdx d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))).analyticOnNhd Set.univ
  | some s =>
    cases s with
    | inl p =>
      exact ((ContinuousLinearMap.proj (R := ℂ) p).comp
        ((ContinuousLinearMap.fst ℂ (BivectorIdx d → ℂ)
          ((Fin d → ℂ) × (Fin d → ℂ))).comp
          (ContinuousLinearMap.snd ℂ ℂ
            ((BivectorIdx d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))))).analyticOnNhd Set.univ
    | inr t =>
      cases t with
      | inl k =>
        exact ((ContinuousLinearMap.proj (R := ℂ) k).comp
          ((ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ)).comp
            ((ContinuousLinearMap.snd ℂ (BivectorIdx d → ℂ)
              ((Fin d → ℂ) × (Fin d → ℂ))).comp
              (ContinuousLinearMap.snd ℂ ℂ
                ((BivectorIdx d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)))))).analyticOnNhd Set.univ
      | inr k =>
        exact ((ContinuousLinearMap.proj (R := ℂ) k).comp
          ((ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin d → ℂ)).comp
            ((ContinuousLinearMap.snd ℂ (BivectorIdx d → ℂ)
              ((Fin d → ℂ) × (Fin d → ℂ))).comp
              (ContinuousLinearMap.snd ℂ ℂ
                ((BivectorIdx d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)))))).analyticOnNhd Set.univ

/-- Pure-Mathlib clopen identity continuation on any connected complex normed space `B`:
    if `G.val b * q b = p b` holds on `U ∩ G.reg` for a nonempty open set `U`, with `p, q`
    entire analytic, then `G.val b * q b = p b` holds on all of `G.reg`. -/
private lemma baseMeroFun_mul_eq_of_open {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (G : BaseMeroFun B) {p q : B → ℂ}
    (hp : AnalyticOnNhd ℂ p Set.univ) (hq : AnalyticOnNhd ℂ q Set.univ)
    {U : Set B} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (heq : ∀ b ∈ U, b ∈ G.reg → G.val b * q b = p b) :
    ∀ b ∈ G.reg, G.val b * q b = p b := by
  let S : Set B := {b₀ | ∃ W : Set B, IsOpen W ∧ b₀ ∈ W ∧ ∀ b ∈ W, b ∈ G.reg → G.val b * q b = p b}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro b₀ ⟨W, hW_open, hb₀W, hW⟩
    exact Filter.mem_of_superset (hW_open.mem_nhds hb₀W) (fun b hb => ⟨W, hW_open, hb, hW⟩)
  have hS_ne : S.Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hU_ne
    exact ⟨b₀, U, hU_open, hb₀, heq⟩
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro b₀ hb₀
    obtain ⟨V, f, g, hV_open, hV_conn, hb₀V, hf, hg, ⟨b₁, hb₁V, hgb₁⟩, hquot⟩ := G.local_quot b₀
    obtain ⟨b₂, hb₂V, W, hW_open, hb₂W, hW⟩ :=
      mem_closure_iff.mp hb₀ V hV_open hb₀V
    have hgnz_in_VW : ∃ b₃ ∈ V ∩ W, g b₃ ≠ 0 := by
      by_contra hcontra
      push Not at hcontra
      have hge : g =ᶠ[nhds b₂] 0 := by
        filter_upwards [(hV_open.inter hW_open).mem_nhds ⟨hb₂V, hb₂W⟩] with b hb
        exact hcontra b hb
      have hg0 : Set.EqOn g 0 V := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hV_conn hb₂V hge
      exact hgb₁ (hg0 hb₁V)
    obtain ⟨b₃, ⟨hb₃V, hb₃W⟩, hgb₃⟩ := hgnz_in_VW
    have hg_cont : ContinuousAt g b₃ := (hg b₃ hb₃V).continuousAt
    have hV_nhds : V ∈ nhds b₃ := hV_open.mem_nhds hb₃V
    have hW_nhds : W ∈ nhds b₃ := hW_open.mem_nhds hb₃W
    have hnz_nhds : {b | g b ≠ 0} ∈ nhds b₃ :=
      hg_cont.eventually_ne hgb₃
    let hfun : B → ℂ := fun b => f b * q b - p b * g b
    have hh_an : AnalyticOnNhd ℂ hfun V :=
      (hf.mul (hq.mono (Set.subset_univ _))).sub ((hp.mono (Set.subset_univ _)).mul hg)
    have hh_ev : hfun =ᶠ[nhds b₃] 0 := by
      filter_upwards [hV_nhds, hW_nhds, hnz_nhds] with b hbV hbW hgb
      obtain ⟨hb_reg, hval⟩ := hquot b hbV hgb
      have hmul := hW b hbW hb_reg
      rw [hval] at hmul
      dsimp only [hfun, Pi.zero_apply]
      have h1 : f b * q b = p b * g b := by
        calc
          f b * q b = (f b / g b * q b) * g b := by field_simp [hgb]
          _ = p b * g b := by rw [hmul]
      exact sub_eq_zero.mpr h1
    have hh0 : Set.EqOn hfun 0 V :=
      hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hV_conn hb₃V hh_ev
    refine ⟨V, hV_open, hb₀V, fun b hbV hb_reg => ?_⟩
    have hdiff_cont : ContinuousAt (fun x => G.val x * q x - p x) b := by
      have hG_cont : ContinuousAt G.val b := (G.holo_on_reg b hb_reg).continuousAt
      have hq_cont : ContinuousAt q b := (hq b (Set.mem_univ _)).continuousAt
      have hp_cont : ContinuousAt p b := (hp b (Set.mem_univ _)).continuousAt
      exact (hG_cont.mul hq_cont).sub hp_cont
    have hb_mem_clos : b ∈ closure {x ∈ V | g x ≠ 0} := by
      rw [mem_closure_iff]
      intro O hO hbO
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hge : g =ᶠ[nhds b] 0 := by
        filter_upwards [(hO.inter hV_open).mem_nhds ⟨hbO, hbV⟩] with x hx
        by_contra hgx
        have : x ∈ O ∩ {y ∈ V | g y ≠ 0} := ⟨hx.1, hx.2, hgx⟩
        rw [hempty] at this
        exact this
      have hg0 : Set.EqOn g 0 V := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hV_conn hbV hge
      exact hgb₁ (hg0 hb₁V)
    have hzero_on : ∀ x ∈ {y ∈ V | g y ≠ 0}, G.val x * q x - p x = 0 := by
      intro x ⟨hxV, hgx⟩
      obtain ⟨_, hval⟩ := hquot x hxV hgx
      have hhx : f x * q x - p x * g x = 0 := hh0 hxV
      rw [hval]
      have h1 : f x * q x = p x * g x := sub_eq_zero.mp hhx
      have h2 : f x / g x * q x = p x := by
        field_simp [hgx]
        exact h1.trans (mul_comm _ _)
      exact sub_eq_zero.mpr h2
    have hmem_closed : b ∈ {x | G.val x * q x - p x = 0} := by
      have hcont_at : Filter.Tendsto (fun x => G.val x * q x - p x)
          (nhdsWithin b {y ∈ V | g y ≠ 0}) (nhds (G.val b * q b - p b)) :=
        hdiff_cont.continuousWithinAt
      have hconst : Filter.Tendsto (fun x => G.val x * q x - p x)
          (nhdsWithin b {y ∈ V | g y ≠ 0}) (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hzero_on x hx).symm
      have : Filter.NeBot (nhdsWithin b {y ∈ V | g y ≠ 0}) :=
        mem_closure_iff_nhdsWithin_neBot.mp hb_mem_clos
      exact tendsto_nhds_unique hcont_at hconst
    exact sub_eq_zero.mp hmem_closed
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro b hb_reg
  have hbS : b ∈ S := by rw [hS_univ]; exact Set.mem_univ b
  obtain ⟨W, _, hbW, hW⟩ := hbS
  exact hW b hbW hb_reg

private lemma eval_aeval_mvPoly {σ τ : Type*} (f : τ → ℂ) (g : σ → MvPolynomial τ ℂ)
    (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval f (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval f (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.eval_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

private lemma continuous_evalPhasePoly {N d : ℕ} (Q : MvPolynomial (PhasePolyIdx N d) ℂ) :
    Continuous (fun p : ℂ × FullPhaseSpace N d => evalPhasePoly Q p.1 p.2) := by
  unfold evalPhasePoly
  induction Q using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    exact (hp.add hq).congr (fun r => (MvPolynomial.eval_add).symm)
  | mul_X p idx hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    refine hp.mul ?_
    have hamb : Continuous (fun x : FullPhaseSpace N d => x.toAmbient) := continuous_induced_dom
    cases idx with
    | none => exact continuous_fst
    | some s =>
      cases s with
      | inl ik =>
        exact ((continuous_apply ik.2).comp ((continuous_apply ik.1).comp
          (continuous_fst.comp hamb))).comp continuous_snd
      | inr t =>
        cases t with
        | inl ik =>
          exact ((continuous_apply ik.2).comp ((continuous_apply ik.1).comp
            (continuous_fst.comp (continuous_snd.comp hamb)))).comp continuous_snd
        | inr ij =>
          exact ((continuous_apply ij.2).comp ((continuous_apply ij.1).comp
            (continuous_snd.comp (continuous_snd.comp hamb)))).comp continuous_snd

private lemma totalMass_ne_zero_of_pos {N : ℕ} (hN : 3 ≤ N)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) : totalMass m ≠ 0 := by
  have hpos : 0 < totalMass m := by
    unfold totalMass
    have h0 : m ⟨0, by omega⟩ ≤ ∑ i : Fin N, m i :=
      Finset.single_le_sum (fun i _ => le_of_lt (hm i)) (Finset.mem_univ _)
    exact lt_of_lt_of_le (hm ⟨0, by omega⟩) h0
  exact ne_of_gt hpos

/-- Helper: given a nondegenerate position `pos₀`, construct the polynomial velocity section
    `vSec : CenteredBase d → centeredSubspace N d m` and its polynomial representation
    passing through a prescribed velocity `v₁` with `w₀ = v₁ - v_ℓ(ℓ₁) ≠ 0`. -/
private lemma centered_isotropic_section_poly {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (x₁ : CenteredPhaseSpace N d m)
    (hx₁_pos : (⟨x₁.q, x₁.r, x₁.r_diag, x₁.r_symm, x₁.r_ne, x₁.r_sq, x₁.cm_q⟩ :
      CenteredPosSpace N d m) ∈ nondegPosSet m)
    (hw₀_ne : (⟨x₁.v, x₁.cm_v⟩ : centeredSubspace N d m) -
      angularLift ⟨x₁.q, x₁.r, x₁.r_diag, x₁.r_symm, x₁.r_ne, x₁.r_sq, x₁.cm_q⟩
        ((angMomGram m x₁.q)⁻¹.mulVec (angMomL m x₁.toFullPhaseSpace)) ≠ 0) :
    ∃ (vSec : CenteredBase d → centeredSubspace N d m)
      (vPoly : Fin N → Fin d → MvPolynomial (Option (BivectorIdx d)) ℂ),
      (∀ b i k, (vSec b).1 i k = evalCenteredBasePoly (vPoly i k) b) ∧
      (vSec (centeredIntegrals m x₁)).1 = x₁.v ∧
      (∀ b : CenteredBase d,
        let xb : CenteredPhaseSpace N d m :=
          { q := x₁.q, v := (vSec b).1, r := x₁.r, r_diag := x₁.r_diag, r_symm := x₁.r_symm,
            r_ne := x₁.r_ne, r_sq := x₁.r_sq, cm_q := x₁.cm_q, cm_v := (vSec b).2 }
        centeredIntegrals m xb = b) := by
  let pos₀ : CenteredPosSpace N d m :=
    ⟨x₁.q, x₁.r, x₁.r_diag, x₁.r_symm, x₁.r_ne, x₁.r_sq, x₁.cm_q⟩
  have hdet : (angMomGram m x₁.q).det ≠ 0 := hx₁_pos
  have hG_mul : (angMomGram m x₁.q) * (angMomGram m x₁.q)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (angMomGram m x₁.q) (isUnit_iff_ne_zero.mpr hdet)
  let Ginv := (angMomGram m x₁.q)⁻¹
  let vL : (BivectorIdx d → ℂ) → centeredSubspace N d m := fun ℓ =>
    angularLift pos₀ (Ginv.mulVec ℓ)
  have hvL_ang : ∀ ℓ, angMomOp m x₁.q (vL ℓ) = ℓ := by
    intro ℓ
    change angMomOp m pos₀.q (angularLift pos₀ (Ginv.mulVec ℓ)) = ℓ
    rw [angularLift_gram, Matrix.mulVec_mulVec, hG_mul, Matrix.one_mulVec]
  let ℓ₁ : BivectorIdx d → ℂ := angMomL m x₁.toFullPhaseSpace
  let v₁ : centeredSubspace N d m := ⟨x₁.v, x₁.cm_v⟩
  let w₀ : centeredSubspace N d m := v₁ - vL ℓ₁
  have hw₀_ker : angMomOp m x₁.q w₀ = 0 := by
    rw [map_sub, hvL_ang]
    change angMomL m x₁.toFullPhaseSpace - ℓ₁ = 0
    exact sub_self ℓ₁
  obtain ⟨u, hu_ker, hu_iso, hpair⟩ :=
    exists_isotropic_dual_in_ker hN hd hm pos₀ hx₁_pos w₀ hw₀_ne hw₀_ker
  let U₀ : ℂ := ∑ i : Fin N, ∑ j : Fin N,
    if i < j then ((m i * m j : ℝ) : ℂ) / x₁.r i j else 0
  let Δ : CenteredBase d → ℂ := fun b =>
    b.1 + U₀ - (1 / 2 : ℂ) * complexMassForm m (vL b.2).1 (vL b.2).1
  let vSec : CenteredBase d → centeredSubspace N d m := fun b =>
    vL b.2 + (w₀ + (Δ b - (1 / 2 : ℂ) * complexMassForm m w₀.1 w₀.1) • u)
  let varE : MvPolynomial (Option (BivectorIdx d)) ℂ := MvPolynomial.X none
  let varL : BivectorIdx d → MvPolynomial (Option (BivectorIdx d)) ℂ :=
    fun p => MvPolynomial.X (some p)
  let vLPoly : Fin N → Fin d → MvPolynomial (Option (BivectorIdx d)) ℂ := fun i k =>
    ∑ p : BivectorIdx d,
      (∑ t : BivectorIdx d, MvPolynomial.C (Ginv p t) * varL t) *
        MvPolynomial.C ((if k = p.1.2 then x₁.q i p.1.1 else 0) -
          (if k = p.1.1 then x₁.q i p.1.2 else 0))
  have hvLPoly_eval : ∀ b i k, evalCenteredBasePoly (vLPoly i k) b = (vL b.2).1 i k := by
    intro b i k
    change MvPolynomial.eval _ (vLPoly i k) = (angularLift pos₀ (Ginv.mulVec b.2)).1 i k
    rw [angularLift_apply]
    unfold vLPoly angMomAdjVec Matrix.mulVec dotProduct
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, varL]
    rfl
  let kinLPoly : MvPolynomial (Option (BivectorIdx d)) ℂ :=
    MvPolynomial.C (1 / 2 : ℂ) *
      ∑ i : Fin N, MvPolynomial.C (m i : ℂ) * ∑ k : Fin d, vLPoly i k * vLPoly i k
  have hkinL_eval : ∀ b, evalCenteredBasePoly kinLPoly b =
      (1 / 2 : ℂ) * complexMassForm m (vL b.2).1 (vL b.2).1 := by
    intro b
    unfold kinLPoly complexMassForm cdot
    simp only [evalCenteredBasePoly, map_mul, map_sum, MvPolynomial.eval_C]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := hvLPoly_eval b i k
    unfold evalCenteredBasePoly at h1
    rw [h1]
  let coeffUPoly : MvPolynomial (Option (BivectorIdx d)) ℂ :=
    varE + MvPolynomial.C U₀ - kinLPoly -
      MvPolynomial.C ((1 / 2 : ℂ) * complexMassForm m w₀.1 w₀.1)
  let vPoly : Fin N → Fin d → MvPolynomial (Option (BivectorIdx d)) ℂ := fun i k =>
    vLPoly i k + MvPolynomial.C (w₀.1 i k) + coeffUPoly * MvPolynomial.C (u.1 i k)
  have hvPoly_eval : ∀ b i k, (vSec b).1 i k = evalCenteredBasePoly (vPoly i k) b := by
    intro b i k
    change (vL b.2).1 i k + (w₀.1 i k + (Δ b - (1 / 2 : ℂ) * complexMassForm m w₀.1 w₀.1) * u.1 i k) = _
    unfold vPoly coeffUPoly
    simp only [evalCenteredBasePoly, map_add, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, varE]
    have h1 := hvLPoly_eval b i k
    have h2 := hkinL_eval b
    unfold evalCenteredBasePoly at h1 h2
    rw [h1, h2]
    dsimp only [Δ]
    ring
  have horth_ker : ∀ (ℓ : BivectorIdx d → ℂ) (z : centeredSubspace N d m),
      angMomOp m x₁.q z = 0 → complexMassForm m (vL ℓ).1 z.1 = 0 := by
    intro ℓ z hz
    have h1 := angularLift_orthogonal pos₀ z hz (Ginv.mulVec ℓ)
    have h2 : complexMassForm m (vL ℓ).1 z.1 = complexMassForm m z.1 (vL ℓ).1 :=
      massB_symm (vL ℓ) z
    rw [h2]
    exact h1
  have hcm_add : ∀ (a b : centeredSubspace N d m),
      complexMassForm m (a + b).1 (a + b).1 =
        complexMassForm m a.1 a.1 + 2 * complexMassForm m a.1 b.1 + complexMassForm m b.1 b.1 := by
    intro a b
    have h1 : complexMassForm m (a + b).1 (a + b).1 = massB m d (a + b) (a + b) := rfl
    rw [h1, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, massB_symm b a]
    change massB m d a a + massB m d a b + (massB m d a b + massB m d b b) =
      massB m d a a + 2 * massB m d a b + massB m d b b
    ring
  have hsec_x₁ : (vSec (centeredIntegrals m x₁)).1 = x₁.v := by
    have hΔ1 : Δ (centeredIntegrals m x₁) = (1 / 2 : ℂ) * complexMassForm m w₀.1 w₀.1 := by
      dsimp only [Δ, centeredIntegrals, energyH]
      have hU : (∑ i : Fin N, ∑ j : Fin N,
          if i < j then ((m i * m j : ℝ) : ℂ) / x₁.r i j else 0) = U₀ := rfl
      have hkin : (∑ i : Fin N, (m i : ℂ) * cdot (x₁.v i) (x₁.v i)) =
          complexMassForm m v₁.1 v₁.1 := rfl
      have hv1_eq : v₁ = vL ℓ₁ + w₀ := by simp [w₀]
      have hv1_form : complexMassForm m v₁.1 v₁.1 =
          complexMassForm m (vL ℓ₁).1 (vL ℓ₁).1 + complexMassForm m w₀.1 w₀.1 := by
        rw [hv1_eq, hcm_add, horth_ker ℓ₁ w₀ hw₀_ker]
        ring
      change (1 / 2 : ℂ) * complexMassForm m v₁.1 v₁.1 - U₀ + U₀ -
        (1 / 2 : ℂ) * complexMassForm m (vL ℓ₁).1 (vL ℓ₁).1 = _
      rw [hv1_form]
      ring
    change (vL ℓ₁ + (w₀ + (Δ (centeredIntegrals m x₁) -
      (1 / 2 : ℂ) * complexMassForm m w₀.1 w₀.1) • u)).1 = x₁.v
    rw [hΔ1, sub_self, zero_smul, add_zero]
    have : vL ℓ₁ + w₀ = v₁ := by simp [w₀]
    rw [this]
  have hsec_int : ∀ b : CenteredBase d,
      let xb : CenteredPhaseSpace N d m :=
        { q := x₁.q, v := (vSec b).1, r := x₁.r, r_diag := x₁.r_diag, r_symm := x₁.r_symm,
          r_ne := x₁.r_ne, r_sq := x₁.r_sq, cm_q := x₁.cm_q, cm_v := (vSec b).2 }
      centeredIntegrals m xb = b := by
    intro b
    dsimp only [centeredIntegrals]
    have hid := isotropic_polynomial_section_identity hw₀_ker hu_ker hu_iso hpair (Δ b)
    set wb : centeredSubspace N d m :=
      w₀ + (Δ b - (1 / 2 : ℂ) * complexMassForm m w₀.1 w₀.1) • u
    have hwb_ker : angMomOp m x₁.q wb = 0 := hid.1
    have hwb_form : (1 / 2 : ℂ) * complexMassForm m wb.1 wb.1 = Δ b := hid.2.2.2
    apply Prod.ext
    · change (1 / 2 : ℂ) * complexMassForm m (vL b.2 + wb).1 (vL b.2 + wb).1 - U₀ = b.1
      rw [hcm_add, horth_ker b.2 wb hwb_ker]
      have hsplit : (1 / 2 : ℂ) * (complexMassForm m (vL b.2).1 (vL b.2).1 + 2 * 0 +
          complexMassForm m wb.1 wb.1) =
        (1 / 2 : ℂ) * complexMassForm m (vL b.2).1 (vL b.2).1 +
          (1 / 2 : ℂ) * complexMassForm m wb.1 wb.1 := by ring
      rw [hsplit, hwb_form]
      dsimp only [Δ]
      ring
    · change angMomOp m x₁.q (vL b.2 + wb) = b.2
      rw [map_add, hvL_ang, hwb_ker, add_zero]
  exact ⟨vSec, vPoly, hvPoly_eval, hsec_x₁, hsec_int⟩

/-- Pure-Mathlib proof of centered rationality descent using our isotropic polynomial section
    and clopen identity continuation on `BaseMeroFun (CenteredBase d)`. -/
private lemma centered_rational_descent {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {D : Set ℂ}
    (hDesc : SubmersionDescentBridge N d m D)
    (F : CenteredMeroFun N d m D) (G : BaseMeroFun (CenteredBase d))
    (hpull : IsPullbackCentered F G) (hrat : IsRationalCentered F) :
    IsRationalCenteredBase G := by
  obtain ⟨P, Q, hQ_ne, hFQ⟩ := hrat
  obtain ⟨τ₀, x₀, hx₀_reg, hx₀_pos, hQx₀⟩ :=
    hDesc.phasePoly_ne_zero_on_nondegPos_centered F Q hQ_ne
  let pos₀ : CenteredPosSpace N d m :=
    ⟨x₀.q, x₀.r, x₀.r_diag, x₀.r_symm, x₀.r_ne, x₀.r_sq, x₀.cm_q⟩
  obtain ⟨⟨w₁, hw₁_ne, hw₁_ker, _⟩, _⟩ :=
    puncturedQuadricFiber_nonempty_and_connected hN hd hm pos₀ hx₀_pos 0
  let vPert : ℂ → centeredSubspace N d m := fun t => ⟨x₀.v, x₀.cm_v⟩ + t • w₁
  let pert : ℂ → CenteredPhaseSpace N d m := fun t =>
    { q := x₀.q, v := (vPert t).1,
      r := x₀.r, r_diag := x₀.r_diag, r_symm := x₀.r_symm, r_ne := x₀.r_ne, r_sq := x₀.r_sq,
      cm_q := x₀.cm_q, cm_v := (vPert t).2 }
  have hpert_cont : Continuous pert := by
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
    refine Continuous.prodMk continuous_const (Continuous.prodMk ?_ continuous_const)
    refine continuous_pi fun i => continuous_pi fun k => ?_
    change Continuous (fun t : ℂ => x₀.v i k + t * w₁.1 i k)
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hpert0 : pert 0 = x₀ := by
    refine centeredPhaseSpace_ext rfl ?_ rfl
    funext i k
    change x₀.v i k + 0 * w₁.1 i k = x₀.v i k
    ring
  have hpert_reg : Continuous (fun t : ℂ => (τ₀, pert t)) :=
    continuous_const.prodMk hpert_cont
  have hopen_t : IsOpen {t : ℂ | (τ₀, pert t) ∈ F.reg ∧ evalPhasePoly Q τ₀ (pert t).toFullPhaseSpace ≠ 0} := by
    change IsOpen (((fun t => (τ₀, pert t)) ⁻¹' F.reg) ∩
      ((fun t => evalPhasePoly Q τ₀ (pert t).toFullPhaseSpace) ⁻¹' {z | z ≠ 0}))
    refine (F.isOpen_reg.preimage hpert_reg).inter ?_
    exact isOpen_ne.preimage ((continuous_evalPhasePoly Q).comp
      (continuous_const.prodMk (continuous_induced_dom.comp hpert_cont)))
  have h0_mem : (0 : ℂ) ∈ {t : ℂ | (τ₀, pert t) ∈ F.reg ∧ evalPhasePoly Q τ₀ (pert t).toFullPhaseSpace ≠ 0} := by
    simpa [hpert0] using ⟨hx₀_reg, hQx₀⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_t 0 h0_mem
  let t₁ : ℂ := if (⟨x₀.v, x₀.cm_v⟩ : centeredSubspace N d m) -
      angularLift pos₀ ((angMomGram m x₀.q)⁻¹.mulVec (angMomL m x₀.toFullPhaseSpace)) = 0
    then ((r / 2 : ℝ) : ℂ) else 0
  have ht₁_mem : (τ₀, pert t₁) ∈ F.reg ∧ evalPhasePoly Q τ₀ (pert t₁).toFullPhaseSpace ≠ 0 := by
    apply hr_sub
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [t₁]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
      linarith
    · simpa using hr_pos
  let x₁ : CenteredPhaseSpace N d m := pert t₁
  have hx₁_pos : (⟨x₁.q, x₁.r, x₁.r_diag, x₁.r_symm, x₁.r_ne, x₁.r_sq, x₁.cm_q⟩ :
      CenteredPosSpace N d m) ∈ nondegPosSet m := hx₀_pos
  have hang_t₁ : angMomL m x₁.toFullPhaseSpace = angMomL m x₀.toFullPhaseSpace := by
    change angMomOp m x₀.q (⟨x₀.v, x₀.cm_v⟩ + t₁ • w₁) = angMomOp m x₀.q ⟨x₀.v, x₀.cm_v⟩
    rw [map_add, map_smul, hw₁_ker, smul_zero, add_zero]
  have hw₀_ne : (⟨x₁.v, x₁.cm_v⟩ : centeredSubspace N d m) -
      angularLift ⟨x₁.q, x₁.r, x₁.r_diag, x₁.r_symm, x₁.r_ne, x₁.r_sq, x₁.cm_q⟩
        ((angMomGram m x₁.q)⁻¹.mulVec (angMomL m x₁.toFullPhaseSpace)) ≠ 0 := by
    change (⟨x₀.v, x₀.cm_v⟩ + t₁ • w₁ : centeredSubspace N d m) -
      angularLift pos₀ ((angMomGram m x₀.q)⁻¹.mulVec (angMomL m x₁.toFullPhaseSpace)) ≠ 0
    rw [hang_t₁]
    dsimp only [t₁]
    split_ifs with h0
    · have hsub : (⟨x₀.v, x₀.cm_v⟩ + ((r / 2 : ℝ) : ℂ) • w₁) -
          angularLift pos₀ ((angMomGram m x₀.q)⁻¹.mulVec (angMomL m x₀.toFullPhaseSpace)) =
          ((r / 2 : ℝ) : ℂ) • w₁ := by
        calc
          _ = ((⟨x₀.v, x₀.cm_v⟩ : centeredSubspace N d m) -
                angularLift pos₀ ((angMomGram m x₀.q)⁻¹.mulVec (angMomL m x₀.toFullPhaseSpace))) +
                ((r / 2 : ℝ) : ℂ) • w₁ := by abel
          _ = ((r / 2 : ℝ) : ℂ) • w₁ := by rw [h0, zero_add]
      rw [hsub]
      refine smul_ne_zero ?_ hw₁_ne
      exact_mod_cast ne_of_gt (half_pos hr_pos)
    · simpa using h0
  obtain ⟨vSec, vPoly, hvPoly_eval, hsec_x₁, hsec_int⟩ :=
    centered_isotropic_section_poly hN hd hm x₁ hx₁_pos hw₀_ne
  let sec : CenteredBase d → CenteredPhaseSpace N d m := fun b =>
    { q := x₁.q, v := (vSec b).1, r := x₁.r, r_diag := x₁.r_diag, r_symm := x₁.r_symm,
      r_ne := x₁.r_ne, r_sq := x₁.r_sq, cm_q := x₁.cm_q, cm_v := (vSec b).2 }
  have hsec_cont : Continuous sec := by
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
    refine Continuous.prodMk continuous_const (Continuous.prodMk ?_ continuous_const)
    refine continuous_pi fun i => continuous_pi fun k => ?_
    have hcont := (analyticOnNhd_evalCenteredBasePoly (vPoly i k)).continuousOn
    rw [continuousOn_univ] at hcont
    exact hcont.congr (fun b => (hvPoly_eval b i k).symm)
  let subst : PhasePolyIdx N d → MvPolynomial (Option (BivectorIdx d)) ℂ := fun idx =>
    match idx with
    | none => MvPolynomial.C τ₀
    | some (Sum.inl (i, k)) => MvPolynomial.C (x₁.q i k)
    | some (Sum.inr (Sum.inl (i, k))) => vPoly i k
    | some (Sum.inr (Sum.inr (i, j))) => MvPolynomial.C (x₁.r i j)
  let Pb : MvPolynomial (Option (BivectorIdx d)) ℂ := MvPolynomial.aeval subst P
  let Qb : MvPolynomial (Option (BivectorIdx d)) ℂ := MvPolynomial.aeval subst Q
  have heval_subst : ∀ (R : MvPolynomial (PhasePolyIdx N d) ℂ) (b : CenteredBase d),
      evalCenteredBasePoly (MvPolynomial.aeval subst R) b =
        evalPhasePoly R τ₀ (sec b).toFullPhaseSpace := by
    intro R b
    unfold evalCenteredBasePoly evalPhasePoly
    rw [eval_aeval_mvPoly]
    refine congrArg (fun env => MvPolynomial.eval env R) (funext fun idx => ?_)
    cases idx with
    | none => simp [subst]
    | some s =>
      cases s with
      | inl ik => simp [subst, sec]
      | inr t =>
        cases t with
        | inl ik => exact (hvPoly_eval b ik.1 ik.2).symm
        | inr ij => simp [subst, sec]
  let b₁ : CenteredBase d := centeredIntegrals m x₁
  have hsec_b₁ : sec b₁ = x₁ :=
    centeredPhaseSpace_ext rfl hsec_x₁ rfl
  have hQb₁ : evalCenteredBasePoly Qb b₁ ≠ 0 := by
    rw [heval_subst Q b₁, hsec_b₁]
    exact ht₁_mem.2
  have hQb_ne : Qb ≠ 0 := by
    intro h0
    apply hQb₁
    rw [h0]
    simp [evalCenteredBasePoly]
  let U : Set (CenteredBase d) :=
    {b | (τ₀, sec b) ∈ F.reg ∧ evalCenteredBasePoly Qb b ≠ 0}
  have hU_open : IsOpen U := by
    change IsOpen (((fun b => (τ₀, sec b)) ⁻¹' F.reg) ∩
      (evalCenteredBasePoly Qb ⁻¹' {z | z ≠ 0}))
    refine (F.isOpen_reg.preimage (continuous_const.prodMk hsec_cont)).inter ?_
    have hcont := (analyticOnNhd_evalCenteredBasePoly Qb).continuousOn
    rw [continuousOn_univ] at hcont
    exact isOpen_ne.preimage hcont
  have hU_ne : U.Nonempty := ⟨b₁, by simpa [hsec_b₁] using ht₁_mem.1, hQb₁⟩
  have hmul_on_U : ∀ b ∈ U, b ∈ G.reg →
      G.val b * evalCenteredBasePoly Qb b = evalCenteredBasePoly Pb b := by
    intro b ⟨hb_regF, hbQ⟩ hb_regG
    have h1 : F.val (τ₀, sec b) = G.val b := by
      have := hpull τ₀ (sec b) hb_regF (by rwa [hsec_int b])
      rwa [hsec_int b] at this
    have hQne : evalPhasePoly Q τ₀ (sec b).toFullPhaseSpace ≠ 0 := by
      rwa [← heval_subst Q b]
    have h2 : F.val (τ₀, sec b) =
        evalCenteredBasePoly Pb b / evalCenteredBasePoly Qb b := by
      rw [hFQ (τ₀, sec b) hb_regF hQne, heval_subst P b, heval_subst Q b]
    rw [← h1, h2]
    field_simp [hbQ]
  have hmul_all := baseMeroFun_mul_eq_of_open G
    (analyticOnNhd_evalCenteredBasePoly Pb)
    (analyticOnNhd_evalCenteredBasePoly Qb)
    hU_open hU_ne hmul_on_U
  refine ⟨Pb, Qb, hQb_ne, fun b hb_reg hbQ => ?_⟩
  have hm := hmul_all b hb_reg
  field_simp [hbQ]
  exact hm

/-- Theorem `thm:descent` (centered frame, §8): under the hypotheses of Theorem `thm:time`,
    every centered first integral satisfying `DifferentialDepCentered F` is the pullback of a
    meromorphic function `G` on `ℂ^{1 + C(d, 2)}` by `(H, L)`, entire when `F` is holomorphic
    and rational when `F` is rational. -/
theorem thm_3_descent_centered {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsPreconnected D) (hD_ne : D.Nonempty)
    (hDesc : SubmersionDescentBridge N d m D)
    (F : CenteredMeroFun N d m D) (hdiff : DifferentialDepCentered F) :
    ∃ G : BaseMeroFun (CenteredBase d),
      IsPullbackCentered F G ∧
      (IsHolomorphicCentered F → IsEntireBase G) ∧
      (IsRationalCentered F → IsRationalCenteredBase G) := by
  have hne := nondegPosSet_nonempty hN hd hm
  have hconn := hDesc.nondegPos_connected hne
  have hfib := fun x hx c => puncturedQuadricFiber_nonempty_and_connected hN hd hm x hx c
  obtain ⟨G, hpull, hent⟩ :=
    hDesc.centered_submersion_descent hD_open hD_conn hD_ne hne hconn hfib F hdiff
  exact ⟨G, hpull, hent, fun hrat => centered_rational_descent hN hd hm hDesc F G hpull hrat⟩

private lemma galileanShift_unshift {N d : ℕ} (m : Fin N → ℝ) (hM : totalMass m ≠ 0)
    (τ : ℂ) (x : FullPhaseSpace N d) :
    galileanShift m (centerAtZero m τ x) (totalMomentum m x) τ (galileanUnshift m hM τ x) = x := by
  cases x
  simp only [galileanShift, galileanUnshift]
  congr 1 <;> funext i k <;> ring

private lemma galileanUnshift_shift {N d : ℕ} (m : Fin N → ℝ) (hM : totalMass m ≠ 0)
    (A P : Fin d → ℂ) (τ : ℂ) (xr : CenteredPhaseSpace N d m) :
    totalMomentum m (galileanShift m A P τ xr) = P ∧
    centerAtZero m τ (galileanShift m A P τ xr) = A ∧
    galileanUnshift m hM τ (galileanShift m A P τ xr) = xr := by
  have hMc : (totalMass m : ℂ) ≠ 0 := by exact_mod_cast hM
  have hsum : (∑ i : Fin N, (m i : ℂ)) = (totalMass m : ℂ) := by
    unfold totalMass; push_cast; rfl
  have hP : totalMomentum m (galileanShift m A P τ xr) = P := by
    funext k
    unfold totalMomentum galileanShift
    simp only [mul_add, Finset.sum_add_distrib, xr.cm_v k, zero_add, ← Finset.sum_mul, hsum]
    field_simp [hMc]
  have hA : centerAtZero m τ (galileanShift m A P τ xr) = A := by
    funext k
    unfold centerAtZero
    rw [hP]
    dsimp only [galileanShift]
    simp only [mul_add, Finset.sum_add_distrib, xr.cm_q k, zero_add, ← Finset.sum_mul, hsum]
    field_simp [hMc]
    ring
  refine ⟨hP, hA, ?_⟩
  refine centeredPhaseSpace_ext ?_ ?_ rfl
  · funext i k
    change (xr.q i k + A k + τ * P k / (totalMass m : ℂ)) -
      (centerAtZero m τ (galileanShift m A P τ xr) k +
        τ * totalMomentum m (galileanShift m A P τ xr) k / (totalMass m : ℂ)) = xr.q i k
    rw [hP, hA]; ring
  · funext i k
    change (xr.v i k + P k / (totalMass m : ℂ)) -
      totalMomentum m (galileanShift m A P τ xr) k / (totalMass m : ℂ) = xr.v i k
    rw [hP]; ring

/-- Theorem `thm:descent` (full frame, §8): global meromorphic/entire/rational descent in the
    full frame onto `(H_full, L_full, 𝒫, A)`, proved via the explicit polynomial base change
    and isotropic polynomial section with Galilean shift. -/
theorem thm_3_descent_full {N d : ℕ} (hN : 3 ≤ N) (hd : d = 2 ∨ d = 3)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsPreconnected D) (hD_ne : D.Nonempty)
    (hDesc : SubmersionDescentBridge N d m D)
    (F : FullMeroFun N d D) (hdiff : DifferentialDepFull m F) :
    ∃ G : BaseMeroFun (FullBase d),
      IsPullbackFull m F G ∧
      (IsHolomorphicFull F → IsEntireBase G) ∧
      (IsRationalFull F → IsRationalFullBase G) := by
  have hM : totalMass m ≠ 0 := totalMass_ne_zero_of_pos hN hm
  have hMc : (totalMass m : ℂ) ≠ 0 := by exact_mod_cast hM
  have hne := nondegPosSet_nonempty hN hd hm
  have hconn := hDesc.nondegPos_connected hne
  have hfib := fun x hx c => puncturedQuadricFiber_nonempty_and_connected hN hd hm x hx c
  obtain ⟨Grel, hpull_rel, hent_rel⟩ :=
    hDesc.full_submersion_descent_rel hM hD_open hD_conn hD_ne hne hconn hfib F hdiff
  let M0 : ℂ := (totalMass m : ℂ)
  let φ : FullBase d → FullBase d := fun b =>
    (b.1 - cdot b.2.2.1 b.2.2.1 / (2 * M0),
     fun p => b.2.1 p - wedgeComp b.2.2.2 b.2.2.1 p.1.1 p.1.2,
     b.2.2.1, b.2.2.2)
  let ψ : FullBase d → FullBase d := fun b =>
    (b.1 + cdot b.2.2.1 b.2.2.1 / (2 * M0),
     fun p => b.2.1 p + wedgeComp b.2.2.2 b.2.2.1 p.1.1 p.1.2,
     b.2.2.1, b.2.2.2)
  have hφψ : ∀ b, φ (ψ b) = b := by
    intro ⟨E, L, P, A⟩
    refine Prod.ext (by ring) (Prod.ext ?_ rfl)
    funext p; ring
  have hψφ : ∀ b, ψ (φ b) = b := by
    intro ⟨E, L, P, A⟩
    refine Prod.ext (by ring) (Prod.ext ?_ rfl)
    funext p; ring
  have hφ_an : AnalyticOnNhd ℂ φ Set.univ := by
    have hE : AnalyticOnNhd ℂ (fun b : FullBase d => b.1) Set.univ :=
      (ContinuousLinearMap.fst ℂ ℂ
        ((BivectorIdx d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))).analyticOnNhd Set.univ
    have hL : ∀ p, AnalyticOnNhd ℂ (fun b : FullBase d => b.2.1 p) Set.univ := fun p =>
      ((ContinuousLinearMap.proj (R := ℂ) p).comp
        ((ContinuousLinearMap.fst ℂ (BivectorIdx d → ℂ)
          ((Fin d → ℂ) × (Fin d → ℂ))).comp
          (ContinuousLinearMap.snd ℂ ℂ
            ((BivectorIdx d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))))).analyticOnNhd Set.univ
    have hP : ∀ k, AnalyticOnNhd ℂ (fun b : FullBase d => b.2.2.1 k) Set.univ := fun k =>
      ((ContinuousLinearMap.proj (R := ℂ) k).comp
        ((ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ)).comp
          ((ContinuousLinearMap.snd ℂ (BivectorIdx d → ℂ)
            ((Fin d → ℂ) × (Fin d → ℂ))).comp
            (ContinuousLinearMap.snd ℂ ℂ
              ((BivectorIdx d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)))))).analyticOnNhd Set.univ
    have hA : ∀ k, AnalyticOnNhd ℂ (fun b : FullBase d => b.2.2.2 k) Set.univ := fun k =>
      ((ContinuousLinearMap.proj (R := ℂ) k).comp
        ((ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin d → ℂ)).comp
          ((ContinuousLinearMap.snd ℂ (BivectorIdx d → ℂ)
            ((Fin d → ℂ) × (Fin d → ℂ))).comp
            (ContinuousLinearMap.snd ℂ ℂ
              ((BivectorIdx d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)))))).analyticOnNhd Set.univ
    have h1 : AnalyticOnNhd ℂ (fun b : FullBase d => b.1 - cdot b.2.2.1 b.2.2.1 / (2 * M0)) Set.univ := by
      intro b hb
      have hsum : AnalyticAt ℂ (fun x : FullBase d => cdot x.2.2.1 x.2.2.1) b := by
        unfold cdot
        exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (hP k b hb).mul (hP k b hb)
      have hdiv : AnalyticAt ℂ (fun x : FullBase d => cdot x.2.2.1 x.2.2.1 / (2 * M0)) b := by
        exact (hsum.mul (analyticAt_const (v := (2 * M0)⁻¹))).congr
          (Filter.Eventually.of_forall fun x => by simp [div_eq_mul_inv])
      exact (hE b hb).sub hdiv
    have h2 : AnalyticOnNhd ℂ (fun b : FullBase d => fun p => b.2.1 p - wedgeComp b.2.2.2 b.2.2.1 p.1.1 p.1.2) Set.univ := by
      intro b hb
      have hsum : AnalyticAt ℂ (fun x : FullBase d =>
          ∑ p : BivectorIdx d, (x.2.1 p - wedgeComp x.2.2.2 x.2.2.1 p.1.1 p.1.2) •
            Pi.single p (1 : ℂ)) b := by
        refine Finset.analyticAt_fun_sum Finset.univ fun p _ => ?_
        have hcomp : AnalyticAt ℂ (fun x : FullBase d =>
            x.2.1 p - wedgeComp x.2.2.2 x.2.2.1 p.1.1 p.1.2) b :=
          (hL p b hb).sub (((hA p.1.1 b hb).mul (hP p.1.2 b hb)).sub
            ((hA p.1.2 b hb).mul (hP p.1.1 b hb)))
        exact hcomp.smul analyticAt_const
      refine hsum.congr (Filter.Eventually.of_forall fun x => ?_)
      funext q
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have h3 : AnalyticOnNhd ℂ (fun b : FullBase d => b.2.2.1) Set.univ :=
      ((ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ)).comp
        ((ContinuousLinearMap.snd ℂ (BivectorIdx d → ℂ)
          ((Fin d → ℂ) × (Fin d → ℂ))).comp
          (ContinuousLinearMap.snd ℂ ℂ
            ((BivectorIdx d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))))).analyticOnNhd Set.univ
    have h4 : AnalyticOnNhd ℂ (fun b : FullBase d => b.2.2.2) Set.univ :=
      ((ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin d → ℂ)).comp
        ((ContinuousLinearMap.snd ℂ (BivectorIdx d → ℂ)
          ((Fin d → ℂ) × (Fin d → ℂ))).comp
          (ContinuousLinearMap.snd ℂ ℂ
            ((BivectorIdx d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))))).analyticOnNhd Set.univ
    exact h1.prod (h2.prod (h3.prod h4))
  have hψ_cont : Continuous ψ := by
    have hE : Continuous (fun b : FullBase d => b.1) := continuous_fst
    have hL : Continuous (fun b : FullBase d => b.2.1) := continuous_fst.comp continuous_snd
    have hP : Continuous (fun b : FullBase d => b.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hA : Continuous (fun b : FullBase d => b.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk hP hA))
    · refine hE.add (Continuous.div_const ?_ _)
      exact continuous_sum_complex Finset.univ _ fun k _ =>
        ((continuous_apply k).comp hP).mul ((continuous_apply k).comp hP)
    · refine continuous_pi fun p => ((continuous_apply p).comp hL).add ?_
      exact (((continuous_apply p.1.1).comp hA).mul ((continuous_apply p.1.2).comp hP)).sub
        (((continuous_apply p.1.2).comp hA).mul ((continuous_apply p.1.1).comp hP))
  have hφ_cont : Continuous φ := by
    have := hφ_an.continuousOn
    rwa [continuousOn_univ] at this
  let G : BaseMeroFun (FullBase d) :=
    { val := Grel.val ∘ φ
      reg := φ ⁻¹' Grel.reg
      isOpen_reg := Grel.isOpen_reg.preimage hφ_cont
      dense_reg := by
        rw [dense_iff_inter_open]
        intro W hW hWne
        obtain ⟨b, hbW⟩ := hWne
        have hψW_ne : (ψ ⁻¹' W).Nonempty := ⟨φ b, by simpa [hψφ] using hbW⟩
        obtain ⟨y, hyW, hyReg⟩ :=
          Grel.dense_reg.inter_open_nonempty (ψ ⁻¹' W) (hW.preimage hψ_cont) hψW_ne
        exact ⟨ψ y, hyW, by simpa [hφψ] using hyReg⟩
      holo_on_reg := fun b hb => (Grel.holo_on_reg (φ b) hb).comp (hφ_an b (Set.mem_univ _))
      local_quot := fun b₀ => by
        obtain ⟨U, f, g, hU_open, hU_conn, hφb₀, hf, hg, ⟨y₁, hy₁U, hgy₁⟩, hquot⟩ :=
          Grel.local_quot (φ b₀)
        refine ⟨φ ⁻¹' U, f ∘ φ, g ∘ φ, hU_open.preimage hφ_cont, ?_, hφb₀,
          fun b hb => (hf (φ b) hb).comp (hφ_an b (Set.mem_univ _)),
          fun b hb => (hg (φ b) hb).comp (hφ_an b (Set.mem_univ _)),
          ⟨ψ y₁, by simpa [hφψ] using hy₁U, by simpa [hφψ] using hgy₁⟩,
          fun b hb hgb => hquot (φ b) hb hgb⟩
        have him : ψ '' U = φ ⁻¹' U := by
          ext b
          constructor
          · rintro ⟨y, hy, rfl⟩; simpa [hφψ] using hy
          · intro hb; exact ⟨φ b, hb, hψφ b⟩
        rw [← him]
        exact hU_conn.image ψ hψ_cont.continuousOn }
  have hφ_int : ∀ (τ : ℂ) (x : FullPhaseSpace N d),
      φ (fullIntegrals m τ x) =
        (energyH m (galileanUnshift m hM τ x).toFullPhaseSpace,
         angMomL m (galileanUnshift m hM τ x).toFullPhaseSpace,
         totalMomentum m x, centerAtZero m τ x) := by
    intro τ x
    have hbc := full_frame_polynomial_base_change hM τ x
    dsimp only [φ, fullIntegrals]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · dsimp only [energyH, galileanUnshift]
      have h3 := hbc.2.2.1
      dsimp only [M0] at h3 ⊢
      rw [h3]
      ring
    · funext p
      have h4 := hbc.2.2.2 p
      dsimp only [angMomL, galileanUnshift] at h4 ⊢
      rw [h4]
      ring
  have hpull_full : IsPullbackFull m F G := by
    intro τ x hxF hxG
    have hrel_reg : (energyH m (galileanUnshift m hM τ x).toFullPhaseSpace,
        angMomL m (galileanUnshift m hM τ x).toFullPhaseSpace,
        totalMomentum m x, centerAtZero m τ x) ∈ Grel.reg := by
      rw [← hφ_int τ x]; exact hxG
    have := hpull_rel τ x hxF hrel_reg
    simpa [G, hφ_int τ x] using this
  have hent_full : IsHolomorphicFull F → IsEntireBase G := by
    intro hholo
    have hrel_univ : Grel.reg = Set.univ := hent_rel hholo
    change φ ⁻¹' Grel.reg = Set.univ
    rw [hrel_univ, Set.preimage_univ]
  refine ⟨G, hpull_full, hent_full, fun hrat => ?_⟩
  obtain ⟨P, Q, hQ_ne, hFQ⟩ := hrat
  obtain ⟨τ₀, x₀, hx₀_reg, hx₀_pos, hQx₀⟩ :=
    hDesc.phasePoly_ne_zero_on_nondegPos_full hM F Q hQ_ne
  let xr₀ : CenteredPhaseSpace N d m := galileanUnshift m hM τ₀ x₀
  let pos₀ : CenteredPosSpace N d m :=
    ⟨xr₀.q, xr₀.r, xr₀.r_diag, xr₀.r_symm, xr₀.r_ne, xr₀.r_sq, xr₀.cm_q⟩
  obtain ⟨⟨w₁, hw₁_ne, hw₁_ker, _⟩, _⟩ :=
    puncturedQuadricFiber_nonempty_and_connected hN hd hm pos₀ hx₀_pos 0
  let pert : ℂ → FullPhaseSpace N d := fun t =>
    { q := x₀.q, v := fun i k => x₀.v i k + t * w₁.1 i k, r := x₀.r,
      r_diag := x₀.r_diag, r_symm := x₀.r_symm, r_ne := x₀.r_ne, r_sq := x₀.r_sq }
  have hpert_cont : Continuous pert := by
    refine continuous_induced_rng.mpr ?_
    refine Continuous.prodMk continuous_const (Continuous.prodMk ?_ continuous_const)
    exact continuous_pi fun i => continuous_pi fun k =>
      continuous_const.add (continuous_id.mul continuous_const)
  have hpert0 : pert 0 = x₀ := by
    cases x₀
    simp only [pert, zero_mul, add_zero]
  have hopen_t : IsOpen {t : ℂ | (τ₀, pert t) ∈ F.reg ∧ evalPhasePoly Q τ₀ (pert t) ≠ 0} := by
    change IsOpen (((fun t => (τ₀, pert t)) ⁻¹' F.reg) ∩
      ((fun t => evalPhasePoly Q τ₀ (pert t)) ⁻¹' {z | z ≠ 0}))
    refine (F.isOpen_reg.preimage (continuous_const.prodMk hpert_cont)).inter ?_
    exact isOpen_ne.preimage ((continuous_evalPhasePoly Q).comp
      (continuous_const.prodMk hpert_cont))
  have h0_mem : (0 : ℂ) ∈ {t : ℂ | (τ₀, pert t) ∈ F.reg ∧ evalPhasePoly Q τ₀ (pert t) ≠ 0} := by
    simpa [hpert0] using ⟨hx₀_reg, hQx₀⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_t 0 h0_mem
  let t₁ : ℂ := if (⟨xr₀.v, xr₀.cm_v⟩ : centeredSubspace N d m) -
      angularLift pos₀ ((angMomGram m xr₀.q)⁻¹.mulVec (angMomL m xr₀.toFullPhaseSpace)) = 0
    then ((r / 2 : ℝ) : ℂ) else 0
  have ht₁_mem : (τ₀, pert t₁) ∈ F.reg ∧ evalPhasePoly Q τ₀ (pert t₁) ≠ 0 := by
    apply hr_sub
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [t₁]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
      linarith
    · simpa using hr_pos
  let x₁ : FullPhaseSpace N d := pert t₁
  have hP_pert : totalMomentum m x₁ = totalMomentum m x₀ := by
    funext k
    unfold totalMomentum x₁ pert
    simp only [mul_add, Finset.sum_add_distrib]
    have hcm : ∑ i : Fin N, (m i : ℂ) * (t₁ * w₁.1 i k) = 0 := by
      have : (∑ i : Fin N, (m i : ℂ) * (t₁ * w₁.1 i k)) =
          t₁ * ∑ i : Fin N, (m i : ℂ) * w₁.1 i k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, w₁.2 k, mul_zero]
    rw [hcm, add_zero]
  have hA_pert : centerAtZero m τ₀ x₁ = centerAtZero m τ₀ x₀ := by
    funext k
    unfold centerAtZero
    rw [hP_pert]
  let xr₁ : CenteredPhaseSpace N d m := galileanUnshift m hM τ₀ x₁
  have hxr₁_q : xr₁.q = xr₀.q := by
    funext i k
    change x₁.q i k - (centerAtZero m τ₀ x₁ k + τ₀ * totalMomentum m x₁ k / M0) =
      x₀.q i k - (centerAtZero m τ₀ x₀ k + τ₀ * totalMomentum m x₀ k / M0)
    rw [hP_pert, hA_pert]
  have hxr₁_r : xr₁.r = xr₀.r := rfl
  have hxr₁_v : (⟨xr₁.v, xr₁.cm_v⟩ : centeredSubspace N d m) =
      ⟨xr₀.v, xr₀.cm_v⟩ + t₁ • w₁ := by
    apply Subtype.ext
    funext i k
    change x₀.v i k + t₁ * w₁.1 i k - totalMomentum m x₁ k / M0 =
      (x₀.v i k - totalMomentum m x₀ k / M0) + t₁ * w₁.1 i k
    rw [hP_pert]
    ring
  have hxr₁_pos : (⟨xr₁.q, xr₁.r, xr₁.r_diag, xr₁.r_symm, xr₁.r_ne, xr₁.r_sq, xr₁.cm_q⟩ :
      CenteredPosSpace N d m) ∈ nondegPosSet m := by
    change (angMomGram m xr₁.q).det ≠ 0
    rw [hxr₁_q]
    exact hx₀_pos
  have hang_xr₁ : angMomL m xr₁.toFullPhaseSpace = angMomL m xr₀.toFullPhaseSpace := by
    change angMomOp m xr₁.q ⟨xr₁.v, xr₁.cm_v⟩ = angMomOp m xr₀.q ⟨xr₀.v, xr₀.cm_v⟩
    rw [hxr₁_q, hxr₁_v, map_add, map_smul, hw₁_ker, smul_zero, add_zero]
  have hw₀_ne : (⟨xr₁.v, xr₁.cm_v⟩ : centeredSubspace N d m) -
      angularLift ⟨xr₁.q, xr₁.r, xr₁.r_diag, xr₁.r_symm, xr₁.r_ne, xr₁.r_sq, xr₁.cm_q⟩
        ((angMomGram m xr₁.q)⁻¹.mulVec (angMomL m xr₁.toFullPhaseSpace)) ≠ 0 := by
    have hpos_eq : (⟨xr₁.q, xr₁.r, xr₁.r_diag, xr₁.r_symm, xr₁.r_ne, xr₁.r_sq, xr₁.cm_q⟩ :
        CenteredPosSpace N d m) = pos₀ :=
      centeredPosSpace_ext hxr₁_q hxr₁_r
    rw [hpos_eq, hxr₁_q, hang_xr₁, hxr₁_v]
    dsimp only [t₁]
    split_ifs with h0
    · have hsub : (⟨xr₀.v, xr₀.cm_v⟩ + ((r / 2 : ℝ) : ℂ) • w₁) -
          angularLift pos₀ ((angMomGram m xr₀.q)⁻¹.mulVec (angMomL m xr₀.toFullPhaseSpace)) =
          ((r / 2 : ℝ) : ℂ) • w₁ := by
        calc
          _ = ((⟨xr₀.v, xr₀.cm_v⟩ : centeredSubspace N d m) -
                angularLift pos₀ ((angMomGram m xr₀.q)⁻¹.mulVec (angMomL m xr₀.toFullPhaseSpace))) +
                ((r / 2 : ℝ) : ℂ) • w₁ := by abel
          _ = ((r / 2 : ℝ) : ℂ) • w₁ := by rw [h0, zero_add]
      rw [hsub]
      refine smul_ne_zero ?_ hw₁_ne
      exact_mod_cast ne_of_gt (half_pos hr_pos)
    · simpa using h0
  obtain ⟨vSec, vPoly, hvPoly_eval, hsec_xr₁, hsec_int⟩ :=
    centered_isotropic_section_poly hN hd hm xr₁ hxr₁_pos hw₀_ne
  let secRel : FullBase d → CenteredPhaseSpace N d m := fun b =>
    let br : CenteredBase d := ((φ b).1, (φ b).2.1)
    { q := xr₁.q, v := (vSec br).1, r := xr₁.r, r_diag := xr₁.r_diag, r_symm := xr₁.r_symm,
      r_ne := xr₁.r_ne, r_sq := xr₁.r_sq, cm_q := xr₁.cm_q, cm_v := (vSec br).2 }
  let secFull : FullBase d → FullPhaseSpace N d := fun b =>
    galileanShift m b.2.2.2 b.2.2.1 τ₀ (secRel b)
  let varEf : MvPolynomial (FullBaseIdx d) ℂ := MvPolynomial.X none
  let varLf : BivectorIdx d → MvPolynomial (FullBaseIdx d) ℂ :=
    fun p => MvPolynomial.X (some (Sum.inl p))
  let varPf : Fin d → MvPolynomial (FullBaseIdx d) ℂ :=
    fun k => MvPolynomial.X (some (Sum.inr (Sum.inl k)))
  let varAf : Fin d → MvPolynomial (FullBaseIdx d) ℂ :=
    fun k => MvPolynomial.X (some (Sum.inr (Sum.inr k)))
  let cToF : Option (BivectorIdx d) → MvPolynomial (FullBaseIdx d) ℂ := fun idx =>
    match idx with
    | none => varEf - MvPolynomial.C ((2 * M0)⁻¹) * ∑ k : Fin d, varPf k * varPf k
    | some p => varLf p - (varAf p.1.1 * varPf p.1.2 - varAf p.1.2 * varPf p.1.1)
  have hcToF_eval : ∀ (R : MvPolynomial (Option (BivectorIdx d)) ℂ) (b : FullBase d),
      evalFullBasePoly (MvPolynomial.aeval cToF R) b =
        evalCenteredBasePoly R ((φ b).1, (φ b).2.1) := by
    intro R b
    unfold evalFullBasePoly evalCenteredBasePoly
    rw [eval_aeval_mvPoly]
    refine congrArg (fun env => MvPolynomial.eval env R) (funext fun idx => ?_)
    cases idx with
    | none =>
      simp only [cToF, map_sub, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
        varEf, varPf, φ, cdot, div_eq_inv_mul]
    | some p =>
      simp only [cToF, map_sub, map_mul, MvPolynomial.eval_X, varLf, varAf, varPf, φ, wedgeComp]
  let substFull : PhasePolyIdx N d → MvPolynomial (FullBaseIdx d) ℂ := fun idx =>
    match idx with
    | none => MvPolynomial.C τ₀
    | some (Sum.inl (i, k)) =>
      MvPolynomial.C (xr₁.q i k) + varAf k + MvPolynomial.C (τ₀ / M0) * varPf k
    | some (Sum.inr (Sum.inl (i, k))) =>
      MvPolynomial.aeval cToF (vPoly i k) + MvPolynomial.C (M0⁻¹) * varPf k
    | some (Sum.inr (Sum.inr (i, j))) => MvPolynomial.C (xr₁.r i j)
  let Pb : MvPolynomial (FullBaseIdx d) ℂ := MvPolynomial.aeval substFull P
  let Qb : MvPolynomial (FullBaseIdx d) ℂ := MvPolynomial.aeval substFull Q
  have heval_substFull : ∀ (R : MvPolynomial (PhasePolyIdx N d) ℂ) (b : FullBase d),
      evalFullBasePoly (MvPolynomial.aeval substFull R) b = evalPhasePoly R τ₀ (secFull b) := by
    intro R b
    unfold evalFullBasePoly evalPhasePoly
    rw [eval_aeval_mvPoly]
    refine congrArg (fun env => MvPolynomial.eval env R) (funext fun idx => ?_)
    cases idx with
    | none => simp [substFull]
    | some s =>
      cases s with
      | inl ik =>
        simp only [substFull, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          varAf, varPf, secFull, secRel, galileanShift]
        ring
      | inr t =>
        cases t with
        | inl ik =>
          simp only [substFull, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            varPf, secFull, secRel, galileanShift]
          have h1 := hcToF_eval (vPoly ik.1 ik.2) b
          rw [← hvPoly_eval] at h1
          unfold evalFullBasePoly at h1
          rw [h1]
          ring
        | inr ij => simp [substFull, secFull, secRel, galileanShift]
  have hsecFull_cont : Continuous secFull := by
    refine continuous_induced_rng.mpr ?_
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_const)
    · refine continuous_pi fun i => continuous_pi fun k => ?_
      have hcont := (analyticOnNhd_evalFullBasePoly
        (MvPolynomial.C (xr₁.q i k) + varAf k + MvPolynomial.C (τ₀ / M0) * varPf k)).continuousOn
      rw [continuousOn_univ] at hcont
      refine hcont.congr fun b => ?_
      simp only [evalFullBasePoly, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        varAf, varPf, secFull, secRel, galileanShift]
      ring
    · refine continuous_pi fun i => continuous_pi fun k => ?_
      have hcont := (analyticOnNhd_evalFullBasePoly
        (MvPolynomial.aeval cToF (vPoly i k) + MvPolynomial.C (M0⁻¹) * varPf k)).continuousOn
      rw [continuousOn_univ] at hcont
      refine hcont.congr fun b => ?_
      simp only [evalFullBasePoly, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        varPf, secFull, secRel, galileanShift]
      have h1 := hcToF_eval (vPoly i k) b
      rw [← hvPoly_eval] at h1
      unfold evalFullBasePoly at h1
      rw [h1]
      ring
  have hsecFull_int : ∀ b : FullBase d, fullIntegrals m τ₀ (secFull b) = b := by
    intro b
    have hun := galileanUnshift_shift m hM b.2.2.2 b.2.2.1 τ₀ (secRel b)
    have hφs := hφ_int τ₀ (secFull b)
    rw [hun.1, hun.2.1, hun.2.2] at hφs
    have hcr := hsec_int ((φ b).1, (φ b).2.1)
    have hφ_eq : φ (fullIntegrals m τ₀ (secFull b)) = φ b := by
      rw [hφs]
      have h1 : energyH m (secRel b).toFullPhaseSpace = (φ b).1 := congrArg Prod.fst hcr
      have h2 : angMomL m (secRel b).toFullPhaseSpace = (φ b).2.1 := congrArg Prod.snd hcr
      rw [h1, h2]
    have := congrArg ψ hφ_eq
    rwa [hψφ, hψφ] at this
  let b₁ : FullBase d := fullIntegrals m τ₀ x₁
  have hsecFull_b₁ : secFull b₁ = x₁ := by
    have hφb₁ := hφ_int τ₀ x₁
    have hbr : ((φ b₁).1, (φ b₁).2.1) = centeredIntegrals m xr₁ := by
      rw [hφb₁]; rfl
    have hrel_b₁ : secRel b₁ = xr₁ := by
      refine centeredPhaseSpace_ext rfl ?_ rfl
      change (vSec ((φ b₁).1, (φ b₁).2.1)).1 = xr₁.v
      rw [hbr]
      exact hsec_xr₁
    dsimp only [secFull]
    rw [hrel_b₁]
    exact galileanShift_unshift m hM τ₀ x₁
  have hQb₁ : evalFullBasePoly Qb b₁ ≠ 0 := by
    rw [heval_substFull Q b₁, hsecFull_b₁]
    exact ht₁_mem.2
  have hQb_ne : Qb ≠ 0 := by
    intro h0
    apply hQb₁
    rw [h0]
    simp [evalFullBasePoly]
  let U : Set (FullBase d) :=
    {b | (τ₀, secFull b) ∈ F.reg ∧ evalFullBasePoly Qb b ≠ 0}
  have hU_open : IsOpen U := by
    change IsOpen (((fun b => (τ₀, secFull b)) ⁻¹' F.reg) ∩
      (evalFullBasePoly Qb ⁻¹' {z | z ≠ 0}))
    refine (F.isOpen_reg.preimage (continuous_const.prodMk hsecFull_cont)).inter ?_
    have hcont := (analyticOnNhd_evalFullBasePoly Qb).continuousOn
    rw [continuousOn_univ] at hcont
    exact isOpen_ne.preimage hcont
  have hU_ne : U.Nonempty := ⟨b₁, by simpa [hsecFull_b₁] using ht₁_mem.1, hQb₁⟩
  have hmul_on_U : ∀ b ∈ U, b ∈ G.reg →
      G.val b * evalFullBasePoly Qb b = evalFullBasePoly Pb b := by
    intro b ⟨hb_regF, hbQ⟩ hb_regG
    have h1 : F.val (τ₀, secFull b) = G.val b := by
      have := hpull_full τ₀ (secFull b) hb_regF (by rwa [hsecFull_int b])
      rwa [hsecFull_int b] at this
    have hQne : evalPhasePoly Q τ₀ (secFull b) ≠ 0 := by
      rwa [← heval_substFull Q b]
    have h2 : F.val (τ₀, secFull b) =
        evalFullBasePoly Pb b / evalFullBasePoly Qb b := by
      rw [hFQ (τ₀, secFull b) hb_regF hQne, heval_substFull P b, heval_substFull Q b]
    rw [← h1, h2]
    field_simp [hbQ]
  have hmul_all := baseMeroFun_mul_eq_of_open G
    (analyticOnNhd_evalFullBasePoly Pb)
    (analyticOnNhd_evalFullBasePoly Qb)
    hU_open hU_ne hmul_on_U
  refine ⟨Pb, Qb, hQb_ne, fun b hb_reg hbQ => ?_⟩
  have hm := hmul_all b hb_reg
  field_simp [hbQ]
  exact hm

end NBodyMeromorphic
