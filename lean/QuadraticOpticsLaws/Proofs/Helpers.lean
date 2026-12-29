-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuadraticOpticsLaws.Defs
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# QuadraticOpticsLaws.Proofs.Helpers

Shared finite-dimensional linear algebra, integral Cauchy–Schwarz, AM–GM,
convex conversion optimization, and complex-symmetric Takagi norm lemmas.
-/

@[expose] public section

namespace QuadraticOpticsLaws

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-! ## 1. Vector Norms, Inner Products, and Cauchy–Schwarz on `ℂⁿ` -/

lemma vNormSq_nonneg {n : ℕ} (u : Fin n → ℂ) : 0 ≤ vNormSq u :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (u i))

lemma vNorm_nonneg {n : ℕ} (u : Fin n → ℂ) : 0 ≤ vNorm u :=
  Real.sqrt_nonneg _

lemma vNorm_sq {n : ℕ} (u : Fin n → ℂ) : vNorm u ^ 2 = vNormSq u :=
  Real.sq_sqrt (vNormSq_nonneg u)

lemma vNormSq_eq_zero {n : ℕ} {u : Fin n → ℂ} : vNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext i
    have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (u j))).mp h i hmem
    exact Complex.normSq_eq_zero.mp hi
  · intro h
    subst h
    simp [vNormSq]

lemma vNorm_eq_zero {n : ℕ} {u : Fin n → ℂ} : vNorm u = 0 ↔ u = 0 := by
  rw [vNorm, Real.sqrt_eq_zero (vNormSq_nonneg u), vNormSq_eq_zero]

lemma vNormSq_smul {n : ℕ} (c : ℂ) (u : Fin n → ℂ) :
    vNormSq (c • u) = Complex.normSq c * vNormSq u := by
  simp only [vNormSq, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

lemma vNorm_smul {n : ℕ} (c : ℂ) (u : Fin n → ℂ) :
    vNorm (c • u) = ‖c‖ * vNorm u := by
  rw [vNorm, vNormSq_smul, Real.sqrt_mul (Complex.normSq_nonneg c),
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg c), vNorm]

lemma vNormSq_vecConj {n : ℕ} (u : Fin n → ℂ) : vNormSq (vecConj u) = vNormSq u := by
  simp [vNormSq, vecConj]

lemma vNorm_vecConj {n : ℕ} (u : Fin n → ℂ) : vNorm (vecConj u) = vNorm u := by
  simp [vNorm, vNormSq_vecConj]

lemma vInner_self {n : ℕ} (u : Fin n → ℂ) : vInner u u = (vNormSq u : ℂ) := by
  simp only [vInner, vNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma vInner_conj_symm {n : ℕ} (u v : Fin n → ℂ) : star (vInner u v) = vInner v u := by
  simp only [vInner, star_sum, star_mul, star_star]

lemma vInner_add_left {n : ℕ} (u₁ u₂ v : Fin n → ℂ) :
    vInner (u₁ + u₂) v = vInner u₁ v + vInner u₂ v := by
  simp only [vInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

lemma vInner_add_right {n : ℕ} (u v₁ v₂ : Fin n → ℂ) :
    vInner u (v₁ + v₂) = vInner u v₁ + vInner u v₂ := by
  simp only [vInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma vInner_sub_left {n : ℕ} (u₁ u₂ v : Fin n → ℂ) :
    vInner (u₁ - u₂) v = vInner u₁ v - vInner u₂ v := by
  simp only [vInner, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

lemma vInner_sub_right {n : ℕ} (u v₁ v₂ : Fin n → ℂ) :
    vInner u (v₁ - v₂) = vInner u v₁ - vInner u v₂ := by
  simp only [vInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma vInner_smul_left {n : ℕ} (c : ℂ) (u v : Fin n → ℂ) :
    vInner (c • u) v = star c * vInner u v := by
  simp only [vInner, Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, Finset.mul_sum]

lemma vInner_smul_right {n : ℕ} (c : ℂ) (u v : Fin n → ℂ) :
    vInner u (c • v) = c * vInner u v := by
  simp only [vInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

lemma vNormSq_sub_expand {n : ℕ} (u v : Fin n → ℂ) :
    vNormSq (u - v) = vNormSq u + vNormSq v - 2 * (vInner u v).re := by
  have h1 : (vNormSq (u - v) : ℂ) = vInner (u - v) (u - v) := (vInner_self (u - v)).symm
  have h2 : vInner (u - v) (u - v) =
      vInner u u + vInner v v - vInner u v - vInner v u := by
    rw [vInner_sub_left, vInner_sub_right, vInner_sub_right]
    ring
  have h3 := congrArg Complex.re (h1.trans h2)
  simp only [Complex.ofReal_re, vInner_self, Complex.sub_re, Complex.add_re] at h3
  have h4 : (vInner v u).re = (vInner u v).re := by
    rw [← vInner_conj_symm u v, Complex.star_def, Complex.conj_re]
  linarith

lemma vInner_cauchy_schwarz_sq {n : ℕ} (u v : Fin n → ℂ) :
    ‖vInner u v‖ ^ 2 ≤ vNormSq u * vNormSq v := by
  by_cases hv : vNormSq v = 0
  · have hv0 : v = 0 := vNormSq_eq_zero.mp hv
    subst hv0
    simp [vInner, vNormSq]
  · have hv_pos : 0 < vNormSq v := lt_of_le_of_ne (vNormSq_nonneg v) (Ne.symm hv)
    set c : ℂ := vInner v u / (vNormSq v : ℂ)
    have hnn : 0 ≤ vNormSq (u - c • v) := vNormSq_nonneg _
    rw [vNormSq_sub_expand, vNormSq_smul, vInner_smul_right] at hnn
    have hcv : Complex.normSq c * vNormSq v = ‖vInner u v‖ ^ 2 / vNormSq v := by
      rw [show c = vInner v u / (vNormSq v : ℂ) from rfl, map_div₀,
        Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
      have hnorm : ‖vInner v u‖ = ‖vInner u v‖ := by
        rw [← vInner_conj_symm u v, Complex.star_def, Complex.norm_conj]
      rw [hnorm]
      field_simp [hv_pos.ne']
    have hre : (c * vInner u v).re = ‖vInner u v‖ ^ 2 / vNormSq v := by
      rw [show c = vInner v u / (vNormSq v : ℂ) from rfl, ← vInner_conj_symm u v,
        Complex.star_def, div_mul_eq_mul_div, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hcv, hre] at hnn
    have hmul : 0 ≤ (vNormSq u - ‖vInner u v‖ ^ 2 / vNormSq v) * vNormSq v :=
      mul_nonneg (by linarith) hv_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hv_pos.ne'] at hmul
    linarith

lemma vInner_cauchy_schwarz {n : ℕ} (u v : Fin n → ℂ) :
    ‖vInner u v‖ ≤ vNorm u * vNorm v := by
  have hsq := vInner_cauchy_schwarz_sq u v
  rw [← Real.sqrt_sq (norm_nonneg (vInner u v)), vNorm, vNorm,
    ← Real.sqrt_mul (vNormSq_nonneg u)]
  exact Real.sqrt_le_sqrt hsq

/-! ## 2. Matrix Adjoint, Hermitian, Operator Norm, and Tensor Norm Lemmas -/

lemma vInner_mulVec_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (u : Fin n → ℂ) (v : Fin m → ℂ) :
    vInner (A.mulVec u) v = vInner u (Aᴴ.mulVec v) := by
  simp only [vInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

lemma vInner_mulVec_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (u : Fin m → ℂ) (v : Fin n → ℂ) :
    vInner u (A.mulVec v) = vInner (Aᴴ.mulVec u) v := by
  have h := (vInner_mulVec_left Aᴴ u v).symm
  rwa [Matrix.conjTranspose_conjTranspose] at h

lemma matQuadForm_hermitian_im {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (u : Fin n → ℂ) :
    (matQuadForm A u).im = 0 := by
  have h : star (matQuadForm A u) = matQuadForm A u := by
    rw [matQuadForm, vInner_conj_symm, vInner_mulVec_left, hA.eq]
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma matQuadForm_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    matQuadForm (matConj A) u = star (matQuadForm A (vecConj u)) := by
  simp only [matQuadForm, vInner, Matrix.mulVec, dotProduct, matConj, vecConj,
    Matrix.of_apply, star_sum, star_mul', star_star, Finset.mul_sum]

lemma matQuadForm_conj_re {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    (matQuadForm (matConj A) u).re = (matQuadForm A (vecConj u)).re := by
  rw [matQuadForm_conj, Complex.star_def, Complex.conj_re]

lemma matOpNorm_set_bddAbove {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    BddAbove { r : ℝ | ∃ u : Fin n → ℂ, vNormSq u = 1 ∧ r = vNorm (A.mulVec u) } := by
  refine ⟨Real.sqrt (∑ i : Fin m, ∑ j : Fin n, Complex.normSq (A i j)), ?_⟩
  rintro r ⟨u, hu, rfl⟩
  rw [vNorm]
  apply Real.sqrt_le_sqrt
  simp only [vNormSq, Matrix.mulVec, dotProduct]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hrow : ‖∑ j : Fin n, A i j * u j‖ ^ 2 ≤
      (∑ j : Fin n, Complex.normSq (A i j)) * vNormSq u := by
    have hcs := vInner_cauchy_schwarz_sq (fun j => star (A i j)) u
    simpa [vInner, vNormSq] using hcs
  rw [hu, mul_one, ← Complex.normSq_eq_norm_sq] at hrow
  exact hrow

lemma matOpNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    0 ≤ matOpNorm A := by
  by_cases hn : n = 0
  · subst hn
    have hempty : { r : ℝ | ∃ u : Fin 0 → ℂ, vNormSq u = 1 ∧ r = vNorm (A.mulVec u) } = ∅ := by
      ext r
      simp [vNormSq]
    rw [matOpNorm, hempty, Real.sSup_empty]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let e0 : Fin n → ℂ := fun j => if j = ⟨0, hpos⟩ then 1 else 0
    have he0 : vNormSq e0 = 1 := by
      simp [vNormSq, e0]
    exact le_trans (vNorm_nonneg _)
      (le_csSup (matOpNorm_set_bddAbove A) ⟨e0, he0, rfl⟩)

lemma matOpNorm_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (u : Fin n → ℂ) :
    vNorm (A.mulVec u) ≤ matOpNorm A * vNorm u := by
  by_cases hu : u = 0
  · subst hu
    simp [vNorm, vNormSq]
  · have hnorm_pos : 0 < vNorm u := lt_of_le_of_ne (vNorm_nonneg u) (Ne.symm (mt vNorm_eq_zero.mp hu))
    let c : ℂ := ((vNorm u)⁻¹ : ℝ)
    let u1 : Fin n → ℂ := c • u
    have hu1 : vNormSq u1 = 1 := by
      rw [vNormSq_smul, Complex.normSq_ofReal, ← vNorm_sq u]
      field_simp [hnorm_pos.ne']
    have hle : vNorm (A.mulVec u1) ≤ matOpNorm A :=
      le_csSup (matOpNorm_set_bddAbove A) ⟨u1, hu1, rfl⟩
    have hmul : A.mulVec u1 = c • (A.mulVec u) := by
      ext i
      simp [u1, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    rw [hmul, vNorm_smul] at hle
    have hc_norm : ‖c‖ = (vNorm u)⁻¹ := by
      simp [c, abs_of_pos hnorm_pos]
    rw [hc_norm] at hle
    have hmul2 := mul_le_mul_of_nonneg_right hle hnorm_pos.le
    have hcancel : (vNorm u)⁻¹ * vNorm (A.mulVec u) * vNorm u = vNorm (A.mulVec u) := by
      field_simp [hnorm_pos.ne']
    linarith

lemma matBilinForm_le_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (u : Fin m → ℂ) (v : Fin n → ℂ) :
    ‖matBilinForm A u v‖ ≤ matOpNorm A * vNorm u * vNorm v := by
  calc ‖matBilinForm A u v‖
      = ‖vInner u (A.mulVec v)‖ := rfl
    _ ≤ vNorm u * vNorm (A.mulVec v) := vInner_cauchy_schwarz u (A.mulVec v)
    _ ≤ vNorm u * (matOpNorm A * vNorm v) :=
        mul_le_mul_of_nonneg_left (matOpNorm_mulVec_le A v) (vNorm_nonneg u)
    _ = matOpNorm A * vNorm u * vNorm v := by ring

lemma chi2SHGNorm_set_bddAbove (T : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    BddAbove { r : ℝ | ∃ u v : Vec3, vNormSq u = 1 ∧ vNormSq v = 1 ∧
      r = ‖chi2Contract T u u v‖ } := by
  refine ⟨∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ‖T k i j‖, ?_⟩
  rintro r ⟨u, v, hu, hv, rfl⟩
  have hcomp : ∀ (w : Vec3), vNormSq w = 1 → ∀ i : Fin 3, ‖w i‖ ≤ 1 := by
    intro w hw i
    have hle : Complex.normSq (w i) ≤ vNormSq w :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (w j)) (Finset.mem_univ i)
    rw [hw, Complex.normSq_eq_norm_sq] at hle
    nlinarith [norm_nonneg (w i)]
  rw [chi2Contract]
  calc ‖∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, T k i j * u i * u j * v k‖
      ≤ ∑ i : Fin 3, ‖∑ j : Fin 3, ∑ k : Fin 3, T k i j * u i * u j * v k‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖∑ k : Fin 3, T k i j * u i * u j * v k‖ :=
        Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ‖T k i j * u i * u j * v k‖ :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => norm_sum_le _ _))
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ‖T k i j‖ := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          Finset.sum_le_sum (fun k _ => ?_)))
        simp only [norm_mul]
        have hu1 := hcomp u hu i
        have hu2 := hcomp u hu j
        have hv1 := hcomp v hv k
        have h1 : ‖T k i j‖ * ‖u i‖ ≤ ‖T k i j‖ * 1 :=
          mul_le_mul_of_nonneg_left hu1 (norm_nonneg _)
        have h2 : ‖T k i j‖ * ‖u i‖ * ‖u j‖ ≤ ‖T k i j‖ * 1 * 1 :=
          mul_le_mul h1 hu2 (norm_nonneg _) (by positivity)
        have h3 : ‖T k i j‖ * ‖u i‖ * ‖u j‖ * ‖v k‖ ≤ ‖T k i j‖ * 1 * 1 * 1 :=
          mul_le_mul h2 hv1 (norm_nonneg _) (by positivity)
        linarith

lemma chi2SHGNorm_nonneg (T : Fin 3 → Fin 3 → Fin 3 → ℂ) : 0 ≤ chi2SHGNorm T := by
  let e0 : Vec3 := fun j => if j = 0 then 1 else 0
  have he0 : vNormSq e0 = 1 := by simp [vNormSq, e0]
  exact le_trans (norm_nonneg _)
    (le_csSup (chi2SHGNorm_set_bddAbove T) ⟨e0, e0, he0, he0, rfl⟩)

lemma chi2Contract_le_shgNorm (T : Fin 3 → Fin 3 → Fin 3 → ℂ) (u v : Vec3) :
    ‖chi2Contract T u u v‖ ≤ chi2SHGNorm T * vNormSq u * vNorm v := by
  by_cases hu : u = 0
  · subst hu
    simp [chi2Contract, vNormSq]
  · by_cases hv : v = 0
    · subst hv
      simp [chi2Contract, vNorm, vNormSq]
    · have hupos : 0 < vNorm u := lt_of_le_of_ne (vNorm_nonneg u) (Ne.symm (mt vNorm_eq_zero.mp hu))
      have hvpos : 0 < vNorm v := lt_of_le_of_ne (vNorm_nonneg v) (Ne.symm (mt vNorm_eq_zero.mp hv))
      let cu : ℂ := ((vNorm u)⁻¹ : ℝ)
      let cv : ℂ := ((vNorm v)⁻¹ : ℝ)
      let u1 : Vec3 := cu • u
      let v1 : Vec3 := cv • v
      have hu1 : vNormSq u1 = 1 := by
        rw [vNormSq_smul, Complex.normSq_ofReal, ← vNorm_sq u]
        field_simp [hupos.ne']
      have hv1 : vNormSq v1 = 1 := by
        rw [vNormSq_smul, Complex.normSq_ofReal, ← vNorm_sq v]
        field_simp [hvpos.ne']
      have hle : ‖chi2Contract T u1 u1 v1‖ ≤ chi2SHGNorm T :=
        le_csSup (chi2SHGNorm_set_bddAbove T) ⟨u1, v1, hu1, hv1, rfl⟩
      have hscale : chi2Contract T u1 u1 v1 = (cu * cu * cv) * chi2Contract T u u v := by
        simp only [chi2Contract, u1, v1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun k _ => by ring)))
      rw [hscale, norm_mul, norm_mul, norm_mul] at hle
      have hcu : ‖cu‖ = (vNorm u)⁻¹ := by simp [cu, abs_of_pos hupos]
      have hcv : ‖cv‖ = (vNorm v)⁻¹ := by simp [cv, abs_of_pos hvpos]
      rw [hcu, hcv] at hle
      have hpos_prod : 0 < vNormSq u * vNorm v := mul_pos (by rw [← vNorm_sq]; positivity) hvpos
      have hmul := mul_le_mul_of_nonneg_right hle hpos_prod.le
      have hcancel : (vNorm u)⁻¹ * (vNorm u)⁻¹ * (vNorm v)⁻¹ * ‖chi2Contract T u u v‖ *
          (vNormSq u * vNorm v) = ‖chi2Contract T u u v‖ := by
        rw [← vNorm_sq u]
        field_simp [hupos.ne', hvpos.ne']
      rw [hcancel] at hmul
      linarith

/-! ## 3. Integral Cauchy–Schwarz, AM–GM, and Conversion Optimization -/

/-- Elementary Bochner-integral Cauchy–Schwarz via nonnegative quadratic discriminant. -/
lemma integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ}
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  set A : ℝ := ∫ x, f x ^ 2 ∂μ
  set B : ℝ := ∫ x, f x * g x ∂μ
  set C : ℝ := ∫ x, g x ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    intro t
    have hsub_int : Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    have h1 : 0 ≤ ∫ x, ((t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2) ∂μ := by
      refine integral_nonneg (fun x => ?_)
      change (0 : ℝ) ≤ (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2
      nlinarith [sq_nonneg (t * f x - g x)]
    rw [integral_add hsub_int hg2,
      integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h1
    linarith
  have hA : 0 ≤ A := integral_nonneg (fun x => sq_nonneg _)
  have hC : 0 ≤ C := integral_nonneg (fun x => sq_nonneg _)
  by_cases hA0 : A = 0
  · rw [hA0, zero_mul]
    have hlin : ∀ t : ℝ, 0 ≤ -2 * B * t + C := fun t => by simpa [hA0] using hquad t
    have hB0 : B = 0 := by
      by_contra hB
      have h1 := hlin ((C + 1) / (2 * B))
      have h2 : -2 * B * ((C + 1) / (2 * B)) + C = -1 := by field_simp [hB]; ring
      linarith
    rw [hB0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hquad (B / A)
    have hmul := mul_nonneg hmin hApos.le
    have hid : (A * (B / A) ^ 2 - 2 * B * (B / A) + C) * A = A * C - B ^ 2 := by
      field_simp [hApos.ne']; ring
    rw [hid] at hmul
    linarith

lemma etaCeiling_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) : 0 ≤ etaCeiling Λ := by
  rw [etaCeiling]
  have h1 : 1 ≤ Real.sqrt (1 + Λ) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + Λ) := Real.sqrt_le_sqrt (by linarith)
  exact div_nonneg (by linarith) (by linarith)

lemma etaCeiling_lt_one {Λ : ℝ} (hΛ : 0 ≤ Λ) : etaCeiling Λ < 1 := by
  rw [etaCeiling]
  have hden : 0 < Real.sqrt (1 + Λ) + 1 := by positivity
  rw [div_lt_one hden]
  linarith

lemma etaCeiling_zero : etaCeiling 0 = 0 := by
  simp [etaCeiling]

lemma etaCeiling_mono {Λ₁ Λ₂ : ℝ} (h₁ : 0 ≤ Λ₁) (hle : Λ₁ ≤ Λ₂) :
    etaCeiling Λ₁ ≤ etaCeiling Λ₂ := by
  rw [etaCeiling, etaCeiling]
  set s1 := Real.sqrt (1 + Λ₁)
  set s2 := Real.sqrt (1 + Λ₂)
  have hs1 : 0 < s1 + 1 := by positivity
  have hs2 : 0 < s2 + 1 := by positivity
  rw [div_le_div_iff₀ hs1 hs2]
  have hsle : s1 ≤ s2 := Real.sqrt_le_sqrt (by linarith)
  nlinarith

/-- Core Law 1A/1B/1D concave optimization:
if `0 < Λ`, `0 ≤ x ≤ 1`, `0 ≤ y ≤ x`, and `x² ≤ Λ (1 - x) (x - y)`,
then `x < 1` and `y ≤ (√(1 + Λ) - 1) / (√(1 + Λ) + 1)`. -/
lemma quadratic_conversion_opt {Λ x y : ℝ} (hΛ : 0 < Λ)
    (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (_hy0 : 0 ≤ y)
    (hineq : x ^ 2 ≤ Λ * (1 - x) * (x - y)) :
    x < 1 ∧ y ≤ etaCeiling Λ := by
  have hxlt : x < 1 := by
    by_contra h
    have hxeq : x = 1 := le_antisymm hx1 (not_lt.mp h)
    rw [hxeq] at hineq
    norm_num at hineq
  refine ⟨hxlt, ?_⟩
  have h1mx : 0 < 1 - x := by linarith
  set s := Real.sqrt (1 + Λ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 + Λ := Real.sq_sqrt (by linarith)
  have hΛ_eq : Λ = s ^ 2 - 1 := by linarith
  -- Direct algebraic completion of square:
  -- Λ (1 - x) (etaCeiling Λ - y) ≥ (s (1 - x) - 1)^2 / (s + 1)^2 * ...
  -- Specifically: (s - 1)/(s + 1) - (x - x^2 / (Λ (1 - x)))
  -- = (s (1 - x) - 1)^2 / ((s - 1)(s + 1)^2 (1 - x)) ≥ 0 !
  have hdiff_nonneg :
      0 ≤ (etaCeiling Λ - y) * (Λ * (1 - x)) := by
    have hstep : y * (Λ * (1 - x)) ≤ x * (Λ * (1 - x)) - x ^ 2 := by nlinarith
    have hid : etaCeiling Λ * (Λ * (1 - x)) - (x * (Λ * (1 - x)) - x ^ 2) =
        (s * (1 - x) - 1) ^ 2 := by
      have heta : etaCeiling Λ = (s - 1) / (s + 1) := rfl
      rw [heta, hΛ_eq]
      have hs1_ne : s + 1 ≠ 0 := by linarith
      field_simp [hs1_ne]
      ring
    nlinarith [sq_nonneg (s * (1 - x) - 1)]
  have hden : 0 < Λ * (1 - x) := mul_pos hΛ h1mx
  have hsub : 0 ≤ etaCeiling Λ - y := nonneg_of_mul_nonneg_left hdiff_nonneg hden
  linarith

/-- Strict version of `quadratic_conversion_opt` when `x² < Λ (1 - x) (x - y)` or
`1 - x ≠ 1 / √(1 + Λ)`. -/
lemma quadratic_conversion_opt_strict_of_lt {Λ x y : ℝ} (hΛ : 0 < Λ)
    (hx1 : x < 1) (hineq : x ^ 2 < Λ * (1 - x) * (x - y)) :
    y < etaCeiling Λ := by
  have h1mx : 0 < 1 - x := by linarith
  set s := Real.sqrt (1 + Λ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 + Λ := Real.sq_sqrt (by linarith)
  have hΛ_eq : Λ = s ^ 2 - 1 := by linarith
  have hstep : y * (Λ * (1 - x)) < x * (Λ * (1 - x)) - x ^ 2 := by nlinarith
  have hid : etaCeiling Λ * (Λ * (1 - x)) - (x * (Λ * (1 - x)) - x ^ 2) =
      (s * (1 - x) - 1) ^ 2 := by
    have heta : etaCeiling Λ = (s - 1) / (s + 1) := rfl
    rw [heta, hΛ_eq]
    have hs1_ne : s + 1 ≠ 0 := by linarith
    field_simp [hs1_ne]
    ring
  have hdiff_pos : 0 < (etaCeiling Λ - y) * (Λ * (1 - x)) := by
    nlinarith [sq_nonneg (s * (1 - x) - 1)]
  have hden : 0 < Λ * (1 - x) := mul_pos hΛ h1mx
  have hsub : 0 < etaCeiling Λ - y := pos_of_mul_pos_left hdiff_pos hden.le
  linarith

/-- Three-term AM–GM inequality `3 (a b c)^(1/3) ≤ a + b + c` for nonnegative reals. -/
lemma three_term_am_gm {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * (a * b * c) ^ ((1 / 3 : ℝ)) ≤ a + b + c := by
  set x := a ^ ((1 / 3 : ℝ))
  set y := b ^ ((1 / 3 : ℝ))
  set z := c ^ ((1 / 3 : ℝ))
  have hx : 0 ≤ x := Real.rpow_nonneg ha _
  have hy : 0 ≤ y := Real.rpow_nonneg hb _
  have hz : 0 ≤ z := Real.rpow_nonneg hc _
  have hx3 : x ^ 3 = a := by
    rw [show (3 : ℕ) = (3 : ℕ) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  have hy3 : y ^ 3 = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  have hz3 : z ^ 3 = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
  have hprod : (a * b * c) ^ ((1 / 3 : ℝ)) = x * y * z := by
    rw [Real.mul_rpow (mul_nonneg ha hb) hc, Real.mul_rpow ha hb]
  rw [hprod, ← hx3, ← hy3, ← hz3]
  have hid : x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z) =
      (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by ring
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

/-! ## 4. Complex-Symmetric Takagi Numerical Radius Identity (Horn–Johnson Cor. 4.4.4(c)) -/

/-- For any complex symmetric matrix `G = Gᵀ ∈ ℂⁿˣⁿ`, the symmetric quadratic radius equals
the spectral operator norm: `sup_{|u|=1} |uᵀ G u| = ‖G‖_op`.
Proved directly from Mathlib's Hermitian spectral theorem on `Gᴴ G` without external postulates. -/
theorem matTakagiRadius_eq_matOpNorm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG : Gᵀ = G) :
    matTakagiRadius G = matOpNorm G := by
  have hG_conj : Gᴴ = matConj G := by
    ext i j
    have hij := congrFun (congrFun hG j) i
    simp only [Matrix.conjTranspose_apply, matConj, Matrix.of_apply]
    rw [← hij]
    rfl
  have hsym_le : ∀ u : Fin n → ℂ, ‖matSymQuad G u‖ ≤ matOpNorm G * vNormSq u := by
    intro u
    have hrew : matSymQuad G u = matBilinForm G (vecConj u) u := by
      simp only [matSymQuad, matBilinForm, vInner, Matrix.mulVec, dotProduct, vecConj,
        star_star, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hrew]
    calc ‖matBilinForm G (vecConj u) u‖
        ≤ matOpNorm G * vNorm (vecConj u) * vNorm u := matBilinForm_le_opNorm G (vecConj u) u
      _ = matOpNorm G * (vNorm u ^ 2) := by rw [vNorm_vecConj]; ring
      _ = matOpNorm G * vNormSq u := by rw [vNorm_sq]
  have hbdd : BddAbove { r : ℝ | ∃ u : Fin n → ℂ, vNormSq u = 1 ∧ r = ‖matSymQuad G u‖ } := by
    refine ⟨matOpNorm G, ?_⟩
    rintro r ⟨u, hu, rfl⟩
    simpa [hu] using hsym_le u
  by_cases hn : n = 0
  · subst hn
    have h1 : { r : ℝ | ∃ u : Fin 0 → ℂ, vNormSq u = 1 ∧ r = ‖matSymQuad G u‖ } = ∅ := by
      ext r; simp [vNormSq]
    have h2 : { r : ℝ | ∃ u : Fin 0 → ℂ, vNormSq u = 1 ∧ r = vNorm (G.mulVec u) } = ∅ := by
      ext r; simp [vNormSq]
    rw [matTakagiRadius, matOpNorm, h1, h2]
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hne : ({ r : ℝ | ∃ u : Fin n → ℂ, vNormSq u = 1 ∧ r = ‖matSymQuad G u‖ }).Nonempty := by
    let e0 : Fin n → ℂ := fun j => if j = ⟨0, hpos⟩ then 1 else 0
    exact ⟨‖matSymQuad G e0‖, e0, by simp [vNormSq, e0], rfl⟩
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro r ⟨u, hu, rfl⟩
    simpa [hu] using hsym_le u
  · -- Lower bound: use an eigenvector of the Hermitian PSD matrix `M = Gᴴ * G`
    let M : Matrix (Fin n) (Fin n) ℂ := Gᴴ * G
    have hM : M.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    -- Find index `i₀` maximizing eigenvalue `hM.eigenvalues`
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ hM.eigenvalues huniv
    set lamMax : ℝ := hM.eigenvalues i0
    -- Eigenvector `v` of `M = Gᴴ * G` with `vNormSq v = 1` and `M *ᵥ v = lamMax • v`
    let v : Fin n → ℂ := fun j => (hM.eigenvectorBasis i0).ofLp j
    have hv_norm : vNormSq v = 1 := by
      have h1 : ‖hM.eigenvectorBasis i0‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i0
      have h2 : ‖hM.eigenvectorBasis i0‖ ^ 2 = vNormSq v := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [vNormSq, v, Complex.normSq_eq_norm_sq]
      rw [← h2, h1, one_pow]
    have hMv : M.mulVec v = (lamMax : ℂ) • v := by
      have heig := hM.mulVec_eigenvectorBasis i0
      simpa [M, v, lamMax] using heig
    have hlam_nonneg : 0 ≤ lamMax := by
      have hq : matQuadForm M v = (lamMax : ℂ) := by
        rw [matQuadForm, hMv, vInner_smul_right, vInner_self, hv_norm, Complex.ofReal_one, mul_one]
      have hGv : matQuadForm M v = (vNormSq (G.mulVec v) : ℂ) := by
        rw [matQuadForm, ← Matrix.mulVec_mulVec, vInner_mulVec_right,
          Matrix.conjTranspose_conjTranspose, vInner_self]
      have hre := congrArg Complex.re (hq.symm.trans hGv)
      simp only [Complex.ofReal_re] at hre
      rw [hre]
      exact vNormSq_nonneg _
    -- First show `matOpNorm G ≤ Real.sqrt lamMax`
    have hop_le : matOpNorm G ≤ Real.sqrt lamMax := by
      have hne_op : ({ r : ℝ | ∃ u : Fin n → ℂ, vNormSq u = 1 ∧ r = vNorm (G.mulVec u) }).Nonempty := by
        exact ⟨vNorm (G.mulVec v), v, hv_norm, rfl⟩
      refine csSup_le hne_op ?_
      rintro r ⟨u, hu, rfl⟩
      rw [vNorm]
      apply Real.sqrt_le_sqrt
      -- Expand `u` in `hM.eigenvectorBasis`
      let uE : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 u
      have huE_sq : ∑ i : Fin n, ‖inner ℂ (hM.eigenvectorBasis i) uE‖ ^ 2 = 1 := by
        have hparse := hM.eigenvectorBasis.sum_sq_norm_inner_right uE
        have huE_norm : ‖uE‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simpa [uE, vNormSq, Complex.normSq_eq_norm_sq] using hu
        linarith
      -- Express `vNormSq (G *ᵥ u) = Re (u† M u) = ∑ i, λ_i * |⟨e_i, u⟩|^2`
      have hMquad : (vNormSq (G.mulVec u) : ℂ) = matQuadForm M u := by
        rw [matQuadForm, ← Matrix.mulVec_mulVec, vInner_mulVec_right,
          Matrix.conjTranspose_conjTranspose, vInner_self]
      have hspectral : matQuadForm M u =
          ∑ i : Fin n, (hM.eigenvalues i : ℂ) * ((‖inner ℂ (hM.eigenvectorBasis i) uE‖ ^ 2 : ℝ) : ℂ) := by
        have hsum := hM.eigenvectorBasis.sum_repr' uE
        have hu_eq : u = ∑ i : Fin n, (inner ℂ (hM.eigenvectorBasis i) uE) •
            (fun j => (hM.eigenvectorBasis i).ofLp j) := by
          ext j
          have hj := congrFun (congrArg WithLp.ofLp hsum.symm) j
          simpa [uE] using hj
        have hMu : M.mulVec u = ∑ i : Fin n,
            ((inner ℂ (hM.eigenvectorBasis i) uE) * (hM.eigenvalues i : ℂ)) •
              (fun j => (hM.eigenvectorBasis i).ofLp j) := by
          conv_lhs => rw [hu_eq]
          rw [Matrix.mulVec_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis i]
          ext j; simp [Complex.real_smul]; ring
        rw [matQuadForm, hMu]
        have hvin : ∀ (c : Fin n → ℂ),
            vInner u (∑ i : Fin n, c i • (fun j => (hM.eigenvectorBasis i).ofLp j)) =
              ∑ i : Fin n, c i * star (inner ℂ (hM.eigenvectorBasis i) uE) := by
          intro c
          simp only [vInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hinner : inner ℂ (hM.eigenvectorBasis i) uE =
              ∑ j : Fin n, star ((hM.eigenvectorBasis i).ofLp j) * u j := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, uE, mul_comm]
          rw [hinner, star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by simp only [star_mul', star_star]; ring)
        rw [hvin]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hns : (inner ℂ (hM.eigenvectorBasis i) uE) * star (inner ℂ (hM.eigenvectorBasis i) uE) =
            ((‖inner ℂ (hM.eigenvectorBasis i) uE‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        calc (inner ℂ (hM.eigenvectorBasis i) uE) * (hM.eigenvalues i : ℂ) *
              star (inner ℂ (hM.eigenvectorBasis i) uE)
            = (hM.eigenvalues i : ℂ) *
              ((inner ℂ (hM.eigenvectorBasis i) uE) * star (inner ℂ (hM.eigenvectorBasis i) uE)) := by ring
          _ = (hM.eigenvalues i : ℂ) * ((‖inner ℂ (hM.eigenvectorBasis i) uE‖ ^ 2 : ℝ) : ℂ) := by
              rw [hns]
      have hre := congrArg Complex.re (hMquad.trans hspectral)
      simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im,
        mul_zero, sub_zero] at hre
      rw [hre]
      calc ∑ i : Fin n, hM.eigenvalues i * ‖inner ℂ (hM.eigenvectorBasis i) uE‖ ^ 2
          ≤ ∑ i : Fin n, lamMax * ‖inner ℂ (hM.eigenvectorBasis i) uE‖ ^ 2 := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            exact mul_le_mul_of_nonneg_right (hi0_max i (Finset.mem_univ i)) (sq_nonneg _)
        _ = lamMax * ∑ i : Fin n, ‖inner ℂ (hM.eigenvectorBasis i) uE‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = lamMax := by rw [huE_sq, mul_one]
    -- Now show `Real.sqrt lamMax ≤ matTakagiRadius G` using `w = v + vecConj (σ⁻¹ • G *ᵥ v)`
    set σ : ℝ := Real.sqrt lamMax
    by_cases hσ : σ = 0
    · calc matOpNorm G ≤ σ := hop_le
        _ = 0 := hσ
        _ ≤ matTakagiRadius G :=
            le_trans (norm_nonneg _) (le_csSup hbdd ⟨v, hv_norm, rfl⟩)
    · have hσ_pos : 0 < σ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hσ)
      have hσ_sq : σ ^ 2 = lamMax := Real.sq_sqrt hlam_nonneg
      let y : Fin n → ℂ := ((σ⁻¹ : ℝ) : ℂ) • (G.mulVec v)
      have hGy_conj : G.mulVec (vecConj y) = (σ : ℂ) • vecConj v := by
        have hM_eq : (matConj G).mulVec (G.mulVec v) = (lamMax : ℂ) • v := by
          rw [← hG_conj, Matrix.mulVec_mulVec]; exact hMv
        have hconj_mul : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ),
            vecConj ((matConj A).mulVec x) = A.mulVec (vecConj x) := by
          intro A x; ext i
          simp [vecConj, matConj, Matrix.mulVec, dotProduct]
        have h1 : G.mulVec (vecConj (G.mulVec v)) = (lamMax : ℂ) • vecConj v := by
          rw [← hconj_mul G (G.mulVec v), hM_eq]
          ext i; simp [vecConj]
        have hy_conj : vecConj y = ((σ⁻¹ : ℝ) : ℂ) • vecConj (G.mulVec v) := by
          ext i; simp [y, vecConj]
        rw [hy_conj, Matrix.mulVec_smul, h1, smul_smul]
        congr 1
        rw [← hσ_sq]
        have hcalc : (σ⁻¹ * σ ^ 2 : ℝ) = σ := by field_simp [hσ_pos.ne']
        exact_mod_cast hcalc
      have hGv_eq : G.mulVec v = (σ : ℂ) • y := by
        simp only [y, smul_smul]
        have h1 : ((σ : ℂ) * ((σ⁻¹ : ℝ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hσ_pos.ne', Complex.ofReal_one]
        rw [h1, one_smul]
      -- Case split on `w = v + vecConj y = 0` vs `≠ 0`
      let w : Fin n → ℂ := v + vecConj y
      by_cases hw : w = 0
      · -- `vecConj y = -v`, so `y = -vecConj v`, hence `G *ᵥ v = (-σ) • vecConj v`
        have hy_eq : y = -(vecConj v) := by
          ext i
          have hi := congrFun hw i
          have hi' : v i + star (y i) = 0 := hi
          have hstar := congrArg star hi'
          simp only [star_add, star_star, star_zero] at hstar
          simp only [Pi.neg_apply, vecConj]
          exact eq_neg_of_add_eq_zero_right hstar
        have hGv_neg : G.mulVec v = (-(σ : ℂ)) • vecConj v := by
          rw [hGv_eq, hy_eq, smul_neg, neg_smul]
        have hquad : matSymQuad G v = (-(σ : ℂ)) * (vNormSq v : ℂ) := by
          have hrew : matSymQuad G v = vInner (vecConj v) (G.mulVec v) := by
            simp only [matSymQuad, vInner, Matrix.mulVec, dotProduct, vecConj,
              star_star, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
          rw [hrew, hGv_neg, vInner_smul_right, vInner_self, vNormSq_vecConj]
        have hnorm : ‖matSymQuad G v‖ = σ := by
          rw [hquad, hv_norm, Complex.ofReal_one, mul_one, norm_neg, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hσ_pos]
        exact le_trans hop_le (hnorm ▸ le_csSup hbdd ⟨v, hv_norm, rfl⟩)
      · -- `w ≠ 0` and `G *ᵥ w = σ • vecConj w`!
        have hGw : G.mulVec w = (σ : ℂ) • vecConj w := by
          rw [show w = v + vecConj y from rfl, Matrix.mulVec_add, hGv_eq, hGy_conj,
            ← smul_add]
          congr 1
          ext i
          simp [vecConj, add_comm]
        have hw_pos : 0 < vNorm w :=
          lt_of_le_of_ne (vNorm_nonneg w) (Ne.symm (mt vNorm_eq_zero.mp hw))
        let u : Fin n → ℂ := (((vNorm w)⁻¹ : ℝ) : ℂ) • w
        have hu_norm : vNormSq u = 1 := by
          rw [show u = (((vNorm w)⁻¹ : ℝ) : ℂ) • w from rfl,
            vNormSq_smul, Complex.normSq_ofReal, ← vNorm_sq w]
          field_simp [hw_pos.ne']
        have hGu : G.mulVec u = (σ : ℂ) • vecConj u := by
          have huc : vecConj u = (((vNorm w)⁻¹ : ℝ) : ℂ) • vecConj w := by
            ext i; simp [u, vecConj]
          rw [show u = (((vNorm w)⁻¹ : ℝ) : ℂ) • w from rfl, Matrix.mulVec_smul, hGw, huc,
            smul_smul, smul_smul, mul_comm]
        have hquad : matSymQuad G u = (σ : ℂ) * (vNormSq u : ℂ) := by
          have hrew : matSymQuad G u = vInner (vecConj u) (G.mulVec u) := by
            simp only [matSymQuad, vInner, Matrix.mulVec, dotProduct, vecConj,
              star_star, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
          rw [hrew, hGu, vInner_smul_right, vInner_self, vNormSq_vecConj]
        have hnorm : ‖matSymQuad G u‖ = σ := by
          rw [hquad, hu_norm, Complex.ofReal_one, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hσ_pos]
        exact le_trans hop_le (hnorm ▸ le_csSup hbdd ⟨u, hu_norm, rfl⟩)

/-- Polarization + scaling optimization for complex symmetric matrices `G = Gᵀ` and passive
real symmetric PSD loss tensors `E`: the single-vector Takagi bound Eq. (14)
`‖uᵀ G u‖ ≤ γ Re(u† E u)` for all `u` implies the two-vector whitened bilinear bound
`‖x† G y‖ ≤ γ √(Re(x† E x)) √(Re(y† E y))` for all `x, y` (including anisotropic/singular `E`). -/
lemma symBilin_le_of_symQuad_le {n : ℕ}
    (G E : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ)
    (hG : Gᵀ = G)
    (hE_conj : ∀ u : Fin n → ℂ, (matQuadForm E (vecConj u)).re = (matQuadForm E u).re)
    (hE_psd : ∀ u : Fin n → ℂ, 0 ≤ (matQuadForm E u).re)
    (hγ : 0 ≤ γ)
    (h_single : ∀ u : Fin n → ℂ, ‖matSymQuad G u‖ ≤ γ * (matQuadForm E u).re)
    (x y : Fin n → ℂ) :
    ‖matBilinForm G x y‖ ≤
      γ * Real.sqrt (matQuadForm E x).re * Real.sqrt (matQuadForm E y).re := by
  set a : Fin n → ℂ := vecConj x
  set A : ℝ := (matQuadForm E x).re
  set B : ℝ := (matQuadForm E y).re
  have hA : 0 ≤ A := hE_psd x
  have hB : 0 ≤ B := hE_psd y
  have hqa : (matQuadForm E a).re = A := hE_conj x
  have hpol : ∀ p q : Fin n → ℂ,
      matSymQuad G (p + q) - matSymQuad G (p - q) = 4 * matBilinForm G (vecConj p) q := by
    intro p q
    have hdiff : matSymQuad G (p + q) - matSymQuad G (p - q) =
        2 * (∑ i : Fin n, ∑ j : Fin n, p i * G i j * q j) +
        2 * (∑ i : Fin n, ∑ j : Fin n, q i * G i j * p j) := by
      unfold matSymQuad
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hsym : (∑ i : Fin n, ∑ j : Fin n, q i * G i j * p j) =
        ∑ i : Fin n, ∑ j : Fin n, p i * G i j * q j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have hGij : G j i = G i j := by
        have := congrFun (congrFun hG i) j
        simpa [Matrix.transpose_apply] using this
      rw [hGij]; ring
    have hbil : matBilinForm G (vecConj p) q = ∑ i : Fin n, ∑ j : Fin n, p i * G i j * q j := by
      simp only [matBilinForm, vInner, Matrix.mulVec, dotProduct, vecConj, star_star, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hdiff, hsym, hbil]; ring
  have hpara : ∀ p q : Fin n → ℂ,
      matQuadForm E (p + q) + matQuadForm E (p - q) =
        2 * matQuadForm E p + 2 * matQuadForm E q := by
    intro p q
    simp only [matQuadForm, Matrix.mulVec_add, Matrix.mulVec_sub,
      vInner_add_left, vInner_sub_left, vInner_add_right, vInner_sub_right]
    ring
  have hscale : ∀ t : ℝ, 0 < t →
      ‖matBilinForm G x y‖ ≤ (γ / 2) * (t ^ 2 * A + t⁻¹ ^ 2 * B) := by
    intro t ht
    set p : Fin n → ℂ := (t : ℂ) • a
    set q : Fin n → ℂ := ((t⁻¹ : ℝ) : ℂ) • y
    have hpq_bil : matBilinForm G (vecConj p) q = matBilinForm G x y := by
      have hvp : vecConj p = (t : ℂ) • x := by
        ext i; simp [p, a, vecConj]
      rw [hvp, matBilinForm, Matrix.mulVec_smul, vInner_smul_left, vInner_smul_right]
      simp only [Complex.star_def, Complex.conj_ofReal]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_mul]
      rfl
    have hqp : (matQuadForm E p).re = t ^ 2 * A := by
      have h1 : matQuadForm E p = ((t ^ 2 : ℝ) : ℂ) * matQuadForm E a := by
        simp only [matQuadForm, p, Matrix.mulVec_smul, vInner_smul_left, vInner_smul_right,
          Complex.star_def, Complex.conj_ofReal, sq]
        push_cast; ring
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hqa]
    have hqq : (matQuadForm E q).re = t⁻¹ ^ 2 * B := by
      have h1 : matQuadForm E q = ((t⁻¹ ^ 2 : ℝ) : ℂ) * matQuadForm E y := by
        simp only [matQuadForm, q, Matrix.mulVec_smul, vInner_smul_left, vInner_smul_right,
          Complex.star_def, Complex.conj_ofReal, sq]
        push_cast; ring
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h4 : 4 * ‖matBilinForm G x y‖ ≤
        γ * ((matQuadForm E (p + q)).re + (matQuadForm E (p - q)).re) := by
      have heq := hpol p q
      rw [hpq_bil] at heq
      have hnorm : 4 * ‖matBilinForm G x y‖ = ‖matSymQuad G (p + q) - matSymQuad G (p - q)‖ := by
        rw [heq, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      rw [hnorm]
      calc ‖matSymQuad G (p + q) - matSymQuad G (p - q)‖
          ≤ ‖matSymQuad G (p + q)‖ + ‖matSymQuad G (p - q)‖ := norm_sub_le _ _
        _ ≤ γ * (matQuadForm E (p + q)).re + γ * (matQuadForm E (p - q)).re :=
            add_le_add (h_single (p + q)) (h_single (p - q))
        _ = γ * ((matQuadForm E (p + q)).re + (matQuadForm E (p - q)).re) := by ring
    have hsum_re : (matQuadForm E (p + q)).re + (matQuadForm E (p - q)).re =
        2 * (t ^ 2 * A + t⁻¹ ^ 2 * B) := by
      have hre := congrArg Complex.re (hpara p q)
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero] at hre
      rw [hqp, hqq] at hre
      linarith
    rw [hsum_re] at h4
    linarith
  set c : ℝ := ‖matBilinForm G x y‖
  have hc_nn : 0 ≤ c := norm_nonneg _
  by_cases hA0 : A = 0
  · have hc0 : c = 0 := by
      by_contra hne
      have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hne)
      set t : ℝ := Real.sqrt (γ * B / c + 1)
      have ht2 : t ^ 2 = γ * B / c + 1 := Real.sq_sqrt (by positivity)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have hst := hscale t ht_pos
      rw [hA0, mul_zero, zero_add] at hst
      have hmul := mul_le_mul_of_nonneg_right hst (sq_nonneg t)
      have hcancel : (γ / 2) * (t⁻¹ ^ 2 * B) * t ^ 2 = (γ * B) / 2 := by
        field_simp [ht_pos.ne']
      rw [hcancel, ht2] at hmul
      have hlhs : c * (γ * B / c + 1) = γ * B + c := by field_simp [hc_pos.ne']
      nlinarith [mul_nonneg hγ hB]
    rw [hc0, hA0, Real.sqrt_zero, mul_zero, zero_mul]
  · by_cases hB0 : B = 0
    · have hc0 : c = 0 := by
        by_contra hne
        have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hne)
        set s : ℝ := Real.sqrt (γ * A / c + 1)
        have hs2 : s ^ 2 = γ * A / c + 1 := Real.sq_sqrt (by positivity)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
        have hst := hscale s⁻¹ (inv_pos.mpr hs_pos)
        rw [hB0, mul_zero, add_zero] at hst
        have hmul := mul_le_mul_of_nonneg_right hst (sq_nonneg s)
        have hcancel : (γ / 2) * ((s⁻¹) ^ 2 * A) * s ^ 2 = (γ * A) / 2 := by
          field_simp [hs_pos.ne']
        rw [hcancel, hs2] at hmul
        have hlhs : c * (γ * A / c + 1) = γ * A + c := by field_simp [hc_pos.ne']
        nlinarith [mul_nonneg hγ hA]
      rw [hc0, hB0, Real.sqrt_zero, mul_zero]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
      have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
      set t : ℝ := Real.sqrt (Real.sqrt B / Real.sqrt A)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hsB hsA)
      have ht2 : t ^ 2 = Real.sqrt B / Real.sqrt A := Real.sq_sqrt (div_pos hsB hsA).le
      have hti2 : t⁻¹ ^ 2 = Real.sqrt A / Real.sqrt B := by
        rw [inv_pow, ht2, inv_div]
      have hst := hscale t ht_pos
      rw [ht2, hti2] at hst
      have hterm1 : (Real.sqrt B / Real.sqrt A) * A = Real.sqrt A * Real.sqrt B := by
        calc (Real.sqrt B / Real.sqrt A) * A
            = (Real.sqrt B / Real.sqrt A) * (Real.sqrt A * Real.sqrt A) := by
                rw [Real.mul_self_sqrt hA]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsA.ne']
      have hterm2 : (Real.sqrt A / Real.sqrt B) * B = Real.sqrt A * Real.sqrt B := by
        calc (Real.sqrt A / Real.sqrt B) * B
            = (Real.sqrt A / Real.sqrt B) * (Real.sqrt B * Real.sqrt B) := by
                rw [Real.mul_self_sqrt hB]
          _ = Real.sqrt A * Real.sqrt B := by field_simp [hsB.ne']
      rw [hterm1, hterm2] at hst
      linarith

end QuadraticOpticsLaws
