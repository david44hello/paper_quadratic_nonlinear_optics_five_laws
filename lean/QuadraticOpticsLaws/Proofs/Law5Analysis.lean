-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuadraticOpticsLaws.Proofs.Law5Bullets
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# QuadraticOpticsLaws.Proofs.Law5Analysis

Function-level analytical proofs for Theorem 5 (Laws 5A, 5B, 5C) on actual
`Space3 → ℂ` and `ℝ → ℂ` envelopes using Mathlib Bochner integrals, Hölder's
inequality, diagonal coordinate rescaling, 1D/3D integration by parts,
unconditional 1D Agmon inequality, unconditional 1D/3D Heisenberg–Weyl and
two-component Manley–Rowe uncertainty, and 3D stationary Nehari & Pohozaev
virial identities.
-/

@[expose] public section

namespace QuadraticOpticsLaws

open scoped BigOperators ComplexConjugate Pointwise
open MeasureTheory Filter

/-! ## 1. Bochner Hölder Inequality & `L²–L⁶` / Cubic Interpolation -/

/-- General Bochner-integral Hölder inequality for nonnegative real functions
with conjugate exponents `1 < p, q`, `1/p + 1/q = 1`, proved directly from
`Real.young_inequality_of_nonneg`. -/
lemma integral_mul_le_rpow_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {f g : α → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp : Integrable (fun x => f x ^ p) μ)
    (hgq : Integrable (fun x => g x ^ q) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤
      (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hpq_conj : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp, by simpa [one_div] using hpq⟩
  set Ip : ℝ := ∫ x, f x ^ p ∂μ
  set Iq : ℝ := ∫ x, g x ^ q ∂μ
  have hIp_nn : 0 ≤ Ip := integral_nonneg (fun x => Real.rpow_nonneg (hf_nn x) p)
  have hIq_nn : 0 ≤ Iq := integral_nonneg (fun x => Real.rpow_nonneg (hg_nn x) q)
  by_cases hIp0 : Ip = 0
  · have hae : (fun x => f x ^ p) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (hf_nn x) p) hfp).mp hIp0
    have hfg0 : (fun x => f x * g x) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [hae] with x hx
      have hfx : f x = 0 := by
        by_contra hne
        have hpos : 0 < f x := lt_of_le_of_ne (hf_nn x) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos p).ne' hx
      simp [hfx]
    rw [integral_congr_ae hfg0, integral_zero]
    exact mul_nonneg (Real.rpow_nonneg hIp_nn _) (Real.rpow_nonneg hIq_nn _)
  · by_cases hIq0 : Iq = 0
    · have hae : (fun x => g x ^ q) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (hg_nn x) q) hgq).mp hIq0
      have hfg0 : (fun x => f x * g x) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
        filter_upwards [hae] with x hx
        have hgx : g x = 0 := by
          by_contra hne
          have hpos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hne)
          exact (Real.rpow_pos_of_pos hpos q).ne' hx
        simp [hgx]
      rw [integral_congr_ae hfg0, integral_zero]
      exact mul_nonneg (Real.rpow_nonneg hIp_nn _) (Real.rpow_nonneg hIq_nn _)
    · have hIp_pos : 0 < Ip := lt_of_le_of_ne hIp_nn (Ne.symm hIp0)
      have hIq_pos : 0 < Iq := lt_of_le_of_ne hIq_nn (Ne.symm hIq0)
      set A : ℝ := Ip ^ (1 / p)
      set B : ℝ := Iq ^ (1 / q)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos hIp_pos _
      have hB_pos : 0 < B := Real.rpow_pos_of_pos hIq_pos _
      have hAp : A ^ p = Ip := by
        simp only [A, ← Real.rpow_mul hIp_nn]
        rw [one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hBq : B ^ q = Iq := by
        simp only [B, ← Real.rpow_mul hIq_nn]
        rw [one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have hpw : ∀ x, (f x * g x) / (A * B) ≤
          (1 / (p * Ip)) * f x ^ p + (1 / (q * Iq)) * g x ^ q := by
        intro x
        have hy := Real.young_inequality_of_nonneg (div_nonneg (hf_nn x) hA_pos.le)
          (div_nonneg (hg_nn x) hB_pos.le) hpq_conj
        rw [Real.div_rpow (hf_nn x) hA_pos.le, Real.div_rpow (hg_nn x) hB_pos.le,
          hAp, hBq] at hy
        have hl : (f x / A) * (g x / B) = (f x * g x) / (A * B) := by ring
        have hr1 : f x ^ p / Ip / p = (1 / (p * Ip)) * f x ^ p := by ring
        have hr2 : g x ^ q / Iq / q = (1 / (q * Iq)) * g x ^ q := by ring
        linarith
      have hint_l : Integrable (fun x => (f x * g x) / (A * B)) μ := hfg.div_const (A * B)
      have hint_r : Integrable (fun x =>
          (1 / (p * Ip)) * f x ^ p + (1 / (q * Iq)) * g x ^ q) μ :=
        (hfp.const_mul _).add (hgq.const_mul _)
      have hle := integral_mono hint_l hint_r hpw
      rw [integral_div, integral_add (hfp.const_mul _) (hgq.const_mul _),
        integral_const_mul, integral_const_mul] at hle
      have hrhs : (1 / (p * Ip)) * Ip + (1 / (q * Iq)) * Iq = 1 := by
        have h1 : (1 / (p * Ip)) * Ip = 1 / p := by field_simp [hp_pos.ne', hIp_pos.ne']
        have h2 : (1 / (q * Iq)) * Iq = 1 / q := by field_simp [hq_pos.ne', hIq_pos.ne']
        linarith
      rw [hrhs, div_le_one (mul_pos hA_pos hB_pos)] at hle
      exact hle

/-- `L²–L⁶` interpolation to `L³`: `∫ ‖u‖³ ≤ (∫ |u|²)^(3/4) * (∫ ‖u‖⁶)^(1/4)`. -/
lemma l3_le_l2_l6 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : α → ℂ)
    (hl2 : Integrable (fun x => Complex.normSq (u x)) μ)
    (hl3 : Integrable (fun x => ‖u x‖ ^ (3 : ℕ)) μ)
    (hl6 : Integrable (fun x => ‖u x‖ ^ (6 : ℕ)) μ) :
    ∫ x, ‖u x‖ ^ (3 : ℕ) ∂μ ≤
      (∫ x, Complex.normSq (u x) ∂μ) ^ ((3 / 4 : ℝ)) *
        (∫ x, ‖u x‖ ^ (6 : ℕ) ∂μ) ^ ((1 / 4 : ℝ)) := by
  have hf_eq : ∀ x, (‖u x‖ ^ ((3 / 2 : ℝ))) ^ ((4 / 3 : ℝ)) = Complex.normSq (u x) := by
    intro x
    rw [← Real.rpow_mul (norm_nonneg _), show (3 / 2 : ℝ) * (4 / 3 : ℝ) = (2 : ℝ) by norm_num,
      Real.rpow_two, Complex.normSq_eq_norm_sq]
  have hg_eq : ∀ x, (‖u x‖ ^ ((3 / 2 : ℝ))) ^ ((4 : ℝ)) = ‖u x‖ ^ (6 : ℕ) := by
    intro x
    rw [← Real.rpow_mul (norm_nonneg _), show (3 / 2 : ℝ) * (4 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hprod_eq : ∀ x, ‖u x‖ ^ ((3 / 2 : ℝ)) * ‖u x‖ ^ ((3 / 2 : ℝ)) = ‖u x‖ ^ (3 : ℕ) := by
    intro x
    by_cases hu : ‖u x‖ = 0
    · simp [hu, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    · have hpos : 0 < ‖u x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
      rw [← Real.rpow_add hpos, show (3 / 2 : ℝ) + (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
  have h := integral_mul_le_rpow_of_nonneg (μ := μ)
    (p := 4 / 3) (q := 4) (by norm_num) (by norm_num) (by norm_num)
    (f := fun x => ‖u x‖ ^ ((3 / 2 : ℝ))) (g := fun x => ‖u x‖ ^ ((3 / 2 : ℝ)))
    (fun x => Real.rpow_nonneg (norm_nonneg _) _)
    (fun x => Real.rpow_nonneg (norm_nonneg _) _)
    (by simpa only [hf_eq] using hl2)
    (by simpa only [hg_eq] using hl6)
    (by simpa only [hprod_eq] using hl3)
  simpa only [hprod_eq, hf_eq, hg_eq, show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num] using h

/-- `L²–L⁶` interpolation to `L⁴` via Cauchy–Schwarz:
`(∫ ‖u‖⁴)^(1/2) ≤ (∫ |u|²)^(1/4) * (∫ ‖u‖⁶)^(1/4)`. -/
lemma l4_sq_le_l2_l6 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : α → ℂ)
    (hl2 : Integrable (fun x => Complex.normSq (u x)) μ)
    (hl4 : Integrable (fun x => ‖u x‖ ^ (4 : ℕ)) μ)
    (hl6 : Integrable (fun x => ‖u x‖ ^ (6 : ℕ)) μ) :
    Real.sqrt (∫ x, ‖u x‖ ^ (4 : ℕ) ∂μ) ≤
      (∫ x, Complex.normSq (u x) ∂μ) ^ ((1 / 4 : ℝ)) *
        (∫ x, ‖u x‖ ^ (6 : ℕ) ∂μ) ^ ((1 / 4 : ℝ)) := by
  have hcs := integral_mul_sq_le (μ := μ)
    (f := fun x => ‖u x‖) (g := fun x => ‖u x‖ ^ (3 : ℕ))
    (by simpa only [Complex.normSq_eq_norm_sq] using hl2)
    (by convert hl6 using 1; ext x; ring)
    (by convert hl4 using 1; ext x; ring)
  have hrew : (∫ x, ‖u x‖ * ‖u x‖ ^ (3 : ℕ) ∂μ) = ∫ x, ‖u x‖ ^ (4 : ℕ) ∂μ := by
    congr 1; ext x; ring
  have hrew2 : (∫ x, ‖u x‖ ^ 2 ∂μ) = ∫ x, Complex.normSq (u x) ∂μ := by
    congr 1; ext x; exact (Complex.normSq_eq_norm_sq _).symm
  have hrew6 : (∫ x, (‖u x‖ ^ (3 : ℕ)) ^ 2 ∂μ) = ∫ x, ‖u x‖ ^ (6 : ℕ) ∂μ := by
    congr 1; ext x; ring
  rw [hrew, hrew2, hrew6] at hcs
  have hI2 : 0 ≤ ∫ x, Complex.normSq (u x) ∂μ := integral_nonneg (fun _ => Complex.normSq_nonneg _)
  have hI4 : 0 ≤ ∫ x, ‖u x‖ ^ (4 : ℕ) ∂μ := integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 4)
  have hI6 : 0 ≤ ∫ x, ‖u x‖ ^ (6 : ℕ) ∂μ := integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 6)
  have h1 : ∫ x, ‖u x‖ ^ (4 : ℕ) ∂μ ≤
      Real.sqrt (∫ x, Complex.normSq (u x) ∂μ) * Real.sqrt (∫ x, ‖u x‖ ^ (6 : ℕ) ∂μ) := by
    rw [← Real.sqrt_mul hI2, ← Real.sqrt_sq hI4]
    exact Real.sqrt_le_sqrt hcs
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (Real.sqrt_nonneg _)] at h2
  have hs2 : Real.sqrt (Real.sqrt (∫ x, Complex.normSq (u x) ∂μ)) =
      (∫ x, Complex.normSq (u x) ∂μ) ^ ((1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hI2]; norm_num
  have hs6 : Real.sqrt (Real.sqrt (∫ x, ‖u x‖ ^ (6 : ℕ) ∂μ)) =
      (∫ x, ‖u x‖ ^ (6 : ℕ) ∂μ) ^ ((1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hI6]; norm_num
  rwa [hs2, hs6] at h2

/-- Symmetric cubic Hölder inequality (`p = 3/2, q = 3`):
`∫ |A₁|² |A₂| ≤ (∫ |A₁|³)^(2/3) * (∫ |A₂|³)^(1/3)`. -/
lemma cubic_le_l3_sym {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A1 A2 : α → ℂ)
    (hl3_1 : Integrable (fun x => ‖A1 x‖ ^ (3 : ℕ)) μ)
    (hl3_2 : Integrable (fun x => ‖A2 x‖ ^ (3 : ℕ)) μ)
    (hcubic : Integrable (fun x => Complex.normSq (A1 x) * ‖A2 x‖) μ) :
    ∫ x, Complex.normSq (A1 x) * ‖A2 x‖ ∂μ ≤
      ((∫ x, ‖A1 x‖ ^ (3 : ℕ) ∂μ) ^ ((1 / 3 : ℝ))) ^ 2 *
        (∫ x, ‖A2 x‖ ^ (3 : ℕ) ∂μ) ^ ((1 / 3 : ℝ)) := by
  have hf_eq : ∀ x, Complex.normSq (A1 x) ^ ((3 / 2 : ℝ)) = ‖A1 x‖ ^ (3 : ℕ) := by
    intro x
    rw [Complex.normSq_eq_norm_sq, show ‖A1 x‖ ^ 2 = ‖A1 x‖ ^ ((2 : ℝ)) by exact (Real.rpow_two _).symm,
      ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hg_eq : ∀ x, ‖A2 x‖ ^ ((3 : ℝ)) = ‖A2 x‖ ^ (3 : ℕ) := fun x => Real.rpow_ofNat _ 3
  have h := integral_mul_le_rpow_of_nonneg (μ := μ)
    (p := 3 / 2) (q := 3) (by norm_num) (by norm_num) (by norm_num)
    (f := fun x => Complex.normSq (A1 x)) (g := fun x => ‖A2 x‖)
    (fun _ => Complex.normSq_nonneg _) (fun _ => norm_nonneg _)
    (by simpa only [hf_eq] using hl3_1)
    (by simpa only [hg_eq] using hl3_2)
    hcubic
  simp only [hf_eq, hg_eq, show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num] at h
  have hI1 : 0 ≤ ∫ x, ‖A1 x‖ ^ (3 : ℕ) ∂μ := integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 3)
  have hsq : ((∫ x, ‖A1 x‖ ^ (3 : ℕ) ∂μ) ^ ((1 / 3 : ℝ))) ^ 2 =
      (∫ x, ‖A1 x‖ ^ (3 : ℕ) ∂μ) ^ ((2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hI1]; norm_num
  rwa [hsq]

/-- Asymmetric 3D cubic Cauchy–Schwarz inequality:
`∫ |A₁|² |A₂| ≤ √(∫ |A₁|⁴) * √(∫ |A₂|²)`. -/
lemma cubic_le_l4_l2_asym {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A1 A2 : α → ℂ)
    (hl4_1 : Integrable (fun x => ‖A1 x‖ ^ (4 : ℕ)) μ)
    (hl2_2 : Integrable (fun x => Complex.normSq (A2 x)) μ)
    (hcubic : Integrable (fun x => Complex.normSq (A1 x) * ‖A2 x‖) μ) :
    ∫ x, Complex.normSq (A1 x) * ‖A2 x‖ ∂μ ≤
      Real.sqrt (∫ x, ‖A1 x‖ ^ (4 : ℕ) ∂μ) *
        Real.sqrt (∫ x, Complex.normSq (A2 x) ∂μ) := by
  have hcs := integral_mul_sq_le (μ := μ)
    (f := fun x => Complex.normSq (A1 x)) (g := fun x => ‖A2 x‖)
    (by convert hl4_1 using 1; ext x; rw [Complex.normSq_eq_norm_sq]; ring)
    (by simpa only [Complex.normSq_eq_norm_sq] using hl2_2)
    hcubic
  have hrew4 : (∫ x, Complex.normSq (A1 x) ^ 2 ∂μ) = ∫ x, ‖A1 x‖ ^ (4 : ℕ) ∂μ := by
    congr 1; ext x; rw [Complex.normSq_eq_norm_sq]; ring
  have hrew2 : (∫ x, ‖A2 x‖ ^ 2 ∂μ) = ∫ x, Complex.normSq (A2 x) ∂μ := by
    congr 1; ext x; exact (Complex.normSq_eq_norm_sq _).symm
  rw [hrew4, hrew2] at hcs
  have hI_nn : 0 ≤ ∫ x, Complex.normSq (A1 x) * ‖A2 x‖ ∂μ :=
    integral_nonneg (fun _ => mul_nonneg (Complex.normSq_nonneg _) (norm_nonneg _))
  have hI4_nn : 0 ≤ ∫ x, ‖A1 x‖ ^ (4 : ℕ) ∂μ := integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 4)
  rw [← Real.sqrt_sq hI_nn, ← Real.sqrt_mul hI4_nn]
  exact Real.sqrt_le_sqrt hcs

/-! ## 2. Real-Part Complex Derivative Helpers, Unconditional 1D Agmon, & 1D/3D Heisenberg–Weyl -/

/-- Real-part derivative of `star (u s) * v s`:
`d/ds Re(u* v) = Re((u')* v + u* v')`. -/
lemma hasDerivAt_re_conj_mul {u v : ℝ → ℂ} {u' v' : ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ => (star (u s) * v s).re)
      ((star u' * v t).re + (star (u t) * v').re) t := by
  have hu_re : HasDerivAt (fun s => (u s).re) u'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hu_im : HasDerivAt (fun s => (u s).im) u'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hv_re : HasDerivAt (fun s => (v s).re) v'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hv
  have hv_im : HasDerivAt (fun s => (v s).im) v'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hv
  have hsum := (hu_re.mul hv_re).add (hu_im.mul hv_im)
  have hfun : (((fun s : ℝ => (u s).re) * (fun s : ℝ => (v s).re)) +
      ((fun s : ℝ => (u s).im) * (fun s : ℝ => (v s).im))) =
      (fun s : ℝ => (star (u s) * v s).re) := by
    ext s; simp only [Pi.add_apply, Pi.mul_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring
  have hval : u'.re * (v t).re + (u t).re * v'.re + (u'.im * (v t).im + (u t).im * v'.im) =
      (star u' * v t).re + (star (u t) * v').re := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [hfun, hval] at hsum
  exact hsum

/-- Derivative of `|u(s)|²`: `d/ds |u(s)|² = 2 Re(u(s)* u'(s))`. -/
lemma hasDerivAt_normSq_complex {u : ℝ → ℂ} {u' : ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ => Complex.normSq (u s)) (2 * (star (u t) * u').re) t := by
  have h := hasDerivAt_re_conj_mul hu hu
  have hfun : (fun s : ℝ => (star (u s) * u s).re) = (fun s : ℝ => Complex.normSq (u s)) := by
    ext s; simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring
  have hval : (star u' * u t).re + (star (u t) * u').re = 2 * (star (u t) * u').re := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [hfun, hval] at h
  exact h

/-- Derivative of `Re(u₁(s)² u₂(s)*)`:
`d/ds Re(u₁² u₂*) = 2 Re(u₁ u₁' u₂*) + Re(u₁² (u₂')*)`. -/
lemma hasDerivAt_re_sq_mul_conj {u1 u2 : ℝ → ℂ} {u1' u2' : ℂ} {t : ℝ}
    (h1 : HasDerivAt u1 u1' t) (h2 : HasDerivAt u2 u2' t) :
    HasDerivAt (fun s : ℝ => (u1 s ^ 2 * star (u2 s)).re)
      (2 * (u1 t * u1' * star (u2 t)).re + (u1 t ^ 2 * star u2').re) t := by
  have hsq : HasDerivAt (fun s : ℝ => u1 s ^ 2) (2 * u1 t * u1') t := by
    have hm := h1.mul h1
    have hf : (u1 * u1) = (fun s : ℝ => u1 s ^ 2) := by ext s; simp only [Pi.mul_apply]; ring
    have hv : u1' * u1 t + u1 t * u1' = 2 * u1 t * u1' := by ring
    rwa [hf, hv] at hm
  have h := hasDerivAt_re_conj_mul h2 hsq
  have hf : (fun s : ℝ => (star (u2 s) * u1 s ^ 2).re) = (fun s : ℝ => (u1 s ^ 2 * star (u2 s)).re) := by
    ext s; rw [mul_comm]
  have hv : (star u2' * u1 t ^ 2).re + (star (u2 t) * (2 * u1 t * u1')).re =
      2 * (u1 t * u1' * star (u2 t)).re + (u1 t ^ 2 * star u2').re := by
    have ha : star u2' * u1 t ^ 2 = u1 t ^ 2 * star u2' := mul_comm _ _
    have hb : star (u2 t) * (2 * u1 t * u1') = (2 : ℝ) * (u1 t * u1' * star (u2 t)) := by
      push_cast; ring
    rw [ha, hb, Complex.re_ofReal_mul]; ring
  rw [hf, hv] at h
  exact h

/-- Unconditional 1D Agmon inequality proved directly from Mathlib FTC + Cauchy–Schwarz
(no decay assumption needed: `u, u' ∈ L²(ℝ)` automatically forces `|u(t)|² → 0` at `±∞`):
for every `t₀ ∈ ℝ`, `‖u t₀‖² ≤ √(∫ |u|²) * √(∫ |u'|²)`. -/
theorem agmon_1d_sq (u du : ℝ → ℂ)
    (hderiv : ∀ t : ℝ, HasDerivAt u (du t) t)
    (hl2 : Integrable (fun t : ℝ => Complex.normSq (u t)))
    (hdu2 : Integrable (fun t : ℝ => Complex.normSq (du t)))
    (hprod : Integrable (fun t : ℝ => ‖u t‖ * ‖du t‖))
    (t0 : ℝ) :
    Complex.normSq (u t0) ≤
      Real.sqrt (∫ t : ℝ, Complex.normSq (u t)) *
        Real.sqrt (∫ t : ℝ, Complex.normSq (du t)) := by
  have hF_deriv : ∀ t : ℝ, HasDerivAt (fun s => Complex.normSq (u s))
      (2 * (star (u t) * du t).re) t := fun t => hasDerivAt_normSq_complex (hderiv t)
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ => 2 * (star (u t) * du t).re) volume := by
    have heq : (fun t : ℝ => 2 * (star (u t) * du t).re) = deriv (fun s => Complex.normSq (u s)) := by
      ext t; exact (hF_deriv t).deriv.symm
    rw [heq]
    exact aestronglyMeasurable_deriv _ _
  have hF'_int : Integrable (fun t : ℝ => 2 * (star (u t) * du t).re) := by
    refine (hprod.const_mul 2).mono' hF'_meas (Eventually.of_forall (fun t => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hre : |(star (u t) * du t).re| ≤ ‖star (u t) * du t‖ := Complex.abs_re_le_norm _
    rw [norm_mul, Complex.star_def, Complex.norm_conj] at hre
    exact mul_le_mul_of_nonneg_left hre (by norm_num)
  have hbot : Tendsto (fun s => Complex.normSq (u s)) atBot (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := t0) (fun x _ => hF_deriv x)
      hF'_int.integrableOn hl2.integrableOn
  have htop : Tendsto (fun s => Complex.normSq (u s)) atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := t0) (fun x _ => hF_deriv x)
      hF'_int.integrableOn hl2.integrableOn
  have hIic : ∫ t in Set.Iic t0, 2 * (star (u t) * du t).re = Complex.normSq (u t0) := by
    have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := t0) (fun x _ => hF_deriv x)
      hF'_int.integrableOn hbot
    linarith
  have hIoi : ∫ t in Set.Ioi t0, 2 * (star (u t) * du t).re = -Complex.normSq (u t0) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t0) (fun x _ => hF_deriv x)
      hF'_int.integrableOn htop
    linarith
  have hle_left : Complex.normSq (u t0) ≤ ∫ t in Set.Iic t0, 2 * (‖u t‖ * ‖du t‖) := by
    rw [← hIic]
    refine setIntegral_mono_on hF'_int.integrableOn (hprod.const_mul 2).integrableOn
      measurableSet_Iic (fun t _ => ?_)
    have hre : (star (u t) * du t).re ≤ ‖star (u t) * du t‖ := Complex.re_le_norm _
    rw [norm_mul, Complex.star_def, Complex.norm_conj] at hre
    exact mul_le_mul_of_nonneg_left hre (by norm_num)
  have hle_right : Complex.normSq (u t0) ≤ ∫ t in Set.Ioi t0, 2 * (‖u t‖ * ‖du t‖) := by
    have hneg : Complex.normSq (u t0) = ∫ t in Set.Ioi t0, -(2 * (star (u t) * du t).re) := by
      rw [integral_neg, hIoi, neg_neg]
    rw [hneg]
    refine setIntegral_mono_on hF'_int.neg.integrableOn (hprod.const_mul 2).integrableOn
      measurableSet_Ioi (fun t _ => ?_)
    have hre : |(star (u t) * du t).re| ≤ ‖star (u t) * du t‖ := Complex.abs_re_le_norm _
    rw [norm_mul, Complex.star_def, Complex.norm_conj] at hre
    have h1 : -(star (u t) * du t).re ≤ ‖u t‖ * ‖du t‖ := le_trans (neg_le_abs _) hre
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hsum : 2 * Complex.normSq (u t0) ≤ 2 * ∫ t : ℝ, ‖u t‖ * ‖du t‖ := by
    have hunion := setIntegral_union (Set.Iic_disjoint_Ioi (a := t0) (b := t0) le_rfl)
      measurableSet_Ioi
      ((hprod.const_mul 2).integrableOn (s := Set.Iic t0))
      ((hprod.const_mul 2).integrableOn (s := Set.Ioi t0))
    rw [Set.Iic_union_Ioi, setIntegral_univ, integral_const_mul] at hunion
    linarith
  have hcs := integral_mul_sq_le (μ := volume)
    (f := fun t => ‖u t‖) (g := fun t => ‖du t‖)
    (by simpa only [Complex.normSq_eq_norm_sq] using hl2)
    (by simpa only [Complex.normSq_eq_norm_sq] using hdu2)
    hprod
  have hrew1 : (∫ t : ℝ, ‖u t‖ ^ 2) = ∫ t : ℝ, Complex.normSq (u t) := by
    congr 1; ext t; exact (Complex.normSq_eq_norm_sq _).symm
  have hrew2 : (∫ t : ℝ, ‖du t‖ ^ 2) = ∫ t : ℝ, Complex.normSq (du t) := by
    congr 1; ext t; exact (Complex.normSq_eq_norm_sq _).symm
  rw [hrew1, hrew2] at hcs
  have hprod_nn : 0 ≤ ∫ t : ℝ, ‖u t‖ * ‖du t‖ :=
    integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hl2_nn : 0 ≤ ∫ t : ℝ, Complex.normSq (u t) :=
    integral_nonneg (fun _ => Complex.normSq_nonneg _)
  have hcs_sqrt : ∫ t : ℝ, ‖u t‖ * ‖du t‖ ≤
      Real.sqrt (∫ t : ℝ, Complex.normSq (u t)) * Real.sqrt (∫ t : ℝ, Complex.normSq (du t)) := by
    rw [← Real.sqrt_sq hprod_nn, ← Real.sqrt_mul hl2_nn]
    exact Real.sqrt_le_sqrt hcs
  linarith

/-- Unconditional 1D Heisenberg–Weyl uncertainty proved directly from Mathlib
`integral_eq_zero_of_hasDerivAt_of_integrable` + Cauchy–Schwarz (no decay hypothesis needed):
`(1/2) ∫ |u|² ≤ √(∫ (t - a)² |u|²) * √(∫ |u'|²)`. -/
theorem heisenberg_weyl_1d (u du : ℝ → ℂ) (a : ℝ)
    (hderiv : ∀ t : ℝ, HasDerivAt u (du t) t)
    (hl2 : Integrable (fun t : ℝ => Complex.normSq (u t)))
    (hdu2 : Integrable (fun t : ℝ => Complex.normSq (du t)))
    (hmom : Integrable (fun t : ℝ => (t - a) ^ 2 * Complex.normSq (u t))) :
    (1 / 2 : ℝ) * l2Mass1 u ≤
      Real.sqrt (∫ t : ℝ, (t - a) ^ 2 * Complex.normSq (u t)) * Real.sqrt (l2Mass1 du) := by
  have hF_deriv : ∀ t : ℝ, HasDerivAt (fun s => (s - a) * Complex.normSq (u s))
      (Complex.normSq (u t) + 2 * (t - a) * (star (u t) * du t).re) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
    have h2 := hasDerivAt_normSq_complex (hderiv t)
    convert h1.mul h2 using 1
    ring
  have hF_meas : AEStronglyMeasurable (fun t : ℝ => (t - a) * Complex.normSq (u t)) volume :=
    (continuous_iff_continuousAt.mpr (fun t => (hF_deriv t).continuousAt)).aestronglyMeasurable
  have hF_int : Integrable (fun t : ℝ => (t - a) * Complex.normSq (u t)) := by
    have hdom : Integrable (fun t : ℝ => (1 / 2 : ℝ) * (Complex.normSq (u t) + (t - a) ^ 2 * Complex.normSq (u t))) :=
      (hl2.add hmom).const_mul (1 / 2 : ℝ)
    refine hdom.mono' hF_meas (Eventually.of_forall (fun t => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
    have h1 : |t - a| ≤ (1 / 2 : ℝ) * (1 + (t - a) ^ 2) := by
      nlinarith [sq_nonneg (|t - a| - 1), sq_abs (t - a)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Complex.normSq_nonneg (u t))
    linarith
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => Complex.normSq (u t) + 2 * (t - a) * (star (u t) * du t).re) volume := by
    have heq : (fun t : ℝ => Complex.normSq (u t) + 2 * (t - a) * (star (u t) * du t).re) =
        deriv (fun s => (s - a) * Complex.normSq (u s)) := by
      ext t; exact (hF_deriv t).deriv.symm
    rw [heq]; exact aestronglyMeasurable_deriv _ _
  have hcross_meas : AEStronglyMeasurable
      (fun t : ℝ => 2 * (t - a) * (star (u t) * du t).re) volume := by
    have hsub : AEStronglyMeasurable
        (fun t : ℝ => (Complex.normSq (u t) + 2 * (t - a) * (star (u t) * du t).re) -
          Complex.normSq (u t)) volume := hF'_meas.sub hl2.aestronglyMeasurable
    exact hsub.congr (Eventually.of_forall (fun t => by ring))
  have hcross_int : Integrable (fun t : ℝ => 2 * (t - a) * (star (u t) * du t).re) := by
    have hdom : Integrable (fun t : ℝ => (t - a) ^ 2 * Complex.normSq (u t) + Complex.normSq (du t)) :=
      hmom.add hdu2
    refine hdom.mono' hcross_meas (Eventually.of_forall (fun t => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hre : |(star (u t) * du t).re| ≤ ‖u t‖ * ‖du t‖ := by
      have h1 := Complex.abs_re_le_norm (star (u t) * du t)
      rwa [norm_mul, Complex.star_def, Complex.norm_conj] at h1
    have h2 : 2 * |t - a| * |(star (u t) * du t).re| ≤ 2 * (|t - a| * ‖u t‖) * ‖du t‖ := by
      have := mul_le_mul_of_nonneg_left hre (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (t - a)))
      linarith
    have ham : 2 * (|t - a| * ‖u t‖) * ‖du t‖ ≤ (|t - a| * ‖u t‖) ^ 2 + ‖du t‖ ^ 2 := by
      nlinarith [sq_nonneg (|t - a| * ‖u t‖ - ‖du t‖)]
    rw [mul_pow, sq_abs, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at ham
    linarith
  have hF'_int : Integrable (fun t : ℝ =>
      Complex.normSq (u t) + 2 * (t - a) * (star (u t) * du t).re) := hl2.add hcross_int
  have hzero : ∫ t : ℝ, (Complex.normSq (u t) + 2 * (t - a) * (star (u t) * du t).re) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hF_deriv hF'_int hF_int
  rw [integral_add hl2 hcross_int] at hzero
  have hprod_meas : AEStronglyMeasurable (fun t : ℝ => |t - a| * ‖u t‖ * ‖du t‖) volume := by
    have hu_cont : Continuous u := continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)
    have hdu_meas : AEStronglyMeasurable du volume := by
      have heq : du = deriv u := by ext t; exact (hderiv t).deriv.symm
      rw [heq]; exact aestronglyMeasurable_deriv _ _
    exact (((continuous_id.sub continuous_const).abs.aestronglyMeasurable.mul
      hu_cont.norm.aestronglyMeasurable).mul hdu_meas.norm)
  have hprod_int : Integrable (fun t : ℝ => |t - a| * ‖u t‖ * ‖du t‖) := by
    have hdom : Integrable (fun t : ℝ => (1 / 2 : ℝ) * ((t - a) ^ 2 * Complex.normSq (u t) + Complex.normSq (du t))) :=
      (hmom.add hdu2).const_mul (1 / 2 : ℝ)
    refine hdom.mono' hprod_meas (Eventually.of_forall (fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have ham : (|t - a| * ‖u t‖) * ‖du t‖ ≤ (1 / 2 : ℝ) * ((|t - a| * ‖u t‖) ^ 2 + ‖du t‖ ^ 2) := by
      nlinarith [sq_nonneg (|t - a| * ‖u t‖ - ‖du t‖)]
    rw [mul_pow, sq_abs, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at ham
    linarith
  have hmass_le : l2Mass1 u ≤ 2 * ∫ t : ℝ, |t - a| * ‖u t‖ * ‖du t‖ := by
    have heq : l2Mass1 u = ∫ t : ℝ, -(2 * (t - a) * (star (u t) * du t).re) := by
      unfold l2Mass1; rw [integral_neg]; linarith
    rw [heq, ← integral_const_mul]
    refine integral_mono hcross_int.neg (hprod_int.const_mul 2) (fun t => ?_)
    have hre : |(star (u t) * du t).re| ≤ ‖u t‖ * ‖du t‖ := by
      have h1 := Complex.abs_re_le_norm (star (u t) * du t)
      rwa [norm_mul, Complex.star_def, Complex.norm_conj] at h1
    have h1 : -(2 * (t - a) * (star (u t) * du t).re) ≤ 2 * |t - a| * |(star (u t) * du t).re| := by
      have habs : |2 * (t - a) * (star (u t) * du t).re| =
          2 * |t - a| * |(star (u t) * du t).re| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [neg_le_abs (2 * (t - a) * (star (u t) * du t).re)]
    have h2 := mul_le_mul_of_nonneg_left hre (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (t - a)))
    linarith
  have hcs := integral_mul_sq_le (μ := volume)
    (f := fun t => |t - a| * ‖u t‖) (g := fun t => ‖du t‖)
    (by
      refine hmom.congr (Eventually.of_forall (fun t => ?_))
      dsimp only; rw [mul_pow, sq_abs, Complex.normSq_eq_norm_sq])
    (by simpa only [Complex.normSq_eq_norm_sq] using hdu2)
    hprod_int
  have hrew1 : (∫ t : ℝ, (|t - a| * ‖u t‖) ^ 2) = ∫ t : ℝ, (t - a) ^ 2 * Complex.normSq (u t) := by
    congr 1; ext t; rw [mul_pow, sq_abs, Complex.normSq_eq_norm_sq]
  have hrew2 : (∫ t : ℝ, ‖du t‖ ^ 2) = l2Mass1 du := by
    unfold l2Mass1; congr 1; ext t; exact (Complex.normSq_eq_norm_sq _).symm
  rw [hrew1, hrew2] at hcs
  have hprod_nn : 0 ≤ ∫ t : ℝ, |t - a| * ‖u t‖ * ‖du t‖ :=
    integral_nonneg (fun _ => by positivity)
  have hmom_nn : 0 ≤ ∫ t : ℝ, (t - a) ^ 2 * Complex.normSq (u t) :=
    integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
  have hcs_sqrt : ∫ t : ℝ, |t - a| * ‖u t‖ * ‖du t‖ ≤
      Real.sqrt (∫ t : ℝ, (t - a) ^ 2 * Complex.normSq (u t)) * Real.sqrt (l2Mass1 du) := by
    rw [← Real.sqrt_sq hprod_nn, ← Real.sqrt_mul hmom_nn]
    exact Real.sqrt_le_sqrt hcs
  linarith

/-- Helper: `Function.update (e.symm (s, y)) i s' = e.symm (s', y)` for `piFinSuccAbove`. -/
lemma piFinSuccAbove_symm_update (i : Fin 3) (s s' : ℝ) (y : Fin 2 → ℝ) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
    Function.update (e.symm (s, y)) i s' = e.symm (s', y) := by
  dsimp only
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj]
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp

/-- 3D slice integration by parts on `Space3 = Fin 3 → ℝ`: if `F` has partial derivative
`dF` along coordinate `i` everywhere and both `F` and `dF` are integrable on `Space3`,
then `∫_{ℝ³} dF = 0`. -/
theorem integral3_partial_deriv_eq_zero (F dF : Space3 → ℝ) (i : Fin 3)
    (hderiv : ∀ ξ : Space3, HasDerivAt (fun s : ℝ => F (Function.update ξ i s)) (dF ξ) (ξ i))
    (hF : Integrable F) (hdF : Integrable dF) :
    ∫ ξ : Space3, dF ξ = 0 := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hsymm_emb := e.symm.measurableEmbedding
  have hF_comp : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (e.symm p)) :=
    (hmp.symm.integrable_comp_emb hsymm_emb).mpr hF
  have hdF_comp : Integrable (fun p : ℝ × (Fin 2 → ℝ) => dF (e.symm p)) :=
    (hmp.symm.integrable_comp_emb hsymm_emb).mpr hdF
  have hrewrite : ∫ ξ : Space3, dF ξ = ∫ y : Fin 2 → ℝ, ∫ s : ℝ, dF (e.symm (s, y)) := by
    rw [← hmp.symm.integral_comp' (g := dF), Measure.volume_eq_prod,
      integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  rw [hrewrite]
  have hae_F := hF_comp.prod_left_ae
  have hae_dF := hdF_comp.prod_left_ae
  have hzero_ae : (fun y : Fin 2 → ℝ => ∫ s : ℝ, dF (e.symm (s, y))) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    filter_upwards [hae_F, hae_dF] with y hyF hydF
    refine integral_eq_zero_of_hasDerivAt_of_integrable (fun s => ?_) hydF hyF
    have h1 := hderiv (e.symm (s, y))
    have hxi : e.symm (s, y) i = s := by simp [e]
    rw [hxi] at h1
    have hfun : (fun s' : ℝ => F (Function.update (e.symm (s, y)) i s')) =
        (fun s' : ℝ => F (e.symm (s', y))) := by
      ext s'; rw [piFinSuccAbove_symm_update]
    rwa [hfun] at h1
  rw [integral_congr_ae hzero_ae, integral_zero]

/-- Unconditional 3D Heisenberg–Weyl uncertainty along any coordinate `i : Fin 3`
about any center `a : ℝ`, proved directly via `integral3_partial_deriv_eq_zero` +
3D Cauchy–Schwarz: `(1/2) ∫_{ℝ³} |u|² ≤ √(∫_{ℝ³} (ξ_i - a)² |u|²) * √(∫_{ℝ³} |∂_i u|²)`. -/
theorem heisenberg_weyl_3d (u du : Space3 → ℂ) (i : Fin 3) (a : ℝ)
    (hderiv : HasPartialDeriv3 u du i)
    (hl2 : Integrable (fun ξ : Space3 => Complex.normSq (u ξ)))
    (hdu2 : Integrable (fun ξ : Space3 => Complex.normSq (du ξ)))
    (hmom : Integrable (fun ξ : Space3 => (ξ i - a) ^ 2 * Complex.normSq (u ξ)))
    (hF_meas : AEStronglyMeasurable (fun ξ : Space3 => (ξ i - a) * Complex.normSq (u ξ)) volume)
    (hcross_meas : AEStronglyMeasurable
      (fun ξ : Space3 => 2 * (ξ i - a) * (star (u ξ) * du ξ).re) volume)
    (hprod_meas : AEStronglyMeasurable (fun ξ : Space3 => |ξ i - a| * ‖u ξ‖ * ‖du ξ‖) volume) :
    (1 / 2 : ℝ) * l2Mass3 u ≤
      Real.sqrt (∫ ξ : Space3, (ξ i - a) ^ 2 * Complex.normSq (u ξ)) * Real.sqrt (l2Mass3 du) := by
  have hF_deriv : ∀ ξ : Space3, HasDerivAt
      (fun s : ℝ => (Function.update ξ i s i - a) * Complex.normSq (u (Function.update ξ i s)))
      (Complex.normSq (u ξ) + 2 * (ξ i - a) * (star (u ξ) * du ξ).re) (ξ i) := by
    intro ξ
    have h1 : HasDerivAt (fun s : ℝ => s - a) 1 (ξ i) := (hasDerivAt_id (ξ i)).sub_const a
    have h2 := hasDerivAt_normSq_complex (hderiv ξ)
    have hm := h1.mul h2
    have hfun : ((fun s : ℝ => s - a) * (fun s : ℝ => Complex.normSq (u (Function.update ξ i s)))) =
        (fun s : ℝ => (Function.update ξ i s i - a) * Complex.normSq (u (Function.update ξ i s))) := by
      ext s; simp [Pi.mul_apply, Function.update_self]
    have hval : 1 * Complex.normSq (u (Function.update ξ i (ξ i))) +
        (ξ i - a) * (2 * (star (u (Function.update ξ i (ξ i))) * du ξ).re) =
        Complex.normSq (u ξ) + 2 * (ξ i - a) * (star (u ξ) * du ξ).re := by
      simp only [Function.update_eq_self]; ring
    rwa [hfun, hval] at hm
  have hF_int : Integrable (fun ξ : Space3 => (ξ i - a) * Complex.normSq (u ξ)) := by
    have hdom : Integrable (fun ξ : Space3 =>
        (1 / 2 : ℝ) * (Complex.normSq (u ξ) + (ξ i - a) ^ 2 * Complex.normSq (u ξ))) :=
      (hl2.add hmom).const_mul (1 / 2 : ℝ)
    refine hdom.mono' hF_meas (Eventually.of_forall (fun ξ => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
    have h1 : |ξ i - a| ≤ (1 / 2 : ℝ) * (1 + (ξ i - a) ^ 2) := by
      nlinarith [sq_nonneg (|ξ i - a| - 1), sq_abs (ξ i - a)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Complex.normSq_nonneg (u ξ))
    linarith
  have hcross_int : Integrable (fun ξ : Space3 => 2 * (ξ i - a) * (star (u ξ) * du ξ).re) := by
    have hdom : Integrable (fun ξ : Space3 =>
        (ξ i - a) ^ 2 * Complex.normSq (u ξ) + Complex.normSq (du ξ)) := hmom.add hdu2
    refine hdom.mono' hcross_meas (Eventually.of_forall (fun ξ => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hre : |(star (u ξ) * du ξ).re| ≤ ‖u ξ‖ * ‖du ξ‖ := by
      have h1 := Complex.abs_re_le_norm (star (u ξ) * du ξ)
      rwa [norm_mul, Complex.star_def, Complex.norm_conj] at h1
    have h2 : 2 * |ξ i - a| * |(star (u ξ) * du ξ).re| ≤ 2 * (|ξ i - a| * ‖u ξ‖) * ‖du ξ‖ := by
      have := mul_le_mul_of_nonneg_left hre (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (ξ i - a)))
      linarith
    have ham : 2 * (|ξ i - a| * ‖u ξ‖) * ‖du ξ‖ ≤ (|ξ i - a| * ‖u ξ‖) ^ 2 + ‖du ξ‖ ^ 2 := by
      nlinarith [sq_nonneg (|ξ i - a| * ‖u ξ‖ - ‖du ξ‖)]
    rw [mul_pow, sq_abs, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at ham
    linarith
  have hF'_int : Integrable (fun ξ : Space3 =>
      Complex.normSq (u ξ) + 2 * (ξ i - a) * (star (u ξ) * du ξ).re) := hl2.add hcross_int
  have hzero := integral3_partial_deriv_eq_zero
    (fun ξ => (ξ i - a) * Complex.normSq (u ξ))
    (fun ξ => Complex.normSq (u ξ) + 2 * (ξ i - a) * (star (u ξ) * du ξ).re)
    i hF_deriv hF_int hF'_int
  rw [integral_add hl2 hcross_int] at hzero
  have hprod_int : Integrable (fun ξ : Space3 => |ξ i - a| * ‖u ξ‖ * ‖du ξ‖) := by
    have hdom : Integrable (fun ξ : Space3 =>
        (1 / 2 : ℝ) * ((ξ i - a) ^ 2 * Complex.normSq (u ξ) + Complex.normSq (du ξ))) :=
      (hmom.add hdu2).const_mul (1 / 2 : ℝ)
    refine hdom.mono' hprod_meas (Eventually.of_forall (fun ξ => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have ham : (|ξ i - a| * ‖u ξ‖) * ‖du ξ‖ ≤ (1 / 2 : ℝ) * ((|ξ i - a| * ‖u ξ‖) ^ 2 + ‖du ξ‖ ^ 2) := by
      nlinarith [sq_nonneg (|ξ i - a| * ‖u ξ‖ - ‖du ξ‖)]
    rw [mul_pow, sq_abs, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at ham
    linarith
  have hmass_le : l2Mass3 u ≤ 2 * ∫ ξ : Space3, |ξ i - a| * ‖u ξ‖ * ‖du ξ‖ := by
    have heq : l2Mass3 u = ∫ ξ : Space3, -(2 * (ξ i - a) * (star (u ξ) * du ξ).re) := by
      unfold l2Mass3; rw [integral_neg]; linarith
    rw [heq, ← integral_const_mul]
    refine integral_mono hcross_int.neg (hprod_int.const_mul 2) (fun ξ => ?_)
    have hre : |(star (u ξ) * du ξ).re| ≤ ‖u ξ‖ * ‖du ξ‖ := by
      have h1 := Complex.abs_re_le_norm (star (u ξ) * du ξ)
      rwa [norm_mul, Complex.star_def, Complex.norm_conj] at h1
    have h1 : -(2 * (ξ i - a) * (star (u ξ) * du ξ).re) ≤ 2 * |ξ i - a| * |(star (u ξ) * du ξ).re| := by
      have habs : |2 * (ξ i - a) * (star (u ξ) * du ξ).re| =
          2 * |ξ i - a| * |(star (u ξ) * du ξ).re| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [neg_le_abs (2 * (ξ i - a) * (star (u ξ) * du ξ).re)]
    have h2 := mul_le_mul_of_nonneg_left hre (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (ξ i - a)))
    linarith
  have hcs := integral_mul_sq_le (μ := volume)
    (f := fun ξ : Space3 => |ξ i - a| * ‖u ξ‖) (g := fun ξ : Space3 => ‖du ξ‖)
    (by
      refine hmom.congr (Eventually.of_forall (fun ξ => ?_))
      dsimp only; rw [mul_pow, sq_abs, Complex.normSq_eq_norm_sq])
    (by simpa only [Complex.normSq_eq_norm_sq] using hdu2)
    hprod_int
  have hrew1 : (∫ ξ : Space3, (|ξ i - a| * ‖u ξ‖) ^ 2) =
      ∫ ξ : Space3, (ξ i - a) ^ 2 * Complex.normSq (u ξ) := by
    congr 1; ext ξ; rw [mul_pow, sq_abs, Complex.normSq_eq_norm_sq]
  have hrew2 : (∫ ξ : Space3, ‖du ξ‖ ^ 2) = l2Mass3 du := by
    unfold l2Mass3; congr 1; ext ξ; exact (Complex.normSq_eq_norm_sq _).symm
  rw [hrew1, hrew2] at hcs
  have hprod_nn : 0 ≤ ∫ ξ : Space3, |ξ i - a| * ‖u ξ‖ * ‖du ξ‖ :=
    integral_nonneg (fun _ => by positivity)
  have hmom_nn : 0 ≤ ∫ ξ : Space3, (ξ i - a) ^ 2 * Complex.normSq (u ξ) :=
    integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
  have hcs_sqrt : ∫ ξ : Space3, |ξ i - a| * ‖u ξ‖ * ‖du ξ‖ ≤
      Real.sqrt (∫ ξ : Space3, (ξ i - a) ^ 2 * Complex.normSq (u ξ)) * Real.sqrt (l2Mass3 du) := by
    rw [← Real.sqrt_sq hprod_nn, ← Real.sqrt_mul hmom_nn]
    exact Real.sqrt_le_sqrt hcs
  linarith

/-- Two-component Manley–Rowe uncertainty aggregation lemma (Appendix E Step 5):
combines single-component Heisenberg–Weyl bounds for `A₁` and `Ã₂` about a common center
with `c_min = min(c₁, (1/2) c₂)` and `M = M₁ + 2 M₂ > 0` to prove `0 < σ` and
`c_min * M / (4 * σ²) ≤ K`, where `σ = √((V₁ + 2 V₂) / M)` and `K = c₁ D₁ + c₂ D₂`. -/
lemma manley_rowe_uncertainty_combine
    {c1 c2 M1 M2 V1 V2 D1 D2 : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (_hM1 : 0 ≤ M1) (_hM2 : 0 ≤ M2) (hM_pos : 0 < M1 + 2 * M2)
    (hV1 : 0 ≤ V1) (hV2 : 0 ≤ V2) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hHW1 : (1 / 2 : ℝ) * M1 ≤ Real.sqrt V1 * Real.sqrt D1)
    (hHW2 : (1 / 2 : ℝ) * M2 ≤ Real.sqrt V2 * Real.sqrt D2) :
    let M := M1 + 2 * M2
    let c_min := min c1 ((1 / 2 : ℝ) * c2)
    let K := c1 * D1 + c2 * D2
    let σ := Real.sqrt ((V1 + 2 * V2) / M)
    0 < σ ∧ c_min * M / (4 * σ ^ 2) ≤ K := by
  dsimp only
  set M := M1 + 2 * M2
  set c_min := min c1 ((1 / 2 : ℝ) * c2)
  set K := c1 * D1 + c2 * D2
  set σ := Real.sqrt ((V1 + 2 * V2) / M)
  have hcmin_pos : 0 < c_min := lt_min hc1 (by positivity)
  have hc1_ge : c_min ≤ c1 := min_le_left _ _
  have hc2_ge : 2 * c_min ≤ c2 := by linarith [min_le_right c1 ((1 / 2 : ℝ) * c2)]
  have h2cs : Real.sqrt V1 * Real.sqrt D1 + 2 * (Real.sqrt V2 * Real.sqrt D2) ≤
      Real.sqrt (V1 + 2 * V2) * Real.sqrt (D1 + 2 * D2) := by
    have hsq : (Real.sqrt V1 * Real.sqrt D1 + 2 * (Real.sqrt V2 * Real.sqrt D2)) ^ 2 ≤
        (V1 + 2 * V2) * (D1 + 2 * D2) := by
      have hv1 : Real.sqrt V1 ^ 2 = V1 := Real.sq_sqrt hV1
      have hv2 : Real.sqrt V2 ^ 2 = V2 := Real.sq_sqrt hV2
      have hd1 : Real.sqrt D1 ^ 2 = D1 := Real.sq_sqrt hD1
      have hd2 : Real.sqrt D2 ^ 2 = D2 := Real.sq_sqrt hD2
      nlinarith [sq_nonneg (Real.sqrt V1 * Real.sqrt D2 - Real.sqrt V2 * Real.sqrt D1)]
    have hnn : 0 ≤ Real.sqrt V1 * Real.sqrt D1 + 2 * (Real.sqrt V2 * Real.sqrt D2) := by positivity
    calc Real.sqrt V1 * Real.sqrt D1 + 2 * (Real.sqrt V2 * Real.sqrt D2)
        = Real.sqrt ((Real.sqrt V1 * Real.sqrt D1 + 2 * (Real.sqrt V2 * Real.sqrt D2)) ^ 2) :=
          (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((V1 + 2 * V2) * (D1 + 2 * D2)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (V1 + 2 * V2) * Real.sqrt (D1 + 2 * D2) := Real.sqrt_mul (by linarith) _
  have hD_le : D1 + 2 * D2 ≤ K / c_min := by
    rw [le_div_iff₀ hcmin_pos]
    have h1 := mul_le_mul_of_nonneg_right hc1_ge hD1
    have h2 := mul_le_mul_of_nonneg_right hc2_ge hD2
    linarith
  have hM_half : (1 / 2 : ℝ) * M ≤ Real.sqrt (V1 + 2 * V2) * Real.sqrt (K / c_min) := by
    have hstep1 : (1 / 2 : ℝ) * M ≤ Real.sqrt (V1 + 2 * V2) * Real.sqrt (D1 + 2 * D2) := by
      linarith
    have hstep2 : Real.sqrt (D1 + 2 * D2) ≤ Real.sqrt (K / c_min) := Real.sqrt_le_sqrt hD_le
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (Real.sqrt_nonneg _))
  have hV_pos : 0 < V1 + 2 * V2 := by
    by_contra hle
    have h0 : V1 + 2 * V2 = 0 := le_antisymm (not_lt.mp hle) (by linarith)
    rw [h0, Real.sqrt_zero, zero_mul] at hM_half
    linarith
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos hV_pos hM_pos)
  refine ⟨hσ_pos, ?_⟩
  have hsq_M := pow_le_pow_left₀ (by positivity) hM_half 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith),
    Real.sq_sqrt (div_nonneg (by positivity) hcmin_pos.le)] at hsq_M
  have hσ_sq : σ ^ 2 = (V1 + 2 * V2) / M := Real.sq_sqrt (div_nonneg hV_pos.le hM_pos.le)
  rw [hσ_sq, div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hsq_M hcmin_pos.le
  rw [mul_assoc (V1 + 2 * V2), div_mul_cancel₀ _ hcmin_pos.ne'] at hmul
  have hrew : K * (4 * ((V1 + 2 * V2) / M)) = 4 * (V1 + 2 * V2) * K / M := by ring
  rw [hrew, le_div_iff₀ hM_pos]
  linarith

/-! ## 3. 1D and 3D Diagonal Coordinate Rescaling & Anisotropic Gagliardo–Nirenberg -/

/-- 1D positive-scale change of variables: `∫ t, g (α * t) = α⁻¹ * ∫ t, g t`. -/
lemma integral_rescale1 {α : ℝ} (hα : 0 < α) (g : ℝ → ℝ) :
    ∫ t : ℝ, g (α * t) = α⁻¹ * ∫ t : ℝ, g t := by
  have h := Measure.integral_comp_mul_left g α
  simpa only [smul_eq_mul, abs_of_pos (inv_pos.mpr hα)] using h

/-- 1D positive-scale integrability transfer. -/
lemma integrable_rescale1 {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun t : ℝ => g (α * t)) :=
  hg.comp_mul_left' hα.ne'

/-- Single-coordinate positive rescaling on `Space3`: scaling coordinate `i` by `α > 0`. -/
lemma integrable_rescale3_coord (i : Fin 3) {α : ℝ} (hα : 0 < α) {g : Space3 → ℝ}
    (hg : Integrable g) :
    Integrable (fun ξ : Space3 => g (Function.update ξ i (α * ξ i))) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hg_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => g (e.symm p)) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
  have hsmul_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => g (e.symm (α * p.1, p.2))) := by
    have h1 : Measure.map (fun x : ℝ => α * x) (volume : Measure ℝ) =
        ENNReal.ofReal α⁻¹ • (volume : Measure ℝ) := by
      ext s hs
      rw [Measure.map_apply (measurable_const_mul α) hs, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      have hpre : (fun x : ℝ => α * x) ⁻¹' s = α⁻¹ • s := by
        ext x
        rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hα.ne'),
          inv_inv, smul_eq_mul]
      rw [hpre]
      have hsmul := Measure.addHaar_smul (volume : Measure ℝ) α⁻¹ s
      simp only [abs_of_pos (inv_pos.mpr hα), Module.finrank_self, pow_one] at hsmul
      exact hsmul
    have hmul_map : Measure.map (fun p : ℝ × (Fin 2 → ℝ) => (α * p.1, p.2)) volume =
        ENNReal.ofReal α⁻¹ • volume := by
      rw [Measure.volume_eq_prod,
        show (fun p : ℝ × (Fin 2 → ℝ) => (α * p.1, p.2)) = Prod.map (fun x => α * x) id from rfl,
        ← Measure.map_prod_map _ _ (measurable_const_mul α) measurable_id, h1, Measure.map_id]
      ext s hs
      rw [Measure.prod_apply hs, FunLike.coe_smul, Pi.smul_apply,
        Measure.prod_apply hs, lintegral_smul_measure, smul_eq_mul]
    have hmeas : Measurable (fun p : ℝ × (Fin 2 → ℝ) => (α * p.1, p.2)) :=
      (measurable_const_mul α).prodMap measurable_id
    have hlt : ENNReal.ofReal α⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hg_map : Integrable (fun p : ℝ × (Fin 2 → ℝ) => g (e.symm p))
        (Measure.map (fun p : ℝ × (Fin 2 → ℝ) => (α * p.1, p.2)) volume) := by
      rw [hmul_map]
      exact hg_prod.smul_measure hlt
    exact (integrable_map_measure hg_map.aestronglyMeasurable hmeas.aemeasurable).mp hg_map
  have hback : Integrable (fun ξ : Space3 => g (e.symm (α * (e ξ).1, (e ξ).2))) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hsmul_prod
  refine hback.congr (Eventually.of_forall (fun ξ => ?_))
  dsimp only
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp [e]
  · rw [Function.update_of_ne hj]
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [e, Fin.insertNth_apply_succAbove]
    rfl

/-- Single-coordinate positive rescaling integral formula on `Space3`:
`∫ ξ, g (update ξ i (α * ξ i)) = α⁻¹ * ∫ ξ, g ξ`. -/
lemma integral_rescale3_coord (i : Fin 3) {α : ℝ} (hα : 0 < α) {g : Space3 → ℝ}
    (hg : Integrable g) :
    ∫ ξ : Space3, g (Function.update ξ i (α * ξ i)) = α⁻¹ * ∫ ξ : Space3, g ξ := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hg_scaled := integrable_rescale3_coord i hα hg
  have hg_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => g (e.symm p)) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
  have hgs_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      g (Function.update (e.symm p) i (α * (e.symm p) i))) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg_scaled
  rw [← hmp.symm.integral_comp' (g := fun ξ => g (Function.update ξ i (α * ξ i))),
    ← hmp.symm.integral_comp' (g := g), Measure.volume_eq_prod,
    integral_prod_symm _ (by rwa [← Measure.volume_eq_prod]),
    integral_prod_symm _ (by rwa [← Measure.volume_eq_prod]), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
  dsimp only
  have heq : (fun s : ℝ => g (Function.update (e.symm (s, y)) i (α * (e.symm (s, y)) i))) =
      (fun s : ℝ => g (e.symm (α * s, y))) := by
    ext s
    have hsi : e.symm (s, y) i = s := by simp [e]
    rw [hsi, piFinSuccAbove_symm_update]
  rw [heq]
  exact integral_rescale1 hα (fun s => g (e.symm (s, y)))

/-- 3D anisotropic diagonal rescaling `D(ξ) = ![α₀ ξ₀, α₁ ξ₁, α₂ ξ₂]`: integrability & integral
formula `∫ g (D ξ) = (α₀ α₁ α₂)⁻¹ ∫ g`. -/
lemma integrable_and_integral_rescale3 {α0 α1 α2 : ℝ} (h0 : 0 < α0) (h1 : 0 < α1) (h2 : 0 < α2)
    {g : Space3 → ℝ} (hg : Integrable g) :
    let D : Space3 → Space3 := fun ξ => ![α0 * ξ 0, α1 * ξ 1, α2 * ξ 2]
    Integrable (fun ξ : Space3 => g (D ξ)) ∧
      ∫ ξ : Space3, g (D ξ) = (α0 * α1 * α2)⁻¹ * ∫ ξ : Space3, g ξ := by
  dsimp only
  let S0 : Space3 → Space3 := fun ξ => Function.update ξ 0 (α0 * ξ 0)
  let S1 : Space3 → Space3 := fun ξ => Function.update ξ 1 (α1 * ξ 1)
  let S2 : Space3 → Space3 := fun ξ => Function.update ξ 2 (α2 * ξ 2)
  have hcomp : ∀ ξ : Space3, S0 (S1 (S2 ξ)) = ![α0 * ξ 0, α1 * ξ 1, α2 * ξ 2] := by
    intro ξ; ext j; fin_cases j <;> simp [S0, S1, S2]
  have hI0 := integrable_rescale3_coord 0 h0 hg
  have hI1 := integrable_rescale3_coord 1 h1 hI0
  have hI2 := integrable_rescale3_coord 2 h2 hI1
  have hint_eq : (fun ξ : Space3 => g (![α0 * ξ 0, α1 * ξ 1, α2 * ξ 2])) =
      (fun ξ : Space3 => g (S0 (S1 (S2 ξ)))) := by ext ξ; rw [hcomp]
  rw [hint_eq]
  refine ⟨hI2, ?_⟩
  rw [integral_rescale3_coord 2 h2 hI1, integral_rescale3_coord 1 h1 hI0,
    integral_rescale3_coord 0 h0 hg]
  field_simp [h0.ne', h1.ne', h2.ne']

/-- Partial derivative of anisotropically rescaled 3D function `ũ(ξ) = u(√c_⊥ ξ₀, √c_⊥ ξ₁, √c_t ξ₂)`. -/
lemma hasPartialDeriv3_rescale3 {c_p c_t : ℝ} (u du : Space3 → ℂ) (i : Fin 3)
    (hdu : HasPartialDeriv3 u du i) :
    let D : Space3 → Space3 := fun ξ => ![Real.sqrt c_p * ξ 0, Real.sqrt c_p * ξ 1, Real.sqrt c_t * ξ 2]
    let α : ℝ := if i = 2 then Real.sqrt c_t else Real.sqrt c_p
    HasPartialDeriv3 (fun ξ => u (D ξ)) (fun ξ => (α : ℂ) * du (D ξ)) i := by
  dsimp only
  intro ξ
  set D : Space3 → Space3 := fun η => ![Real.sqrt c_p * η 0, Real.sqrt c_p * η 1, Real.sqrt c_t * η 2]
  set α : ℝ := if i = 2 then Real.sqrt c_t else Real.sqrt c_p
  have h1 : HasDerivAt (fun s : ℝ => α * s) α (ξ i) := by
    have h := (hasDerivAt_id' (ξ i)).const_mul α
    simpa only [mul_one] using h
  have h2 := hdu (D ξ)
  have hDi : D ξ i = α * ξ i := by fin_cases i <;> simp [D, α]
  rw [hDi] at h2
  have hcomp := HasDerivAt.scomp (ξ i) h2 h1
  have hfun : ((fun s => u (Function.update (D ξ) i s)) ∘ (fun s => α * s)) =
      (fun s => u (D (Function.update ξ i s))) := by
    ext s; simp only [Function.comp_apply]; congr 1; ext j
    fin_cases i <;> fin_cases j <;> simp [D, α]
  have hval : α • du (D ξ) = (α : ℂ) * du (D ξ) := Complex.real_smul
  rwa [hfun, hval] at hcomp

/-- Step 2 (3D): Derive BOTH anisotropically rescaled 3D Gagliardo–Nirenberg inequalities
(`L³` and `L⁴`) directly from isotropic Talenti–Aubin 3D Sobolev (`IsotropicTalentiSobolev3Holds`),
`L²–L⁶` Hölder interpolation, and diagonal rescaling with Jacobian `J = c_⊥ √c_t`. -/
theorem anisotropic_gn_3d (hTalenti : IsotropicTalentiSobolev3Holds)
    {c_p c_t : ℝ} (hcp : 0 < c_p) (hct : 0 < c_t)
    (u dux duy dut : Space3 → ℂ)
    (hux : HasPartialDeriv3 u dux 0) (huy : HasPartialDeriv3 u duy 1) (hut : HasPartialDeriv3 u dut 2)
    (hl2 : Integrable (fun ξ : Space3 => Complex.normSq (u ξ)))
    (hl3 : Integrable (fun ξ : Space3 => ‖u ξ‖ ^ (3 : ℕ)))
    (hl4 : Integrable (fun ξ : Space3 => ‖u ξ‖ ^ (4 : ℕ)))
    (hl6 : Integrable (fun ξ : Space3 => ‖u ξ‖ ^ (6 : ℕ)))
    (hdx : Integrable (fun ξ : Space3 => Complex.normSq (dux ξ)))
    (hdy : Integrable (fun ξ : Space3 => Complex.normSq (duy ξ)))
    (hdt : Integrable (fun ξ : Space3 => Complex.normSq (dut ξ))) :
    let J := c_p * Real.sqrt c_t
    let M := l2Mass3 u
    let K := c_p * l2Mass3 dux + c_p * l2Mass3 duy + c_t * l2Mass3 dut
    (∫ ξ : Space3, ‖u ξ‖ ^ (3 : ℕ)) ≤
        constC3 * J ^ (-(1 / 2 : ℝ)) * M ^ ((3 / 4 : ℝ)) * K ^ ((3 / 4 : ℝ)) ∧
      Real.sqrt (∫ ξ : Space3, ‖u ξ‖ ^ (4 : ℕ)) ≤
        constC3 * J ^ (-(1 / 2 : ℝ)) * M ^ ((1 / 4 : ℝ)) * K ^ ((3 / 4 : ℝ)) := by
  dsimp only
  set αp := Real.sqrt c_p
  set αt := Real.sqrt c_t
  have hαp : 0 < αp := Real.sqrt_pos.mpr hcp
  have hαt : 0 < αt := Real.sqrt_pos.mpr hct
  set J := c_p * Real.sqrt c_t
  have hJ_pos : 0 < J := by positivity
  have hJ_eq : αp * αp * αt = J := by
    simp only [αp, αt, J]; rw [Real.mul_self_sqrt hcp.le]
  let D : Space3 → Space3 := fun ξ => ![αp * ξ 0, αp * ξ 1, αt * ξ 2]
  let ut : Space3 → ℂ := fun ξ => u (D ξ)
  let dutx : Space3 → ℂ := fun ξ => (αp : ℂ) * dux (D ξ)
  let duty : Space3 → ℂ := fun ξ => (αp : ℂ) * duy (D ξ)
  let dutt : Space3 → ℂ := fun ξ => (αt : ℂ) * dut (D ξ)
  have hutx : HasPartialDeriv3 ut dutx 0 := by simpa [ut, dutx, D, αp, αt] using hasPartialDeriv3_rescale3 u dux 0 hux
  have huty : HasPartialDeriv3 ut duty 1 := by simpa [ut, duty, D, αp, αt] using hasPartialDeriv3_rescale3 u duy 1 huy
  have hutt : HasPartialDeriv3 ut dutt 2 := by simpa [ut, dutt, D, αp, αt] using hasPartialDeriv3_rescale3 u dut 2 hut
  have hr_l2 := integrable_and_integral_rescale3 hαp hαp hαt hl2
  have hr_l6 := integrable_and_integral_rescale3 hαp hαp hαt hl6
  have hr_dx := integrable_and_integral_rescale3 hαp hαp hαt hdx
  have hr_dy := integrable_and_integral_rescale3 hαp hαp hαt hdy
  have hr_dt := integrable_and_integral_rescale3 hαp hαp hαt hdt
  have hgrad_eq : ∀ ξ : Space3,
      Complex.normSq (dutx ξ) + Complex.normSq (duty ξ) + Complex.normSq (dutt ξ) =
      c_p * Complex.normSq (dux (D ξ)) + c_p * Complex.normSq (duy (D ξ)) +
        c_t * Complex.normSq (dut (D ξ)) := by
    intro ξ
    simp only [dutx, duty, dutt, map_mul, Complex.normSq_ofReal, αp, αt,
      Real.mul_self_sqrt hcp.le, Real.mul_self_sqrt hct.le]
  have hgrad_int : Integrable (fun ξ : Space3 =>
      Complex.normSq (dutx ξ) + Complex.normSq (duty ξ) + Complex.normSq (dutt ξ)) := by
    have h1 : Integrable (fun ξ : Space3 =>
        c_p * Complex.normSq (dux (D ξ)) + c_p * Complex.normSq (duy (D ξ)) +
          c_t * Complex.normSq (dut (D ξ))) :=
      ((hr_dx.1.const_mul c_p).add (hr_dy.1.const_mul c_p)).add (hr_dt.1.const_mul c_t)
    exact h1.congr (Eventually.of_forall (fun ξ => (hgrad_eq ξ).symm))
  have hsob := hTalenti ut dutx duty dutt hutx huty hutt hr_l2.1 hr_l6.1 hgrad_int
  set I6 := ∫ ξ : Space3, ‖u ξ‖ ^ (6 : ℕ)
  set K := c_p * l2Mass3 dux + c_p * l2Mass3 duy + c_t * l2Mass3 dut
  have hI6_nn : 0 ≤ I6 := integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 6)
  have hK_nn : 0 ≤ K := by
    unfold K l2Mass3
    have h1 : 0 ≤ ∫ ξ : Space3, Complex.normSq (dux ξ) := integral_nonneg (fun _ => Complex.normSq_nonneg _)
    have h2 : 0 ≤ ∫ ξ : Space3, Complex.normSq (duy ξ) := integral_nonneg (fun _ => Complex.normSq_nonneg _)
    have h3 : 0 ≤ ∫ ξ : Space3, Complex.normSq (dut ξ) := integral_nonneg (fun _ => Complex.normSq_nonneg _)
    positivity
  have hgrad_val : (∫ ξ : Space3,
      Complex.normSq (dutx ξ) + Complex.normSq (duty ξ) + Complex.normSq (dutt ξ)) = J⁻¹ * K := by
    have hcongr : (∫ ξ : Space3,
        Complex.normSq (dutx ξ) + Complex.normSq (duty ξ) + Complex.normSq (dutt ξ)) =
        ∫ ξ : Space3, (c_p * Complex.normSq (dux (D ξ)) + c_p * Complex.normSq (duy (D ξ)) +
          c_t * Complex.normSq (dut (D ξ))) :=
      integral_congr_ae (Eventually.of_forall hgrad_eq)
    have h1 : Integrable (fun ξ : Space3 => c_p * Complex.normSq (dux (D ξ))) := hr_dx.1.const_mul c_p
    have h2 : Integrable (fun ξ : Space3 => c_p * Complex.normSq (duy (D ξ))) := hr_dy.1.const_mul c_p
    have h3 : Integrable (fun ξ : Space3 => c_t * Complex.normSq (dut (D ξ))) := hr_dt.1.const_mul c_t
    have h12 : Integrable (fun ξ : Space3 => c_p * Complex.normSq (dux (D ξ)) + c_p * Complex.normSq (duy (D ξ))) :=
      h1.add h2
    rw [hcongr, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hr_dx.2, hr_dy.2, hr_dt.2, hJ_eq]
    unfold K l2Mass3; ring
  have hl6_val : (∫ ξ : Space3, ‖ut ξ‖ ^ (6 : ℕ)) = J⁻¹ * I6 := by
    simpa [ut, D, I6, hJ_eq] using hr_l6.2
  rw [hl6_val, hgrad_val] at hsob
  have hI6_quarter : I6 ^ ((1 / 4 : ℝ)) ≤ constC3 * J ^ (-(1 / 2 : ℝ)) * K ^ ((3 / 4 : ℝ)) := by
    have hS3_pos : 0 < talentiS3 := by unfold talentiS3; positivity [Real.pi_pos]
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hsob (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul (by positivity), show (1 / 6 : ℝ) * (3 / 2 : ℝ) = (1 / 4 : ℝ) by norm_num,
      Real.mul_rpow hS3_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (3 / 2 : ℝ) = (3 / 4 : ℝ) by norm_num,
      Real.mul_rpow (inv_nonneg.mpr hJ_pos.le) hI6_nn,
      Real.mul_rpow (inv_nonneg.mpr hJ_pos.le) hK_nn] at hp
    have hJinv_pos : 0 < (J⁻¹) ^ ((1 / 4 : ℝ)) := Real.rpow_pos_of_pos (inv_pos.mpr hJ_pos) _
    have hJratio : (J⁻¹) ^ ((3 / 4 : ℝ)) / (J⁻¹) ^ ((1 / 4 : ℝ)) = J ^ (-(1 / 2 : ℝ)) := by
      rw [Real.inv_rpow hJ_pos.le, Real.inv_rpow hJ_pos.le, ← Real.rpow_neg hJ_pos.le,
        ← Real.rpow_neg hJ_pos.le, ← Real.rpow_sub hJ_pos]
      congr 1; norm_num
    have hdiv := div_le_div_of_nonneg_right hp hJinv_pos.le
    rw [mul_div_cancel_left₀ _ hJinv_pos.ne'] at hdiv
    refine le_trans hdiv (le_of_eq ?_)
    unfold constC3
    have hre : talentiS3 ^ ((3 / 2 : ℝ)) * ((J⁻¹) ^ ((3 / 4 : ℝ)) * K ^ ((3 / 4 : ℝ))) /
        (J⁻¹) ^ ((1 / 4 : ℝ)) =
        talentiS3 ^ ((3 / 2 : ℝ)) * ((J⁻¹) ^ ((3 / 4 : ℝ)) / (J⁻¹) ^ ((1 / 4 : ℝ))) * K ^ ((3 / 4 : ℝ)) := by
      ring
    rw [hre, hJratio]
  have hM_nn : 0 ≤ l2Mass3 u := integral_nonneg (fun _ => Complex.normSq_nonneg _)
  constructor
  · have h3 := l3_le_l2_l6 u hl2 hl3 hl6
    have hmul := mul_le_mul_of_nonneg_left hI6_quarter (Real.rpow_nonneg hM_nn (3 / 4 : ℝ))
    exact le_trans h3 (le_trans hmul (le_of_eq (by unfold l2Mass3; ring)))
  · have h4 := l4_sq_le_l2_l6 u hl2 hl4 hl6
    have hmul := mul_le_mul_of_nonneg_left hI6_quarter (Real.rpow_nonneg hM_nn (1 / 4 : ℝ))
    exact le_trans h4 (le_trans hmul (le_of_eq (by unfold l2Mass3; ring)))

/-- Step 2 (1D): Derive the `c_t`-rescaled 1D Gagliardo–Nirenberg inequality directly
from isotropic Sz.-Nagy / Weinstein (`IsotropicSzNagyGN1Holds`) and 1D rescaling. -/
theorem anisotropic_gn_1d (hSzNagy : IsotropicSzNagyGN1Holds)
    {c_t : ℝ} (hct : 0 < c_t) (u du : ℝ → ℂ)
    (hderiv : ∀ t : ℝ, HasDerivAt u (du t) t)
    (hl2 : Integrable (fun t : ℝ => Complex.normSq (u t)))
    (hl3 : Integrable (fun t : ℝ => ‖u t‖ ^ (3 : ℕ)))
    (hdu2 : Integrable (fun t : ℝ => Complex.normSq (du t))) :
    ∫ t : ℝ, ‖u t‖ ^ (3 : ℕ) ≤
      constC1 * c_t ^ (-(1 / 4 : ℝ)) * l2Mass1 u ^ ((5 / 4 : ℝ)) *
        (c_t * l2Mass1 du) ^ ((1 / 4 : ℝ)) := by
  set α := Real.sqrt c_t
  have hα : 0 < α := Real.sqrt_pos.mpr hct
  let ut : ℝ → ℂ := fun t => u (α * t)
  let dut : ℝ → ℂ := fun t => (α : ℂ) * du (α * t)
  have hut_deriv : ∀ t : ℝ, HasDerivAt ut (dut t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => α * s) α t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul α
    have hcomp := HasDerivAt.scomp t (hderiv (α * t)) h1
    have hval : α • du (α * t) = dut t := Complex.real_smul
    simpa only [ut, Function.comp_def, hval] using hcomp
  have hl2_r := integrable_rescale1 hα hl2
  have hl3_r := integrable_rescale1 hα hl3
  have hdu_r : Integrable (fun t : ℝ => Complex.normSq (dut t)) := by
    have h1 := (integrable_rescale1 hα hdu2).const_mul c_t
    refine h1.congr (Eventually.of_forall (fun t => ?_))
    simp only [dut, map_mul, Complex.normSq_ofReal, α, Real.mul_self_sqrt hct.le]
  have hgn := hSzNagy ut dut hut_deriv hl2_r hl3_r hdu_r
  have heq3 : (∫ t : ℝ, ‖ut t‖ ^ (3 : ℕ)) = α⁻¹ * ∫ t : ℝ, ‖u t‖ ^ (3 : ℕ) :=
    integral_rescale1 hα (fun t => ‖u t‖ ^ (3 : ℕ))
  have heq2 : (∫ t : ℝ, Complex.normSq (ut t)) = α⁻¹ * l2Mass1 u :=
    integral_rescale1 hα (fun t => Complex.normSq (u t))
  have heqd : (∫ t : ℝ, Complex.normSq (dut t)) = α⁻¹ * (c_t * l2Mass1 du) := by
    have h1 : (∫ t : ℝ, Complex.normSq (dut t)) = ∫ t : ℝ, c_t * Complex.normSq (du (α * t)) :=
      integral_congr_ae (Eventually.of_forall (fun t => by
        simp only [dut, map_mul, Complex.normSq_ofReal, α, Real.mul_self_sqrt hct.le]))
    rw [h1, integral_const_mul, integral_rescale1 hα (fun t => Complex.normSq (du t))]
    unfold l2Mass1; ring
  rw [heq3, heq2, heqd] at hgn
  have hM_nn : 0 ≤ l2Mass1 u := integral_nonneg (fun _ => Complex.normSq_nonneg _)
  have hK_nn : 0 ≤ c_t * l2Mass1 du := mul_nonneg hct.le (integral_nonneg (fun _ => Complex.normSq_nonneg _))
  rw [Real.mul_rpow (inv_nonneg.mpr hα.le) hM_nn,
    Real.mul_rpow (inv_nonneg.mpr hα.le) hK_nn] at hgn
  have hmul := mul_le_mul_of_nonneg_left hgn hα.le
  rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at hmul
  refine le_trans hmul (le_of_eq ?_)
  have hα_pow : α * (α⁻¹ ^ ((5 / 4 : ℝ)) * α⁻¹ ^ ((1 / 4 : ℝ))) = c_t ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add (inv_pos.mpr hα), show (5 / 4 : ℝ) + (1 / 4 : ℝ) = (3 / 2 : ℝ) by norm_num,
      Real.inv_rpow hα.le, ← Real.rpow_neg hα.le]
    calc α * α ^ (-(3 / 2 : ℝ))
        = α ^ ((1 : ℝ)) * α ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = α ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hα _ _).symm
      _ = (c_t ^ ((1 / 2 : ℝ))) ^ (-(1 / 2 : ℝ)) := by
          rw [show (1 : ℝ) + -(3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]; simp only [α, Real.sqrt_eq_rpow]
      _ = c_t ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_mul hct.le]; norm_num
  calc α * (constC1 * (α⁻¹ ^ ((5 / 4 : ℝ)) * l2Mass1 u ^ ((5 / 4 : ℝ))) *
        (α⁻¹ ^ ((1 / 4 : ℝ)) * (c_t * l2Mass1 du) ^ ((1 / 4 : ℝ))))
      = constC1 * (α * (α⁻¹ ^ ((5 / 4 : ℝ)) * α⁻¹ ^ ((1 / 4 : ℝ)))) *
          l2Mass1 u ^ ((5 / 4 : ℝ)) * (c_t * l2Mass1 du) ^ ((1 / 4 : ℝ)) := by ring
    _ = constC1 * c_t ^ (-(1 / 4 : ℝ)) * l2Mass1 u ^ ((5 / 4 : ℝ)) *
          (c_t * l2Mass1 du) ^ ((1 / 4 : ℝ)) := by rw [hα_pow]

/-! ## 4. Walk-Off Gauge Calculus & Full End-to-End Theorems 5A and 5B -/

/-- Exact partial derivatives of the 3D gauge-shifted envelope `Ã₂ = walkoffGauge3 c_t2 δ s A2`. -/
lemma walkoffGauge3_hasPartialDeriv {c_t2 δ s_sign : ℝ}
    (A2 dA2x dA2y dA2t : Space3 → ℂ)
    (hx : HasPartialDeriv3 A2 dA2x 0) (hy : HasPartialDeriv3 A2 dA2y 1)
    (ht : HasPartialDeriv3 A2 dA2t 2) :
    let phase : Space3 → ℂ := fun ξ =>
      Complex.exp (Complex.I * (((s_sign * δ / (2 * c_t2)) * ξ 2 : ℝ) : ℂ))
    HasPartialDeriv3 (walkoffGauge3 c_t2 δ s_sign A2) (fun ξ => phase ξ * dA2x ξ) 0 ∧
    HasPartialDeriv3 (walkoffGauge3 c_t2 δ s_sign A2) (fun ξ => phase ξ * dA2y ξ) 1 ∧
    HasPartialDeriv3 (walkoffGauge3 c_t2 δ s_sign A2) (walkoffGaugeDeriv3 c_t2 δ s_sign A2 dA2t) 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro ξ
    have h := (hx ξ).const_mul (Complex.exp (Complex.I * (((s_sign * δ / (2 * c_t2)) * ξ 2 : ℝ) : ℂ)))
    convert h using 1; ext s; simp [walkoffGauge3]
  · intro ξ
    have h := (hy ξ).const_mul (Complex.exp (Complex.I * (((s_sign * δ / (2 * c_t2)) * ξ 2 : ℝ) : ℂ)))
    convert h using 1; ext s; simp [walkoffGauge3]
  · intro ξ
    set θ : ℝ := s_sign * δ / (2 * c_t2)
    have hlin : HasDerivAt (fun s : ℝ => Complex.I * (((θ * s : ℝ) : ℂ))) (Complex.I * (θ : ℂ)) (ξ 2) := by
      have h1 : HasDerivAt (fun s : ℝ => θ * s) θ (ξ 2) := by
        simpa only [mul_one] using (hasDerivAt_id' (ξ 2)).const_mul θ
      exact h1.ofReal_comp.const_mul Complex.I
    have hmul := hlin.cexp.mul (ht ξ)
    have hfun : ((fun s : ℝ => Complex.exp (Complex.I * (((θ * s : ℝ) : ℂ)))) *
        (fun s : ℝ => A2 (Function.update ξ 2 s))) =
        (fun s : ℝ => walkoffGauge3 c_t2 δ s_sign A2 (Function.update ξ 2 s)) := by
      ext s; simp [Pi.mul_apply, walkoffGauge3, θ]
    have hval : Complex.exp (Complex.I * (((θ * ξ 2 : ℝ) : ℂ))) * (Complex.I * (θ : ℂ)) *
          A2 (Function.update ξ 2 (ξ 2)) +
        Complex.exp (Complex.I * (((θ * ξ 2 : ℝ) : ℂ))) * dA2t ξ =
        walkoffGaugeDeriv3 c_t2 δ s_sign A2 dA2t ξ := by
      simp only [Function.update_eq_self, walkoffGaugeDeriv3, θ]; ring
    rwa [hfun, hval] at hmul

/-- Exact derivative of the 1D gauge-shifted envelope `Ã₂ = walkoffGauge1 c_t2 δ s A2`. -/
lemma walkoffGauge1_hasDeriv {c_t2 δ s_sign : ℝ} (A2 dA2t : ℝ → ℂ)
    (ht : ∀ t : ℝ, HasDerivAt A2 (dA2t t) t) :
    ∀ t : ℝ, HasDerivAt (walkoffGauge1 c_t2 δ s_sign A2)
      (walkoffGaugeDeriv1 c_t2 δ s_sign A2 dA2t t) t := by
  intro t
  set θ : ℝ := s_sign * δ / (2 * c_t2)
  have hlin : HasDerivAt (fun s : ℝ => Complex.I * (((θ * s : ℝ) : ℂ))) (Complex.I * (θ : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ => θ * s) θ t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul θ
    exact h1.ofReal_comp.const_mul Complex.I
  have hmul := hlin.cexp.mul (ht t)
  have hfun : ((fun s : ℝ => Complex.exp (Complex.I * (((θ * s : ℝ) : ℂ)))) * A2) =
      walkoffGauge1 c_t2 δ s_sign A2 := by ext s; rfl
  have hval : Complex.exp (Complex.I * (((θ * t : ℝ) : ℂ))) * (Complex.I * (θ : ℂ)) * A2 t +
      Complex.exp (Complex.I * (((θ * t : ℝ) : ℂ))) * dA2t t =
      walkoffGaugeDeriv1 c_t2 δ s_sign A2 dA2t t := by
    simp only [walkoffGaugeDeriv1, θ]; ring
  rwa [hfun, hval] at hmul

lemma norm_walkoff_phase (θ t : ℝ) :
    ‖Complex.exp (Complex.I * (((θ * t : ℝ) : ℂ)))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma normSq_walkoff_phase (θ t : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (((θ * t : ℝ) : ℂ)))) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_walkoff_phase, one_pow]

/-- Full function-level Theorem 5A (coupled 3D cubic bound + coercivity energy bound +
unique upper root + closed-form Young kinetic ceiling + unconditional Manley–Rowe
Heisenberg–Weyl duration and 3D light-bullet volume floors), assuming ONLY
isotropic 3D Talenti–Aubin Sobolev (`IsotropicTalentiSobolev3Holds`). -/
theorem law5A_envelope_full (hTalenti : IsotropicTalentiSobolev3Holds) (E : Envelope3DData) :
    let J1 := E.c_perp1 * Real.sqrt E.c_t1
    let J2 := E.c_perp2 * Real.sqrt E.c_t2
    let Γ3 := law5Gamma3 E.κ J1 J2
    let M := mrMass3 E.A1 E.A2
    let K_δ := kin3 E.c_perp1 E.c_perp2 E.c_t1 E.c_t2 E.δ E.A2
      E.dA1x E.dA1y E.dA1t E.dA2x E.dA2y E.dA2t
    let H := ham3 E.c_perp1 E.c_perp2 E.c_t1 E.c_t2 E.δ E.Δk E.κ
      E.A1 E.A2 E.dA1x E.dA1y E.dA1t E.dA2x E.dA2y E.dA2t
    let Δk_eff := E.Δk - E.δ ^ 2 / (4 * E.c_t2)
    let E_eff := H + (1 / 2 : ℝ) * max 0 (-Δk_eff) * M
    E.κ * cubicInt3 E.A1 E.A2 ≤ Γ3 * M ^ ((3 / 4 : ℝ)) * K_δ ^ ((3 / 4 : ℝ)) ∧
    law5Phi3 Γ3 M K_δ ≤ E_eff ∧
    -(27 / 256 : ℝ) * Γ3 ^ 4 * M ^ 3 ≤ E_eff ∧
    (∃! K_root : ℝ, IsLaw5UpperRoot3 Γ3 M E_eff K_root) ∧
    (∀ K_root : ℝ, IsLaw5UpperRoot3 Γ3 M E_eff K_root →
      K_δ ≤ K_root ∧ K_root ≤ law5Kmax3Closed Γ3 M E_eff) ∧
    (∀ K_root : ℝ, IsLaw5UpperRoot3 Γ3 M E_eff K_root →
      ∀ (cx cy ct : ℝ),
        (∀ i : Fin 3,
          let ci : ℝ := ![cx, cy, ct] i
          Integrable (fun ξ : Space3 => (ξ i - ci) ^ 2 * Complex.normSq (E.A1 ξ)) ∧
          Integrable (fun ξ : Space3 => (ξ i - ci) ^ 2 * Complex.normSq (E.A2 ξ)) ∧
          AEStronglyMeasurable (fun ξ : Space3 => (ξ i - ci) * Complex.normSq (E.A1 ξ)) volume ∧
          AEStronglyMeasurable (fun ξ : Space3 => (ξ i - ci) * Complex.normSq (E.A2 ξ)) volume ∧
          AEStronglyMeasurable (fun ξ : Space3 =>
            2 * (ξ i - ci) * (star (E.A1 ξ) * (![E.dA1x, E.dA1y, E.dA1t] i ξ)).re) volume ∧
          AEStronglyMeasurable (fun ξ : Space3 =>
            2 * (ξ i - ci) * (star (walkoffGauge3 E.c_t2 E.δ 1 E.A2 ξ) *
              (![fun η => Complex.exp (Complex.I * (((1 * E.δ / (2 * E.c_t2)) * η 2 : ℝ) : ℂ)) * E.dA2x η,
                 fun η => Complex.exp (Complex.I * (((1 * E.δ / (2 * E.c_t2)) * η 2 : ℝ) : ℂ)) * E.dA2y η,
                 walkoffGaugeDeriv3 E.c_t2 E.δ 1 E.A2 E.dA2t] i ξ)).re) volume ∧
          AEStronglyMeasurable (fun ξ : Space3 =>
            |ξ i - ci| * ‖E.A1 ξ‖ * ‖![E.dA1x, E.dA1y, E.dA1t] i ξ‖) volume ∧
          AEStronglyMeasurable (fun ξ : Space3 =>
            |ξ i - ci| * ‖walkoffGauge3 E.c_t2 E.δ 1 E.A2 ξ‖ *
              ‖![fun η => Complex.exp (Complex.I * (((1 * E.δ / (2 * E.c_t2)) * η 2 : ℝ) : ℂ)) * E.dA2x η,
                 fun η => Complex.exp (Complex.I * (((1 * E.δ / (2 * E.c_t2)) * η 2 : ℝ) : ℂ)) * E.dA2y η,
                 walkoffGaugeDeriv3 E.c_t2 E.δ 1 E.A2 E.dA2t] i ξ‖) volume) →
        let c_pmin := min E.c_perp1 ((1 / 2 : ℝ) * E.c_perp2)
        let c_tmin := min E.c_t1 ((1 / 2 : ℝ) * E.c_t2)
        let wx := mrRms3 E.A1 E.A2 0 cx
        let wy := mrRms3 E.A1 E.A2 1 cy
        let τ_MR := mrRms3 E.A1 E.A2 2 ct
        (1 / 2 : ℝ) * Real.sqrt (c_tmin * M / K_root) ≤ τ_MR ∧
        (3 * Real.sqrt 3 / 8) * c_pmin * c_tmin ^ ((1 / 2 : ℝ)) *
            (M / K_root) ^ ((3 / 2 : ℝ)) ≤ wx * wy * τ_MR) := by
  dsimp only
  set J1 := E.c_perp1 * Real.sqrt E.c_t1
  set J2 := E.c_perp2 * Real.sqrt E.c_t2
  have hJ1 : 0 < J1 := by positivity [E.hcp1, E.hct1]
  have hJ2 : 0 < J2 := by positivity [E.hcp2, E.hct2]
  set Γ3 := law5Gamma3 E.κ J1 J2
  have hC3_pos : 0 < constC3 := by rw [law5_constC3_closed_form]; positivity [Real.pi_pos]
  have hΓ3_pos : 0 < Γ3 := by unfold Γ3 law5Gamma3; exact lt_min (by positivity [E.hκ]) (by positivity [E.hκ])
  set A2t := walkoffGauge3 E.c_t2 E.δ 1 E.A2
  set dA2tx : Space3 → ℂ := fun ξ =>
    Complex.exp (Complex.I * (((1 * E.δ / (2 * E.c_t2)) * ξ 2 : ℝ) : ℂ)) * E.dA2x ξ
  set dA2ty : Space3 → ℂ := fun ξ =>
    Complex.exp (Complex.I * (((1 * E.δ / (2 * E.c_t2)) * ξ 2 : ℝ) : ℂ)) * E.dA2y ξ
  set dA2tt := walkoffGaugeDeriv3 E.c_t2 E.δ 1 E.A2 E.dA2t
  have hgauge_deriv := walkoffGauge3_hasPartialDeriv (c_t2 := E.c_t2) (δ := E.δ) (s_sign := 1)
    E.A2 E.dA2x E.dA2y E.dA2t E.h_dA2x E.h_dA2y E.h_dA2t
  have hA2t_norm : ∀ ξ, ‖A2t ξ‖ = ‖E.A2 ξ‖ := fun ξ => by
    simp only [A2t, walkoffGauge3, norm_mul, norm_walkoff_phase, one_mul]
  have hA2t_ns : ∀ ξ, Complex.normSq (A2t ξ) = Complex.normSq (E.A2 ξ) := fun ξ => by
    simp only [A2t, walkoffGauge3, map_mul, normSq_walkoff_phase, one_mul]
  have hdA2tx_ns : ∀ ξ, Complex.normSq (dA2tx ξ) = Complex.normSq (E.dA2x ξ) := fun ξ => by
    simp only [dA2tx, map_mul, normSq_walkoff_phase, one_mul]
  have hdA2ty_ns : ∀ ξ, Complex.normSq (dA2ty ξ) = Complex.normSq (E.dA2y ξ) := fun ξ => by
    simp only [dA2ty, map_mul, normSq_walkoff_phase, one_mul]
  have hpw_sq : ∀ ξ, E.c_t2 * Complex.normSq (dA2tt ξ) =
      E.c_t2 * Complex.normSq (E.dA2t ξ) +
        (-Complex.I * (E.δ : ℂ) * star (E.A2 ξ) * E.dA2t ξ).re +
        (E.δ ^ 2 / (4 * E.c_t2)) * Complex.normSq (E.A2 ξ) := by
    intro ξ
    have hsq := (law5_walkoff_gauge_square (c_t2 := E.c_t2) (δ := E.δ) (s_sign := 1) (t := ξ 2)
      E.hct2 (by norm_num : (1 : ℝ) ^ 2 = 1) (E.A2 ξ) (E.dA2t ξ)).2
    simp only [one_mul] at hsq
    change E.c_t2 * Complex.normSq (walkoffGaugeDeriv3 E.c_t2 E.δ 1 E.A2 E.dA2t ξ) = _
    unfold walkoffGaugeDeriv3
    simp only [one_mul]
    linarith
  have hdA2tt_int : Integrable (fun ξ : Space3 => Complex.normSq (dA2tt ξ)) := by
    have h1 : Integrable (fun ξ : Space3 =>
        (E.c_t2 * Complex.normSq (E.dA2t ξ) +
          (-Complex.I * (E.δ : ℂ) * star (E.A2 ξ) * E.dA2t ξ).re +
          (E.δ ^ 2 / (4 * E.c_t2)) * Complex.normSq (E.A2 ξ)) / E.c_t2) :=
      (((E.h_int_dA2t.const_mul E.c_t2).add E.h_int_walkoff).add
        (E.h_int_A2_l2.const_mul (E.δ ^ 2 / (4 * E.c_t2)))).div_const E.c_t2
    refine h1.congr (Eventually.of_forall (fun ξ => ?_))
    dsimp only; rw [← hpw_sq ξ]; field_simp [E.hct2.ne']
  have hA2t_l2_int : Integrable (fun ξ : Space3 => Complex.normSq (A2t ξ)) :=
    E.h_int_A2_l2.congr (Eventually.of_forall (fun ξ => (hA2t_ns ξ).symm))
  have hA2t_l3_int : Integrable (fun ξ : Space3 => ‖A2t ξ‖ ^ (3 : ℕ)) :=
    E.h_int_A2_l3.congr (Eventually.of_forall (fun ξ => by simp only [hA2t_norm]))
  have hA2t_l6_int : Integrable (fun ξ : Space3 => ‖A2t ξ‖ ^ (6 : ℕ)) :=
    E.h_int_A2_l6.congr (Eventually.of_forall (fun ξ => by simp only [hA2t_norm]))
  have hA2t_l4_int : Integrable (fun ξ : Space3 => ‖A2t ξ‖ ^ (4 : ℕ)) := by
    have hdom : Integrable (fun ξ : Space3 => Complex.normSq (E.A2 ξ) + ‖E.A2 ξ‖ ^ (6 : ℕ)) :=
      E.h_int_A2_l2.add E.h_int_A2_l6
    refine hdom.mono' ?_ (Eventually.of_forall (fun ξ => ?_))
    · have h4eq : (fun ξ : Space3 => ‖A2t ξ‖ ^ (4 : ℕ)) =
          (fun ξ : Space3 => Complex.normSq (E.A2 ξ) ^ 2) := by
        ext ξ; rw [hA2t_norm, Complex.normSq_eq_norm_sq]; ring
      rw [h4eq]; exact E.h_int_A2_l2.aestronglyMeasurable.pow 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4), hA2t_norm,
        Complex.normSq_eq_norm_sq]
      nlinarith [sq_nonneg (‖E.A2 ξ‖ * (‖E.A2 ξ‖ ^ 2 - 1))]
  have hGN_A1 := anisotropic_gn_3d hTalenti E.hcp1 E.hct1 E.A1 E.dA1x E.dA1y E.dA1t
    E.h_dA1x E.h_dA1y E.h_dA1t E.h_int_A1_l2 E.h_int_A1_l3 E.h_int_A1_l4 E.h_int_A1_l6
    E.h_int_dA1x E.h_int_dA1y E.h_int_dA1t
  have hGN_A2 := anisotropic_gn_3d hTalenti E.hcp2 E.hct2 A2t dA2tx dA2ty dA2tt
    hgauge_deriv.1 hgauge_deriv.2.1 hgauge_deriv.2.2
    hA2t_l2_int hA2t_l3_int hA2t_l4_int hA2t_l6_int
    (E.h_int_dA2x.congr (Eventually.of_forall (fun ξ => (hdA2tx_ns ξ).symm)))
    (E.h_int_dA2y.congr (Eventually.of_forall (fun ξ => (hdA2ty_ns ξ).symm)))
    hdA2tt_int
  set M1 := l2Mass3 E.A1
  set M2 := l2Mass3 E.A2
  set M := mrMass3 E.A1 E.A2
  set K1 := E.c_perp1 * l2Mass3 E.dA1x + E.c_perp1 * l2Mass3 E.dA1y + E.c_t1 * l2Mass3 E.dA1t
  set K2 := E.c_perp2 * l2Mass3 E.dA2x + E.c_perp2 * l2Mass3 E.dA2y + E.c_t2 * l2Mass3 dA2tt
  set K_δ := kin3 E.c_perp1 E.c_perp2 E.c_t1 E.c_t2 E.δ E.A2 E.dA1x E.dA1y E.dA1t E.dA2x E.dA2y E.dA2t
  have hM1_nn : 0 ≤ M1 := integral_nonneg (fun _ => Complex.normSq_nonneg _)
  have hM2_nn : 0 ≤ M2 := integral_nonneg (fun _ => Complex.normSq_nonneg _)
  have hK1_nn : 0 ≤ K1 := by
    unfold K1 l2Mass3
    have := integral_nonneg (μ := volume) (f := fun ξ : Space3 => Complex.normSq (E.dA1x ξ)) (fun _ => Complex.normSq_nonneg _)
    have := integral_nonneg (μ := volume) (f := fun ξ : Space3 => Complex.normSq (E.dA1y ξ)) (fun _ => Complex.normSq_nonneg _)
    have := integral_nonneg (μ := volume) (f := fun ξ : Space3 => Complex.normSq (E.dA1t ξ)) (fun _ => Complex.normSq_nonneg _)
    positivity [E.hcp1, E.hct1]
  have hK2_nn : 0 ≤ K2 := by
    unfold K2 l2Mass3
    have := integral_nonneg (μ := volume) (f := fun ξ : Space3 => Complex.normSq (E.dA2x ξ)) (fun _ => Complex.normSq_nonneg _)
    have := integral_nonneg (μ := volume) (f := fun ξ : Space3 => Complex.normSq (E.dA2y ξ)) (fun _ => Complex.normSq_nonneg _)
    have := integral_nonneg (μ := volume) (f := fun ξ : Space3 => Complex.normSq (dA2tt ξ)) (fun _ => Complex.normSq_nonneg _)
    positivity [E.hcp2, E.hct2]
  have hK_sum : K1 + K2 = K_δ := by unfold K1 K2 K_δ kin3 dA2tt; ring
  have hK_nn : 0 ≤ K_δ := by linarith
  have hM2_eq : l2Mass3 A2t = M2 := integral_congr_ae (Eventually.of_forall hA2t_ns)
  have hdx2_eq : l2Mass3 dA2tx = l2Mass3 E.dA2x := integral_congr_ae (Eventually.of_forall hdA2tx_ns)
  have hdy2_eq : l2Mass3 dA2ty = l2Mass3 E.dA2y := integral_congr_ae (Eventually.of_forall hdA2ty_ns)
  have hL3_1_nn : 0 ≤ (∫ ξ : Space3, ‖E.A1 ξ‖ ^ (3 : ℕ)) ^ ((1 / 3 : ℝ)) :=
    Real.rpow_nonneg (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 3)) _
  have hL3_2_nn : 0 ≤ (∫ ξ : Space3, ‖E.A2 ξ‖ ^ (3 : ℕ)) ^ ((1 / 3 : ℝ)) :=
    Real.rpow_nonneg (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 3)) _
  have hL3_1_cube : ((∫ ξ : Space3, ‖E.A1 ξ‖ ^ (3 : ℕ)) ^ ((1 / 3 : ℝ))) ^ 3 =
      ∫ ξ : Space3, ‖E.A1 ξ‖ ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 3))]
    norm_num
  have hL3_2_cube : ((∫ ξ : Space3, ‖E.A2 ξ‖ ^ (3 : ℕ)) ^ ((1 / 3 : ℝ))) ^ 3 =
      ∫ ξ : Space3, ‖E.A2 ξ‖ ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 3))]
    norm_num
  have hL4_1_sq : (Real.sqrt (Real.sqrt (∫ ξ : Space3, ‖E.A1 ξ‖ ^ (4 : ℕ)))) ^ 2 =
      Real.sqrt (∫ ξ : Space3, ‖E.A1 ξ‖ ^ (4 : ℕ)) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hcubic_bound : E.κ * cubicInt3 E.A1 E.A2 ≤ Γ3 * M ^ ((3 / 4 : ℝ)) * K_δ ^ ((3 / 4 : ℝ)) := by
    refine law5A_coupled_cubic_bound E.hκ hJ1 hJ2 hM1_nn hM2_nn rfl hK1_nn hK2_nn hK_sum
      hL3_1_nn hL3_2_nn
      (cubic_le_l3_sym E.A1 E.A2 E.h_int_A1_l3 E.h_int_A2_l3 E.h_int_cubic)
      (by rw [hL4_1_sq]; exact cubic_le_l4_l2_asym E.A1 E.A2 E.h_int_A1_l4 E.h_int_A2_l2 E.h_int_cubic)
      (by rw [hL3_1_cube]; exact hGN_A1.1)
      (by
        rw [hL3_2_cube]
        have h1 := hGN_A2.1
        have h3eq : (∫ ξ : Space3, ‖A2t ξ‖ ^ (3 : ℕ)) = ∫ ξ : Space3, ‖E.A2 ξ‖ ^ (3 : ℕ) :=
          integral_congr_ae (Eventually.of_forall (fun ξ => by simp only [hA2t_norm]))
        rwa [h3eq, hM2_eq, hdx2_eq, hdy2_eq] at h1)
      (by rw [hL4_1_sq]; exact hGN_A1.2)
  set H := ham3 E.c_perp1 E.c_perp2 E.c_t1 E.c_t2 E.δ E.Δk E.κ
    E.A1 E.A2 E.dA1x E.dA1y E.dA1t E.dA2x E.dA2y E.dA2t
  set Δk_eff := E.Δk - E.δ ^ 2 / (4 * E.c_t2)
  set E_eff := H + (1 / 2 : ℝ) * max 0 (-Δk_eff) * M
  have hH_id : H = K_δ + Δk_eff * M2 - E.κ * cubicReInt3 E.A1 E.A2 := by
    have hpt : ∀ ξ : Space3,
        E.c_perp1 * (Complex.normSq (E.dA1x ξ) + Complex.normSq (E.dA1y ξ)) +
        E.c_perp2 * (Complex.normSq (E.dA2x ξ) + Complex.normSq (E.dA2y ξ)) +
        E.c_t1 * Complex.normSq (E.dA1t ξ) + E.c_t2 * Complex.normSq (E.dA2t ξ) +
        (-Complex.I * (E.δ : ℂ) * star (E.A2 ξ) * E.dA2t ξ).re +
        E.Δk * Complex.normSq (E.A2 ξ) - E.κ * (E.A1 ξ ^ 2 * star (E.A2 ξ)).re =
        (((((E.c_perp1 * Complex.normSq (E.dA1x ξ) + E.c_perp1 * Complex.normSq (E.dA1y ξ)) +
          E.c_perp2 * Complex.normSq (E.dA2x ξ)) + E.c_perp2 * Complex.normSq (E.dA2y ξ)) +
          E.c_t1 * Complex.normSq (E.dA1t ξ)) + E.c_t2 * Complex.normSq (dA2tt ξ)) +
        Δk_eff * Complex.normSq (E.A2 ξ) - E.κ * (E.A1 ξ ^ 2 * star (E.A2 ξ)).re := by
      intro ξ; simp only [Δk_eff]; linarith [hpw_sq ξ]
    have i1 : Integrable (fun ξ : Space3 => E.c_perp1 * Complex.normSq (E.dA1x ξ)) := E.h_int_dA1x.const_mul _
    have i2 : Integrable (fun ξ : Space3 => E.c_perp1 * Complex.normSq (E.dA1y ξ)) := E.h_int_dA1y.const_mul _
    have i3 : Integrable (fun ξ : Space3 => E.c_perp2 * Complex.normSq (E.dA2x ξ)) := E.h_int_dA2x.const_mul _
    have i4 : Integrable (fun ξ : Space3 => E.c_perp2 * Complex.normSq (E.dA2y ξ)) := E.h_int_dA2y.const_mul _
    have i5 : Integrable (fun ξ : Space3 => E.c_t1 * Complex.normSq (E.dA1t ξ)) := E.h_int_dA1t.const_mul _
    have i6 : Integrable (fun ξ : Space3 => E.c_t2 * Complex.normSq (dA2tt ξ)) := hdA2tt_int.const_mul _
    have i7 : Integrable (fun ξ : Space3 => Δk_eff * Complex.normSq (E.A2 ξ)) := E.h_int_A2_l2.const_mul _
    have i8 : Integrable (fun ξ : Space3 => E.κ * (E.A1 ξ ^ 2 * star (E.A2 ξ)).re) := E.h_int_cubic_re.const_mul _
    have j12 : Integrable (fun ξ => E.c_perp1 * Complex.normSq (E.dA1x ξ) + E.c_perp1 * Complex.normSq (E.dA1y ξ)) := i1.add i2
    have j13 : Integrable (fun ξ => (E.c_perp1 * Complex.normSq (E.dA1x ξ) + E.c_perp1 * Complex.normSq (E.dA1y ξ)) + E.c_perp2 * Complex.normSq (E.dA2x ξ)) := j12.add i3
    have j14 : Integrable (fun ξ => ((E.c_perp1 * Complex.normSq (E.dA1x ξ) + E.c_perp1 * Complex.normSq (E.dA1y ξ)) + E.c_perp2 * Complex.normSq (E.dA2x ξ)) + E.c_perp2 * Complex.normSq (E.dA2y ξ)) := j13.add i4
    have j15 : Integrable (fun ξ => (((E.c_perp1 * Complex.normSq (E.dA1x ξ) + E.c_perp1 * Complex.normSq (E.dA1y ξ)) + E.c_perp2 * Complex.normSq (E.dA2x ξ)) + E.c_perp2 * Complex.normSq (E.dA2y ξ)) + E.c_t1 * Complex.normSq (E.dA1t ξ)) := j14.add i5
    have j16 : Integrable (fun ξ => ((((E.c_perp1 * Complex.normSq (E.dA1x ξ) + E.c_perp1 * Complex.normSq (E.dA1y ξ)) + E.c_perp2 * Complex.normSq (E.dA2x ξ)) + E.c_perp2 * Complex.normSq (E.dA2y ξ)) + E.c_t1 * Complex.normSq (E.dA1t ξ)) + E.c_t2 * Complex.normSq (dA2tt ξ)) := j15.add i6
    have j17 : Integrable (fun ξ => (((((E.c_perp1 * Complex.normSq (E.dA1x ξ) + E.c_perp1 * Complex.normSq (E.dA1y ξ)) + E.c_perp2 * Complex.normSq (E.dA2x ξ)) + E.c_perp2 * Complex.normSq (E.dA2y ξ)) + E.c_t1 * Complex.normSq (E.dA1t ξ)) + E.c_t2 * Complex.normSq (dA2tt ξ)) + Δk_eff * Complex.normSq (E.A2 ξ)) := j16.add i7
    unfold H ham3
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_sub j17 i8, integral_add j16 i7, integral_add j15 i6,
      integral_add j14 i5, integral_add j13 i4, integral_add j12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    unfold K_δ kin3 M2 l2Mass3 cubicReInt3 dA2tt; ring
  have hre_le_cubic : cubicReInt3 E.A1 E.A2 ≤ cubicInt3 E.A1 E.A2 := by
    refine integral_mono E.h_int_cubic_re E.h_int_cubic (fun ξ => ?_)
    have h1 : (E.A1 ξ ^ 2 * star (E.A2 ξ)).re ≤ ‖E.A1 ξ ^ 2 * star (E.A2 ξ)‖ := Complex.re_le_norm _
    rw [norm_mul, norm_pow, Complex.star_def, Complex.norm_conj, ← Complex.normSq_eq_norm_sq] at h1
    exact h1
  have hΔk_lb : -(1 / 2 : ℝ) * max 0 (-Δk_eff) * M ≤ Δk_eff * M2 := by
    have h1 : -max 0 (-Δk_eff) ≤ Δk_eff := by linarith [le_max_right (0 : ℝ) (-Δk_eff)]
    have h2 : (-max 0 (-Δk_eff)) * M2 ≤ Δk_eff * M2 := mul_le_mul_of_nonneg_right h1 hM2_nn
    have h3 : 2 * M2 ≤ M := by unfold M mrMass3; linarith
    have h4 : max 0 (-Δk_eff) * M2 ≤ (1 / 2 : ℝ) * max 0 (-Δk_eff) * M := by
      have hm : 0 ≤ max 0 (-Δk_eff) := le_max_left _ _
      nlinarith
    linarith
  have h_energy : law5Phi3 Γ3 M K_δ ≤ E_eff := by
    unfold law5Phi3
    have h1 : E.κ * cubicReInt3 E.A1 E.A2 ≤ E.κ * cubicInt3 E.A1 E.A2 :=
      mul_le_mul_of_nonneg_left hre_le_cubic E.hκ.le
    have h2 : E_eff = H + (1 / 2 : ℝ) * max 0 (-Δk_eff) * M := rfl
    linarith [hH_id, hΔk_lb, hcubic_bound, h1, h2]
  have hcoerc := law5A_coercivity_and_floors hΓ3_pos E.hM_pos hK_nn E.hcp1 E.hcp2 E.hct1 E.hct2 h_energy
  refine ⟨hcubic_bound, h_energy, hcoerc.1, hcoerc.2.1, hcoerc.2.2.1, ?_⟩
  intro Kr hKr cx cy ct hmom
  have haxis : ∀ i : Fin 3,
      let ci : ℝ := ![cx, cy, ct] i
      let c1 : ℝ := if i = 2 then E.c_t1 else E.c_perp1
      let c2 : ℝ := if i = 2 then E.c_t2 else E.c_perp2
      let d1 : Space3 → ℂ := ![E.dA1x, E.dA1y, E.dA1t] i
      let d2 : Space3 → ℂ := ![dA2tx, dA2ty, dA2tt] i
      0 < mrRms3 E.A1 E.A2 i ci ∧
        min c1 ((1 / 2 : ℝ) * c2) * M / (4 * mrRms3 E.A1 E.A2 i ci ^ 2) ≤
          c1 * l2Mass3 d1 + c2 * l2Mass3 d2 := by
    intro i
    dsimp only
    obtain ⟨hm1, hm2, hF1, hF2, hcr1, hcr2, hpr1, hpr2⟩ := hmom i
    set ci : ℝ := ![cx, cy, ct] i
    have hHW1 : (1 / 2 : ℝ) * M1 ≤
        Real.sqrt (∫ ξ : Space3, (ξ i - ci) ^ 2 * Complex.normSq (E.A1 ξ)) *
          Real.sqrt (l2Mass3 (![E.dA1x, E.dA1y, E.dA1t] i)) := by
      fin_cases i
      · exact heisenberg_weyl_3d E.A1 E.dA1x 0 cx E.h_dA1x E.h_int_A1_l2 E.h_int_dA1x hm1 hF1 hcr1 hpr1
      · exact heisenberg_weyl_3d E.A1 E.dA1y 1 cy E.h_dA1y E.h_int_A1_l2 E.h_int_dA1y hm1 hF1 hcr1 hpr1
      · exact heisenberg_weyl_3d E.A1 E.dA1t 2 ct E.h_dA1t E.h_int_A1_l2 E.h_int_dA1t hm1 hF1 hcr1 hpr1
    have hHW2 : (1 / 2 : ℝ) * M2 ≤
        Real.sqrt (∫ ξ : Space3, (ξ i - ci) ^ 2 * Complex.normSq (E.A2 ξ)) *
          Real.sqrt (l2Mass3 (![dA2tx, dA2ty, dA2tt] i)) := by
      have hm2' : Integrable (fun ξ : Space3 => (ξ i - ci) ^ 2 * Complex.normSq (A2t ξ)) :=
        hm2.congr (Eventually.of_forall (fun ξ => by simp only [hA2t_ns]))
      have hF2' : AEStronglyMeasurable (fun ξ : Space3 => (ξ i - ci) * Complex.normSq (A2t ξ)) volume :=
        hF2.congr (Eventually.of_forall (fun ξ => by simp only [hA2t_ns]))
      have hmom_eq : (∫ ξ : Space3, (ξ i - ci) ^ 2 * Complex.normSq (A2t ξ)) =
          ∫ ξ : Space3, (ξ i - ci) ^ 2 * Complex.normSq (E.A2 ξ) :=
        integral_congr_ae (Eventually.of_forall (fun ξ => by simp only [hA2t_ns]))
      rw [← hM2_eq, ← hmom_eq]
      fin_cases i
      · exact heisenberg_weyl_3d A2t dA2tx 0 cx hgauge_deriv.1 hA2t_l2_int
          (E.h_int_dA2x.congr (Eventually.of_forall (fun ξ => (hdA2tx_ns ξ).symm)))
          hm2' hF2' hcr2 hpr2
      · exact heisenberg_weyl_3d A2t dA2ty 1 cy hgauge_deriv.2.1 hA2t_l2_int
          (E.h_int_dA2y.congr (Eventually.of_forall (fun ξ => (hdA2ty_ns ξ).symm)))
          hm2' hF2' hcr2 hpr2
      · exact heisenberg_weyl_3d A2t dA2tt 2 ct hgauge_deriv.2.2 hA2t_l2_int
          hdA2tt_int hm2' hF2' hcr2 hpr2
    have hV_split : (∫ ξ : Space3, (ξ i - ci) ^ 2 * (Complex.normSq (E.A1 ξ) + 2 * Complex.normSq (E.A2 ξ))) =
        (∫ ξ : Space3, (ξ i - ci) ^ 2 * Complex.normSq (E.A1 ξ)) +
          2 * (∫ ξ : Space3, (ξ i - ci) ^ 2 * Complex.normSq (E.A2 ξ)) := by
      rw [← integral_const_mul, ← integral_add hm1 (hm2.const_mul 2)]
      refine integral_congr_ae (Eventually.of_forall (fun ξ => ?_)); ring
    have hrms_eq : mrRms3 E.A1 E.A2 i ci =
        Real.sqrt (((∫ ξ : Space3, (ξ i - ci) ^ 2 * Complex.normSq (E.A1 ξ)) +
          2 * (∫ ξ : Space3, (ξ i - ci) ^ 2 * Complex.normSq (E.A2 ξ))) / M) := by
      unfold mrRms3 M; rw [hV_split]
    rw [hrms_eq]
    have hc1_pos : 0 < (if i = 2 then E.c_t1 else E.c_perp1) := by fin_cases i <;> simp [E.hcp1, E.hct1]
    have hc2_pos : 0 < (if i = 2 then E.c_t2 else E.c_perp2) := by fin_cases i <;> simp [E.hcp2, E.hct2]
    exact manley_rowe_uncertainty_combine hc1_pos hc2_pos hM1_nn hM2_nn E.hM_pos
      (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)))
      (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)))
      (integral_nonneg (fun _ => Complex.normSq_nonneg _))
      (integral_nonneg (fun _ => Complex.normSq_nonneg _))
      hHW1 hHW2
  have hx := haxis 0
  have hy := haxis 1
  have ht := haxis 2
  simp only [Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, hdx2_eq, hdy2_eq] at hx hy ht
  set Kx := E.c_perp1 * l2Mass3 E.dA1x + E.c_perp2 * l2Mass3 E.dA2x
  set Ky := E.c_perp1 * l2Mass3 E.dA1y + E.c_perp2 * l2Mass3 E.dA2y
  set Kt := E.c_t1 * l2Mass3 E.dA1t + E.c_t2 * l2Mass3 dA2tt
  have hKx_nn : 0 ≤ Kx := by
    unfold Kx l2Mass3
    have := integral_nonneg (μ := volume) (f := fun ξ : Space3 => Complex.normSq (E.dA1x ξ)) (fun _ => Complex.normSq_nonneg _)
    have := integral_nonneg (μ := volume) (f := fun ξ : Space3 => Complex.normSq (E.dA2x ξ)) (fun _ => Complex.normSq_nonneg _)
    positivity [E.hcp1, E.hcp2]
  have hKy_nn : 0 ≤ Ky := by
    unfold Ky l2Mass3
    have := integral_nonneg (μ := volume) (f := fun ξ : Space3 => Complex.normSq (E.dA1y ξ)) (fun _ => Complex.normSq_nonneg _)
    have := integral_nonneg (μ := volume) (f := fun ξ : Space3 => Complex.normSq (E.dA2y ξ)) (fun _ => Complex.normSq_nonneg _)
    positivity [E.hcp1, E.hcp2]
  have hKt_nn : 0 ≤ Kt := by
    unfold Kt l2Mass3
    have := integral_nonneg (μ := volume) (f := fun ξ : Space3 => Complex.normSq (E.dA1t ξ)) (fun _ => Complex.normSq_nonneg _)
    have := integral_nonneg (μ := volume) (f := fun ξ : Space3 => Complex.normSq (dA2tt ξ)) (fun _ => Complex.normSq_nonneg _)
    positivity [E.hct1, E.hct2]
  exact hcoerc.2.2.2 Kr hKr Kx Ky Kt (mrRms3 E.A1 E.A2 0 cx) (mrRms3 E.A1 E.A2 1 cy)
    (mrRms3 E.A1 E.A2 2 ct) hKx_nn hKy_nn hKt_nn rfl hx.1 hy.1 ht.1 hx.2 hy.2 ht.2

/-- Full function-level Theorem 5B (coupled 1D cubic bound + coercivity energy bound +
unique upper root + closed-form Young kinetic ceiling + unconditional 1D Manley–Rowe
Heisenberg–Weyl duration floor), assuming ONLY isotropic 1D Sz.-Nagy / Weinstein
(`IsotropicSzNagyGN1Holds`). 1D Agmon and 1D Heisenberg–Weyl are proved unconditionally. -/
theorem law5B_envelope_full (hSzNagy : IsotropicSzNagyGN1Holds) (E : Envelope1DData) :
    let Γ1 := law5Gamma1 E.κ E.c_t1 E.c_t2
    let M := mrMass1 E.A1 E.A2
    let K_δ := kin1 E.c_t1 E.c_t2 E.σ E.δ E.A2 E.dA1t E.dA2t
    let H := ham1 E.c_t1 E.c_t2 E.σ E.δ E.Δk E.κ E.A1 E.A2 E.dA1t E.dA2t
    let Δk_eff := -E.σ * E.Δk - E.δ ^ 2 / (4 * E.c_t2)
    let E_eff := (-E.σ * H) + (1 / 2 : ℝ) * max 0 (-Δk_eff) * M
    E.κ * cubicInt1 E.A1 E.A2 ≤ Γ1 * M ^ ((5 / 4 : ℝ)) * K_δ ^ ((1 / 4 : ℝ)) ∧
    law5Phi1 Γ1 M K_δ ≤ E_eff ∧
    -(3 * (2 : ℝ) ^ ((1 / 3 : ℝ)) / 8) * Γ1 ^ ((4 / 3 : ℝ)) * M ^ ((5 / 3 : ℝ)) ≤ E_eff ∧
    (∃! K_root : ℝ, IsLaw5UpperRoot1 Γ1 M E_eff K_root) ∧
    (∀ K_root : ℝ, IsLaw5UpperRoot1 Γ1 M E_eff K_root →
      K_δ ≤ K_root ∧ K_root ≤ law5Kmax1Closed Γ1 M E_eff) ∧
    (∀ K_root : ℝ, IsLaw5UpperRoot1 Γ1 M E_eff K_root →
      ∀ ct : ℝ,
        Integrable (fun t : ℝ => (t - ct) ^ 2 * Complex.normSq (E.A1 t)) →
        Integrable (fun t : ℝ => (t - ct) ^ 2 * Complex.normSq (E.A2 t)) →
        let c_tmin := min E.c_t1 ((1 / 2 : ℝ) * E.c_t2)
        (1 / 2 : ℝ) * Real.sqrt (c_tmin * M / K_root) ≤ mrRms1 E.A1 E.A2 ct) := by
  dsimp only
  set Γ1 := law5Gamma1 E.κ E.c_t1 E.c_t2
  have hC1_pos : 0 < constC1 := Real.rpow_pos_of_pos (by norm_num) _
  have hΓ1_pos : 0 < Γ1 := by unfold Γ1 law5Gamma1; exact lt_min (by positivity [E.hκ, E.hct1, E.hct2]) (by positivity [E.hκ, E.hct1])
  set A2t := walkoffGauge1 E.c_t2 E.δ (-E.σ) E.A2
  set dA2tt := walkoffGaugeDeriv1 E.c_t2 E.δ (-E.σ) E.A2 E.dA2t
  have hA2t_deriv := walkoffGauge1_hasDeriv (c_t2 := E.c_t2) (δ := E.δ) (s_sign := -E.σ)
    E.A2 E.dA2t E.h_dA2t
  have hA2t_norm : ∀ t, ‖A2t t‖ = ‖E.A2 t‖ := fun t => by
    simp only [A2t, walkoffGauge1, norm_mul, norm_walkoff_phase, one_mul]
  have hA2t_ns : ∀ t, Complex.normSq (A2t t) = Complex.normSq (E.A2 t) := fun t => by
    simp only [A2t, walkoffGauge1, map_mul, normSq_walkoff_phase, one_mul]
  have hms_sq : (-E.σ) ^ 2 = 1 := by rw [neg_sq]; exact E.hσ
  have hpw_sq : ∀ t, E.c_t2 * Complex.normSq (dA2tt t) =
      E.c_t2 * Complex.normSq (E.dA2t t) +
        (-E.σ) * (-Complex.I * (E.δ : ℂ) * star (E.A2 t) * E.dA2t t).re +
        (E.δ ^ 2 / (4 * E.c_t2)) * Complex.normSq (E.A2 t) := by
    intro t
    have hsq := (law5_walkoff_gauge_square (c_t2 := E.c_t2) (δ := E.δ) (s_sign := -E.σ) (t := t)
      E.hct2 hms_sq (E.A2 t) (E.dA2t t)).2
    have hre_scale : (-Complex.I * ((-E.σ * E.δ : ℝ) : ℂ) * star (E.A2 t) * E.dA2t t).re =
        (-E.σ) * (-Complex.I * (E.δ : ℂ) * star (E.A2 t) * E.dA2t t).re := by
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hre_scale] at hsq
    change E.c_t2 * Complex.normSq (walkoffGaugeDeriv1 E.c_t2 E.δ (-E.σ) E.A2 E.dA2t t) = _
    unfold walkoffGaugeDeriv1
    linarith
  have hdA2tt_int : Integrable (fun t : ℝ => Complex.normSq (dA2tt t)) := by
    have h1 : Integrable (fun t : ℝ =>
        (E.c_t2 * Complex.normSq (E.dA2t t) +
          (-E.σ) * (-Complex.I * (E.δ : ℂ) * star (E.A2 t) * E.dA2t t).re +
          (E.δ ^ 2 / (4 * E.c_t2)) * Complex.normSq (E.A2 t)) / E.c_t2) :=
      (((E.h_int_dA2t.const_mul E.c_t2).add (E.h_int_walkoff.const_mul (-E.σ))).add
        (E.h_int_A2_l2.const_mul (E.δ ^ 2 / (4 * E.c_t2)))).div_const E.c_t2
    refine h1.congr (Eventually.of_forall (fun t => ?_))
    dsimp only; rw [← hpw_sq t]; field_simp [E.hct2.ne']
  set M1 := l2Mass1 E.A1
  set M2 := l2Mass1 E.A2
  set M := mrMass1 E.A1 E.A2
  set K1 := E.c_t1 * l2Mass1 E.dA1t
  set K2 := E.c_t2 * l2Mass1 dA2tt
  set K_δ := kin1 E.c_t1 E.c_t2 E.σ E.δ E.A2 E.dA1t E.dA2t
  have hM1_nn : 0 ≤ M1 := integral_nonneg (fun _ => Complex.normSq_nonneg _)
  have hM2_nn : 0 ≤ M2 := integral_nonneg (fun _ => Complex.normSq_nonneg _)
  have hK1_nn : 0 ≤ K1 := mul_nonneg E.hct1.le (integral_nonneg (fun _ => Complex.normSq_nonneg _))
  have hK2_nn : 0 ≤ K2 := mul_nonneg E.hct2.le (integral_nonneg (fun _ => Complex.normSq_nonneg _))
  have hK_nn : 0 ≤ K_δ := add_nonneg hK1_nn hK2_nn
  have hM2_eq : l2Mass1 A2t = M2 := integral_congr_ae (Eventually.of_forall hA2t_ns)
  have hGN1 := anisotropic_gn_1d hSzNagy E.hct1 E.A1 E.dA1t E.h_dA1t
    E.h_int_A1_l2 E.h_int_A1_l3 E.h_int_dA1t
  have hGN2 := anisotropic_gn_1d hSzNagy E.hct2 A2t dA2tt hA2t_deriv
    (E.h_int_A2_l2.congr (Eventually.of_forall (fun t => (hA2t_ns t).symm)))
    (E.h_int_A2_l3.congr (Eventually.of_forall (fun t => by simp only [hA2t_norm])))
    hdA2tt_int
  set Linf_1 : ℝ := Real.sqrt (Real.sqrt M1 * Real.sqrt (l2Mass1 E.dA1t))
  have hA1_le_Linf : ∀ t : ℝ, ‖E.A1 t‖ ≤ Linf_1 := by
    intro t
    have hag := agmon_1d_sq E.A1 E.dA1t E.h_dA1t E.h_int_A1_l2 E.h_int_dA1t E.h_int_A1_dA1 t
    rw [Complex.normSq_eq_norm_sq] at hag
    rw [← Real.sqrt_sq (norm_nonneg (E.A1 t))]
    exact Real.sqrt_le_sqrt hag
  have hI_asym : cubicInt1 E.A1 E.A2 ≤ Linf_1 * Real.sqrt M1 * Real.sqrt M2 := by
    have h1 : cubicInt1 E.A1 E.A2 ≤ Linf_1 * ∫ t : ℝ, ‖E.A1 t‖ * ‖E.A2 t‖ := by
      unfold cubicInt1
      rw [← integral_const_mul]
      refine integral_mono E.h_int_cubic (E.h_int_A1_A2.const_mul Linf_1) (fun t => ?_)
      rw [Complex.normSq_eq_norm_sq, sq]
      have := mul_le_mul_of_nonneg_right (hA1_le_Linf t) (mul_nonneg (norm_nonneg (E.A1 t)) (norm_nonneg (E.A2 t)))
      linarith
    have hcs := integral_mul_sq_le (μ := volume)
      (f := fun t : ℝ => ‖E.A1 t‖) (g := fun t : ℝ => ‖E.A2 t‖)
      (by simpa only [Complex.normSq_eq_norm_sq] using E.h_int_A1_l2)
      (by simpa only [Complex.normSq_eq_norm_sq] using E.h_int_A2_l2)
      E.h_int_A1_A2
    have hrew1 : (∫ t : ℝ, ‖E.A1 t‖ ^ 2) = M1 := by
      unfold M1 l2Mass1; congr 1; ext t; exact (Complex.normSq_eq_norm_sq _).symm
    have hrew2 : (∫ t : ℝ, ‖E.A2 t‖ ^ 2) = M2 := by
      unfold M2 l2Mass1; congr 1; ext t; exact (Complex.normSq_eq_norm_sq _).symm
    rw [hrew1, hrew2] at hcs
    have hprod_nn : 0 ≤ ∫ t : ℝ, ‖E.A1 t‖ * ‖E.A2 t‖ :=
      integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hcs_sqrt : ∫ t : ℝ, ‖E.A1 t‖ * ‖E.A2 t‖ ≤ Real.sqrt M1 * Real.sqrt M2 := by
      rw [← Real.sqrt_sq hprod_nn, ← Real.sqrt_mul hM1_nn]
      exact Real.sqrt_le_sqrt hcs
    have h2 := mul_le_mul_of_nonneg_left hcs_sqrt (Real.sqrt_nonneg (Real.sqrt M1 * Real.sqrt (l2Mass1 E.dA1t)))
    linarith
  have hAgmon : Linf_1 * Real.sqrt M1 ≤
      E.c_t1 ^ (-(1 / 4 : ℝ)) * M1 ^ ((3 / 4 : ℝ)) * K1 ^ ((1 / 4 : ℝ)) := by
    have hD1_nn : 0 ≤ l2Mass1 E.dA1t := integral_nonneg (fun _ => Complex.normSq_nonneg _)
    have hLinf_eq : Linf_1 = M1 ^ ((1 / 4 : ℝ)) * (l2Mass1 E.dA1t) ^ ((1 / 4 : ℝ)) := by
      unfold Linf_1
      rw [Real.sqrt_mul (Real.sqrt_nonneg _)]
      have hs1 : Real.sqrt (Real.sqrt M1) = M1 ^ ((1 / 4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hM1_nn]; norm_num
      have hs2 : Real.sqrt (Real.sqrt (l2Mass1 E.dA1t)) = (l2Mass1 E.dA1t) ^ ((1 / 4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hD1_nn]; norm_num
      rw [hs1, hs2]
    rw [hLinf_eq, Real.sqrt_eq_rpow M1]
    have hK1_eq : K1 ^ ((1 / 4 : ℝ)) = E.c_t1 ^ ((1 / 4 : ℝ)) * (l2Mass1 E.dA1t) ^ ((1 / 4 : ℝ)) :=
      Real.mul_rpow E.hct1.le hD1_nn
    rw [hK1_eq]
    have hc_cancel : E.c_t1 ^ (-(1 / 4 : ℝ)) * E.c_t1 ^ ((1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add E.hct1]; norm_num
    have hM1_comb : M1 ^ ((1 / 4 : ℝ)) * M1 ^ ((1 / 2 : ℝ)) = M1 ^ ((3 / 4 : ℝ)) := by
      by_cases h0 : M1 = 0
      · rw [h0, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0),
          Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), zero_mul]
      · have hpos : 0 < M1 := lt_of_le_of_ne hM1_nn (Ne.symm h0)
        rw [← Real.rpow_add hpos]; norm_num
    apply le_of_eq
    calc M1 ^ ((1 / 4 : ℝ)) * l2Mass1 E.dA1t ^ ((1 / 4 : ℝ)) * M1 ^ ((1 / 2 : ℝ))
        = (M1 ^ ((1 / 4 : ℝ)) * M1 ^ ((1 / 2 : ℝ))) * l2Mass1 E.dA1t ^ ((1 / 4 : ℝ)) := by ring
      _ = 1 * M1 ^ ((3 / 4 : ℝ)) * l2Mass1 E.dA1t ^ ((1 / 4 : ℝ)) := by rw [one_mul, hM1_comb]
      _ = (E.c_t1 ^ (-(1 / 4 : ℝ)) * E.c_t1 ^ ((1 / 4 : ℝ))) * M1 ^ ((3 / 4 : ℝ)) *
            l2Mass1 E.dA1t ^ ((1 / 4 : ℝ)) := by rw [hc_cancel]
      _ = E.c_t1 ^ (-(1 / 4 : ℝ)) * M1 ^ ((3 / 4 : ℝ)) *
            (E.c_t1 ^ ((1 / 4 : ℝ)) * l2Mass1 E.dA1t ^ ((1 / 4 : ℝ))) := by ring
  have hL3_1_nn : 0 ≤ (∫ t : ℝ, ‖E.A1 t‖ ^ (3 : ℕ)) ^ ((1 / 3 : ℝ)) :=
    Real.rpow_nonneg (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 3)) _
  have hL3_2_nn : 0 ≤ (∫ t : ℝ, ‖E.A2 t‖ ^ (3 : ℕ)) ^ ((1 / 3 : ℝ)) :=
    Real.rpow_nonneg (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 3)) _
  have hL3_1_cube : ((∫ t : ℝ, ‖E.A1 t‖ ^ (3 : ℕ)) ^ ((1 / 3 : ℝ))) ^ 3 =
      ∫ t : ℝ, ‖E.A1 t‖ ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 3))]
    norm_num
  have hL3_2_cube : ((∫ t : ℝ, ‖E.A2 t‖ ^ (3 : ℕ)) ^ ((1 / 3 : ℝ))) ^ 3 =
      ∫ t : ℝ, ‖E.A2 t‖ ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 3))]
    norm_num
  have hcubic_bound : E.κ * cubicInt1 E.A1 E.A2 ≤ Γ1 * M ^ ((5 / 4 : ℝ)) * K_δ ^ ((1 / 4 : ℝ)) := by
    refine law5B_coupled_cubic_bound E.hκ E.hct1 E.hct2 hM1_nn hM2_nn rfl hK1_nn hK2_nn rfl
      hL3_1_nn hL3_2_nn
      (cubic_le_l3_sym E.A1 E.A2 E.h_int_A1_l3 E.h_int_A2_l3 E.h_int_cubic)
      hI_asym
      (by rw [hL3_1_cube]; exact hGN1)
      (by
        rw [hL3_2_cube]
        have h3eq : (∫ t : ℝ, ‖A2t t‖ ^ (3 : ℕ)) = ∫ t : ℝ, ‖E.A2 t‖ ^ (3 : ℕ) :=
          integral_congr_ae (Eventually.of_forall (fun t => by simp only [hA2t_norm]))
        rwa [h3eq, hM2_eq] at hGN2)
      hAgmon
  set H := ham1 E.c_t1 E.c_t2 E.σ E.δ E.Δk E.κ E.A1 E.A2 E.dA1t E.dA2t
  set Δk_eff := -E.σ * E.Δk - E.δ ^ 2 / (4 * E.c_t2)
  set E_eff := (-E.σ * H) + (1 / 2 : ℝ) * max 0 (-Δk_eff) * M
  have hH_id : -E.σ * H = K_δ + Δk_eff * M2 + E.σ * E.κ * ∫ t : ℝ, (E.A1 t ^ 2 * star (E.A2 t)).re := by
    have hpt : ∀ t : ℝ,
        (-E.σ) * ((-E.σ * E.c_t1) * Complex.normSq (E.dA1t t) +
          (-E.σ * E.c_t2) * Complex.normSq (E.dA2t t) +
          (-Complex.I * (E.δ : ℂ) * star (E.A2 t) * E.dA2t t).re +
          E.Δk * Complex.normSq (E.A2 t) - E.κ * (E.A1 t ^ 2 * star (E.A2 t)).re) =
        ((E.c_t1 * Complex.normSq (E.dA1t t) + E.c_t2 * Complex.normSq (dA2tt t)) +
        Δk_eff * Complex.normSq (E.A2 t)) + E.σ * E.κ * (E.A1 t ^ 2 * star (E.A2 t)).re := by
      intro t
      have hsq_s : E.σ ^ 2 = 1 := E.hσ
      have h1 : (-E.σ) * ((-E.σ * E.c_t1) * Complex.normSq (E.dA1t t)) =
          E.c_t1 * Complex.normSq (E.dA1t t) := by
        calc (-E.σ) * ((-E.σ * E.c_t1) * Complex.normSq (E.dA1t t))
            = E.σ ^ 2 * (E.c_t1 * Complex.normSq (E.dA1t t)) := by ring
          _ = E.c_t1 * Complex.normSq (E.dA1t t) := by rw [hsq_s, one_mul]
      have h2 : (-E.σ) * ((-E.σ * E.c_t2) * Complex.normSq (E.dA2t t)) =
          E.c_t2 * Complex.normSq (E.dA2t t) := by
        calc (-E.σ) * ((-E.σ * E.c_t2) * Complex.normSq (E.dA2t t))
            = E.σ ^ 2 * (E.c_t2 * Complex.normSq (E.dA2t t)) := by ring
          _ = E.c_t2 * Complex.normSq (E.dA2t t) := by rw [hsq_s, one_mul]
      simp only [Δk_eff]
      have hpw := hpw_sq t
      linarith
    have i1 : Integrable (fun t : ℝ => E.c_t1 * Complex.normSq (E.dA1t t)) := E.h_int_dA1t.const_mul _
    have i2 : Integrable (fun t : ℝ => E.c_t2 * Complex.normSq (dA2tt t)) := hdA2tt_int.const_mul _
    have i3 : Integrable (fun t : ℝ => Δk_eff * Complex.normSq (E.A2 t)) := E.h_int_A2_l2.const_mul _
    have i4 : Integrable (fun t : ℝ => E.σ * E.κ * (E.A1 t ^ 2 * star (E.A2 t)).re) :=
      E.h_int_cubic_re.const_mul _
    have j12 : Integrable (fun t : ℝ => E.c_t1 * Complex.normSq (E.dA1t t) + E.c_t2 * Complex.normSq (dA2tt t)) := i1.add i2
    have j13 : Integrable (fun t : ℝ => (E.c_t1 * Complex.normSq (E.dA1t t) + E.c_t2 * Complex.normSq (dA2tt t)) + Δk_eff * Complex.normSq (E.A2 t)) := j12.add i3
    unfold H ham1
    rw [← integral_const_mul, integral_congr_ae (Eventually.of_forall hpt),
      integral_add j13 i4, integral_add j12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    unfold K_δ kin1 M2 l2Mass1 dA2tt; ring
  have hre_bound : -E.σ * E.κ * (∫ t : ℝ, (E.A1 t ^ 2 * star (E.A2 t)).re) ≤
      E.κ * cubicInt1 E.A1 E.A2 := by
    have hσ_abs : |E.σ| = 1 := by
      have := congrArg Real.sqrt E.hσ
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
    have h1 : |∫ t : ℝ, (E.A1 t ^ 2 * star (E.A2 t)).re| ≤ cubicInt1 E.A1 E.A2 := by
      calc |∫ t : ℝ, (E.A1 t ^ 2 * star (E.A2 t)).re|
          ≤ ∫ t : ℝ, |(E.A1 t ^ 2 * star (E.A2 t)).re| := abs_integral_le_integral_abs
        _ ≤ ∫ t : ℝ, Complex.normSq (E.A1 t) * ‖E.A2 t‖ := by
            refine integral_mono E.h_int_cubic_re.abs E.h_int_cubic (fun t => ?_)
            have h := Complex.abs_re_le_norm (E.A1 t ^ 2 * star (E.A2 t))
            rwa [norm_mul, norm_pow, Complex.star_def, Complex.norm_conj, ← Complex.normSq_eq_norm_sq] at h
    have h2 : -E.σ * (∫ t : ℝ, (E.A1 t ^ 2 * star (E.A2 t)).re) ≤
        |∫ t : ℝ, (E.A1 t ^ 2 * star (E.A2 t)).re| := by
      have habs : |-E.σ * (∫ t : ℝ, (E.A1 t ^ 2 * star (E.A2 t)).re)| =
          |∫ t : ℝ, (E.A1 t ^ 2 * star (E.A2 t)).re| := by
        rw [abs_mul, abs_neg, hσ_abs, one_mul]
      linarith [le_abs_self (-E.σ * (∫ t : ℝ, (E.A1 t ^ 2 * star (E.A2 t)).re))]
    have h3 := mul_le_mul_of_nonneg_left (le_trans h2 h1) E.hκ.le
    linarith
  have hΔk_lb : -(1 / 2 : ℝ) * max 0 (-Δk_eff) * M ≤ Δk_eff * M2 := by
    have h1 : -max 0 (-Δk_eff) ≤ Δk_eff := by linarith [le_max_right (0 : ℝ) (-Δk_eff)]
    have h2 : (-max 0 (-Δk_eff)) * M2 ≤ Δk_eff * M2 := mul_le_mul_of_nonneg_right h1 hM2_nn
    have h3 : 2 * M2 ≤ M := by unfold M mrMass1; linarith
    have h4 : max 0 (-Δk_eff) * M2 ≤ (1 / 2 : ℝ) * max 0 (-Δk_eff) * M := by
      have hm : 0 ≤ max 0 (-Δk_eff) := le_max_left _ _
      nlinarith
    linarith
  have h_energy : law5Phi1 Γ1 M K_δ ≤ E_eff := by
    unfold law5Phi1
    have hEdef : E_eff = (-E.σ * H) + (1 / 2 : ℝ) * max 0 (-Δk_eff) * M := rfl
    linarith [hH_id, hΔk_lb, hre_bound, hcubic_bound, hEdef]
  have hcoerc := law5B_coercivity_and_floor hΓ1_pos E.hM_pos hK_nn E.hct1 E.hct2 h_energy
  refine ⟨hcubic_bound, h_energy, hcoerc.1, hcoerc.2.1, hcoerc.2.2.1, ?_⟩
  intro Kr hKr ct hm1 hm2
  have hHW1 := heisenberg_weyl_1d E.A1 E.dA1t ct E.h_dA1t E.h_int_A1_l2 E.h_int_dA1t hm1
  have hm2' : Integrable (fun t : ℝ => (t - ct) ^ 2 * Complex.normSq (A2t t)) :=
    hm2.congr (Eventually.of_forall (fun t => by simp only [hA2t_ns]))
  have hHW2 := heisenberg_weyl_1d A2t dA2tt ct hA2t_deriv
    (E.h_int_A2_l2.congr (Eventually.of_forall (fun t => (hA2t_ns t).symm)))
    hdA2tt_int hm2'
  have hmom_eq : (∫ t : ℝ, (t - ct) ^ 2 * Complex.normSq (A2t t)) =
      ∫ t : ℝ, (t - ct) ^ 2 * Complex.normSq (E.A2 t) :=
    integral_congr_ae (Eventually.of_forall (fun t => by simp only [hA2t_ns]))
  rw [hM2_eq, hmom_eq] at hHW2
  have hcomb := manley_rowe_uncertainty_combine E.hct1 E.hct2 hM1_nn hM2_nn E.hM_pos
    (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)))
    (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)))
    (integral_nonneg (fun _ => Complex.normSq_nonneg _))
    (integral_nonneg (fun _ => Complex.normSq_nonneg _))
    hHW1 hHW2
  have hV_split : (∫ t : ℝ, (t - ct) ^ 2 * (Complex.normSq (E.A1 t) + 2 * Complex.normSq (E.A2 t))) =
      (∫ t : ℝ, (t - ct) ^ 2 * Complex.normSq (E.A1 t)) +
        2 * (∫ t : ℝ, (t - ct) ^ 2 * Complex.normSq (E.A2 t)) := by
    rw [← integral_const_mul, ← integral_add hm1 (hm2.const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall (fun t => ?_)); ring
  have hrms_eq : mrRms1 E.A1 E.A2 ct =
      Real.sqrt (((∫ t : ℝ, (t - ct) ^ 2 * Complex.normSq (E.A1 t)) +
        2 * (∫ t : ℝ, (t - ct) ^ 2 * Complex.normSq (E.A2 t))) / M) := by
    unfold mrRms1 M; rw [hV_split]
  rw [hrms_eq]
  exact hcoerc.2.2.2 Kr hKr _ hcomb.1 hcomb.2

/-! ## 5. Theorem 5C: Direct Proof of Nehari & Anisotropic Pohozaev Identities from Stationary PDE -/

/-- 3D Nehari integration by parts along coordinate `i`: `∫ Re(u* ∂_{ii} u) = -∫ |∂_i u|²`. -/
lemma ibp3_nehari (u dui d2uii : Space3 → ℂ) (i : Fin 3)
    (h1 : HasPartialDeriv3 u dui i) (h2 : HasPartialDeriv3 dui d2uii i)
    (hF : Integrable (fun ξ : Space3 => (star (u ξ) * dui ξ).re))
    (hdu : Integrable (fun ξ : Space3 => Complex.normSq (dui ξ)))
    (hd2 : Integrable (fun ξ : Space3 => (star (u ξ) * d2uii ξ).re)) :
    ∫ ξ : Space3, (star (u ξ) * d2uii ξ).re = -l2Mass3 dui := by
  have hderiv : ∀ ξ : Space3, HasDerivAt
      (fun s : ℝ => (star (u (Function.update ξ i s)) * dui (Function.update ξ i s)).re)
      (Complex.normSq (dui ξ) + (star (u ξ) * d2uii ξ).re) (ξ i) := by
    intro ξ
    have h := hasDerivAt_re_conj_mul (h1 ξ) (h2 ξ)
    have hval : (star (dui ξ) * dui (Function.update ξ i (ξ i))).re +
        (star (u (Function.update ξ i (ξ i))) * d2uii ξ).re =
        Complex.normSq (dui ξ) + (star (u ξ) * d2uii ξ).re := by
      simp only [Function.update_eq_self, Complex.normSq_apply, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rwa [hval] at h
  have hzero := integral3_partial_deriv_eq_zero
    (fun ξ => (star (u ξ) * dui ξ).re)
    (fun ξ => Complex.normSq (dui ξ) + (star (u ξ) * d2uii ξ).re)
    i hderiv hF (hdu.add hd2)
  rw [integral_add hdu hd2] at hzero
  unfold l2Mass3; linarith

/-- 3D dilation mass IBP along coordinate `j`: `2 ∫ ξ_j Re((∂_j u)* u) = -∫ |u|²`. -/
lemma ibp3_dilation_mass (u duj : Space3 → ℂ) (j : Fin 3)
    (h1 : HasPartialDeriv3 u duj j)
    (hu : Integrable (fun ξ : Space3 => Complex.normSq (u ξ)))
    (hF : Integrable (fun ξ : Space3 => ξ j * Complex.normSq (u ξ)))
    (hd : Integrable (fun ξ : Space3 => ξ j * (star (duj ξ) * u ξ).re)) :
    2 * ∫ ξ : Space3, ξ j * (star (duj ξ) * u ξ).re = -l2Mass3 u := by
  have hderiv : ∀ ξ : Space3, HasDerivAt
      (fun s : ℝ => Function.update ξ j s j * Complex.normSq (u (Function.update ξ j s)))
      (Complex.normSq (u ξ) + 2 * (ξ j * (star (duj ξ) * u ξ).re)) (ξ j) := by
    intro ξ
    have hm := (hasDerivAt_id (ξ j)).mul (hasDerivAt_normSq_complex (h1 ξ))
    have hfun : (id * (fun s : ℝ => Complex.normSq (u (Function.update ξ j s)))) =
        (fun s : ℝ => Function.update ξ j s j * Complex.normSq (u (Function.update ξ j s))) := by
      ext s; simp [Pi.mul_apply, Function.update_self]
    have hre_sym : (star (u ξ) * duj ξ).re = (star (duj ξ) * u ξ).re := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hval : 1 * Complex.normSq (u (Function.update ξ j (ξ j))) +
        id (ξ j) * (2 * (star (u (Function.update ξ j (ξ j))) * duj ξ).re) =
        Complex.normSq (u ξ) + 2 * (ξ j * (star (duj ξ) * u ξ).re) := by
      simp only [Function.update_eq_self, id_eq, hre_sym]; ring
    rwa [hfun, hval] at hm
  have hzero := integral3_partial_deriv_eq_zero
    (fun ξ => ξ j * Complex.normSq (u ξ))
    (fun ξ => Complex.normSq (u ξ) + 2 * (ξ j * (star (duj ξ) * u ξ).re))
    j hderiv hF (hu.add (hd.const_mul 2))
  rw [integral_add hu (hd.const_mul 2), integral_const_mul] at hzero
  unfold l2Mass3; linarith

/-- 3D dilation cross-axis kinetic IBP (`k ≠ j`):
`2 ∫ -ξ_j Re((∂_j u)* ∂_{kk} u) = -∫ |∂_k u|²`. -/
lemma ibp3_dilation_kin_cross (duj duk d2ujk d2ukj d2ukk : Space3 → ℂ) (j k : Fin 3)
    (hkj_ne : k ≠ j)
    (h_jk : HasPartialDeriv3 duj d2ujk k)
    (h_kj : HasPartialDeriv3 duk d2ukj j)
    (h_kk : HasPartialDeriv3 duk d2ukk k)
    (h_sym : ∀ ξ : Space3, d2ukj ξ = d2ujk ξ)
    (hduk : Integrable (fun ξ : Space3 => Complex.normSq (duk ξ)))
    (hF_same : Integrable (fun ξ : Space3 => ξ j * Complex.normSq (duk ξ)))
    (hF_cross : Integrable (fun ξ : Space3 => ξ j * (star (duj ξ) * duk ξ).re))
    (hd_kk : Integrable (fun ξ : Space3 => ξ j * (star (duj ξ) * d2ukk ξ).re))
    (hd_mix : Integrable (fun ξ : Space3 => ξ j * (star (duk ξ) * d2ujk ξ).re)) :
    2 * ∫ ξ : Space3, -(ξ j * (star (duj ξ) * d2ukk ξ).re) = -l2Mass3 duk := by
  have hderiv1 : ∀ ξ : Space3, HasDerivAt
      (fun s : ℝ => Function.update ξ k s j *
        (star (duj (Function.update ξ k s)) * duk (Function.update ξ k s)).re)
      (ξ j * (star (duk ξ) * d2ujk ξ).re + ξ j * (star (duj ξ) * d2ukk ξ).re) (ξ k) := by
    intro ξ
    have hm := (hasDerivAt_re_conj_mul (h_jk ξ) (h_kk ξ)).const_mul (ξ j)
    have hfun : (fun s : ℝ => ξ j * (star (duj (Function.update ξ k s)) * duk (Function.update ξ k s)).re) =
        (fun s : ℝ => Function.update ξ k s j *
          (star (duj (Function.update ξ k s)) * duk (Function.update ξ k s)).re) := by
      ext s; rw [Function.update_of_ne (Ne.symm hkj_ne)]
    have hre_sym : (star (d2ujk ξ) * duk ξ).re = (star (duk ξ) * d2ujk ξ).re := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hval : ξ j * ((star (d2ujk ξ) * duk (Function.update ξ k (ξ k))).re +
        (star (duj (Function.update ξ k (ξ k))) * d2ukk ξ).re) =
        ξ j * (star (duk ξ) * d2ujk ξ).re + ξ j * (star (duj ξ) * d2ukk ξ).re := by
      simp only [Function.update_eq_self, hre_sym]; ring
    rwa [hfun, hval] at hm
  have hzero1 := integral3_partial_deriv_eq_zero
    (fun ξ => ξ j * (star (duj ξ) * duk ξ).re)
    (fun ξ => ξ j * (star (duk ξ) * d2ujk ξ).re + ξ j * (star (duj ξ) * d2ukk ξ).re)
    k hderiv1 hF_cross (hd_mix.add hd_kk)
  rw [integral_add hd_mix hd_kk] at hzero1
  have hderiv2 : ∀ ξ : Space3, HasDerivAt
      (fun s : ℝ => Function.update ξ j s j * Complex.normSq (duk (Function.update ξ j s)))
      (Complex.normSq (duk ξ) + 2 * (ξ j * (star (duk ξ) * d2ujk ξ).re)) (ξ j) := by
    intro ξ
    have hm := (hasDerivAt_id (ξ j)).mul (hasDerivAt_normSq_complex (h_kj ξ))
    have hfun : (id * (fun s : ℝ => Complex.normSq (duk (Function.update ξ j s)))) =
        (fun s : ℝ => Function.update ξ j s j * Complex.normSq (duk (Function.update ξ j s))) := by
      ext s; simp [Pi.mul_apply, Function.update_self]
    have hval : 1 * Complex.normSq (duk (Function.update ξ j (ξ j))) +
        id (ξ j) * (2 * (star (duk (Function.update ξ j (ξ j))) * d2ukj ξ).re) =
        Complex.normSq (duk ξ) + 2 * (ξ j * (star (duk ξ) * d2ujk ξ).re) := by
      simp only [Function.update_eq_self, id_eq, h_sym ξ]; ring
    rwa [hfun, hval] at hm
  have hzero2 := integral3_partial_deriv_eq_zero
    (fun ξ => ξ j * Complex.normSq (duk ξ))
    (fun ξ => Complex.normSq (duk ξ) + 2 * (ξ j * (star (duk ξ) * d2ujk ξ).re))
    j hderiv2 hF_same (hduk.add (hd_mix.const_mul 2))
  rw [integral_add hduk (hd_mix.const_mul 2), integral_const_mul] at hzero2
  rw [integral_neg]
  unfold l2Mass3; linarith

/-- 3D dilation same-axis kinetic IBP (`k = j`): `2 ∫ -ξ_j Re((∂_j u)* ∂_{jj} u) = +∫ |∂_j u|²`. -/
lemma ibp3_dilation_kin_same (duj d2ujj : Space3 → ℂ) (j : Fin 3)
    (h_jj : HasPartialDeriv3 duj d2ujj j)
    (hduj : Integrable (fun ξ : Space3 => Complex.normSq (duj ξ)))
    (hF : Integrable (fun ξ : Space3 => ξ j * Complex.normSq (duj ξ)))
    (hd : Integrable (fun ξ : Space3 => ξ j * (star (duj ξ) * d2ujj ξ).re)) :
    2 * ∫ ξ : Space3, -(ξ j * (star (duj ξ) * d2ujj ξ).re) = l2Mass3 duj := by
  have hderiv : ∀ ξ : Space3, HasDerivAt
      (fun s : ℝ => Function.update ξ j s j * Complex.normSq (duj (Function.update ξ j s)))
      (Complex.normSq (duj ξ) + 2 * (ξ j * (star (duj ξ) * d2ujj ξ).re)) (ξ j) := by
    intro ξ
    have hm := (hasDerivAt_id (ξ j)).mul (hasDerivAt_normSq_complex (h_jj ξ))
    have hfun : (id * (fun s : ℝ => Complex.normSq (duj (Function.update ξ j s)))) =
        (fun s : ℝ => Function.update ξ j s j * Complex.normSq (duj (Function.update ξ j s))) := by
      ext s; simp [Pi.mul_apply, Function.update_self]
    have hval : 1 * Complex.normSq (duj (Function.update ξ j (ξ j))) +
        id (ξ j) * (2 * (star (duj (Function.update ξ j (ξ j))) * d2ujj ξ).re) =
        Complex.normSq (duj ξ) + 2 * (ξ j * (star (duj ξ) * d2ujj ξ).re) := by
      simp only [Function.update_eq_self, id_eq]; ring
    rwa [hfun, hval] at hm
  have hzero := integral3_partial_deriv_eq_zero
    (fun ξ => ξ j * Complex.normSq (duj ξ))
    (fun ξ => Complex.normSq (duj ξ) + 2 * (ξ j * (star (duj ξ) * d2ujj ξ).re))
    j hderiv hF (hduj.add (hd.const_mul 2))
  rw [integral_add hduj (hd.const_mul 2), integral_const_mul] at hzero
  rw [integral_neg]
  unfold l2Mass3; linarith

/-- 3D dilation cubic IBP along coordinate `j`:
`∫ (2 ξ_j Re(u₁ ∂_j u₁ u₂*) + ξ_j Re(u₁² (∂_j u₂)*)) = -∫ Re(u₁² u₂*)`. -/
lemma ibp3_dilation_cubic (u1 u2 du1j du2j : Space3 → ℂ) (j : Fin 3)
    (h1 : HasPartialDeriv3 u1 du1j j) (h2 : HasPartialDeriv3 u2 du2j j)
    (hcubic : Integrable (fun ξ : Space3 => (u1 ξ ^ 2 * star (u2 ξ)).re))
    (hF : Integrable (fun ξ : Space3 => ξ j * (u1 ξ ^ 2 * star (u2 ξ)).re))
    (hd1 : Integrable (fun ξ : Space3 => ξ j * (u1 ξ * du1j ξ * star (u2 ξ)).re))
    (hd2 : Integrable (fun ξ : Space3 => ξ j * (u1 ξ ^ 2 * star (du2j ξ)).re)) :
    2 * (∫ ξ : Space3, ξ j * (u1 ξ * du1j ξ * star (u2 ξ)).re) +
      (∫ ξ : Space3, ξ j * (u1 ξ ^ 2 * star (du2j ξ)).re) =
      -cubicReInt3 u1 u2 := by
  have hderiv : ∀ ξ : Space3, HasDerivAt
      (fun s : ℝ => Function.update ξ j s j *
        (u1 (Function.update ξ j s) ^ 2 * star (u2 (Function.update ξ j s))).re)
      ((u1 ξ ^ 2 * star (u2 ξ)).re +
        (2 * (ξ j * (u1 ξ * du1j ξ * star (u2 ξ)).re) +
         ξ j * (u1 ξ ^ 2 * star (du2j ξ)).re)) (ξ j) := by
    intro ξ
    have hm := (hasDerivAt_id (ξ j)).mul (hasDerivAt_re_sq_mul_conj (h1 ξ) (h2 ξ))
    have hfun : (id * (fun s : ℝ => (u1 (Function.update ξ j s) ^ 2 * star (u2 (Function.update ξ j s))).re)) =
        (fun s : ℝ => Function.update ξ j s j *
          (u1 (Function.update ξ j s) ^ 2 * star (u2 (Function.update ξ j s))).re) := by
      ext s; simp [Pi.mul_apply, Function.update_self]
    have hval : 1 * (u1 (Function.update ξ j (ξ j)) ^ 2 * star (u2 (Function.update ξ j (ξ j)))).re +
        id (ξ j) * (2 * (u1 (Function.update ξ j (ξ j)) * du1j ξ * star (u2 (Function.update ξ j (ξ j)))).re +
          (u1 (Function.update ξ j (ξ j)) ^ 2 * star (du2j ξ)).re) =
        (u1 ξ ^ 2 * star (u2 ξ)).re +
          (2 * (ξ j * (u1 ξ * du1j ξ * star (u2 ξ)).re) +
           ξ j * (u1 ξ ^ 2 * star (du2j ξ)).re) := by
      simp only [Function.update_eq_self, id_eq]; ring
    rwa [hfun, hval] at hm
  have hd12 : Integrable (fun ξ : Space3 =>
      2 * (ξ j * (u1 ξ * du1j ξ * star (u2 ξ)).re) + ξ j * (u1 ξ ^ 2 * star (du2j ξ)).re) :=
    (hd1.const_mul 2).add hd2
  have hzero := integral3_partial_deriv_eq_zero
    (fun ξ => ξ j * (u1 ξ ^ 2 * star (u2 ξ)).re)
    (fun ξ => (u1 ξ ^ 2 * star (u2 ξ)).re +
      (2 * (ξ j * (u1 ξ * du1j ξ * star (u2 ξ)).re) +
       ξ j * (u1 ξ ^ 2 * star (du2j ξ)).re))
    j hderiv hF (hcubic.add hd12)
  rw [integral_add hcubic hd12, integral_add (hd1.const_mul 2) hd2, integral_const_mul] at hzero
  unfold cubicReInt3; linarith

/-- Full function-level Theorem 5C: directly proves the Nehari identity, transverse Pohozaev
identity, temporal Pohozaev identity, and exact 2:1 light-bullet Pohozaev–Virial equipartition
from `StationaryLightBulletPDEData` (actual `C²` solution of the coupled 3D elliptic PDE). -/
theorem law5C_stationary_pde_virial (S : StationaryLightBulletPDEData) :
    let K_perp :=
      S.c_perp1 * (l2Mass3 (S.du1 0) + l2Mass3 (S.du1 1)) +
      S.c_perp2 * (l2Mass3 (S.du2 0) + l2Mass3 (S.du2 1))
    let K_t := S.c_t1 * l2Mass3 (S.du1 2) + S.c_t2 * l2Mass3 (S.du2 2)
    let M1 := l2Mass3 S.u1
    let M2 := l2Mass3 S.u2
    let I3 := S.κ * cubicReInt3 S.u1 S.u2
    (K_perp + K_t + S.μ * M1 + (2 * S.μ + S.Δk) * M2 = (3 / 2 : ℝ) * I3) ∧
    (K_t + S.μ * M1 + (2 * S.μ + S.Δk) * M2 = I3) ∧
    (-K_perp + K_t - (S.μ * M1 + (2 * S.μ + S.Δk) * M2) + I3 = 0) ∧
    K_perp = 2 * K_t ∧
    K_perp + K_t = S.μ * M1 + (2 * S.μ + S.Δk) * M2 ∧
    I3 = (4 / 3 : ℝ) * (K_perp + K_t) ∧
    K_perp + K_t + S.Δk * M2 - I3 = -(1 / 3 : ℝ) * (K_perp + K_t) + S.Δk * M2 := by
  dsimp only
  set Kx := S.c_perp1 * l2Mass3 (S.du1 0) + S.c_perp2 * l2Mass3 (S.du2 0)
  set Ky := S.c_perp1 * l2Mass3 (S.du1 1) + S.c_perp2 * l2Mass3 (S.du2 1)
  set Kt := S.c_t1 * l2Mass3 (S.du1 2) + S.c_t2 * l2Mass3 (S.du2 2)
  set K_perp :=
    S.c_perp1 * (l2Mass3 (S.du1 0) + l2Mass3 (S.du1 1)) +
    S.c_perp2 * (l2Mass3 (S.du2 0) + l2Mass3 (S.du2 1))
  set M1 := l2Mass3 S.u1
  set M2 := l2Mass3 S.u2
  set I3 := S.κ * cubicReInt3 S.u1 S.u2
  have hKperp_eq : K_perp = Kx + Ky := by unfold K_perp Kx Ky; ring
  -- 1. Nehari identity from pairing PDEs with `u1*` and `u2*`
  have hneh1 : ∀ i : Fin 3, ∫ ξ : Space3, (star (S.u1 ξ) * S.d2u1 i i ξ).re = -l2Mass3 (S.du1 i) :=
    fun i => ibp3_nehari S.u1 (S.du1 i) (S.d2u1 i i) i (S.h_du1 i) (S.h_d2u1 i i)
      (S.h_int_neh1_F i) (S.h_int_du1 i) (S.h_int_neh1_d i)
  have hneh2 : ∀ i : Fin 3, ∫ ξ : Space3, (star (S.u2 ξ) * S.d2u2 i i ξ).re = -l2Mass3 (S.du2 i) :=
    fun i => ibp3_nehari S.u2 (S.du2 i) (S.d2u2 i i) i (S.h_du2 i) (S.h_d2u2 i i)
      (S.h_int_neh2_F i) (S.h_int_du2 i) (S.h_int_neh2_d i)
  have h_eq_neh1 : S.c_perp1 * (l2Mass3 (S.du1 0) + l2Mass3 (S.du1 1)) +
      S.c_t1 * l2Mass3 (S.du1 2) + S.μ * M1 = I3 := by
    have hpw : ∀ ξ : Space3,
        ((-S.c_perp1) * (star (S.u1 ξ) * S.d2u1 0 0 ξ).re +
         (-S.c_perp1) * (star (S.u1 ξ) * S.d2u1 1 1 ξ).re) +
        (-S.c_t1) * (star (S.u1 ξ) * S.d2u1 2 2 ξ).re +
        S.μ * Complex.normSq (S.u1 ξ) = S.κ * (S.u1 ξ ^ 2 * star (S.u2 ξ)).re := by
      intro ξ
      have h := congrArg (fun z : ℂ => (star (S.u1 ξ) * z).re) (S.h_pde1 ξ)
      simp only [mul_add, mul_sub, Complex.add_re, Complex.sub_re] at h
      have hmul_c : ∀ (c : ℝ) (z : ℂ), (star (S.u1 ξ) * ((c : ℂ) * z)).re = c * (star (S.u1 ξ) * z).re := by
        intro c z; rw [mul_left_comm, Complex.re_ofReal_mul]
      have hmul_neg_c : ∀ (c : ℝ) (z : ℂ), (star (S.u1 ξ) * (-(c : ℂ) * z)).re =
          (-c) * (star (S.u1 ξ) * z).re := by
        intro c z; rw [neg_mul, mul_neg, Complex.neg_re, hmul_c]; ring
      have hns : (star (S.u1 ξ) * ((S.μ : ℂ) * S.u1 ξ)).re = S.μ * Complex.normSq (S.u1 ξ) := by
        rw [hmul_c]; simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]; ring
      have hrhs : (star (S.u1 ξ) * ((S.κ : ℂ) * star (S.u1 ξ) * S.u2 ξ)).re =
          S.κ * (S.u1 ξ ^ 2 * star (S.u2 ξ)).re := by
        have h1 : star (S.u1 ξ) * ((S.κ : ℂ) * star (S.u1 ξ) * S.u2 ξ) =
            (S.κ : ℂ) * star (S.u1 ξ ^ 2 * star (S.u2 ξ)) := by
          simp only [star_mul', star_pow, star_star]; ring
        rw [h1, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
      rw [hmul_neg_c, hmul_neg_c, hmul_c, hns, hrhs] at h
      linarith
    have hint := congrArg (fun f : Space3 → ℝ => ∫ ξ : Space3, f ξ) (funext hpw)
    have i0 : Integrable (fun ξ => (-S.c_perp1) * (star (S.u1 ξ) * S.d2u1 0 0 ξ).re) := (S.h_int_neh1_d 0).const_mul (-S.c_perp1)
    have i1 : Integrable (fun ξ => (-S.c_perp1) * (star (S.u1 ξ) * S.d2u1 1 1 ξ).re) := (S.h_int_neh1_d 1).const_mul (-S.c_perp1)
    have i2 : Integrable (fun ξ => (-S.c_t1) * (star (S.u1 ξ) * S.d2u1 2 2 ξ).re) := (S.h_int_neh1_d 2).const_mul (-S.c_t1)
    have i3 : Integrable (fun ξ => S.μ * Complex.normSq (S.u1 ξ)) := S.h_int_u1.const_mul S.μ
    have j01 : Integrable (fun ξ => (-S.c_perp1) * (star (S.u1 ξ) * S.d2u1 0 0 ξ).re + (-S.c_perp1) * (star (S.u1 ξ) * S.d2u1 1 1 ξ).re) := i0.add i1
    have j02 : Integrable (fun ξ => ((-S.c_perp1) * (star (S.u1 ξ) * S.d2u1 0 0 ξ).re + (-S.c_perp1) * (star (S.u1 ξ) * S.d2u1 1 1 ξ).re) + (-S.c_t1) * (star (S.u1 ξ) * S.d2u1 2 2 ξ).re) := j01.add i2
    rw [integral_add j02 i3, integral_add j01 i2, integral_add i0 i1,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hneh1 0, hneh1 1, hneh1 2] at hint
    change S.c_perp1 * (l2Mass3 (S.du1 0) + l2Mass3 (S.du1 1)) +
      S.c_t1 * l2Mass3 (S.du1 2) + S.μ * (∫ ξ : Space3, Complex.normSq (S.u1 ξ)) =
      S.κ * (∫ ξ : Space3, (S.u1 ξ ^ 2 * star (S.u2 ξ)).re)
    linarith
  have h_eq_neh2 : S.c_perp2 * (l2Mass3 (S.du2 0) + l2Mass3 (S.du2 1)) +
      S.c_t2 * l2Mass3 (S.du2 2) + (2 * S.μ + S.Δk) * M2 = (1 / 2 : ℝ) * I3 := by
    have hpw : ∀ ξ : Space3,
        ((-S.c_perp2) * (star (S.u2 ξ) * S.d2u2 0 0 ξ).re +
         (-S.c_perp2) * (star (S.u2 ξ) * S.d2u2 1 1 ξ).re) +
        (-S.c_t2) * (star (S.u2 ξ) * S.d2u2 2 2 ξ).re +
        (2 * S.μ + S.Δk) * Complex.normSq (S.u2 ξ) = (S.κ / 2) * (S.u1 ξ ^ 2 * star (S.u2 ξ)).re := by
      intro ξ
      have h := congrArg (fun z : ℂ => (star (S.u2 ξ) * z).re) (S.h_pde2 ξ)
      simp only [mul_add, mul_sub, Complex.add_re, Complex.sub_re] at h
      have hmul_c : ∀ (c : ℝ) (z : ℂ), (star (S.u2 ξ) * ((c : ℂ) * z)).re = c * (star (S.u2 ξ) * z).re := by
        intro c z; rw [mul_left_comm, Complex.re_ofReal_mul]
      have hmul_neg_c : ∀ (c : ℝ) (z : ℂ), (star (S.u2 ξ) * (-(c : ℂ) * z)).re =
          (-c) * (star (S.u2 ξ) * z).re := by
        intro c z; rw [neg_mul, mul_neg, Complex.neg_re, hmul_c]; ring
      have hns : (star (S.u2 ξ) * (((2 * S.μ + S.Δk : ℝ) : ℂ) * S.u2 ξ)).re =
          (2 * S.μ + S.Δk) * Complex.normSq (S.u2 ξ) := by
        rw [hmul_c]; simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]; ring
      have hrhs : (star (S.u2 ξ) * (((S.κ / 2 : ℝ) : ℂ) * S.u1 ξ ^ 2)).re =
          (S.κ / 2) * (S.u1 ξ ^ 2 * star (S.u2 ξ)).re := by
        rw [hmul_c, mul_comm (star (S.u2 ξ))]
      rw [hmul_neg_c, hmul_neg_c, hmul_c, hns, hrhs] at h
      linarith
    have hint := congrArg (fun f : Space3 → ℝ => ∫ ξ : Space3, f ξ) (funext hpw)
    have i0 : Integrable (fun ξ => (-S.c_perp2) * (star (S.u2 ξ) * S.d2u2 0 0 ξ).re) := (S.h_int_neh2_d 0).const_mul (-S.c_perp2)
    have i1 : Integrable (fun ξ => (-S.c_perp2) * (star (S.u2 ξ) * S.d2u2 1 1 ξ).re) := (S.h_int_neh2_d 1).const_mul (-S.c_perp2)
    have i2 : Integrable (fun ξ => (-S.c_t2) * (star (S.u2 ξ) * S.d2u2 2 2 ξ).re) := (S.h_int_neh2_d 2).const_mul (-S.c_t2)
    have i3 : Integrable (fun ξ => (2 * S.μ + S.Δk) * Complex.normSq (S.u2 ξ)) := S.h_int_u2.const_mul (2 * S.μ + S.Δk)
    have j01 : Integrable (fun ξ => (-S.c_perp2) * (star (S.u2 ξ) * S.d2u2 0 0 ξ).re + (-S.c_perp2) * (star (S.u2 ξ) * S.d2u2 1 1 ξ).re) := i0.add i1
    have j02 : Integrable (fun ξ => ((-S.c_perp2) * (star (S.u2 ξ) * S.d2u2 0 0 ξ).re + (-S.c_perp2) * (star (S.u2 ξ) * S.d2u2 1 1 ξ).re) + (-S.c_t2) * (star (S.u2 ξ) * S.d2u2 2 2 ξ).re) := j01.add i2
    rw [integral_add j02 i3, integral_add j01 i2, integral_add i0 i1,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hneh2 0, hneh2 1, hneh2 2] at hint
    change S.c_perp2 * (l2Mass3 (S.du2 0) + l2Mass3 (S.du2 1)) +
      S.c_t2 * l2Mass3 (S.du2 2) + (2 * S.μ + S.Δk) * (∫ ξ : Space3, Complex.normSq (S.u2 ξ)) =
      (1 / 2 : ℝ) * (S.κ * (∫ ξ : Space3, (S.u1 ξ ^ 2 * star (S.u2 ξ)).re))
    linarith
  have h_nehari : K_perp + Kt + S.μ * M1 + (2 * S.μ + S.Δk) * M2 = (3 / 2 : ℝ) * I3 := by
    unfold K_perp Kt; linarith [h_eq_neh1, h_eq_neh2]
  -- 2. Single-axis dilation identity for every `j : Fin 3`
  have hdil : ∀ j : Fin 3,
      (if (0 : Fin 3) = j then (1 : ℝ) else -1) * Kx +
      (if (1 : Fin 3) = j then (1 : ℝ) else -1) * Ky +
      (if (2 : Fin 3) = j then (1 : ℝ) else -1) * Kt -
      (S.μ * M1 + (2 * S.μ + S.Δk) * M2) = -I3 := by
    intro j
    have hkin1 : ∀ k : Fin 3,
        2 * ∫ ξ : Space3, -(ξ j * (star (S.du1 j ξ) * S.d2u1 k k ξ).re) =
          (if k = j then (1 : ℝ) else -1) * l2Mass3 (S.du1 k) := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte, one_mul]
        exact ibp3_dilation_kin_same (S.du1 k) (S.d2u1 k k) k (S.h_d2u1 k k)
          (S.h_int_du1 k) (S.h_int_x_du1 k k) (S.h_int_x_d2u1 k k)
      · simp only [hkj, ↓reduceIte, neg_one_mul]
        exact ibp3_dilation_kin_cross (S.du1 j) (S.du1 k) (S.d2u1 j k) (S.d2u1 k j) (S.d2u1 k k) j k hkj
          (S.h_d2u1 j k) (S.h_d2u1 k j) (S.h_d2u1 k k) (S.h_sym1 k j)
          (S.h_int_du1 k) (S.h_int_x_du1 j k) (S.h_int_x_cross1 j k)
          (S.h_int_x_d2u1 j k) (S.h_int_x_mix1 j k)
    have hkin2 : ∀ k : Fin 3,
        2 * ∫ ξ : Space3, -(ξ j * (star (S.du2 j ξ) * S.d2u2 k k ξ).re) =
          (if k = j then (1 : ℝ) else -1) * l2Mass3 (S.du2 k) := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte, one_mul]
        exact ibp3_dilation_kin_same (S.du2 k) (S.d2u2 k k) k (S.h_d2u2 k k)
          (S.h_int_du2 k) (S.h_int_x_du2 k k) (S.h_int_x_d2u2 k k)
      · simp only [hkj, ↓reduceIte, neg_one_mul]
        exact ibp3_dilation_kin_cross (S.du2 j) (S.du2 k) (S.d2u2 j k) (S.d2u2 k j) (S.d2u2 k k) j k hkj
          (S.h_d2u2 j k) (S.h_d2u2 k j) (S.h_d2u2 k k) (S.h_sym2 k j)
          (S.h_int_du2 k) (S.h_int_x_du2 j k) (S.h_int_x_cross2 j k)
          (S.h_int_x_d2u2 j k) (S.h_int_x_mix2 j k)
    have hmass1 := ibp3_dilation_mass S.u1 (S.du1 j) j (S.h_du1 j) S.h_int_u1 (S.h_int_x_u1 j) (S.h_int_x_u1_du1 j)
    have hmass2 := ibp3_dilation_mass S.u2 (S.du2 j) j (S.h_du2 j) S.h_int_u2 (S.h_int_x_u2 j) (S.h_int_x_u2_du2 j)
    have hcub := ibp3_dilation_cubic S.u1 S.u2 (S.du1 j) (S.du2 j) j (S.h_du1 j) (S.h_du2 j)
      S.h_int_cubic_re (S.h_int_x_cubic j) (S.h_int_x_dcubic1 j) (S.h_int_x_dcubic2 j)
    -- Pointwise sum of `2 ξ_j Re(du1_j* · PDE1 + du2_j* · PDE2)`
    have hpw : ∀ ξ : Space3,
        (((((((2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 0 0 ξ).re) +
              (2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 1 1 ξ).re)) +
              (2 * S.c_t1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 2 2 ξ).re)) +
              (2 * S.μ) * (ξ j * (star (S.du1 j ξ) * S.u1 ξ).re)) +
              (2 * S.c_perp2) * -(ξ j * (star (S.du2 j ξ) * S.d2u2 0 0 ξ).re)) +
              (2 * S.c_perp2) * -(ξ j * (star (S.du2 j ξ) * S.d2u2 1 1 ξ).re)) +
              (2 * S.c_t2) * -(ξ j * (star (S.du2 j ξ) * S.d2u2 2 2 ξ).re)) +
              (2 * (2 * S.μ + S.Δk)) * (ξ j * (star (S.du2 j ξ) * S.u2 ξ).re) =
        (2 * S.κ) * (ξ j * (S.u1 ξ * S.du1 j ξ * star (S.u2 ξ)).re) +
          S.κ * (ξ j * (S.u1 ξ ^ 2 * star (S.du2 j ξ)).re) := by
      intro ξ
      have hp1 := congrArg (fun z : ℂ => 2 * ξ j * (star (S.du1 j ξ) * z).re) (S.h_pde1 ξ)
      have hp2 := congrArg (fun z : ℂ => 2 * ξ j * (star (S.du2 j ξ) * z).re) (S.h_pde2 ξ)
      have hmul1 : ∀ (c : ℝ) (z : ℂ), (star (S.du1 j ξ) * ((c : ℂ) * z)).re = c * (star (S.du1 j ξ) * z).re := by
        intro c z; rw [mul_left_comm, Complex.re_ofReal_mul]
      have hmul1_neg : ∀ (c : ℝ) (z : ℂ), (star (S.du1 j ξ) * (-(c : ℂ) * z)).re = (-c) * (star (S.du1 j ξ) * z).re := by
        intro c z; rw [neg_mul, mul_neg, Complex.neg_re, hmul1]; ring
      have hmul2 : ∀ (c : ℝ) (z : ℂ), (star (S.du2 j ξ) * ((c : ℂ) * z)).re = c * (star (S.du2 j ξ) * z).re := by
        intro c z; rw [mul_left_comm, Complex.re_ofReal_mul]
      have hmul2_neg : ∀ (c : ℝ) (z : ℂ), (star (S.du2 j ξ) * (-(c : ℂ) * z)).re = (-c) * (star (S.du2 j ξ) * z).re := by
        intro c z; rw [neg_mul, mul_neg, Complex.neg_re, hmul2]; ring
      have hr1 : (star (S.du1 j ξ) * ((S.κ : ℂ) * star (S.u1 ξ) * S.u2 ξ)).re =
          S.κ * (S.u1 ξ * S.du1 j ξ * star (S.u2 ξ)).re := by
        have h : star (S.du1 j ξ) * ((S.κ : ℂ) * star (S.u1 ξ) * S.u2 ξ) =
            (S.κ : ℂ) * star (S.u1 ξ * S.du1 j ξ * star (S.u2 ξ)) := by
          simp only [star_mul', star_star]; ring
        rw [h, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
      have hr2 : (star (S.du2 j ξ) * (((S.κ / 2 : ℝ) : ℂ) * S.u1 ξ ^ 2)).re =
          (S.κ / 2) * (S.u1 ξ ^ 2 * star (S.du2 j ξ)).re := by
        rw [hmul2, mul_comm (star (S.du2 j ξ))]
      simp only [mul_add, mul_sub, Complex.add_re, Complex.sub_re] at hp1 hp2
      rw [hmul1_neg, hmul1_neg, hmul1, hmul1, hr1] at hp1
      rw [hmul2_neg, hmul2_neg, hmul2, hmul2, hr2] at hp2
      linarith
    have hint := congrArg (fun f : Space3 → ℝ => ∫ ξ : Space3, f ξ) (funext hpw)
    have a1 : Integrable (fun ξ => (2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 0 0 ξ).re)) := (S.h_int_x_d2u1 j 0).neg.const_mul (2 * S.c_perp1)
    have a2 : Integrable (fun ξ => (2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 1 1 ξ).re)) := (S.h_int_x_d2u1 j 1).neg.const_mul (2 * S.c_perp1)
    have a3 : Integrable (fun ξ => (2 * S.c_t1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 2 2 ξ).re)) := (S.h_int_x_d2u1 j 2).neg.const_mul (2 * S.c_t1)
    have a4 : Integrable (fun ξ => (2 * S.μ) * (ξ j * (star (S.du1 j ξ) * S.u1 ξ).re)) := (S.h_int_x_u1_du1 j).const_mul (2 * S.μ)
    have a5 : Integrable (fun ξ => (2 * S.c_perp2) * -(ξ j * (star (S.du2 j ξ) * S.d2u2 0 0 ξ).re)) := (S.h_int_x_d2u2 j 0).neg.const_mul (2 * S.c_perp2)
    have a6 : Integrable (fun ξ => (2 * S.c_perp2) * -(ξ j * (star (S.du2 j ξ) * S.d2u2 1 1 ξ).re)) := (S.h_int_x_d2u2 j 1).neg.const_mul (2 * S.c_perp2)
    have a7 : Integrable (fun ξ => (2 * S.c_t2) * -(ξ j * (star (S.du2 j ξ) * S.d2u2 2 2 ξ).re)) := (S.h_int_x_d2u2 j 2).neg.const_mul (2 * S.c_t2)
    have a8 : Integrable (fun ξ => (2 * (2 * S.μ + S.Δk)) * (ξ j * (star (S.du2 j ξ) * S.u2 ξ).re)) := (S.h_int_x_u2_du2 j).const_mul (2 * (2 * S.μ + S.Δk))
    have r1 : Integrable (fun ξ => (2 * S.κ) * (ξ j * (S.u1 ξ * S.du1 j ξ * star (S.u2 ξ)).re)) := (S.h_int_x_dcubic1 j).const_mul (2 * S.κ)
    have r2 : Integrable (fun ξ => S.κ * (ξ j * (S.u1 ξ ^ 2 * star (S.du2 j ξ)).re)) := (S.h_int_x_dcubic2 j).const_mul S.κ
    have b2 : Integrable (fun ξ => (2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 0 0 ξ).re) + (2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 1 1 ξ).re)) := a1.add a2
    have b3 : Integrable (fun ξ => ((2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 0 0 ξ).re) + (2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 1 1 ξ).re)) + (2 * S.c_t1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 2 2 ξ).re)) := b2.add a3
    have b4 : Integrable (fun ξ => (((2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 0 0 ξ).re) + (2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 1 1 ξ).re)) + (2 * S.c_t1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 2 2 ξ).re)) + (2 * S.μ) * (ξ j * (star (S.du1 j ξ) * S.u1 ξ).re)) := b3.add a4
    have b5 : Integrable (fun ξ => ((((2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 0 0 ξ).re) + (2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 1 1 ξ).re)) + (2 * S.c_t1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 2 2 ξ).re)) + (2 * S.μ) * (ξ j * (star (S.du1 j ξ) * S.u1 ξ).re)) + (2 * S.c_perp2) * -(ξ j * (star (S.du2 j ξ) * S.d2u2 0 0 ξ).re)) := b4.add a5
    have b6 : Integrable (fun ξ => (((((2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 0 0 ξ).re) + (2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 1 1 ξ).re)) + (2 * S.c_t1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 2 2 ξ).re)) + (2 * S.μ) * (ξ j * (star (S.du1 j ξ) * S.u1 ξ).re)) + (2 * S.c_perp2) * -(ξ j * (star (S.du2 j ξ) * S.d2u2 0 0 ξ).re)) + (2 * S.c_perp2) * -(ξ j * (star (S.du2 j ξ) * S.d2u2 1 1 ξ).re)) := b5.add a6
    have b7 : Integrable (fun ξ => ((((((2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 0 0 ξ).re) + (2 * S.c_perp1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 1 1 ξ).re)) + (2 * S.c_t1) * -(ξ j * (star (S.du1 j ξ) * S.d2u1 2 2 ξ).re)) + (2 * S.μ) * (ξ j * (star (S.du1 j ξ) * S.u1 ξ).re)) + (2 * S.c_perp2) * -(ξ j * (star (S.du2 j ξ) * S.d2u2 0 0 ξ).re)) + (2 * S.c_perp2) * -(ξ j * (star (S.du2 j ξ) * S.d2u2 1 1 ξ).re)) + (2 * S.c_t2) * -(ξ j * (star (S.du2 j ξ) * S.d2u2 2 2 ξ).re)) := b6.add a7
    rw [integral_add b7 a8, integral_add b6 a7, integral_add b5 a6, integral_add b4 a5,
      integral_add b3 a4, integral_add b2 a3, integral_add a1 a2, integral_add r1 r2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul] at hint
    have k10 := hkin1 0; have k11 := hkin1 1; have k12 := hkin1 2
    have k20 := hkin2 0; have k21 := hkin2 1; have k22 := hkin2 2
    unfold Kx Ky Kt M1 M2 I3
    linear_combination hint - S.c_perp1 * k10 - S.c_perp1 * k11 - S.c_t1 * k12 -
      S.μ * hmass1 - S.c_perp2 * k20 - S.c_perp2 * k21 - S.c_t2 * k22 -
      (2 * S.μ + S.Δk) * hmass2 + S.κ * hcub
  have hd0 := hdil 0
  have hd1 := hdil 1
  have hd2 := hdil 2
  simp only [↓reduceIte, Fin.reduceEq] at hd0 hd1 hd2
  have h_poh_perp : Kt + S.μ * M1 + (2 * S.μ + S.Δk) * M2 = I3 := by linarith [hd0, hd1]
  have h_poh_t : -K_perp + Kt - (S.μ * M1 + (2 * S.μ + S.Δk) * M2) + I3 = 0 := by
    rw [hKperp_eq]; linarith [hd2]
  have hvir := law5C_pohozaev_virial
    ⟨K_perp, Kt, M1, M2, I3, S.μ, S.Δk, h_nehari, h_poh_perp, h_poh_t⟩
  exact ⟨h_nehari, h_poh_perp, h_poh_t, hvir.1, hvir.2.1, hvir.2.2.1, hvir.2.2.2⟩

/-- Function-level component-wise 3D duration and volume floors:
for any single envelope component `u` with positive mass `M_m > 0`, finite second moments,
and kinetic energy `K_m ≤ K_root`, proves `τ_rms ≥ (1/2) √(c_t M_m / K_root)` and
`w_x w_y τ_rms ≥ c_⊥ √c_t (3 M_m / (4 K_root))^(3/2)` directly from `heisenberg_weyl_3d`. -/
theorem law5A_envelope_component_floors
    {c_perp c_t K_root cx cy ct : ℝ}
    (hcp : 0 < c_perp) (hct : 0 < c_t) (hKr : 0 < K_root)
    (u dux duy dut : Space3 → ℂ)
    (hux : HasPartialDeriv3 u dux 0) (huy : HasPartialDeriv3 u duy 1) (hut : HasPartialDeriv3 u dut 2)
    (hl2 : Integrable (fun ξ : Space3 => Complex.normSq (u ξ)))
    (hdx : Integrable (fun ξ : Space3 => Complex.normSq (dux ξ)))
    (hdy : Integrable (fun ξ : Space3 => Complex.normSq (duy ξ)))
    (hdt : Integrable (fun ξ : Space3 => Complex.normSq (dut ξ)))
    (hMm : 0 < l2Mass3 u)
    (hK_le : c_perp * l2Mass3 dux + c_perp * l2Mass3 duy + c_t * l2Mass3 dut ≤ K_root)
    (hmom : ∀ i : Fin 3,
      let ci : ℝ := ![cx, cy, ct] i
      Integrable (fun ξ : Space3 => (ξ i - ci) ^ 2 * Complex.normSq (u ξ)) ∧
      AEStronglyMeasurable (fun ξ : Space3 => (ξ i - ci) * Complex.normSq (u ξ)) volume ∧
      AEStronglyMeasurable (fun ξ : Space3 =>
        2 * (ξ i - ci) * (star (u ξ) * (![dux, duy, dut] i ξ)).re) volume ∧
      AEStronglyMeasurable (fun ξ : Space3 =>
        |ξ i - ci| * ‖u ξ‖ * ‖![dux, duy, dut] i ξ‖) volume) :
    (1 / 2 : ℝ) * Real.sqrt (c_t * l2Mass3 u / K_root) ≤ compRms3 u 2 ct ∧
      (c_perp * Real.sqrt c_t) * (3 * l2Mass3 u / (4 * K_root)) ^ ((3 / 2 : ℝ)) ≤
        compRms3 u 0 cx * compRms3 u 1 cy * compRms3 u 2 ct := by
  have haxis : ∀ i : Fin 3,
      let ci : ℝ := ![cx, cy, ct] i
      let c_i : ℝ := if i = 2 then c_t else c_perp
      let d_i : Space3 → ℂ := ![dux, duy, dut] i
      0 < compRms3 u i ci ∧ c_i * l2Mass3 u / (4 * compRms3 u i ci ^ 2) ≤ c_i * l2Mass3 d_i := by
    intro i; dsimp only
    obtain ⟨hm, hF, hcr, hpr⟩ := hmom i
    set ci : ℝ := ![cx, cy, ct] i
    set c_i : ℝ := if i = 2 then c_t else c_perp
    have hci_pos : 0 < c_i := by fin_cases i <;> simp [c_i, hcp, hct]
    have hHW : (1 / 2 : ℝ) * l2Mass3 u ≤
        Real.sqrt (∫ ξ : Space3, (ξ i - ci) ^ 2 * Complex.normSq (u ξ)) *
          Real.sqrt (l2Mass3 (![dux, duy, dut] i)) := by
      fin_cases i
      · exact heisenberg_weyl_3d u dux 0 cx hux hl2 hdx hm hF hcr hpr
      · exact heisenberg_weyl_3d u duy 1 cy huy hl2 hdy hm hF hcr hpr
      · exact heisenberg_weyl_3d u dut 2 ct hut hl2 hdt hm hF hcr hpr
    set V := ∫ ξ : Space3, (ξ i - ci) ^ 2 * Complex.normSq (u ξ)
    set D := l2Mass3 (![dux, duy, dut] i)
    have hV_nn : 0 ≤ V := integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
    have hD_nn : 0 ≤ D := integral_nonneg (fun _ => Complex.normSq_nonneg _)
    have hV_pos : 0 < V := by
      by_contra hle
      have h0 : V = 0 := le_antisymm (not_lt.mp hle) hV_nn
      rw [h0, Real.sqrt_zero, zero_mul] at hHW; linarith
    have hrms_pos : 0 < compRms3 u i ci := Real.sqrt_pos.mpr (div_pos hV_pos hMm)
    refine ⟨hrms_pos, ?_⟩
    have hsq := pow_le_pow_left₀ (by positivity) hHW 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hV_nn, Real.sq_sqrt hD_nn] at hsq
    have hrms_sq : compRms3 u i ci ^ 2 = V / l2Mass3 u := Real.sq_sqrt (div_nonneg hV_nn hMm.le)
    rw [hrms_sq, div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsq hci_pos.le
    have hrew : c_i * D * (4 * (V / l2Mass3 u)) = 4 * c_i * V * D / l2Mass3 u := by ring
    rw [hrew, le_div_iff₀ hMm]
    linarith
  have hx := haxis 0; have hy := haxis 1; have ht := haxis 2
  simp only [Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hx hy ht
  have hKx_nn : 0 ≤ c_perp * l2Mass3 dux := mul_nonneg hcp.le (integral_nonneg (fun _ => Complex.normSq_nonneg _))
  have hKy_nn : 0 ≤ c_perp * l2Mass3 duy := mul_nonneg hcp.le (integral_nonneg (fun _ => Complex.normSq_nonneg _))
  have hKt_nn : 0 ≤ c_t * l2Mass3 dut := mul_nonneg hct.le (integral_nonneg (fun _ => Complex.normSq_nonneg _))
  exact law5A_component_floors hcp hct hMm hKr hKx_nn hKy_nn hKt_nn hK_le hx.1 hy.1 ht.1 hx.2 hy.2 ht.2

/-- Function-level component-wise 1D duration floor:
for any single 1D envelope component `u` with positive mass `M_m > 0`, finite second moment,
and kinetic energy `c_t ‖u'‖₂² ≤ K_root`, proves `τ_rms ≥ (1/2) √(c_t M_m / K_root)`
directly from `heisenberg_weyl_1d`. -/
theorem law5B_envelope_component_floor
    {c_t K_root ct : ℝ} (hct : 0 < c_t) (hKr : 0 < K_root)
    (u du : ℝ → ℂ) (hderiv : ∀ t : ℝ, HasDerivAt u (du t) t)
    (hl2 : Integrable (fun t : ℝ => Complex.normSq (u t)))
    (hdu2 : Integrable (fun t : ℝ => Complex.normSq (du t)))
    (hmom : Integrable (fun t : ℝ => (t - ct) ^ 2 * Complex.normSq (u t)))
    (hMm : 0 < l2Mass1 u) (hK_le : c_t * l2Mass1 du ≤ K_root) :
    (1 / 2 : ℝ) * Real.sqrt (c_t * l2Mass1 u / K_root) ≤ compRms1 u ct := by
  have hHW := heisenberg_weyl_1d u du ct hderiv hl2 hdu2 hmom
  set V := ∫ t : ℝ, (t - ct) ^ 2 * Complex.normSq (u t)
  set D := l2Mass1 du
  have hV_nn : 0 ≤ V := integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
  have hD_nn : 0 ≤ D := integral_nonneg (fun _ => Complex.normSq_nonneg _)
  have hV_pos : 0 < V := by
    by_contra hle
    have h0 : V = 0 := le_antisymm (not_lt.mp hle) hV_nn
    rw [h0, Real.sqrt_zero, zero_mul] at hHW; linarith
  have hrms_pos : 0 < compRms1 u ct := Real.sqrt_pos.mpr (div_pos hV_pos hMm)
  have hHW_bound : c_t * l2Mass1 u / (4 * compRms1 u ct ^ 2) ≤ c_t * D := by
    have hsq := pow_le_pow_left₀ (by positivity) hHW 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hV_nn, Real.sq_sqrt hD_nn] at hsq
    have hrms_sq : compRms1 u ct ^ 2 = V / l2Mass1 u := Real.sq_sqrt (div_nonneg hV_nn hMm.le)
    rw [hrms_sq, div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsq hct.le
    have hrew : c_t * D * (4 * (V / l2Mass1 u)) = 4 * c_t * V * D / l2Mass1 u := by ring
    rw [hrew, le_div_iff₀ hMm]
    linarith
  exact law5B_component_floor hct hMm hKr hK_le hrms_pos hHW_bound

end QuadraticOpticsLaws
