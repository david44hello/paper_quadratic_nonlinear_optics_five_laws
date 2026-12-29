-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuadraticOpticsLaws.Proofs.Helpers
public import Mathlib.Topology.Order.IntermediateValue

/-!
# QuadraticOpticsLaws.Proofs.Law1SHG

Complete Lean 4 proofs of Theorem 1 (Laws 1A, 1B, 1C, 1D, 1E) of
*Five Laws Cap How Well Passive Quadratic Crystals Convert, Squeeze and Compress Light*
(Goel 2026, version 1):
- Exact 3D full-wave Manley–Rowe equality `P_{2 ← 1} = P_{1 → 2}` from lossless
  permutation symmetry (Eq. (14));
- Scale- and power-invariant two-photon-absorption (1A) and optical-breakdown (1B) ceilings;
- Cardano depressed cubic existence/uniqueness, exact participation-volume ceiling (1C),
  and universal multiplicative inefficiency floor `1 - η ≥ 3 · 2^(-2/3) η^(2/3) D^(-1/3)`;
- Bilinear 3D quantum frequency conversion ceiling (1D);
- Single-mode doubly resonant cavity saturation for 1A–1D, exterior-incidence strictness
  obstruction under Rellich uniqueness, and multi-constraint inverse-sum tightening (1E).
-/

@[expose] public section

namespace QuadraticOpticsLaws

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-! ## 1. Step 3: Exact 3D Full-Wave Manley–Rowe Identity (Eq. (14)) -/

/-- Exact 3D full-wave Manley–Rowe equality `P_{2 ← 1} = P_{1 → 2}` from lossless
permutation symmetry `χ⁽²⁾_{ikj}(ω; 2ω, -ω) = conj(χ⁽²⁾_{kij}(2ω; ω, ω))`. -/
theorem law1_manley_rowe (D : SHGMaxwellData) :
    shgP2from1 D.ω D.ε₀ D.Ω_NL D.chi2_fwd D.E1 D.E2 =
      shgP1to2 D.ω D.ε₀ D.Ω_NL D.chi2_rev D.E1 D.E2 := by
  unfold shgP2from1 shgP1to2
  set F : Space3 → ℂ := fun r =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      D.chi2_fwd r k i j * star (D.E2 r k) * D.E1 r i * D.E1 r j
  set G : Space3 → ℂ := fun r =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      D.chi2_rev r i k j * star (D.E1 r i) * star (D.E1 r j) * D.E2 r k
  have hpoint : Set.EqOn G (fun r => star (F r)) D.Ω_NL := by
    intro r hr
    simp only [G, F, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun k _ => ?_)))
    rw [D.h_perm.2 r hr k i j]
    ring
  have hint_eq : ∫ r in D.Ω_NL, G r = ∫ r in D.Ω_NL, star (F r) :=
    setIntegral_congr_fun D.hΩ_NL_meas hpoint
  have hconj_int : ∫ r in D.Ω_NL, star (F r) = star (∫ r in D.Ω_NL, F r) := by
    exact integral_conj
  rw [hint_eq, hconj_int, Complex.star_def, Complex.conj_im]
  ring

/-- Nonnegativity of `P_{abs,1}` and its lower bound by `ε_{1,min}'' |E₁|²` on `Ω_NL`. -/
lemma shgPabs1_ge_integral (D : SHGMaxwellData) :
    (D.ω * D.ε₀ / 2) * ∫ r in D.Ω_NL, D.eps1_min r * vNormSq (D.E1 r) ≤
      shgPabs1 D.ω D.ε₀ D.Ω D.eps1_im D.E1 := by
  unfold shgPabs1
  have hc : 0 ≤ D.ω * D.ε₀ / 2 := by positivity [D.hω.le, D.hε₀.le]
  apply mul_le_mul_of_nonneg_left _ hc
  have h1 : ∫ r in D.Ω_NL, D.eps1_min r * vNormSq (D.E1 r) ≤
      ∫ r in D.Ω_NL, (matQuadForm (D.eps1_im r) (D.E1 r)).re := by
    refine setIntegral_mono_on D.h_int_eps1_norm (D.h_int_abs1.mono_set D.hΩ_sub) D.hΩ_NL_meas ?_
    intro r hr
    exact D.h_eps1.2 r (D.hΩ_sub hr) (D.E1 r)
  have h2 : ∫ r in D.Ω_NL, (matQuadForm (D.eps1_im r) (D.E1 r)).re ≤
      ∫ r in D.Ω, (matQuadForm (D.eps1_im r) (D.E1 r)).re := by
    refine setIntegral_mono_set D.h_int_abs1 ?_ (Filter.Eventually.of_forall (fun r hr => D.hΩ_sub hr))
    filter_upwards [ae_restrict_mem D.hΩ_meas] with r hr
    exact le_trans (mul_nonneg (D.h_eps1.1 r hr) (vNormSq_nonneg _)) (D.h_eps1.2 r hr (D.E1 r))
  exact le_trans h1 h2

lemma shgPabs1_nonneg (D : SHGMaxwellData) :
    0 ≤ shgPabs1 D.ω D.ε₀ D.Ω D.eps1_im D.E1 := by
  have h := shgPabs1_ge_integral D
  have h0 : 0 ≤ ∫ r in D.Ω_NL, D.eps1_min r * vNormSq (D.E1 r) := by
    refine setIntegral_nonneg D.hΩ_NL_meas (fun r hr => ?_)
    exact mul_nonneg (D.h_eps1.1 r (D.hΩ_sub hr)) (vNormSq_nonneg _)
  have hc : 0 ≤ D.ω * D.ε₀ / 2 := by positivity [D.hω.le, D.hε₀.le]
  exact le_trans (mul_nonneg hc h0) h

/-- Nonnegativity of `P_{abs,2}` and its lower bound by `ε_{2,min}'' |E₂|²` on `Ω_NL`. -/
lemma shgPabs2_ge_integral (D : SHGMaxwellData) :
    (D.ω * D.ε₀) * ∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r) ≤
      shgPabs2 D.ω D.ε₀ D.Ω D.eps2_im D.E2 := by
  unfold shgPabs2
  have hc : 0 ≤ D.ω * D.ε₀ := mul_nonneg D.hω.le D.hε₀.le
  apply mul_le_mul_of_nonneg_left _ hc
  have h1 : ∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r) ≤
      ∫ r in D.Ω_NL, (matQuadForm (D.eps2_im r) (D.E2 r)).re := by
    refine setIntegral_mono_on D.h_int_eps2_norm (D.h_int_abs2.mono_set D.hΩ_sub) D.hΩ_NL_meas ?_
    intro r hr
    exact D.h_eps2.2 r (D.hΩ_sub hr) (D.E2 r)
  have h2 : ∫ r in D.Ω_NL, (matQuadForm (D.eps2_im r) (D.E2 r)).re ≤
      ∫ r in D.Ω, (matQuadForm (D.eps2_im r) (D.E2 r)).re := by
    refine setIntegral_mono_set D.h_int_abs2 ?_ (Filter.Eventually.of_forall (fun r hr => D.hΩ_sub hr))
    filter_upwards [ae_restrict_mem D.hΩ_meas] with r hr
    exact le_trans (mul_nonneg (D.h_eps2.1 r hr) (vNormSq_nonneg _)) (D.h_eps2.2 r hr (D.E2 r))
  exact le_trans h1 h2

lemma shgPabs2_nonneg (D : SHGMaxwellData) :
    0 ≤ shgPabs2 D.ω D.ε₀ D.Ω D.eps2_im D.E2 := by
  have h := shgPabs2_ge_integral D
  have h0 : 0 ≤ ∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r) := by
    refine setIntegral_nonneg D.hΩ_NL_meas (fun r hr => ?_)
    exact mul_nonneg (D.h_eps2.1 r (D.hΩ_sub hr)) (vNormSq_nonneg _)
  exact le_trans (mul_nonneg (mul_nonneg D.hω.le D.hε₀.le) h0) h

/-- Forward-tensor integral upper bound on `|P_{1 → 2}|` (Step 3). -/
lemma shgP1to2_abs_le_integral (D : SHGMaxwellData) :
    |shgP1to2 D.ω D.ε₀ D.Ω_NL D.chi2_rev D.E1 D.E2| ≤
      (D.ω * D.ε₀ / 2) * ∫ r in D.Ω_NL, chi2SHGNorm (D.chi2_fwd r) * vNormSq (D.E1 r) * vNorm (D.E2 r) := by
  rw [← law1_manley_rowe D]
  unfold shgP2from1
  have hc : 0 ≤ D.ω * D.ε₀ / 2 := by positivity [D.hω.le, D.hε₀.le]
  rw [abs_mul, abs_neg, abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  set F : Space3 → ℂ := fun r =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      D.chi2_fwd r k i j * star (D.E2 r k) * D.E1 r i * D.E1 r j
  have h1 : |(∫ r in D.Ω_NL, F r).im| ≤ ‖∫ r in D.Ω_NL, F r‖ := Complex.abs_im_le_norm _
  have h2 : ‖∫ r in D.Ω_NL, F r‖ ≤ ∫ r in D.Ω_NL, ‖F r‖ := norm_integral_le_integral_norm _
  have h3 : ∫ r in D.Ω_NL, ‖F r‖ ≤
      ∫ r in D.Ω_NL, chi2SHGNorm (D.chi2_fwd r) * vNormSq (D.E1 r) * vNorm (D.E2 r) := by
    refine setIntegral_mono_on D.h_int_nl_fwd.norm D.h_int_nl_bound D.hΩ_NL_meas ?_
    intro r _
    have hF : F r = chi2Contract (D.chi2_fwd r) (D.E1 r) (D.E1 r) (vecConj (D.E2 r)) := by
      simp only [F, chi2Contract, vecConj]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => by ring)))
    rw [hF]
    simpa only [vNorm_vecConj] using
      chi2Contract_le_shgNorm (D.chi2_fwd r) (D.E1 r) (vecConj (D.E2 r))
  exact le_trans (le_trans h1 h2) h3

/-! ## 2. Law 1A (Two-Photon-Absorption Ceiling) & Law 1B (Optical-Breakdown Ceiling) -/

/-- Theorem 1 (1A): Scale- and power-invariant two-photon-absorption conversion ceiling
`P_{rad,2} ≤ ((√(1 + Λ_TPA) - 1) / (√(1 + Λ_TPA) + 1)) P_in` (Eq. (6)),
valid universally including `P_in = 0` and `Λ_TPA = 0`. -/
theorem law1A_tpa_ceiling (D : SHGMaxwellData)
    (chi3_TPA : Space3 → ℝ) (Λ_TPA : ℝ) (hΛ : 0 ≤ Λ_TPA)
    (h_chi3_nn : ∀ r ∈ D.Ω_NL, 0 ≤ chi3_TPA r)
    (h_int_tpa : IntegrableOn (fun r => chi3_TPA r * vNormSq (D.E1 r) ^ 2) D.Ω_NL)
    (h_int_prod : IntegrableOn
      (fun r => Real.sqrt (chi3_TPA r) * vNormSq (D.E1 r) *
        (Real.sqrt (D.eps2_min r) * vNorm (D.E2 r))) D.Ω_NL)
    (h_tpa_lb : (3 * D.ω * D.ε₀ / 8) * ∫ r in D.Ω_NL, chi3_TPA r * vNormSq (D.E1 r) ^ 2 ≤ D.P_TPA1)
    (h_mat : ∀ r ∈ D.Ω_NL,
      chi2SHGNorm (D.chi2_fwd r) ^ 2 ≤ (3 / 2 : ℝ) * Λ_TPA * chi3_TPA r * D.eps2_min r) :
    shgP1to2 D.ω D.ε₀ D.Ω_NL D.chi2_rev D.E1 D.E2 ^ 2 ≤
        Λ_TPA * D.P_TPA1 * shgPabs2 D.ω D.ε₀ D.Ω D.eps2_im D.E2 ∧
      D.P_rad2 ≤ etaCeiling Λ_TPA * D.P_in := by
  set P12 := shgP1to2 D.ω D.ε₀ D.Ω_NL D.chi2_rev D.E1 D.E2
  set Pa1 := shgPabs1 D.ω D.ε₀ D.Ω D.eps1_im D.E1
  set Pa2 := shgPabs2 D.ω D.ε₀ D.Ω D.eps2_im D.E2
  have hMR : D.P_rad2 + Pa2 = P12 := by
    rw [D.h_poynting2, law1_manley_rowe D]
  have hPa1_nn : 0 ≤ Pa1 := shgPabs1_nonneg D
  have hPa2_nn : 0 ≤ Pa2 := shgPabs2_nonneg D
  have hP12_nn : 0 ≤ P12 := by linarith [D.hP_rad2]
  -- Step 4a: Spatial Cauchy–Schwarz gives P12^2 ≤ Λ_TPA * P_TPA1 * Pa2
  have hP12_sq : P12 ^ 2 ≤ Λ_TPA * D.P_TPA1 * Pa2 := by
    have h_abs := shgP1to2_abs_le_integral D
    rw [abs_of_nonneg hP12_nn] at h_abs
    set f : Space3 → ℝ := fun r => Real.sqrt (chi3_TPA r) * vNormSq (D.E1 r)
    set g : Space3 → ℝ := fun r => Real.sqrt (D.eps2_min r) * vNorm (D.E2 r)
    have hpoint : ∀ r ∈ D.Ω_NL,
        chi2SHGNorm (D.chi2_fwd r) * vNormSq (D.E1 r) * vNorm (D.E2 r) ≤
          Real.sqrt ((3 / 2 : ℝ) * Λ_TPA) * (f r * g r) := by
      intro r hr
      have hc3 : 0 ≤ chi3_TPA r := h_chi3_nn r hr
      have he2 : 0 ≤ D.eps2_min r := D.h_eps2.1 r (D.hΩ_sub hr)
      have hsq : chi2SHGNorm (D.chi2_fwd r) ≤
          Real.sqrt ((3 / 2 : ℝ) * Λ_TPA) * Real.sqrt (chi3_TPA r) * Real.sqrt (D.eps2_min r) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        calc chi2SHGNorm (D.chi2_fwd r)
            = Real.sqrt (chi2SHGNorm (D.chi2_fwd r) ^ 2) :=
                (Real.sqrt_sq (chi2SHGNorm_nonneg _)).symm
          _ ≤ Real.sqrt ((3 / 2 : ℝ) * Λ_TPA * chi3_TPA r * D.eps2_min r) :=
                Real.sqrt_le_sqrt (h_mat r hr)
      have hmul := mul_le_mul_of_nonneg_right hsq (mul_nonneg (vNormSq_nonneg (D.E1 r)) (vNorm_nonneg (D.E2 r)))
      calc chi2SHGNorm (D.chi2_fwd r) * vNormSq (D.E1 r) * vNorm (D.E2 r)
          = chi2SHGNorm (D.chi2_fwd r) * (vNormSq (D.E1 r) * vNorm (D.E2 r)) := by ring
        _ ≤ Real.sqrt ((3 / 2 : ℝ) * Λ_TPA) * Real.sqrt (chi3_TPA r) * Real.sqrt (D.eps2_min r) *
              (vNormSq (D.E1 r) * vNorm (D.E2 r)) := hmul
        _ = Real.sqrt ((3 / 2 : ℝ) * Λ_TPA) * (f r * g r) := by simp only [f, g]; ring
    have hint_le :
        ∫ r in D.Ω_NL, chi2SHGNorm (D.chi2_fwd r) * vNormSq (D.E1 r) * vNorm (D.E2 r) ≤
          Real.sqrt ((3 / 2 : ℝ) * Λ_TPA) * ∫ r in D.Ω_NL, f r * g r := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on D.h_int_nl_bound (h_int_prod.const_mul _) D.hΩ_NL_meas hpoint
    have hf2 : Integrable (fun r => f r ^ 2) (volume.restrict D.Ω_NL) := by
      refine h_int_tpa.congr ?_
      filter_upwards [ae_restrict_mem D.hΩ_NL_meas] with r hr
      simp only [f, mul_pow, Real.sq_sqrt (h_chi3_nn r hr)]
    have hg2 : Integrable (fun r => g r ^ 2) (volume.restrict D.Ω_NL) := by
      refine D.h_int_eps2_norm.congr ?_
      filter_upwards [ae_restrict_mem D.hΩ_NL_meas] with r hr
      simp only [g, mul_pow, Real.sq_sqrt (D.h_eps2.1 r (D.hΩ_sub hr)), vNorm_sq]
    have hcs := integral_mul_sq_le hf2 hg2 h_int_prod
    have hf2_eq : ∫ r in D.Ω_NL, f r ^ 2 = ∫ r in D.Ω_NL, chi3_TPA r * vNormSq (D.E1 r) ^ 2 := by
      refine setIntegral_congr_fun D.hΩ_NL_meas (fun r hr => ?_)
      simp only [f, mul_pow, Real.sq_sqrt (h_chi3_nn r hr)]
    have hg2_eq : ∫ r in D.Ω_NL, g r ^ 2 = ∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r) := by
      refine setIntegral_congr_fun D.hΩ_NL_meas (fun r hr => ?_)
      simp only [g, mul_pow, Real.sq_sqrt (D.h_eps2.1 r (D.hΩ_sub hr)), vNorm_sq]
    rw [hf2_eq, hg2_eq] at hcs
    have h1 : P12 ≤ (D.ω * D.ε₀ / 2) * (Real.sqrt ((3 / 2 : ℝ) * Λ_TPA) * ∫ r in D.Ω_NL, f r * g r) :=
      le_trans h_abs (mul_le_mul_of_nonneg_left hint_le (by positivity [D.hω.le, D.hε₀.le]))
    have hsq1 : P12 ^ 2 ≤
        ((D.ω * D.ε₀ / 2) * Real.sqrt ((3 / 2 : ℝ) * Λ_TPA) * ∫ r in D.Ω_NL, f r * g r) ^ 2 := by
      have h1' : P12 ≤ (D.ω * D.ε₀ / 2) * Real.sqrt ((3 / 2 : ℝ) * Λ_TPA) * ∫ r in D.Ω_NL, f r * g r := by
        linarith
      exact pow_le_pow_left₀ hP12_nn h1' 2
    have hI1_nn : 0 ≤ ∫ r in D.Ω_NL, chi3_TPA r * vNormSq (D.E1 r) ^ 2 :=
      setIntegral_nonneg D.hΩ_NL_meas (fun r hr => mul_nonneg (h_chi3_nn r hr) (sq_nonneg _))
    have hI2_nn : 0 ≤ ∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r) :=
      setIntegral_nonneg D.hΩ_NL_meas (fun r hr => mul_nonneg (D.h_eps2.1 r (D.hΩ_sub hr)) (vNormSq_nonneg _))
    have hpa2_lb := shgPabs2_ge_integral D
    have h_const_sq : ((D.ω * D.ε₀ / 2) * Real.sqrt ((3 / 2 : ℝ) * Λ_TPA)) ^ 2 =
        (D.ω * D.ε₀ / 2) ^ 2 * ((3 / 2 : ℝ) * Λ_TPA) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc P12 ^ 2
        ≤ ((D.ω * D.ε₀ / 2) * Real.sqrt ((3 / 2 : ℝ) * Λ_TPA)) ^ 2 * (∫ r in D.Ω_NL, f r * g r) ^ 2 := by
            rw [mul_pow] at hsq1; exact hsq1
      _ ≤ ((D.ω * D.ε₀ / 2) * Real.sqrt ((3 / 2 : ℝ) * Λ_TPA)) ^ 2 *
            ((∫ r in D.Ω_NL, chi3_TPA r * vNormSq (D.E1 r) ^ 2) *
             (∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r))) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = Λ_TPA *
            ((3 * D.ω * D.ε₀ / 8) * ∫ r in D.Ω_NL, chi3_TPA r * vNormSq (D.E1 r) ^ 2) *
            ((D.ω * D.ε₀) * ∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r)) := by
            rw [h_const_sq]; ring
      _ ≤ Λ_TPA * D.P_TPA1 * Pa2 := by
            have hstep1 :
                Λ_TPA * ((3 * D.ω * D.ε₀ / 8) * ∫ r in D.Ω_NL, chi3_TPA r * vNormSq (D.E1 r) ^ 2) ≤
                  Λ_TPA * D.P_TPA1 := mul_le_mul_of_nonneg_left h_tpa_lb hΛ
            exact mul_le_mul hstep1 hpa2_lb
              (mul_nonneg (mul_nonneg D.hω.le D.hε₀.le) hI2_nn) (mul_nonneg hΛ D.hP_TPA1)
  refine ⟨hP12_sq, ?_⟩
  -- Step 4b: Concave quadratic optimization
  by_cases hPin0 : D.P_in = 0
  · have hP12_zero : P12 = 0 := by linarith [D.h_poynting1, D.hP_rad1, hPa1_nn, D.hP_TPA1]
    have hPrad2_zero : D.P_rad2 = 0 := by linarith [hMR, hPa2_nn, D.hP_rad2]
    rw [hPin0, hPrad2_zero, mul_zero]
  · have hPin_pos : 0 < D.P_in := lt_of_le_of_ne D.hP_in (Ne.symm hPin0)
    by_cases hΛ0 : Λ_TPA = 0
    · rw [hΛ0, zero_mul, zero_mul] at hP12_sq
      have hP12_zero : P12 = 0 := sq_eq_zero_iff.mp (le_antisymm hP12_sq (sq_nonneg _))
      have hPrad2_zero : D.P_rad2 = 0 := by linarith [hMR, hPa2_nn, D.hP_rad2]
      rw [hΛ0, etaCeiling_zero, zero_mul, hPrad2_zero]
    · have hΛ_pos : 0 < Λ_TPA := lt_of_le_of_ne hΛ (Ne.symm hΛ0)
      set x := P12 / D.P_in
      set y := D.P_rad2 / D.P_in
      have hx0 : 0 ≤ x := div_nonneg hP12_nn hPin_pos.le
      have hx1 : x ≤ 1 := by
        rw [div_le_one hPin_pos]
        linarith [D.h_poynting1, D.hP_rad1, hPa1_nn, D.hP_TPA1]
      have hy0 : 0 ≤ y := div_nonneg D.hP_rad2 hPin_pos.le
      have hTPA_le : D.P_TPA1 ≤ D.P_in - P12 := by linarith [D.h_poynting1, D.hP_rad1, hPa1_nn]
      have hPa2_eq : Pa2 = P12 - D.P_rad2 := by linarith [hMR]
      have hxy : x ^ 2 ≤ Λ_TPA * (1 - x) * (x - y) := by
        have hmul : P12 ^ 2 ≤ Λ_TPA * (D.P_in - P12) * (P12 - D.P_rad2) := by
          calc P12 ^ 2 ≤ Λ_TPA * D.P_TPA1 * Pa2 := hP12_sq
            _ = Λ_TPA * D.P_TPA1 * (P12 - D.P_rad2) := by rw [hPa2_eq]
            _ ≤ Λ_TPA * (D.P_in - P12) * (P12 - D.P_rad2) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hTPA_le hΛ) (by linarith [hPa2_nn, hPa2_eq])
        have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg D.P_in)
        have hlhs : P12 ^ 2 / D.P_in ^ 2 = x ^ 2 := by rw [div_pow]
        have hrhs : Λ_TPA * (D.P_in - P12) * (P12 - D.P_rad2) / D.P_in ^ 2 =
            Λ_TPA * (1 - x) * (x - y) := by
          simp only [x, y]; field_simp [hPin_pos.ne']
        linarith
      have hopt := (quadratic_conversion_opt hΛ_pos hx0 hx1 hy0 hxy).2
      have hfin := mul_le_mul_of_nonneg_right hopt hPin_pos.le
      rwa [show y * D.P_in = D.P_rad2 from div_mul_cancel₀ _ hPin_pos.ne'] at hfin

/-- Theorem 1 (1B): Optical-breakdown / peak-field conversion ceiling
`P_{rad,2} ≤ ((√(1 + Λ_bd) - 1) / (√(1 + Λ_bd) + 1)) P_in` (Eq. (8)). -/
theorem law1B_breakdown_ceiling (D : SHGMaxwellData)
    (E_bd Λ_bd : ℝ) (hEbd : 0 ≤ E_bd) (hΛ : 0 ≤ Λ_bd)
    (h_peak : ∀ r ∈ D.Ω_NL, vNorm (D.E1 r) ≤ E_bd)
    (h_int_prod : IntegrableOn
      (fun r => Real.sqrt (D.eps1_min r) * vNorm (D.E1 r) *
        (Real.sqrt (D.eps2_min r) * vNorm (D.E2 r))) D.Ω_NL)
    (h_mat : ∀ r ∈ D.Ω_NL,
      chi2SHGNorm (D.chi2_fwd r) ^ 2 * E_bd ^ 2 ≤ 2 * Λ_bd * D.eps1_min r * D.eps2_min r) :
    shgP1to2 D.ω D.ε₀ D.Ω_NL D.chi2_rev D.E1 D.E2 ^ 2 ≤
        Λ_bd * shgPabs1 D.ω D.ε₀ D.Ω D.eps1_im D.E1 * shgPabs2 D.ω D.ε₀ D.Ω D.eps2_im D.E2 ∧
      D.P_rad2 ≤ etaCeiling Λ_bd * D.P_in := by
  set P12 := shgP1to2 D.ω D.ε₀ D.Ω_NL D.chi2_rev D.E1 D.E2
  set Pa1 := shgPabs1 D.ω D.ε₀ D.Ω D.eps1_im D.E1
  set Pa2 := shgPabs2 D.ω D.ε₀ D.Ω D.eps2_im D.E2
  have hMR : D.P_rad2 + Pa2 = P12 := by rw [D.h_poynting2, law1_manley_rowe D]
  have hPa1_nn : 0 ≤ Pa1 := shgPabs1_nonneg D
  have hPa2_nn : 0 ≤ Pa2 := shgPabs2_nonneg D
  have hP12_nn : 0 ≤ P12 := by linarith [D.hP_rad2]
  have hP12_sq : P12 ^ 2 ≤ Λ_bd * Pa1 * Pa2 := by
    have h_abs := shgP1to2_abs_le_integral D
    rw [abs_of_nonneg hP12_nn] at h_abs
    set f : Space3 → ℝ := fun r => Real.sqrt (D.eps1_min r) * vNorm (D.E1 r)
    set g : Space3 → ℝ := fun r => Real.sqrt (D.eps2_min r) * vNorm (D.E2 r)
    have hpoint : ∀ r ∈ D.Ω_NL,
        chi2SHGNorm (D.chi2_fwd r) * vNormSq (D.E1 r) * vNorm (D.E2 r) ≤
          Real.sqrt (2 * Λ_bd) * (f r * g r) := by
      intro r hr
      have he1 : 0 ≤ D.eps1_min r := D.h_eps1.1 r (D.hΩ_sub hr)
      have he2 : 0 ≤ D.eps2_min r := D.h_eps2.1 r (D.hΩ_sub hr)
      have hsq : chi2SHGNorm (D.chi2_fwd r) * E_bd ≤
          Real.sqrt (2 * Λ_bd) * Real.sqrt (D.eps1_min r) * Real.sqrt (D.eps2_min r) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        calc chi2SHGNorm (D.chi2_fwd r) * E_bd
            = Real.sqrt ((chi2SHGNorm (D.chi2_fwd r) * E_bd) ^ 2) :=
                (Real.sqrt_sq (mul_nonneg (chi2SHGNorm_nonneg _) hEbd)).symm
          _ = Real.sqrt (chi2SHGNorm (D.chi2_fwd r) ^ 2 * E_bd ^ 2) := by rw [mul_pow]
          _ ≤ Real.sqrt (2 * Λ_bd * D.eps1_min r * D.eps2_min r) :=
                Real.sqrt_le_sqrt (h_mat r hr)
      have hv1 : vNormSq (D.E1 r) ≤ E_bd * vNorm (D.E1 r) := by
        rw [← vNorm_sq (D.E1 r), sq]
        exact mul_le_mul_of_nonneg_right (h_peak r hr) (vNorm_nonneg _)
      calc chi2SHGNorm (D.chi2_fwd r) * vNormSq (D.E1 r) * vNorm (D.E2 r)
          ≤ chi2SHGNorm (D.chi2_fwd r) * (E_bd * vNorm (D.E1 r)) * vNorm (D.E2 r) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hv1 (chi2SHGNorm_nonneg _)) (vNorm_nonneg _)
        _ = (chi2SHGNorm (D.chi2_fwd r) * E_bd) * (vNorm (D.E1 r) * vNorm (D.E2 r)) := by ring
        _ ≤ (Real.sqrt (2 * Λ_bd) * Real.sqrt (D.eps1_min r) * Real.sqrt (D.eps2_min r)) *
              (vNorm (D.E1 r) * vNorm (D.E2 r)) :=
              mul_le_mul_of_nonneg_right hsq (mul_nonneg (vNorm_nonneg _) (vNorm_nonneg _))
        _ = Real.sqrt (2 * Λ_bd) * (f r * g r) := by simp only [f, g]; ring
    have hint_le :
        ∫ r in D.Ω_NL, chi2SHGNorm (D.chi2_fwd r) * vNormSq (D.E1 r) * vNorm (D.E2 r) ≤
          Real.sqrt (2 * Λ_bd) * ∫ r in D.Ω_NL, f r * g r := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on D.h_int_nl_bound (h_int_prod.const_mul _) D.hΩ_NL_meas hpoint
    have hf2 : Integrable (fun r => f r ^ 2) (volume.restrict D.Ω_NL) := by
      refine D.h_int_eps1_norm.congr ?_
      filter_upwards [ae_restrict_mem D.hΩ_NL_meas] with r hr
      simp only [f, mul_pow, Real.sq_sqrt (D.h_eps1.1 r (D.hΩ_sub hr)), vNorm_sq]
    have hg2 : Integrable (fun r => g r ^ 2) (volume.restrict D.Ω_NL) := by
      refine D.h_int_eps2_norm.congr ?_
      filter_upwards [ae_restrict_mem D.hΩ_NL_meas] with r hr
      simp only [g, mul_pow, Real.sq_sqrt (D.h_eps2.1 r (D.hΩ_sub hr)), vNorm_sq]
    have hcs := integral_mul_sq_le hf2 hg2 h_int_prod
    have hf2_eq : ∫ r in D.Ω_NL, f r ^ 2 = ∫ r in D.Ω_NL, D.eps1_min r * vNormSq (D.E1 r) := by
      refine setIntegral_congr_fun D.hΩ_NL_meas (fun r hr => ?_)
      simp only [f, mul_pow, Real.sq_sqrt (D.h_eps1.1 r (D.hΩ_sub hr)), vNorm_sq]
    have hg2_eq : ∫ r in D.Ω_NL, g r ^ 2 = ∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r) := by
      refine setIntegral_congr_fun D.hΩ_NL_meas (fun r hr => ?_)
      simp only [g, mul_pow, Real.sq_sqrt (D.h_eps2.1 r (D.hΩ_sub hr)), vNorm_sq]
    rw [hf2_eq, hg2_eq] at hcs
    have h1 : P12 ≤ (D.ω * D.ε₀ / 2) * Real.sqrt (2 * Λ_bd) * ∫ r in D.Ω_NL, f r * g r := by
      have ht := le_trans h_abs (mul_le_mul_of_nonneg_left hint_le (by positivity [D.hω.le, D.hε₀.le]))
      linarith
    have hsq1 : P12 ^ 2 ≤
        ((D.ω * D.ε₀ / 2) * Real.sqrt (2 * Λ_bd)) ^ 2 * (∫ r in D.Ω_NL, f r * g r) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hP12_nn h1 2
    have h_const_sq : ((D.ω * D.ε₀ / 2) * Real.sqrt (2 * Λ_bd)) ^ 2 =
        (D.ω * D.ε₀ / 2) ^ 2 * (2 * Λ_bd) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hI2_nn : 0 ≤ ∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r) :=
      setIntegral_nonneg D.hΩ_NL_meas (fun r hr => mul_nonneg (D.h_eps2.1 r (D.hΩ_sub hr)) (vNormSq_nonneg _))
    calc P12 ^ 2
        ≤ ((D.ω * D.ε₀ / 2) * Real.sqrt (2 * Λ_bd)) ^ 2 *
            ((∫ r in D.Ω_NL, D.eps1_min r * vNormSq (D.E1 r)) *
             (∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r))) :=
            le_trans hsq1 (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
      _ = Λ_bd *
            ((D.ω * D.ε₀ / 2) * ∫ r in D.Ω_NL, D.eps1_min r * vNormSq (D.E1 r)) *
            ((D.ω * D.ε₀) * ∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r)) := by
            rw [h_const_sq]; ring
      _ ≤ Λ_bd * Pa1 * Pa2 := by
            have h1' := mul_le_mul_of_nonneg_left (shgPabs1_ge_integral D) hΛ
            exact mul_le_mul h1' (shgPabs2_ge_integral D)
              (mul_nonneg (mul_nonneg D.hω.le D.hε₀.le) hI2_nn) (mul_nonneg hΛ hPa1_nn)
  refine ⟨hP12_sq, ?_⟩
  by_cases hPin0 : D.P_in = 0
  · have hP12_zero : P12 = 0 := by linarith [D.h_poynting1, D.hP_rad1, hPa1_nn, D.hP_TPA1]
    have hPrad2_zero : D.P_rad2 = 0 := by linarith [hMR, hPa2_nn, D.hP_rad2]
    rw [hPin0, hPrad2_zero, mul_zero]
  · have hPin_pos : 0 < D.P_in := lt_of_le_of_ne D.hP_in (Ne.symm hPin0)
    by_cases hΛ0 : Λ_bd = 0
    · rw [hΛ0, zero_mul, zero_mul] at hP12_sq
      have hP12_zero : P12 = 0 := sq_eq_zero_iff.mp (le_antisymm hP12_sq (sq_nonneg _))
      have hPrad2_zero : D.P_rad2 = 0 := by linarith [hMR, hPa2_nn, D.hP_rad2]
      rw [hΛ0, etaCeiling_zero, zero_mul, hPrad2_zero]
    · have hΛ_pos : 0 < Λ_bd := lt_of_le_of_ne hΛ (Ne.symm hΛ0)
      set x := P12 / D.P_in
      set y := D.P_rad2 / D.P_in
      have hx0 : 0 ≤ x := div_nonneg hP12_nn hPin_pos.le
      have hx1 : x ≤ 1 := by
        rw [div_le_one hPin_pos]
        linarith [D.h_poynting1, D.hP_rad1, hPa1_nn, D.hP_TPA1]
      have hy0 : 0 ≤ y := div_nonneg D.hP_rad2 hPin_pos.le
      have hPa1_le : Pa1 ≤ D.P_in - P12 := by linarith [D.h_poynting1, D.hP_rad1, D.hP_TPA1]
      have hPa2_eq : Pa2 = P12 - D.P_rad2 := by linarith [hMR]
      have hxy : x ^ 2 ≤ Λ_bd * (1 - x) * (x - y) := by
        have hmul : P12 ^ 2 ≤ Λ_bd * (D.P_in - P12) * (P12 - D.P_rad2) := by
          calc P12 ^ 2 ≤ Λ_bd * Pa1 * Pa2 := hP12_sq
            _ = Λ_bd * Pa1 * (P12 - D.P_rad2) := by rw [hPa2_eq]
            _ ≤ Λ_bd * (D.P_in - P12) * (P12 - D.P_rad2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hPa1_le hΛ) (by linarith [hPa2_nn, hPa2_eq])
        have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg D.P_in)
        have hlhs : P12 ^ 2 / D.P_in ^ 2 = x ^ 2 := by rw [div_pow]
        have hrhs : Λ_bd * (D.P_in - P12) * (P12 - D.P_rad2) / D.P_in ^ 2 =
            Λ_bd * (1 - x) * (x - y) := by
          simp only [x, y]; field_simp [hPin_pos.ne']
        linarith
      have hopt := (quadratic_conversion_opt hΛ_pos hx0 hx1 hy0 hxy).2
      have hfin := mul_le_mul_of_nonneg_right hopt hPin_pos.le
      rwa [show y * D.P_in = D.P_rad2 from div_mul_cancel₀ _ hPin_pos.ne'] at hfin

/-! ## 3. Law 1C: Cardano Depressed Cubic, Participation-Volume Ceiling, & Multiplicative Floor -/

/-- Existence and uniqueness of `u*(D) ∈ (0, 1)` solving `D u³ + 2 u - 2 = 0` for `D > 0`
(directly proved in Lean via IVT and strict monotonicity, without external postulates). -/
theorem law1C_cardano_unique {D : ℝ} (hD : 0 < D) :
    ∃! u : ℝ, IsCardanoRoot D u := by
  let p : ℝ → ℝ := fun u => D * u ^ 3 + 2 * u - 2
  have hp_cont : ContinuousOn p (Set.Icc 0 1) := by fun_prop
  have hp0 : p 0 = -2 := by simp [p]
  have hp1 : p 1 = D := by simp [p]
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (p 0) (p 1) := by rw [hp0, hp1]; constructor <;> linarith
  obtain ⟨u, hu_mem, hpu⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hp_cont hzero_mem
  have hu_pos : 0 < u := by
    by_contra h
    have hu0 : u = 0 := le_antisymm (not_lt.mp h) hu_mem.1
    rw [hu0, hp0] at hpu; norm_num at hpu
  have hu_lt : u < 1 := by
    by_contra h
    have hu1 : u = 1 := le_antisymm hu_mem.2 (not_lt.mp h)
    rw [hu1, hp1] at hpu; linarith
  refine ⟨u, ⟨hu_pos, hu_lt, hpu⟩, ?_⟩
  intro v ⟨hv_pos, _, hpv⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict : p v < p u := by
      simp only [p]
      have hcube : v ^ 3 < u ^ 3 := pow_lt_pow_left₀ hlt hv_pos.le (by norm_num)
      nlinarith
    linarith
  · have hstrict : p u < p v := by
      simp only [p]
      have hcube : u ^ 3 < v ^ 3 := pow_lt_pow_left₀ hgt hu_pos.le (by norm_num)
      nlinarith
    linarith

/-- Core Law 1C scalar Cardano optimization & multiplicative inefficiency floor
(pure algebra: `2 (1 - u*) u² (g(u*) - g(u)) = (2 (1 - u*) u + u*) (u - u*)² ≥ 0`). -/
lemma law1C_scalar_opt {D u_star x y : ℝ} (hD : 0 < D)
    (hroot : IsCardanoRoot D u_star)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hyx : y ≤ x)
    (hineq : x ^ 2 ≤ D * (1 - x) ^ 2 * (x - y)) :
    x < 1 ∧
      y ≤ etaMaxCardano u_star ∧
      etaMaxCardano u_star < 1 ∧
      3 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * y ^ ((2 / 3 : ℝ)) * D ^ (-(1 / 3 : ℝ)) ≤ 1 - y := by
  obtain ⟨hu_pos, hu_lt, hcubic⟩ := hroot
  have hxlt : x < 1 := by
    by_contra h
    have hxeq : x = 1 := le_antisymm hx1 (not_lt.mp h)
    rw [hxeq] at hineq; norm_num at hineq
  set u := 1 - x
  have hu_pos' : 0 < u := by linarith
  have hD_eq : D = 2 * (1 - u_star) / u_star ^ 3 := by
    have h1 : D * u_star ^ 3 = 2 * (1 - u_star) := by linarith
    field_simp [hu_pos.ne']; linarith
  have hcard : y ≤ etaMaxCardano u_star := by
    have h1 : y * (D * u ^ 2) ≤ (1 - u) * (D * u ^ 2) - (1 - u) ^ 2 := by
      have hx_eq : x = 1 - u := by simp [u]
      rw [hx_eq] at hineq
      nlinarith
    have hden_pos : 0 < 2 * (1 - u_star) * u ^ 2 := by positivity [show 0 < 1 - u_star by linarith]
    have h_alg :
        2 * (1 - u_star) * u ^ 2 * (etaMaxCardano u_star - (1 - u)) +
          u_star ^ 3 * (1 - u) ^ 2 =
        (2 * (1 - u_star) * u + u_star) * (u - u_star) ^ 2 := by
      unfold etaMaxCardano; ring
    have hmul_u3 : 0 ≤ (etaMaxCardano u_star - y) * (D * u ^ 2) * u_star ^ 3 := by
      have hDu3 : D * u ^ 2 * u_star ^ 3 = 2 * (1 - u_star) * u ^ 2 := by
        rw [hD_eq]; field_simp [hu_pos.ne']
      have hstep : (etaMaxCardano u_star - y) * (D * u ^ 2) * u_star ^ 3 ≥
          2 * (1 - u_star) * u ^ 2 * (etaMaxCardano u_star - (1 - u)) +
            u_star ^ 3 * (1 - u) ^ 2 := by
        have h1' := mul_le_mul_of_nonneg_right h1 (pow_nonneg hu_pos.le 3)
        have hlhs : (etaMaxCardano u_star - y) * (D * u ^ 2) * u_star ^ 3 =
            etaMaxCardano u_star * (D * u ^ 2 * u_star ^ 3) - y * (D * u ^ 2) * u_star ^ 3 := by ring
        have hrhs : ((1 - u) * (D * u ^ 2) - (1 - u) ^ 2) * u_star ^ 3 =
            (1 - u) * (D * u ^ 2 * u_star ^ 3) - u_star ^ 3 * (1 - u) ^ 2 := by ring
        rw [hlhs, hDu3]; rw [hrhs, hDu3] at h1'; linarith
      rw [h_alg] at hstep
      have hfac : 0 ≤ (2 * (1 - u_star) * u + u_star) * (u - u_star) ^ 2 :=
        mul_nonneg (by nlinarith) (sq_nonneg _)
      linarith
    have hpos_fac : 0 < D * u ^ 2 * u_star ^ 3 := by positivity
    have hdiff : 0 ≤ etaMaxCardano u_star - y := by
      have hrew : (etaMaxCardano u_star - y) * (D * u ^ 2 * u_star ^ 3) =
          (etaMaxCardano u_star - y) * (D * u ^ 2) * u_star ^ 3 := by ring
      exact nonneg_of_mul_nonneg_left (hrew.symm ▸ hmul_u3) hpos_fac
    linarith
  have hlt1 : etaMaxCardano u_star < 1 := by
    unfold etaMaxCardano; nlinarith
  -- Universal multiplicative inefficiency floor via 3-term AM–GM
  have hmult : 3 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * y ^ ((2 / 3 : ℝ)) * D ^ (-(1 / 3 : ℝ)) ≤ 1 - y := by
    have hxy_lb : x ^ 2 / (D * u ^ 2) ≤ x - y := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h1my : u / 2 + u / 2 + x ^ 2 / (D * u ^ 2) ≤ 1 - y := by
      simp only [u]; linarith
    have hamgm := three_term_am_gm (by positivity : 0 ≤ u / 2)
      (by positivity : 0 ≤ u / 2) (by positivity : 0 ≤ x ^ 2 / (D * u ^ 2))
    have hprod : (u / 2) * (u / 2) * (x ^ 2 / (D * u ^ 2)) = x ^ 2 / (4 * D) := by
      field_simp [hu_pos'.ne', hD.ne']; ring
    rw [hprod] at hamgm
    have hpow_le : (y ^ 2 / (4 * D)) ^ ((1 / 3 : ℝ)) ≤ (x ^ 2 / (4 * D)) ^ ((1 / 3 : ℝ)) := by
      apply Real.rpow_le_rpow (by positivity)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hy0 hyx 2) (by positivity)
      norm_num
    have hrpow_id : (y ^ 2 / (4 * D)) ^ ((1 / 3 : ℝ)) =
        (2 : ℝ) ^ (-(2 / 3 : ℝ)) * y ^ ((2 / 3 : ℝ)) * D ^ (-(1 / 3 : ℝ)) := by
      rw [Real.div_rpow (sq_nonneg y) (by positivity),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hD.le,
        show y ^ 2 = y ^ ((2 : ℝ)) from (Real.rpow_natCast y 2).symm,
        ← Real.rpow_mul hy0,
        show (2 : ℝ) * (1 / 3 : ℝ) = (2 / 3 : ℝ) by norm_num,
        show (4 : ℝ) = (2 : ℝ) ^ ((2 : ℝ)) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) * (1 / 3 : ℝ) = (2 / 3 : ℝ) by norm_num,
        div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg hD.le]
      ring
    linarith [mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 3)]
  exact ⟨hxlt, hcard, hlt1, hmult⟩

/-- Theorem 1 (1C): Finite-power participation-volume strong-depletion Cardano ceiling (Eq. (11))
and universal multiplicative inefficiency floor (Eq. (12)), with Cardano root existence and
uniqueness proved directly. -/
theorem law1C_participation_volume_ceiling (D : SHGMaxwellData)
    (𝒟 : ℝ) (h𝒟 : 0 < 𝒟) (hPin_pos : 0 < D.P_in)
    (h_mass_pos : 0 < ∫ r in D.Ω_NL, D.eps1_min r * vNormSq (D.E1 r))
    (h_l4_pos : 0 < ∫ r in D.Ω_NL, D.eps1_min r ^ 2 * vNormSq (D.E1 r) ^ 2)
    (h_int_l4 : IntegrableOn (fun r => D.eps1_min r ^ 2 * vNormSq (D.E1 r) ^ 2) D.Ω_NL)
    (h_int_prod : IntegrableOn
      (fun r => D.eps1_min r * vNormSq (D.E1 r) *
        (Real.sqrt (D.eps2_min r) * vNorm (D.E2 r))) D.Ω_NL)
    (h_mat : ∀ r ∈ D.Ω_NL,
      chi2SHGNorm (D.chi2_fwd r) ^ 2 ≤
        (𝒟 * D.ω * D.ε₀ * shgVeff1 D.Ω_NL D.eps1_min D.E1 / D.P_in) *
          D.eps1_min r ^ 2 * D.eps2_min r) :
    shgP1to2 D.ω D.ε₀ D.Ω_NL D.chi2_rev D.E1 D.E2 ^ 2 ≤
        (𝒟 / D.P_in) * shgPabs1 D.ω D.ε₀ D.Ω D.eps1_im D.E1 ^ 2 *
          shgPabs2 D.ω D.ε₀ D.Ω D.eps2_im D.E2 ∧
      (∃! u_star : ℝ, IsCardanoRoot 𝒟 u_star) ∧
      (∀ u_star : ℝ, IsCardanoRoot 𝒟 u_star →
        D.P_rad2 / D.P_in ≤ etaMaxCardano u_star ∧ etaMaxCardano u_star < 1) ∧
      3 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (D.P_rad2 / D.P_in) ^ ((2 / 3 : ℝ)) *
          𝒟 ^ (-(1 / 3 : ℝ)) ≤ 1 - D.P_rad2 / D.P_in := by
  set P12 := shgP1to2 D.ω D.ε₀ D.Ω_NL D.chi2_rev D.E1 D.E2
  set Pa1 := shgPabs1 D.ω D.ε₀ D.Ω D.eps1_im D.E1
  set Pa2 := shgPabs2 D.ω D.ε₀ D.Ω D.eps2_im D.E2
  set Veff := shgVeff1 D.Ω_NL D.eps1_min D.E1
  have hVeff_pos : 0 < Veff := div_pos (sq_pos_of_pos h_mass_pos) h_l4_pos
  have hMR : D.P_rad2 + Pa2 = P12 := by rw [D.h_poynting2, law1_manley_rowe D]
  have hPa1_nn : 0 ≤ Pa1 := shgPabs1_nonneg D
  have hPa2_nn : 0 ≤ Pa2 := shgPabs2_nonneg D
  have hP12_nn : 0 ≤ P12 := by linarith [D.hP_rad2]
  have hP12_sq : P12 ^ 2 ≤ (𝒟 / D.P_in) * Pa1 ^ 2 * Pa2 := by
    have h_abs := shgP1to2_abs_le_integral D
    rw [abs_of_nonneg hP12_nn] at h_abs
    set C : ℝ := 𝒟 * D.ω * D.ε₀ * Veff / D.P_in
    have hC_pos : 0 < C := by positivity [D.hω, D.hε₀]
    set f : Space3 → ℝ := fun r => D.eps1_min r * vNormSq (D.E1 r)
    set g : Space3 → ℝ := fun r => Real.sqrt (D.eps2_min r) * vNorm (D.E2 r)
    have hpoint : ∀ r ∈ D.Ω_NL,
        chi2SHGNorm (D.chi2_fwd r) * vNormSq (D.E1 r) * vNorm (D.E2 r) ≤
          Real.sqrt C * (f r * g r) := by
      intro r hr
      have he1 : 0 ≤ D.eps1_min r := D.h_eps1.1 r (D.hΩ_sub hr)
      have he2 : 0 ≤ D.eps2_min r := D.h_eps2.1 r (D.hΩ_sub hr)
      have hsq : chi2SHGNorm (D.chi2_fwd r) ≤
          Real.sqrt C * D.eps1_min r * Real.sqrt (D.eps2_min r) := by
        have hrew : Real.sqrt C * D.eps1_min r * Real.sqrt (D.eps2_min r) =
            Real.sqrt (C * D.eps1_min r ^ 2 * D.eps2_min r) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_pos.le, Real.sqrt_sq he1]
        rw [hrew]
        calc chi2SHGNorm (D.chi2_fwd r)
            = Real.sqrt (chi2SHGNorm (D.chi2_fwd r) ^ 2) :=
                (Real.sqrt_sq (chi2SHGNorm_nonneg _)).symm
          _ ≤ Real.sqrt (C * D.eps1_min r ^ 2 * D.eps2_min r) :=
                Real.sqrt_le_sqrt (h_mat r hr)
      calc chi2SHGNorm (D.chi2_fwd r) * vNormSq (D.E1 r) * vNorm (D.E2 r)
          = chi2SHGNorm (D.chi2_fwd r) * (vNormSq (D.E1 r) * vNorm (D.E2 r)) := by ring
        _ ≤ (Real.sqrt C * D.eps1_min r * Real.sqrt (D.eps2_min r)) *
              (vNormSq (D.E1 r) * vNorm (D.E2 r)) :=
              mul_le_mul_of_nonneg_right hsq (mul_nonneg (vNormSq_nonneg _) (vNorm_nonneg _))
        _ = Real.sqrt C * (f r * g r) := by simp only [f, g]; ring
    have hint_le :
        ∫ r in D.Ω_NL, chi2SHGNorm (D.chi2_fwd r) * vNormSq (D.E1 r) * vNorm (D.E2 r) ≤
          Real.sqrt C * ∫ r in D.Ω_NL, f r * g r := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on D.h_int_nl_bound (h_int_prod.const_mul _) D.hΩ_NL_meas hpoint
    have hf2 : Integrable (fun r => f r ^ 2) (volume.restrict D.Ω_NL) := by
      refine h_int_l4.congr ?_
      filter_upwards [ae_restrict_mem D.hΩ_NL_meas] with r _
      simp only [f, mul_pow]
    have hg2 : Integrable (fun r => g r ^ 2) (volume.restrict D.Ω_NL) := by
      refine D.h_int_eps2_norm.congr ?_
      filter_upwards [ae_restrict_mem D.hΩ_NL_meas] with r hr
      simp only [g, mul_pow, Real.sq_sqrt (D.h_eps2.1 r (D.hΩ_sub hr)), vNorm_sq]
    have hcs := integral_mul_sq_le hf2 hg2 h_int_prod
    have hf2_eq : ∫ r in D.Ω_NL, f r ^ 2 = ∫ r in D.Ω_NL, D.eps1_min r ^ 2 * vNormSq (D.E1 r) ^ 2 := by
      refine setIntegral_congr_fun D.hΩ_NL_meas (fun r _ => by simp only [f, mul_pow])
    have hg2_eq : ∫ r in D.Ω_NL, g r ^ 2 = ∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r) := by
      refine setIntegral_congr_fun D.hΩ_NL_meas (fun r hr => ?_)
      simp only [g, mul_pow, Real.sq_sqrt (D.h_eps2.1 r (D.hΩ_sub hr)), vNorm_sq]
    rw [hf2_eq, hg2_eq] at hcs
    have h1 : P12 ≤ (D.ω * D.ε₀ / 2) * Real.sqrt C * ∫ r in D.Ω_NL, f r * g r := by
      have ht := le_trans h_abs (mul_le_mul_of_nonneg_left hint_le (by positivity [D.hω.le, D.hε₀.le]))
      linarith
    have hsq1 : P12 ^ 2 ≤
        ((D.ω * D.ε₀ / 2) * Real.sqrt C) ^ 2 * (∫ r in D.Ω_NL, f r * g r) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hP12_nn h1 2
    have hVeff_cancel : Veff * ∫ r in D.Ω_NL, D.eps1_min r ^ 2 * vNormSq (D.E1 r) ^ 2 =
        (∫ r in D.Ω_NL, D.eps1_min r * vNormSq (D.E1 r)) ^ 2 :=
      div_mul_cancel₀ _ h_l4_pos.ne'
    have hI2_nn : 0 ≤ ∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r) :=
      setIntegral_nonneg D.hΩ_NL_meas (fun r hr => mul_nonneg (D.h_eps2.1 r (D.hΩ_sub hr)) (vNormSq_nonneg _))
    have hpa1_sq : ((D.ω * D.ε₀ / 2) * ∫ r in D.Ω_NL, D.eps1_min r * vNormSq (D.E1 r)) ^ 2 ≤ Pa1 ^ 2 :=
      pow_le_pow_left₀ (by positivity [D.hω.le, D.hε₀.le, h_mass_pos.le]) (shgPabs1_ge_integral D) 2
    calc P12 ^ 2
        ≤ ((D.ω * D.ε₀ / 2) * Real.sqrt C) ^ 2 *
            ((∫ r in D.Ω_NL, D.eps1_min r ^ 2 * vNormSq (D.E1 r) ^ 2) *
             (∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r))) :=
            le_trans hsq1 (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
      _ = (𝒟 / D.P_in) *
            ((D.ω * D.ε₀ / 2) * ∫ r in D.Ω_NL, D.eps1_min r * vNormSq (D.E1 r)) ^ 2 *
            ((D.ω * D.ε₀) * ∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r)) := by
            rw [mul_pow, Real.sq_sqrt hC_pos.le]
            simp only [C]
            have hmul_eq :
                (D.ω * D.ε₀ / 2) ^ 2 * (𝒟 * D.ω * D.ε₀ * Veff / D.P_in) *
                  ((∫ r in D.Ω_NL, D.eps1_min r ^ 2 * vNormSq (D.E1 r) ^ 2) *
                   (∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r))) =
                (𝒟 / D.P_in) * (D.ω * D.ε₀ / 2) ^ 2 *
                  (Veff * ∫ r in D.Ω_NL, D.eps1_min r ^ 2 * vNormSq (D.E1 r) ^ 2) *
                  ((D.ω * D.ε₀) * ∫ r in D.Ω_NL, D.eps2_min r * vNormSq (D.E2 r)) := by ring
            rw [hmul_eq, hVeff_cancel]
            ring
      _ ≤ (𝒟 / D.P_in) * Pa1 ^ 2 * Pa2 := by
            have h1' := mul_le_mul_of_nonneg_left hpa1_sq (div_nonneg h𝒟.le hPin_pos.le)
            exact mul_le_mul h1' (shgPabs2_ge_integral D)
              (mul_nonneg (mul_nonneg D.hω.le D.hε₀.le) hI2_nn)
              (mul_nonneg (div_nonneg h𝒟.le hPin_pos.le) (sq_nonneg Pa1))
  refine ⟨hP12_sq, ?_⟩
  set x := P12 / D.P_in
  set y := D.P_rad2 / D.P_in
  have hx0 : 0 ≤ x := div_nonneg hP12_nn hPin_pos.le
  have hx1 : x ≤ 1 := by
    rw [div_le_one hPin_pos]; linarith [D.h_poynting1, D.hP_rad1, hPa1_nn, D.hP_TPA1]
  have hy0 : 0 ≤ y := div_nonneg D.hP_rad2 hPin_pos.le
  have hyx : y ≤ x := div_le_div_of_nonneg_right (by linarith [hMR, hPa2_nn]) hPin_pos.le
  have hPa1_le : Pa1 ≤ D.P_in - P12 := by linarith [D.h_poynting1, D.hP_rad1, D.hP_TPA1]
  have hPa2_eq : Pa2 = P12 - D.P_rad2 := by linarith [hMR]
  have hxy : x ^ 2 ≤ 𝒟 * (1 - x) ^ 2 * (x - y) := by
    have hmul : P12 ^ 2 ≤ (𝒟 / D.P_in) * (D.P_in - P12) ^ 2 * (P12 - D.P_rad2) := by
      calc P12 ^ 2 ≤ (𝒟 / D.P_in) * Pa1 ^ 2 * Pa2 := hP12_sq
        _ = (𝒟 / D.P_in) * Pa1 ^ 2 * (P12 - D.P_rad2) := by rw [hPa2_eq]
        _ ≤ (𝒟 / D.P_in) * (D.P_in - P12) ^ 2 * (P12 - D.P_rad2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPa1_nn hPa1_le 2) (by positivity))
              (by linarith [hPa2_nn, hPa2_eq])
    have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg D.P_in)
    have hlhs : P12 ^ 2 / D.P_in ^ 2 = x ^ 2 := by rw [div_pow]
    have hrhs : (𝒟 / D.P_in) * (D.P_in - P12) ^ 2 * (P12 - D.P_rad2) / D.P_in ^ 2 =
        𝒟 * (1 - x) ^ 2 * (x - y) := by
      simp only [x, y]; field_simp [hPin_pos.ne']
    linarith
  obtain ⟨u0, hu0, _⟩ := law1C_cardano_unique h𝒟
  have hmult := (law1C_scalar_opt h𝒟 hu0 hx0 hx1 hy0 hyx hxy).2.2.2
  refine ⟨law1C_cardano_unique h𝒟, fun u_star hroot => ?_, hmult⟩
  have ⟨_, hcard, hlt1, _⟩ := law1C_scalar_opt h𝒟 hroot hx0 hx1 hy0 hyx hxy
  exact ⟨hcard, hlt1⟩

/-! ## 4. Law 1D: Bilinear 3D Quantum Frequency Conversion Ceiling (Eq. (12)) -/

/-- Theorem 1 (1D): Bilinear 3D quantum frequency conversion photon-flux ceiling
`Φ_{rad,c} ≤ ((√(1 + Λ_QFC) - 1) / (√(1 + Λ_QFC) + 1)) Φ_{in,s}`. -/
theorem law1D_qfc_ceiling (Q : QFCMaxwellData)
    (Λ_QFC : ℝ) (hΛ : 0 ≤ Λ_QFC)
    (h_int_prod : IntegrableOn
      (fun r => Real.sqrt (Q.eps_s_min r) * vNorm (Q.E_s r) *
        (Real.sqrt (Q.eps_c_min r) * vNorm (Q.E_c r))) Q.Ω_NL)
    (h_mat : ∀ r ∈ Q.Ω_NL,
      matOpNorm (Q.G_p r) ^ 2 ≤ Λ_QFC * Q.eps_s_min r * Q.eps_c_min r) :
    Q.Φ_rad_c ≤ etaCeiling Λ_QFC * Q.Φ_in_s := by
  set c0 := Q.ε₀ / (2 * Q.ℏ)
  have hc0 : 0 < c0 := by positivity [Q.hε₀, Q.hℏ]
  set Φ_sc := -(c0 * (∫ r in Q.Ω_NL, matBilinForm (Q.G_p r) (Q.E_c r) (Q.E_s r)).im)
  set Φ_abs_s := c0 * ∫ r in Q.Ω, (matQuadForm (Q.eps_s_im r) (Q.E_s r)).re
  set Φ_abs_c := c0 * ∫ r in Q.Ω, (matQuadForm (Q.eps_c_im r) (Q.E_c r)).re
  have h_abs_s_lb : c0 * ∫ r in Q.Ω_NL, Q.eps_s_min r * vNormSq (Q.E_s r) ≤ Φ_abs_s := by
    apply mul_le_mul_of_nonneg_left _ hc0.le
    have h1 : ∫ r in Q.Ω_NL, Q.eps_s_min r * vNormSq (Q.E_s r) ≤
        ∫ r in Q.Ω_NL, (matQuadForm (Q.eps_s_im r) (Q.E_s r)).re :=
      setIntegral_mono_on Q.h_int_s_min (Q.h_int_s.mono_set Q.hΩ_sub) Q.hΩ_NL_meas
        (fun r hr => Q.h_eps_s.2 r (Q.hΩ_sub hr) (Q.E_s r))
    have h2 : ∫ r in Q.Ω_NL, (matQuadForm (Q.eps_s_im r) (Q.E_s r)).re ≤
        ∫ r in Q.Ω, (matQuadForm (Q.eps_s_im r) (Q.E_s r)).re := by
      refine setIntegral_mono_set Q.h_int_s ?_ (Filter.Eventually.of_forall (fun r hr => Q.hΩ_sub hr))
      filter_upwards [ae_restrict_mem Q.hΩ_meas] with r hr
      exact le_trans (mul_nonneg (Q.h_eps_s.1 r hr) (vNormSq_nonneg _)) (Q.h_eps_s.2 r hr (Q.E_s r))
    exact le_trans h1 h2
  have h_abs_c_lb : c0 * ∫ r in Q.Ω_NL, Q.eps_c_min r * vNormSq (Q.E_c r) ≤ Φ_abs_c := by
    apply mul_le_mul_of_nonneg_left _ hc0.le
    have h1 : ∫ r in Q.Ω_NL, Q.eps_c_min r * vNormSq (Q.E_c r) ≤
        ∫ r in Q.Ω_NL, (matQuadForm (Q.eps_c_im r) (Q.E_c r)).re :=
      setIntegral_mono_on Q.h_int_c_min (Q.h_int_c.mono_set Q.hΩ_sub) Q.hΩ_NL_meas
        (fun r hr => Q.h_eps_c.2 r (Q.hΩ_sub hr) (Q.E_c r))
    have h2 : ∫ r in Q.Ω_NL, (matQuadForm (Q.eps_c_im r) (Q.E_c r)).re ≤
        ∫ r in Q.Ω, (matQuadForm (Q.eps_c_im r) (Q.E_c r)).re := by
      refine setIntegral_mono_set Q.h_int_c ?_ (Filter.Eventually.of_forall (fun r hr => Q.hΩ_sub hr))
      filter_upwards [ae_restrict_mem Q.hΩ_meas] with r hr
      exact le_trans (mul_nonneg (Q.h_eps_c.1 r hr) (vNormSq_nonneg _)) (Q.h_eps_c.2 r hr (Q.E_c r))
    exact le_trans h1 h2
  have hIs_nn : 0 ≤ ∫ r in Q.Ω_NL, Q.eps_s_min r * vNormSq (Q.E_s r) :=
    setIntegral_nonneg Q.hΩ_NL_meas (fun r hr => mul_nonneg (Q.h_eps_s.1 r (Q.hΩ_sub hr)) (vNormSq_nonneg _))
  have hIc_nn : 0 ≤ ∫ r in Q.Ω_NL, Q.eps_c_min r * vNormSq (Q.E_c r) :=
    setIntegral_nonneg Q.hΩ_NL_meas (fun r hr => mul_nonneg (Q.h_eps_c.1 r (Q.hΩ_sub hr)) (vNormSq_nonneg _))
  have hAbs_s_nn : 0 ≤ Φ_abs_s := le_trans (mul_nonneg hc0.le hIs_nn) h_abs_s_lb
  have hAbs_c_nn : 0 ≤ Φ_abs_c := le_trans (mul_nonneg hc0.le hIc_nn) h_abs_c_lb
  have hBal_s : Q.Φ_in_s = Q.Φ_rad_s + Φ_abs_s + Φ_sc := by
    simpa [c0, Φ_sc, Φ_abs_s] using Q.h_bal_s
  have hBal_c : Q.Φ_rad_c + Φ_abs_c = Φ_sc := by
    simpa [c0, Φ_sc, Φ_abs_c] using Q.h_bal_c
  have hΦ_sc_nn : 0 ≤ Φ_sc := by linarith [Q.hΦ_rad_c]
  have hΦ_sq : Φ_sc ^ 2 ≤ Λ_QFC * Φ_abs_s * Φ_abs_c := by
    have h_abs : Φ_sc ≤ c0 * ∫ r in Q.Ω_NL, matOpNorm (Q.G_p r) * vNorm (Q.E_s r) * vNorm (Q.E_c r) := by
      have h1 : Φ_sc ≤ |Φ_sc| := le_abs_self _
      have h2 : |Φ_sc| ≤ c0 * ‖∫ r in Q.Ω_NL, matBilinForm (Q.G_p r) (Q.E_c r) (Q.E_s r)‖ := by
        simp only [Φ_sc, abs_neg, abs_mul, abs_of_pos hc0]
        exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hc0.le
      have h3 : ‖∫ r in Q.Ω_NL, matBilinForm (Q.G_p r) (Q.E_c r) (Q.E_s r)‖ ≤
          ∫ r in Q.Ω_NL, matOpNorm (Q.G_p r) * vNorm (Q.E_s r) * vNorm (Q.E_c r) := by
        refine le_trans (norm_integral_le_integral_norm _)
          (setIntegral_mono_on Q.h_int_cross.norm Q.h_int_cross_bound Q.hΩ_NL_meas ?_)
        intro r _
        have hb := matBilinForm_le_opNorm (Q.G_p r) (Q.E_c r) (Q.E_s r)
        linarith
      exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left h3 hc0.le)
    set f : Space3 → ℝ := fun r => Real.sqrt (Q.eps_s_min r) * vNorm (Q.E_s r)
    set g : Space3 → ℝ := fun r => Real.sqrt (Q.eps_c_min r) * vNorm (Q.E_c r)
    have hpoint : ∀ r ∈ Q.Ω_NL,
        matOpNorm (Q.G_p r) * vNorm (Q.E_s r) * vNorm (Q.E_c r) ≤
          Real.sqrt Λ_QFC * (f r * g r) := by
      intro r hr
      have hs : 0 ≤ Q.eps_s_min r := Q.h_eps_s.1 r (Q.hΩ_sub hr)
      have hc : 0 ≤ Q.eps_c_min r := Q.h_eps_c.1 r (Q.hΩ_sub hr)
      have hsq : matOpNorm (Q.G_p r) ≤
          Real.sqrt Λ_QFC * Real.sqrt (Q.eps_s_min r) * Real.sqrt (Q.eps_c_min r) := by
        rw [← Real.sqrt_mul hΛ, ← Real.sqrt_mul (mul_nonneg hΛ hs)]
        calc matOpNorm (Q.G_p r)
            = Real.sqrt (matOpNorm (Q.G_p r) ^ 2) := (Real.sqrt_sq (matOpNorm_nonneg _)).symm
          _ ≤ Real.sqrt (Λ_QFC * Q.eps_s_min r * Q.eps_c_min r) := Real.sqrt_le_sqrt (h_mat r hr)
      calc matOpNorm (Q.G_p r) * vNorm (Q.E_s r) * vNorm (Q.E_c r)
          = matOpNorm (Q.G_p r) * (vNorm (Q.E_s r) * vNorm (Q.E_c r)) := by ring
        _ ≤ (Real.sqrt Λ_QFC * Real.sqrt (Q.eps_s_min r) * Real.sqrt (Q.eps_c_min r)) *
              (vNorm (Q.E_s r) * vNorm (Q.E_c r)) :=
              mul_le_mul_of_nonneg_right hsq (mul_nonneg (vNorm_nonneg _) (vNorm_nonneg _))
        _ = Real.sqrt Λ_QFC * (f r * g r) := by simp only [f, g]; ring
    have hint_le :
        ∫ r in Q.Ω_NL, matOpNorm (Q.G_p r) * vNorm (Q.E_s r) * vNorm (Q.E_c r) ≤
          Real.sqrt Λ_QFC * ∫ r in Q.Ω_NL, f r * g r := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on Q.h_int_cross_bound (h_int_prod.const_mul _) Q.hΩ_NL_meas hpoint
    have hf2 : Integrable (fun r => f r ^ 2) (volume.restrict Q.Ω_NL) := by
      refine Q.h_int_s_min.congr ?_
      filter_upwards [ae_restrict_mem Q.hΩ_NL_meas] with r hr
      simp only [f, mul_pow, Real.sq_sqrt (Q.h_eps_s.1 r (Q.hΩ_sub hr)), vNorm_sq]
    have hg2 : Integrable (fun r => g r ^ 2) (volume.restrict Q.Ω_NL) := by
      refine Q.h_int_c_min.congr ?_
      filter_upwards [ae_restrict_mem Q.hΩ_NL_meas] with r hr
      simp only [g, mul_pow, Real.sq_sqrt (Q.h_eps_c.1 r (Q.hΩ_sub hr)), vNorm_sq]
    have hcs := integral_mul_sq_le hf2 hg2 h_int_prod
    have hf2_eq : ∫ r in Q.Ω_NL, f r ^ 2 = ∫ r in Q.Ω_NL, Q.eps_s_min r * vNormSq (Q.E_s r) := by
      refine setIntegral_congr_fun Q.hΩ_NL_meas (fun r hr => ?_)
      simp only [f, mul_pow, Real.sq_sqrt (Q.h_eps_s.1 r (Q.hΩ_sub hr)), vNorm_sq]
    have hg2_eq : ∫ r in Q.Ω_NL, g r ^ 2 = ∫ r in Q.Ω_NL, Q.eps_c_min r * vNormSq (Q.E_c r) := by
      refine setIntegral_congr_fun Q.hΩ_NL_meas (fun r hr => ?_)
      simp only [g, mul_pow, Real.sq_sqrt (Q.h_eps_c.1 r (Q.hΩ_sub hr)), vNorm_sq]
    rw [hf2_eq, hg2_eq] at hcs
    have h1 : Φ_sc ≤ (c0 * Real.sqrt Λ_QFC) * ∫ r in Q.Ω_NL, f r * g r := by
      have ht := le_trans h_abs (mul_le_mul_of_nonneg_left hint_le hc0.le)
      linarith
    have hsq1 : Φ_sc ^ 2 ≤ (c0 * Real.sqrt Λ_QFC) ^ 2 * (∫ r in Q.Ω_NL, f r * g r) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hΦ_sc_nn h1 2
    calc Φ_sc ^ 2
        ≤ (c0 * Real.sqrt Λ_QFC) ^ 2 *
            ((∫ r in Q.Ω_NL, Q.eps_s_min r * vNormSq (Q.E_s r)) *
             (∫ r in Q.Ω_NL, Q.eps_c_min r * vNormSq (Q.E_c r))) :=
            le_trans hsq1 (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
      _ = Λ_QFC * (c0 * ∫ r in Q.Ω_NL, Q.eps_s_min r * vNormSq (Q.E_s r)) *
            (c0 * ∫ r in Q.Ω_NL, Q.eps_c_min r * vNormSq (Q.E_c r)) := by
            rw [mul_pow, Real.sq_sqrt hΛ]; ring
      _ ≤ Λ_QFC * Φ_abs_s * Φ_abs_c :=
            mul_le_mul (mul_le_mul_of_nonneg_left h_abs_s_lb hΛ) h_abs_c_lb
              (mul_nonneg hc0.le hIc_nn) (mul_nonneg hΛ hAbs_s_nn)
  by_cases hΦ0 : Q.Φ_in_s = 0
  · have hsc0 : Φ_sc = 0 := by linarith [hBal_s, Q.hΦ_rad_s, hAbs_s_nn]
    have hrc0 : Q.Φ_rad_c = 0 := by linarith [hBal_c, hAbs_c_nn, Q.hΦ_rad_c]
    rw [hΦ0, hrc0, mul_zero]
  · have hΦ_pos : 0 < Q.Φ_in_s := lt_of_le_of_ne Q.hΦ_in_s (Ne.symm hΦ0)
    by_cases hΛ0 : Λ_QFC = 0
    · rw [hΛ0, zero_mul, zero_mul] at hΦ_sq
      have hsc0 : Φ_sc = 0 := sq_eq_zero_iff.mp (le_antisymm hΦ_sq (sq_nonneg _))
      have hrc0 : Q.Φ_rad_c = 0 := by linarith [hBal_c, hAbs_c_nn, Q.hΦ_rad_c]
      rw [hΛ0, etaCeiling_zero, zero_mul, hrc0]
    · have hΛ_pos : 0 < Λ_QFC := lt_of_le_of_ne hΛ (Ne.symm hΛ0)
      set x := Φ_sc / Q.Φ_in_s
      set y := Q.Φ_rad_c / Q.Φ_in_s
      have hx0 : 0 ≤ x := div_nonneg hΦ_sc_nn hΦ_pos.le
      have hx1 : x ≤ 1 := by rw [div_le_one hΦ_pos]; linarith [hBal_s, Q.hΦ_rad_s, hAbs_s_nn]
      have hy0 : 0 ≤ y := div_nonneg Q.hΦ_rad_c hΦ_pos.le
      have hxy : x ^ 2 ≤ Λ_QFC * (1 - x) * (x - y) := by
        have hmul : Φ_sc ^ 2 ≤ Λ_QFC * (Q.Φ_in_s - Φ_sc) * (Φ_sc - Q.Φ_rad_c) := by
          calc Φ_sc ^ 2 ≤ Λ_QFC * Φ_abs_s * Φ_abs_c := hΦ_sq
            _ = Λ_QFC * Φ_abs_s * (Φ_sc - Q.Φ_rad_c) := by rw [show Φ_abs_c = Φ_sc - Q.Φ_rad_c by linarith]
            _ ≤ Λ_QFC * (Q.Φ_in_s - Φ_sc) * (Φ_sc - Q.Φ_rad_c) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (by linarith [hBal_s, Q.hΦ_rad_s]) hΛ)
                  (by linarith [hAbs_c_nn, hBal_c])
        have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg Q.Φ_in_s)
        have hlhs : Φ_sc ^ 2 / Q.Φ_in_s ^ 2 = x ^ 2 := by rw [div_pow]
        have hrhs : Λ_QFC * (Q.Φ_in_s - Φ_sc) * (Φ_sc - Q.Φ_rad_c) / Q.Φ_in_s ^ 2 =
            Λ_QFC * (1 - x) * (x - y) := by
          simp only [x, y]; field_simp [hΦ_pos.ne']
        linarith
      have hopt := (quadratic_conversion_opt hΛ_pos hx0 hx1 hy0 hxy).2
      have hfin := mul_le_mul_of_nonneg_right hopt hΦ_pos.le
      rwa [show y * Q.Φ_in_s = Q.Φ_rad_c from div_mul_cancel₀ _ hΦ_pos.ne'] at hfin

/-! ## 5. Law 1E: Single-Mode Cavity Saturation, Exterior Strictness, and Multi-Constraint Tightening -/

/-- Exact power balance of the doubly resonant SHG cavity equations (Eqs. (16)–(17)). -/
lemma shg_cavity_power_identities (C : DoublyResonantSHGCavity) :
    let P_in := Complex.normSq C.s_in
    let P_rad1 := Complex.normSq ((Real.sqrt (2 * C.κ_e1) : ℂ) * C.a1 - C.s_in)
    let P_abs1 := 2 * C.κ_i1 * Complex.normSq C.a1
    let P_TPA1 := 2 * C.γ_TPA * Complex.normSq C.a1 ^ 2
    let P_abs2 := 4 * C.κ_i2 * Complex.normSq C.a2
    let P_rad2 := 4 * C.κ_e2 * Complex.normSq C.a2
    let P_1to2 := 4 * C.g ^ 2 * Complex.normSq C.a1 ^ 2 / (C.κ_i2 + C.κ_e2)
    P_abs2 + P_rad2 = P_1to2 ∧ P_in = P_rad1 + P_abs1 + P_TPA1 + P_1to2 := by
  dsimp only
  have hden_pos : 0 < C.κ_i2 + C.κ_e2 := by linarith [C.hκ_i2, C.hκ_e2]
  have ha2_eq : C.a2 = ((C.g / (C.κ_i2 + C.κ_e2) : ℝ) : ℂ) * C.a1 ^ 2 := by
    have h2 : (((C.κ_i2 + C.κ_e2 : ℝ) : ℂ)) * C.a2 = (C.g : ℂ) * C.a1 ^ 2 := by
      linear_combination -C.h_eq2
    have hne : (((C.κ_i2 + C.κ_e2 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hden_pos.ne'
    apply mul_left_cancel₀ hne
    rw [h2, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hden_pos.ne']
  have hna2 : Complex.normSq C.a2 = C.g ^ 2 * Complex.normSq C.a1 ^ 2 / (C.κ_i2 + C.κ_e2) ^ 2 := by
    rw [ha2_eq, map_mul, Complex.normSq_ofReal, map_pow]
    field_simp [hden_pos.ne']
  have hbal2 : 4 * C.κ_i2 * Complex.normSq C.a2 + 4 * C.κ_e2 * Complex.normSq C.a2 =
      4 * C.g ^ 2 * Complex.normSq C.a1 ^ 2 / (C.κ_i2 + C.κ_e2) := by
    rw [hna2]; field_simp [hden_pos.ne']
  -- From h_eq1: √(2 κ_e1) s_in = (κ_i1 + κ_e1 + γ_TPA |a1|² + 2 g² |a1|² / (κ_i2 + κ_e2)) a1
  set γ_tot : ℝ := C.κ_i1 + C.γ_TPA * Complex.normSq C.a1 +
      2 * C.g ^ 2 * Complex.normSq C.a1 / (C.κ_i2 + C.κ_e2)
  have hsin_eq : (Real.sqrt (2 * C.κ_e1) : ℂ) * C.s_in =
      (((C.κ_e1 + γ_tot : ℝ) : ℂ)) * C.a1 := by
    have h1 : (Real.sqrt (2 * C.κ_e1) : ℂ) * C.s_in =
        (((C.κ_i1 + C.κ_e1 + C.γ_TPA * Complex.normSq C.a1 : ℝ) : ℂ) * C.a1) +
        (2 * C.g : ℂ) * star C.a1 * C.a2 := by
      linear_combination C.h_eq1
    rw [h1, ha2_eq]
    have hprod : star C.a1 * C.a1 ^ 2 = (Complex.normSq C.a1 : ℂ) * C.a1 := by
      rw [sq, ← mul_assoc, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hrew : (2 * C.g : ℂ) * star C.a1 * (((C.g / (C.κ_i2 + C.κ_e2) : ℝ) : ℂ) * C.a1 ^ 2) =
        ((2 * C.g ^ 2 * Complex.normSq C.a1 / (C.κ_i2 + C.κ_e2) : ℝ) : ℂ) * C.a1 := by
      calc (2 * C.g : ℂ) * star C.a1 * (((C.g / (C.κ_i2 + C.κ_e2) : ℝ) : ℂ) * C.a1 ^ 2)
          = (2 * C.g : ℂ) * ((C.g / (C.κ_i2 + C.κ_e2) : ℝ) : ℂ) * (star C.a1 * C.a1 ^ 2) := by ring
        _ = (2 * C.g : ℂ) * ((C.g / (C.κ_i2 + C.κ_e2) : ℝ) : ℂ) * ((Complex.normSq C.a1 : ℂ) * C.a1) := by
            rw [hprod]
        _ = ((2 * C.g ^ 2 * Complex.normSq C.a1 / (C.κ_i2 + C.κ_e2) : ℝ) : ℂ) * C.a1 := by
            push_cast; ring
    rw [hrew]
    simp only [γ_tot]; push_cast; ring
  have hsqrt_pos : 0 < Real.sqrt (2 * C.κ_e1) := Real.sqrt_pos.mpr (by linarith [C.hκ_e1])
  have hsin_solve : C.s_in = (((C.κ_e1 + γ_tot) / Real.sqrt (2 * C.κ_e1) : ℝ) : ℂ) * C.a1 := by
    have hne : (Real.sqrt (2 * C.κ_e1) : ℂ) ≠ 0 := by exact_mod_cast hsqrt_pos.ne'
    apply mul_left_cancel₀ hne
    rw [hsin_eq, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hsqrt_pos.ne']
  have hrefl_eq : (Real.sqrt (2 * C.κ_e1) : ℂ) * C.a1 - C.s_in =
      (((C.κ_e1 - γ_tot) / Real.sqrt (2 * C.κ_e1) : ℝ) : ℂ) * C.a1 := by
    rw [hsin_solve]
    have hsq : Real.sqrt (2 * C.κ_e1) ^ 2 = 2 * C.κ_e1 := Real.sq_sqrt (by linarith [C.hκ_e1])
    have hnum : Real.sqrt (2 * C.κ_e1) - (C.κ_e1 + γ_tot) / Real.sqrt (2 * C.κ_e1) =
        (C.κ_e1 - γ_tot) / Real.sqrt (2 * C.κ_e1) := by
      field_simp [hsqrt_pos.ne']
      nlinarith [hsq]
    calc (Real.sqrt (2 * C.κ_e1) : ℂ) * C.a1 -
          (((C.κ_e1 + γ_tot) / Real.sqrt (2 * C.κ_e1) : ℝ) : ℂ) * C.a1
        = ((Real.sqrt (2 * C.κ_e1) - (C.κ_e1 + γ_tot) / Real.sqrt (2 * C.κ_e1) : ℝ) : ℂ) * C.a1 := by
            push_cast; ring
      _ = (((C.κ_e1 - γ_tot) / Real.sqrt (2 * C.κ_e1) : ℝ) : ℂ) * C.a1 := by rw [hnum]
  have hPin : Complex.normSq C.s_in = (C.κ_e1 + γ_tot) ^ 2 / (2 * C.κ_e1) * Complex.normSq C.a1 := by
    rw [hsin_solve, map_mul, Complex.normSq_ofReal, ← sq, div_pow,
      Real.sq_sqrt (by linarith [C.hκ_e1])]
  have hPrad1 : Complex.normSq ((Real.sqrt (2 * C.κ_e1) : ℂ) * C.a1 - C.s_in) =
      (C.κ_e1 - γ_tot) ^ 2 / (2 * C.κ_e1) * Complex.normSq C.a1 := by
    rw [hrefl_eq, map_mul, Complex.normSq_ofReal, ← sq, div_pow,
      Real.sq_sqrt (by linarith [C.hκ_e1])]
  have hbal1 : Complex.normSq C.s_in =
      Complex.normSq ((Real.sqrt (2 * C.κ_e1) : ℂ) * C.a1 - C.s_in) +
        2 * C.κ_i1 * Complex.normSq C.a1 +
        2 * C.γ_TPA * Complex.normSq C.a1 ^ 2 +
        4 * C.g ^ 2 * Complex.normSq C.a1 ^ 2 / (C.κ_i2 + C.κ_e2) := by
    rw [hPin, hPrad1]
    have hdiff : (C.κ_e1 + γ_tot) ^ 2 / (2 * C.κ_e1) * Complex.normSq C.a1 -
        (C.κ_e1 - γ_tot) ^ 2 / (2 * C.κ_e1) * Complex.normSq C.a1 =
        2 * γ_tot * Complex.normSq C.a1 := by
      field_simp [C.hκ_e1.ne']; ring
    have h2 : 2 * γ_tot * Complex.normSq C.a1 =
        2 * C.κ_i1 * Complex.normSq C.a1 +
        2 * C.γ_TPA * Complex.normSq C.a1 ^ 2 +
        4 * C.g ^ 2 * Complex.normSq C.a1 ^ 2 / (C.κ_i2 + C.κ_e2) := by
      simp only [γ_tot]; ring
    linarith
  exact ⟨hbal2, hbal1⟩

/-- Theorem 1 (1E) — Single-mode cavity exact saturation for Laws 1A, 1B, 1C, and 1D. -/
theorem law1E_cavity_saturation_1A {γ_TPA κ_i2 g a1_sq : ℝ}
    (hγ : 0 < γ_TPA) (hκ : 0 < κ_i2) (hg : 0 < g) (ha : 0 < a1_sq) :
    let Λ_cav := 2 * g ^ 2 / (γ_TPA * κ_i2)
    let κ_e2 := κ_i2 * Real.sqrt (1 + Λ_cav)
    let κ_e1 := γ_TPA * a1_sq + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)
    ∃ C : DoublyResonantSHGCavity,
      C.κ_i1 = 0 ∧ C.κ_i2 = κ_i2 ∧ C.κ_e2 = κ_e2 ∧ C.κ_e1 = κ_e1 ∧
      C.γ_TPA = γ_TPA ∧ C.g = g ∧ Complex.normSq C.a1 = a1_sq ∧
      Complex.normSq ((Real.sqrt (2 * C.κ_e1) : ℂ) * C.a1 - C.s_in) = 0 ∧
      4 * C.κ_e2 * Complex.normSq C.a2 = etaCeiling Λ_cav * Complex.normSq C.s_in := by
  dsimp only
  set Λ_cav := 2 * g ^ 2 / (γ_TPA * κ_i2)
  set s := Real.sqrt (1 + Λ_cav)
  have hΛ_pos : 0 < Λ_cav := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 + Λ_cav := Real.sq_sqrt (by linarith)
  set κ_e2 := κ_i2 * s
  set κ_e1 := γ_TPA * a1_sq + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)
  have hκe1_pos : 0 < κ_e1 := by positivity
  have hκe2_pos : 0 < κ_e2 := mul_pos hκ hs_pos
  set a1 : ℂ := (Real.sqrt a1_sq : ℂ)
  set a2 : ℂ := ((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 ^ 2
  set s_in : ℂ := (Real.sqrt (2 * κ_e1) : ℂ) * a1
  have hna1 : Complex.normSq a1 = a1_sq := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt ha.le]
  have heq2 : -(((κ_i2 + κ_e2 : ℝ) : ℂ) * a2) + (g : ℂ) * a1 ^ 2 = 0 := by
    have hden_ne : (κ_i2 + κ_e2 : ℝ) ≠ 0 := by linarith
    simp only [a2]
    have h1 : (((κ_i2 + κ_e2 : ℝ) : ℂ)) * (((g / (κ_i2 + κ_e2) : ℝ) : ℂ)) = (g : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hden_ne]
    calc -(((κ_i2 + κ_e2 : ℝ) : ℂ) * ((((g / (κ_i2 + κ_e2) : ℝ) : ℂ)) * a1 ^ 2)) + (g : ℂ) * a1 ^ 2
        = -((((κ_i2 + κ_e2 : ℝ) : ℂ) * (((g / (κ_i2 + κ_e2) : ℝ) : ℂ))) * a1 ^ 2) + (g : ℂ) * a1 ^ 2 := by ring
      _ = 0 := by rw [h1]; ring
  have heq1 : -(((0 + κ_e1 + γ_TPA * Complex.normSq a1 : ℝ) : ℂ) * a1) -
      (2 * g : ℂ) * star a1 * a2 + (Real.sqrt (2 * κ_e1) : ℂ) * s_in = 0 := by
    simp only [s_in, a2]
    have hsq_e1 : (Real.sqrt (2 * κ_e1) : ℂ) * (Real.sqrt (2 * κ_e1) : ℂ) = ((2 * κ_e1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    have hstar : star a1 * a1 ^ 2 = (a1_sq : ℂ) * a1 := by
      rw [sq, ← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.normSq_eq_norm_sq, hna1]
    calc -(((0 + κ_e1 + γ_TPA * Complex.normSq a1 : ℝ) : ℂ) * a1) -
          (2 * g : ℂ) * star a1 * (((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 ^ 2) +
          (Real.sqrt (2 * κ_e1) : ℂ) * ((Real.sqrt (2 * κ_e1) : ℂ) * a1)
        = (((2 * κ_e1 - (κ_e1 + γ_TPA * a1_sq + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)) : ℝ) : ℂ)) * a1 := by
            rw [hna1]
            have h1 : (Real.sqrt (2 * κ_e1) : ℂ) * ((Real.sqrt (2 * κ_e1) : ℂ) * a1) =
                ((2 * κ_e1 : ℝ) : ℂ) * a1 := by rw [← mul_assoc, hsq_e1]
            have h2 : (2 * g : ℂ) * star a1 * (((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 ^ 2) =
                ((2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 := by
              calc (2 * g : ℂ) * star a1 * (((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 ^ 2)
                  = (2 * g : ℂ) * ((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * (star a1 * a1 ^ 2) := by ring
                _ = (2 * g : ℂ) * ((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * ((a1_sq : ℂ) * a1) := by rw [hstar]
                _ = ((2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 := by push_cast; ring
            rw [h1, h2]; push_cast; ring
      _ = 0 := by
          have hz : (2 * κ_e1 - (κ_e1 + γ_TPA * a1_sq + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)) : ℝ) = 0 := by
            simp only [κ_e1]; ring
          rw [hz, Complex.ofReal_zero, zero_mul]
  refine ⟨⟨0, κ_e1, κ_i2, κ_e2, γ_TPA, g, a1, a2, s_in, le_rfl, hκe1_pos, hκ, hκe2_pos.le,
    hγ.le, hg.le, heq1, heq2⟩, rfl, rfl, rfl, rfl, rfl, rfl, hna1, ?_, ?_⟩
  · simp [s_in]
  · -- Verify exact equality `4 κ_e2 |a2|² = etaCeiling Λ_cav * |s_in|²`
    have hnsin : Complex.normSq s_in = 2 * κ_e1 * a1_sq := by
      simp only [s_in, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith : 0 ≤ 2 * κ_e1), hna1]
    have hna2 : Complex.normSq a2 = g ^ 2 * a1_sq ^ 2 / (κ_i2 + κ_e2) ^ 2 := by
      simp only [a2, map_mul, Complex.normSq_ofReal, map_pow, hna1]
      have hden_ne : (κ_i2 + κ_e2 : ℝ) ≠ 0 := by linarith
      field_simp [hden_ne]
    rw [hnsin, hna2]
    have heta : etaCeiling Λ_cav = (s - 1) / (s + 1) := rfl
    rw [heta]
    have h2g2 : 2 * g ^ 2 = (s ^ 2 - 1) * (γ_TPA * κ_i2) := by
      have : Λ_cav = s ^ 2 - 1 := by linarith
      have : 2 * g ^ 2 / (γ_TPA * κ_i2) = s ^ 2 - 1 := this
      field_simp [hγ.ne', hκ.ne'] at this
      linarith
    simp only [κ_e1, κ_e2]
    have hs1_ne : s + 1 ≠ 0 := by linarith
    have hden_ne : κ_i2 + κ_i2 * s ≠ 0 := by positivity
    field_simp [hs1_ne, hden_ne]
    nlinarith [h2g2]

/-- Theorem 1 (1E) — Single-mode cavity exact saturation for Law 1B (optical breakdown)
with active breakdown-cap power `P_in = 2 κ_i1 √(1 + Λ_bd^cav) |a1|²`. -/
theorem law1E_cavity_saturation_1B {κ_i1 κ_i2 g a1_sq : ℝ}
    (hκ1 : 0 < κ_i1) (hκ2 : 0 < κ_i2) (hg : 0 < g) (ha : 0 < a1_sq) :
    let Λ_cav := 2 * g ^ 2 * a1_sq / (κ_i1 * κ_i2)
    let κ_e2 := κ_i2 * Real.sqrt (1 + Λ_cav)
    let κ_e1 := κ_i1 + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)
    ∃ C : DoublyResonantSHGCavity,
      C.κ_i1 = κ_i1 ∧ C.κ_i2 = κ_i2 ∧ C.κ_e2 = κ_e2 ∧ C.κ_e1 = κ_e1 ∧
      C.γ_TPA = 0 ∧ C.g = g ∧ Complex.normSq C.a1 = a1_sq ∧
      Complex.normSq C.s_in = 2 * κ_i1 * Real.sqrt (1 + Λ_cav) * a1_sq ∧
      Complex.normSq ((Real.sqrt (2 * C.κ_e1) : ℂ) * C.a1 - C.s_in) = 0 ∧
      4 * C.κ_e2 * Complex.normSq C.a2 = etaCeiling Λ_cav * Complex.normSq C.s_in := by
  dsimp only
  set Λ_cav := 2 * g ^ 2 * a1_sq / (κ_i1 * κ_i2)
  set s := Real.sqrt (1 + Λ_cav)
  have hΛ_pos : 0 < Λ_cav := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 + Λ_cav := Real.sq_sqrt (by linarith)
  set κ_e2 := κ_i2 * s
  set κ_e1 := κ_i1 + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)
  have hκe1_pos : 0 < κ_e1 := by positivity
  have hκe2_pos : 0 < κ_e2 := mul_pos hκ2 hs_pos
  set a1 : ℂ := (Real.sqrt a1_sq : ℂ)
  set a2 : ℂ := ((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 ^ 2
  set s_in : ℂ := (Real.sqrt (2 * κ_e1) : ℂ) * a1
  have hna1 : Complex.normSq a1 = a1_sq := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt ha.le]
  have h2g2 : 2 * g ^ 2 * a1_sq = (s ^ 2 - 1) * (κ_i1 * κ_i2) := by
    have h1 : 2 * g ^ 2 * a1_sq / (κ_i1 * κ_i2) = s ^ 2 - 1 := by linarith
    field_simp [hκ1.ne', hκ2.ne'] at h1
    linarith
  have hκe1_eq : κ_e1 = κ_i1 * s := by
    simp only [κ_e1, κ_e2]
    have hden_ne : κ_i2 + κ_i2 * s ≠ 0 := by positivity
    field_simp [hden_ne]
    nlinarith [h2g2]
  have heq2 : -(((κ_i2 + κ_e2 : ℝ) : ℂ) * a2) + (g : ℂ) * a1 ^ 2 = 0 := by
    have hden_ne : (κ_i2 + κ_e2 : ℝ) ≠ 0 := by linarith
    simp only [a2]
    have h1 : (((κ_i2 + κ_e2 : ℝ) : ℂ)) * (((g / (κ_i2 + κ_e2) : ℝ) : ℂ)) = (g : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hden_ne]
    calc -(((κ_i2 + κ_e2 : ℝ) : ℂ) * ((((g / (κ_i2 + κ_e2) : ℝ) : ℂ)) * a1 ^ 2)) + (g : ℂ) * a1 ^ 2
        = -((((κ_i2 + κ_e2 : ℝ) : ℂ) * (((g / (κ_i2 + κ_e2) : ℝ) : ℂ))) * a1 ^ 2) + (g : ℂ) * a1 ^ 2 := by ring
      _ = 0 := by rw [h1]; ring
  have heq1 : -(((κ_i1 + κ_e1 + 0 * Complex.normSq a1 : ℝ) : ℂ) * a1) -
      (2 * g : ℂ) * star a1 * a2 + (Real.sqrt (2 * κ_e1) : ℂ) * s_in = 0 := by
    simp only [s_in, a2]
    have hsq_e1 : (Real.sqrt (2 * κ_e1) : ℂ) * (Real.sqrt (2 * κ_e1) : ℂ) = ((2 * κ_e1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    have hstar : star a1 * a1 ^ 2 = (a1_sq : ℂ) * a1 := by
      rw [sq, ← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.normSq_eq_norm_sq, hna1]
    have h1 : (Real.sqrt (2 * κ_e1) : ℂ) * ((Real.sqrt (2 * κ_e1) : ℂ) * a1) =
        ((2 * κ_e1 : ℝ) : ℂ) * a1 := by rw [← mul_assoc, hsq_e1]
    have h2 : (2 * g : ℂ) * star a1 * (((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 ^ 2) =
        ((2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 := by
      calc (2 * g : ℂ) * star a1 * (((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 ^ 2)
          = (2 * g : ℂ) * ((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * (star a1 * a1 ^ 2) := by ring
        _ = (2 * g : ℂ) * ((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * ((a1_sq : ℂ) * a1) := by rw [hstar]
        _ = ((2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 := by push_cast; ring
    rw [h1, h2]
    have hcoeff : -(((κ_i1 + κ_e1 + 0 * Complex.normSq a1 : ℝ) : ℂ) * a1) -
        ((2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 + ((2 * κ_e1 : ℝ) : ℂ) * a1 =
        ((2 * κ_e1 - (κ_i1 + κ_e1 + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)) : ℝ) : ℂ) * a1 := by
      push_cast; ring
    rw [hcoeff]
    have hz : (2 * κ_e1 - (κ_i1 + κ_e1 + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)) : ℝ) = 0 := by
      simp only [κ_e1]; ring
    rw [hz, Complex.ofReal_zero, zero_mul]
  refine ⟨⟨κ_i1, κ_e1, κ_i2, κ_e2, 0, g, a1, a2, s_in, hκ1.le, hκe1_pos, hκ2, hκe2_pos.le,
    le_rfl, hg.le, heq1, heq2⟩, rfl, rfl, rfl, rfl, rfl, rfl, hna1, ?_, ?_, ?_⟩
  · simp only [s_in, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith : 0 ≤ 2 * κ_e1), hna1]
    rw [hκe1_eq]; ring
  · simp [s_in]
  · have hnsin : Complex.normSq s_in = 2 * κ_i1 * s * a1_sq := by
      simp only [s_in, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith : 0 ≤ 2 * κ_e1), hna1]
      rw [hκe1_eq]; ring
    have hna2 : Complex.normSq a2 = g ^ 2 * a1_sq ^ 2 / (κ_i2 + κ_e2) ^ 2 := by
      simp only [a2, map_mul, Complex.normSq_ofReal, map_pow, hna1]
      have hden_ne : (κ_i2 + κ_e2 : ℝ) ≠ 0 := by linarith
      field_simp [hden_ne]
    rw [hnsin, hna2]
    have heta : etaCeiling Λ_cav = (s - 1) / (s + 1) := rfl
    rw [heta]
    simp only [κ_e2]
    have hs1_ne : s + 1 ≠ 0 := by linarith
    have hden_ne : κ_i2 + κ_i2 * s ≠ 0 := by positivity
    field_simp [hs1_ne, hden_ne]
    nlinarith [h2g2]

/-- Theorem 1 (1E) — Single-mode cavity exact saturation for Law 1C (Cardano cubic)
at critical fundamental coupling and `κ_e2 / κ_i2 = (2 - u*) / u*`. -/
theorem law1E_cavity_saturation_1C {κ_i1 κ_i2 g P_in u_star : ℝ}
    (hκ1 : 0 < κ_i1) (hκ2 : 0 < κ_i2) (hg : 0 < g) (hPin : 0 < P_in)
    (hroot : IsCardanoRoot (g ^ 2 * P_in / (κ_i1 ^ 2 * κ_i2)) u_star) :
    let κ_e2 := κ_i2 * ((2 - u_star) / u_star)
    let a1_sq := u_star * P_in / (2 * κ_i1)
    let κ_e1 := κ_i1 + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)
    ∃ C : DoublyResonantSHGCavity,
      C.κ_i1 = κ_i1 ∧ C.κ_i2 = κ_i2 ∧ C.κ_e2 = κ_e2 ∧ C.κ_e1 = κ_e1 ∧
      C.γ_TPA = 0 ∧ C.g = g ∧ Complex.normSq C.s_in = P_in ∧
      Complex.normSq ((Real.sqrt (2 * C.κ_e1) : ℂ) * C.a1 - C.s_in) = 0 ∧
      4 * C.κ_e2 * Complex.normSq C.a2 = etaMaxCardano u_star * P_in := by
  dsimp only
  obtain ⟨hu_pos, hu_lt, hcubic⟩ := hroot
  set 𝒟 := g ^ 2 * P_in / (κ_i1 ^ 2 * κ_i2)
  have h2mu_pos : 0 < 2 - u_star := by linarith
  set κ_e2 := κ_i2 * ((2 - u_star) / u_star)
  have hκe2_pos : 0 < κ_e2 := by positivity
  set a1_sq := u_star * P_in / (2 * κ_i1)
  have ha1_pos : 0 < a1_sq := by positivity
  set κ_e1 := κ_i1 + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)
  have hκe1_pos : 0 < κ_e1 := by positivity
  have h_sum2 : κ_i2 + κ_e2 = 2 * κ_i2 / u_star := by
    simp only [κ_e2]; field_simp [hu_pos.ne']; ring
  have h_g2P : g ^ 2 * P_in * u_star ^ 3 = 2 * (1 - u_star) * κ_i1 ^ 2 * κ_i2 := by
    have h1 : 𝒟 * u_star ^ 3 = 2 * (1 - u_star) := by linarith
    simp only [𝒟] at h1
    field_simp [hκ1.ne', hκ2.ne'] at h1
    linarith
  have hκe1_eq : κ_e1 = κ_i1 / u_star := by
    simp only [κ_e1, a1_sq]
    rw [h_sum2]
    field_simp [hu_pos.ne', hκ1.ne', hκ2.ne']
    nlinarith [h_g2P]
  set a1 : ℂ := (Real.sqrt a1_sq : ℂ)
  set a2 : ℂ := ((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 ^ 2
  set s_in : ℂ := (Real.sqrt (2 * κ_e1) : ℂ) * a1
  have hna1 : Complex.normSq a1 = a1_sq := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt ha1_pos.le]
  have heq2 : -(((κ_i2 + κ_e2 : ℝ) : ℂ) * a2) + (g : ℂ) * a1 ^ 2 = 0 := by
    have hden_ne : (κ_i2 + κ_e2 : ℝ) ≠ 0 := by linarith
    simp only [a2]
    have h1 : (((κ_i2 + κ_e2 : ℝ) : ℂ)) * (((g / (κ_i2 + κ_e2) : ℝ) : ℂ)) = (g : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hden_ne]
    calc -(((κ_i2 + κ_e2 : ℝ) : ℂ) * ((((g / (κ_i2 + κ_e2) : ℝ) : ℂ)) * a1 ^ 2)) + (g : ℂ) * a1 ^ 2
        = -((((κ_i2 + κ_e2 : ℝ) : ℂ) * (((g / (κ_i2 + κ_e2) : ℝ) : ℂ))) * a1 ^ 2) + (g : ℂ) * a1 ^ 2 := by ring
      _ = 0 := by rw [h1]; ring
  have heq1 : -(((κ_i1 + κ_e1 + 0 * Complex.normSq a1 : ℝ) : ℂ) * a1) -
      (2 * g : ℂ) * star a1 * a2 + (Real.sqrt (2 * κ_e1) : ℂ) * s_in = 0 := by
    simp only [s_in, a2]
    have hsq_e1 : (Real.sqrt (2 * κ_e1) : ℂ) * (Real.sqrt (2 * κ_e1) : ℂ) = ((2 * κ_e1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    have hstar : star a1 * a1 ^ 2 = (a1_sq : ℂ) * a1 := by
      rw [sq, ← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.normSq_eq_norm_sq, hna1]
    have h1 : (Real.sqrt (2 * κ_e1) : ℂ) * ((Real.sqrt (2 * κ_e1) : ℂ) * a1) =
        ((2 * κ_e1 : ℝ) : ℂ) * a1 := by rw [← mul_assoc, hsq_e1]
    have h2 : (2 * g : ℂ) * star a1 * (((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 ^ 2) =
        ((2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 := by
      calc (2 * g : ℂ) * star a1 * (((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 ^ 2)
          = (2 * g : ℂ) * ((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * (star a1 * a1 ^ 2) := by ring
        _ = (2 * g : ℂ) * ((g / (κ_i2 + κ_e2) : ℝ) : ℂ) * ((a1_sq : ℂ) * a1) := by rw [hstar]
        _ = ((2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 := by push_cast; ring
    rw [h1, h2]
    have hcoeff : -(((κ_i1 + κ_e1 + 0 * Complex.normSq a1 : ℝ) : ℂ) * a1) -
        ((2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2) : ℝ) : ℂ) * a1 + ((2 * κ_e1 : ℝ) : ℂ) * a1 =
        ((2 * κ_e1 - (κ_i1 + κ_e1 + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)) : ℝ) : ℂ) * a1 := by
      push_cast; ring
    rw [hcoeff]
    have hz : (2 * κ_e1 - (κ_i1 + κ_e1 + 2 * g ^ 2 * a1_sq / (κ_i2 + κ_e2)) : ℝ) = 0 := by
      simp only [κ_e1]; ring
    rw [hz, Complex.ofReal_zero, zero_mul]
  refine ⟨⟨κ_i1, κ_e1, κ_i2, κ_e2, 0, g, a1, a2, s_in, hκ1.le, hκe1_pos, hκ2, hκe2_pos.le,
    le_rfl, hg.le, heq1, heq2⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [s_in, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith : 0 ≤ 2 * κ_e1), hna1]
    rw [hκe1_eq]; simp only [a1_sq]; field_simp [hκ1.ne', hu_pos.ne']
  · simp [s_in]
  · have hna2 : Complex.normSq a2 = g ^ 2 * a1_sq ^ 2 / (κ_i2 + κ_e2) ^ 2 := by
      simp only [a2, map_mul, Complex.normSq_ofReal, map_pow, hna1]
      have hden_ne : (κ_i2 + κ_e2 : ℝ) ≠ 0 := by linarith
      field_simp [hden_ne]
    rw [hna2, h_sum2]
    unfold etaMaxCardano
    simp only [κ_e2, a1_sq]
    field_simp [hu_pos.ne', hκ1.ne', hκ2.ne']
    nlinarith [h_g2P]

/-- Theorem 1 (1E) — Single-mode bilinear QFC cavity exact saturation for Law 1D. -/
theorem law1E_cavity_saturation_1D {κ_is κ_ic g as_sq : ℝ}
    (hκs : 0 < κ_is) (hκc : 0 < κ_ic) (hg : 0 < g) (ha : 0 < as_sq) :
    let Λ_cav := g ^ 2 / (κ_is * κ_ic)
    let κ_ec := κ_ic * Real.sqrt (1 + Λ_cav)
    let κ_es := κ_is + g ^ 2 / (κ_ic + κ_ec)
    ∃ C : BilinearQFCCavity,
      C.κ_is = κ_is ∧ C.κ_ic = κ_ic ∧ C.κ_ec = κ_ec ∧ C.κ_es = κ_es ∧ C.g = g ∧
      Complex.normSq ((Real.sqrt (2 * C.κ_es) : ℂ) * C.a_s - C.s_in) = 0 ∧
      2 * C.κ_ec * Complex.normSq C.a_c = etaCeiling Λ_cav * Complex.normSq C.s_in := by
  dsimp only
  set Λ_cav := g ^ 2 / (κ_is * κ_ic)
  set s := Real.sqrt (1 + Λ_cav)
  have hΛ_pos : 0 < Λ_cav := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 + Λ_cav := Real.sq_sqrt (by linarith)
  set κ_ec := κ_ic * s
  set κ_es := κ_is + g ^ 2 / (κ_ic + κ_ec)
  have hκec_pos : 0 < κ_ec := mul_pos hκc hs_pos
  have hκes_pos : 0 < κ_es := by positivity
  set a_s : ℂ := (Real.sqrt as_sq : ℂ)
  set a_c : ℂ := (-Complex.I) * ((g / (κ_ic + κ_ec) : ℝ) : ℂ) * a_s
  set s_in : ℂ := (Real.sqrt (2 * κ_es) : ℂ) * a_s
  have hnas : Complex.normSq a_s = as_sq := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt ha.le]
  have heqc : -(((κ_ic + κ_ec : ℝ) : ℂ) * a_c) - Complex.I * (g : ℂ) * a_s = 0 := by
    have hden_ne : (κ_ic + κ_ec : ℝ) ≠ 0 := by linarith
    simp only [a_c]
    have h1 : (((κ_ic + κ_ec : ℝ) : ℂ)) * (((g / (κ_ic + κ_ec) : ℝ) : ℂ)) = (g : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hden_ne]
    calc -(((κ_ic + κ_ec : ℝ) : ℂ) * (-Complex.I * ((g / (κ_ic + κ_ec) : ℝ) : ℂ) * a_s)) -
          Complex.I * (g : ℂ) * a_s
        = Complex.I * ((((κ_ic + κ_ec : ℝ) : ℂ) * ((g / (κ_ic + κ_ec) : ℝ) : ℂ)) * a_s) -
          Complex.I * (g : ℂ) * a_s := by ring
      _ = 0 := by rw [h1]; ring
  have heqs : -(((κ_is + κ_es : ℝ) : ℂ) * a_s) - Complex.I * (g : ℂ) * a_c +
      (Real.sqrt (2 * κ_es) : ℂ) * s_in = 0 := by
    simp only [s_in, a_c]
    have hsq : (Real.sqrt (2 * κ_es) : ℂ) * (Real.sqrt (2 * κ_es) : ℂ) = ((2 * κ_es : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    have h1 : (Real.sqrt (2 * κ_es) : ℂ) * ((Real.sqrt (2 * κ_es) : ℂ) * a_s) =
        ((2 * κ_es : ℝ) : ℂ) * a_s := by rw [← mul_assoc, hsq]
    have h2 : Complex.I * (g : ℂ) * (-Complex.I * ((g / (κ_ic + κ_ec) : ℝ) : ℂ) * a_s) =
        ((g ^ 2 / (κ_ic + κ_ec) : ℝ) : ℂ) * a_s := by
      have hi : Complex.I * (-Complex.I) = 1 := by
        rw [mul_neg, Complex.I_mul_I, neg_neg]
      calc Complex.I * (g : ℂ) * (-Complex.I * ((g / (κ_ic + κ_ec) : ℝ) : ℂ) * a_s)
          = (Complex.I * (-Complex.I)) * ((g : ℂ) * ((g / (κ_ic + κ_ec) : ℝ) : ℂ)) * a_s := by ring
        _ = ((g ^ 2 / (κ_ic + κ_ec) : ℝ) : ℂ) * a_s := by rw [hi, one_mul]; push_cast; ring
    rw [h1, h2]
    have hcoeff : -(((κ_is + κ_es : ℝ) : ℂ) * a_s) - ((g ^ 2 / (κ_ic + κ_ec) : ℝ) : ℂ) * a_s +
        ((2 * κ_es : ℝ) : ℂ) * a_s =
        ((2 * κ_es - (κ_is + κ_es + g ^ 2 / (κ_ic + κ_ec)) : ℝ) : ℂ) * a_s := by push_cast; ring
    rw [hcoeff]
    have hz : (2 * κ_es - (κ_is + κ_es + g ^ 2 / (κ_ic + κ_ec)) : ℝ) = 0 := by
      simp only [κ_es]; ring
    rw [hz, Complex.ofReal_zero, zero_mul]
  refine ⟨⟨κ_is, κ_es, κ_ic, κ_ec, g, a_s, a_c, s_in, hκs, hκes_pos, hκc, hκec_pos.le,
    hg.le, heqs, heqc⟩, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [s_in]
  · have hnsin : Complex.normSq s_in = 2 * κ_es * as_sq := by
      simp only [s_in, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith : 0 ≤ 2 * κ_es), hnas]
    have hnac : Complex.normSq a_c = g ^ 2 / (κ_ic + κ_ec) ^ 2 * as_sq := by
      simp only [a_c, map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul,
        Complex.normSq_ofReal, hnas]
      have hden_ne : (κ_ic + κ_ec : ℝ) ≠ 0 := by linarith
      field_simp [hden_ne]
    rw [hnsin, hnac]
    have heta : etaCeiling Λ_cav = (s - 1) / (s + 1) := rfl
    rw [heta]
    have hg2 : g ^ 2 = (s ^ 2 - 1) * (κ_is * κ_ic) := by
      have h1 : g ^ 2 / (κ_is * κ_ic) = s ^ 2 - 1 := by linarith
      field_simp [hκs.ne', hκc.ne'] at h1; linarith
    simp only [κ_es, κ_ec]
    have hs1_ne : s + 1 ≠ 0 := by linarith
    have hden_ne : κ_ic + κ_ic * s ≠ 0 := by positivity
    field_simp [hs1_ne, hden_ne]
    nlinarith [hg2]

/-- Theorem 1 (1E) — Exterior-incidence strictness obstruction under Rellich uniqueness
(Colton–Kress 2019, Thm 6.10: `P_{scat,1} = 0 → P_{ext,1} = 0`).
Whenever `P_in > 0` and `Λ > 0` (or `𝒟 > 0`), exterior-wave excitation enforces
strict inequality `<` in Laws 1A, 1B, 1C, and 1D. -/
theorem law1E_exterior_strict_quadratic {Λ P_in P_rad1 P_rad2 P_1to2 P_loss1 P_abs2 : ℝ}
    (hΛ : 0 < Λ) (hPin : 0 < P_in) (hPr1 : 0 ≤ P_rad1) (hPr2 : 0 ≤ P_rad2)
    (hPl1 : 0 ≤ P_loss1) (hPa2 : 0 ≤ P_abs2)
    (hbal1 : P_in = P_rad1 + P_loss1 + P_1to2)
    (hbal2 : P_rad2 + P_abs2 = P_1to2)
    (hcs : P_1to2 ^ 2 ≤ Λ * P_loss1 * P_abs2)
    (h_rellich : P_rad1 = 0 → P_in = 0) :
    P_rad2 < etaCeiling Λ * P_in := by
  have hPr1_pos : 0 < P_rad1 :=
    lt_of_le_of_ne hPr1 (fun h => hPin.ne' (h_rellich h.symm))
  have hP12_nn : 0 ≤ P_1to2 := by linarith
  by_cases hP12_0 : P_1to2 = 0
  · have hPr2_0 : P_rad2 = 0 := by linarith
    rw [hPr2_0]
    have heta_pos : 0 < etaCeiling Λ := by
      rw [etaCeiling]
      have h1 : 1 < Real.sqrt (1 + Λ) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt (1 + Λ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      exact div_pos (by linarith) (by linarith)
    exact mul_pos heta_pos hPin
  · have hP12_pos : 0 < P_1to2 := lt_of_le_of_ne hP12_nn (Ne.symm hP12_0)
    have hPa2_pos : 0 < P_abs2 := by
      by_contra h
      have h0 : P_abs2 = 0 := le_antisymm (not_lt.mp h) hPa2
      rw [h0, mul_zero] at hcs
      nlinarith
    set x := P_1to2 / P_in
    set y := P_rad2 / P_in
    have hxlt : x < 1 := by rw [div_lt_one hPin]; linarith
    have hstrict_mul : P_1to2 ^ 2 < Λ * (P_in - P_1to2) * (P_1to2 - P_rad2) := by
      have hlt : P_loss1 < P_in - P_1to2 := by linarith
      have h2 : Λ * P_loss1 * P_abs2 < Λ * (P_in - P_1to2) * P_abs2 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hΛ) hPa2_pos
      have hpa2_eq : P_abs2 = P_1to2 - P_rad2 := by linarith
      rw [hpa2_eq] at h2 hcs
      linarith
    have hxy_strict : x ^ 2 < Λ * (1 - x) * (x - y) := by
      have hdiv := div_lt_div_of_pos_right hstrict_mul (sq_pos_of_pos hPin)
      have hlhs : P_1to2 ^ 2 / P_in ^ 2 = x ^ 2 := by rw [div_pow]
      have hrhs : Λ * (P_in - P_1to2) * (P_1to2 - P_rad2) / P_in ^ 2 =
          Λ * (1 - x) * (x - y) := by
        simp only [x, y]; field_simp [hPin.ne']
      linarith
    have hlt := quadratic_conversion_opt_strict_of_lt hΛ hxlt hxy_strict
    have hfin := mul_lt_mul_of_pos_right hlt hPin
    rwa [show y * P_in = P_rad2 from div_mul_cancel₀ _ hPin.ne'] at hfin

/-- Theorem 1 (1E) — Exterior-incidence strictness obstruction for Law 1C (Cardano ceiling)
under Rellich uniqueness (`P_{scat,1} = 0 → P_{ext,1} = 0`): whenever `P_in > 0` and `D > 0`,
`P_rad2 < etaMaxCardano u_star * P_in`. -/
theorem law1E_exterior_strict_1C {D u_star P_in P_rad1 P_rad2 P_1to2 P_abs1 P_abs2 : ℝ}
    (hD : 0 < D) (hu : IsCardanoRoot D u_star)
    (hPin : 0 < P_in) (hPr1 : 0 ≤ P_rad1) (hPr2 : 0 ≤ P_rad2)
    (hPa1 : 0 ≤ P_abs1) (hPa2 : 0 ≤ P_abs2)
    (hbal1 : P_in = P_rad1 + P_abs1 + P_1to2)
    (hbal2 : P_rad2 + P_abs2 = P_1to2)
    (hcs : P_1to2 ^ 2 * P_in ≤ D * P_abs1 ^ 2 * P_abs2)
    (h_rellich : P_rad1 = 0 → P_in = 0) :
    P_rad2 < etaMaxCardano u_star * P_in := by
  have hPr1_pos : 0 < P_rad1 :=
    lt_of_le_of_ne hPr1 (fun h => hPin.ne' (h_rellich h.symm))
  have hP12_nn : 0 ≤ P_1to2 := by linarith
  have heta_pos : 0 < etaMaxCardano u_star := by
    unfold etaMaxCardano
    rcases hu with ⟨hu0, hu1, _⟩
    have hfac : 1 - (3 / 2 : ℝ) * u_star + (1 / 2 : ℝ) * u_star ^ 2 =
        (1 - u_star) * (1 - (1 / 2 : ℝ) * u_star) := by ring
    rw [hfac]; exact mul_pos (by linarith) (by linarith)
  by_cases hP12_0 : P_1to2 = 0
  · have hPr2_0 : P_rad2 = 0 := by linarith
    rw [hPr2_0]; exact mul_pos heta_pos hPin
  · have hP12_pos : 0 < P_1to2 := lt_of_le_of_ne hP12_nn (Ne.symm hP12_0)
    have hPa2_pos : 0 < P_abs2 := by
      by_contra h
      have h0 : P_abs2 = 0 := le_antisymm (not_lt.mp h) hPa2
      rw [h0, mul_zero] at hcs
      have hpos : 0 < P_1to2 ^ 2 * P_in := mul_pos (sq_pos_of_pos hP12_pos) hPin
      linarith
    have hPa1_pos : 0 < P_abs1 := by
      by_contra h
      have h0 : P_abs1 = 0 := le_antisymm (not_lt.mp h) hPa1
      rw [h0, zero_pow (by norm_num), mul_zero, zero_mul] at hcs
      have hpos : 0 < P_1to2 ^ 2 * P_in := mul_pos (sq_pos_of_pos hP12_pos) hPin
      linarith
    -- Strictly enlarge `P_abs1` to `P_in - P_1to2 = P_abs1 + P_rad1 > P_abs1`
    set P_eff := P_in - P_1to2
    have hPeff_gt : P_abs1 < P_eff := by linarith
    have hsq_lt : P_abs1 ^ 2 < P_eff ^ 2 := by nlinarith
    have hstrict_cs : P_1to2 ^ 2 * P_in < D * P_eff ^ 2 * P_abs2 := by
      have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq_lt hD) hPa2_pos
      linarith
    set x := P_1to2 / P_in
    set y := P_rad2 / P_in
    have hx_pos : 0 < x := div_pos hP12_pos hPin
    have hx_lt1 : x < 1 := by rw [div_lt_one hPin]; linarith
    have hxy_strict : x ^ 2 < D * (1 - x) ^ 2 * (x - y) := by
      have hdiv := div_lt_div_of_pos_right hstrict_cs (pow_pos hPin 3)
      have hlhs : P_1to2 ^ 2 * P_in / P_in ^ 3 = x ^ 2 := by
        simp only [x]; field_simp [hPin.ne']
      have hrhs : D * P_eff ^ 2 * P_abs2 / P_in ^ 3 = D * (1 - x) ^ 2 * (x - y) := by
        have hpa2 : P_abs2 = P_1to2 - P_rad2 := by linarith
        simp only [x, y, P_eff, hpa2]; field_simp [hPin.ne']
      linarith
    -- Strict tangent inequality from `y < x - x² / (D (1 - x)²) ≤ 1 - (3/2) u* + (1/2) u*²`
    have hu_eq : D * u_star ^ 3 = 2 * (1 - u_star) := by linarith [hu.2.2]
    have h1mx_pos : 0 < 1 - x := by linarith
    have hden_pos : 0 < D * (1 - x) ^ 2 := mul_pos hD (sq_pos_of_pos h1mx_pos)
    have hy_lt : y < x - x ^ 2 / (D * (1 - x) ^ 2) := by
      have h1 : x ^ 2 / (D * (1 - x) ^ 2) < x - y := (div_lt_iff₀ hden_pos).mpr (by linarith)
      linarith
    have hupper : x - x ^ 2 / (D * (1 - x) ^ 2) ≤ etaMaxCardano u_star := by
      set y' := x - x ^ 2 / (D * (1 - x) ^ 2)
      by_cases hy' : 0 ≤ y'
      · have hyx : y' ≤ x := by
          simp only [y']; linarith [div_nonneg (sq_nonneg x) hden_pos.le]
        have hcs' : x ^ 2 ≤ D * (1 - x) ^ 2 * (x - y') := by
          have hrew : x - y' = x ^ 2 / (D * (1 - x) ^ 2) := by simp only [y']; ring
          rw [hrew, mul_div_cancel₀ _ hden_pos.ne']
        exact (law1C_scalar_opt hD hu hx_pos.le (by linarith) hy' hyx hcs').2.1
      · linarith [heta_pos]
    have hy_strict : y < etaMaxCardano u_star := lt_of_lt_of_le hy_lt hupper
    have hfin := mul_lt_mul_of_pos_right hy_strict hPin
    rwa [show y * P_in = P_rad2 from div_mul_cancel₀ _ hPin.ne'] at hfin

/-- Remark 1 — Multi-constraint inverse-sum tightening when TPA and linear loss act together:
`x² ≤ (Λ_TPA⁻¹ + Λ_bd⁻¹)⁻¹ (1 - x) (x - y)`. -/
theorem law1_multi_constraint_tightening {Λ_TPA Λ_bd x y a_T a_L : ℝ}
    (hLT : 0 < Λ_TPA) (hLB : 0 < Λ_bd)
    (_haT : 0 ≤ a_T) (_haL : 0 ≤ a_L) (hsum : a_T + a_L ≤ 1 - x)
    (hxy : 0 ≤ x - y)
    (h1 : x ^ 2 ≤ Λ_TPA * a_T * (x - y))
    (h2 : x ^ 2 ≤ Λ_bd * a_L * (x - y)) :
    x ^ 2 ≤ (Λ_TPA⁻¹ + Λ_bd⁻¹)⁻¹ * (1 - x) * (x - y) := by
  have hinv_pos : 0 < Λ_TPA⁻¹ + Λ_bd⁻¹ := by positivity
  have hT : Λ_TPA⁻¹ * x ^ 2 ≤ a_T * (x - y) := by
    have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hLT.le)
    have hrew : Λ_TPA⁻¹ * (Λ_TPA * a_T * (x - y)) = a_T * (x - y) := by
      field_simp [hLT.ne']
    linarith
  have hB : Λ_bd⁻¹ * x ^ 2 ≤ a_L * (x - y) := by
    have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hLB.le)
    have hrew : Λ_bd⁻¹ * (Λ_bd * a_L * (x - y)) = a_L * (x - y) := by
      field_simp [hLB.ne']
    linarith
  have hcomb : (Λ_TPA⁻¹ + Λ_bd⁻¹) * x ^ 2 ≤ (1 - x) * (x - y) := by
    nlinarith [mul_le_mul_of_nonneg_right hsum hxy]
  have hfin := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hinv_pos.le)
  have hrew : (Λ_TPA⁻¹ + Λ_bd⁻¹)⁻¹ * ((Λ_TPA⁻¹ + Λ_bd⁻¹) * x ^ 2) = x ^ 2 := by
    field_simp [hinv_pos.ne']
  linarith

end QuadraticOpticsLaws
