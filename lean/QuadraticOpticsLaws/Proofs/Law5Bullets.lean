-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuadraticOpticsLaws.Proofs.Helpers
public import Mathlib.Topology.Order.IntermediateValue

/-!
# QuadraticOpticsLaws.Proofs.Law5Bullets

Complete Lean 4 proofs of Theorem 5 (Laws 5A, 5B, 5C) of
*Five Laws Cap How Well Passive Quadratic Crystals Convert, Squeeze and Compress Light*
(Goel 2026, version 1):
- Exact GVM walk-off unitary gauge completion of the square (Step 1, both Regimes 5A & 5B);
- Closed-form conservative 3D Gagliardo–Nirenberg constant `C₃ = S₃^(3/2) = 2 / (3^(3/4) π)`;
- Coupled cubic bounds via symmetric & asymmetric Hölder + weighted AM–GM (`Γ₃`, `Γ₁`);
- Coercivity energy lower bounds, unique upper roots `K_max^{(d),root}`, and closed-form
  Young kinetic ceilings `K_max^{(d)}` for `d = 3` (5A) and `d = 1` (5B);
- Manley–Rowe-weighted and component-wise Heisenberg–Weyl duration & 3D light-bullet
  volume floors (Eqs. (47)–(48));
- Exact (3+1)D stationary light-bullet 2:1 Pohozaev–Virial equipartition at `δ = 0` (5C, Eq. (49)).
-/

@[expose] public section

namespace QuadraticOpticsLaws

open scoped BigOperators ComplexConjugate

/-! ## 1. Step 1: Exact GVM Walk-Off Unitary Gauge Completion of Square -/

/-- Exact unitary gauge completion of the square for the GVM walk-off term (Step 1 of Theorem 5).
With `θ = s_sign * δ / (2 * c_t2)` (`s_sign ∈ {+1, -1}`) and `Ã₂(t) = exp(i θ t) A₂(t)`:
(1) `|Ã₂(t)|² = |A₂(t)|²` (gauge invariance of density);
(2) `c_t2 |A₂'|² + Re(-i s_sign δ A₂* A₂') = c_t2 |Ã₂'|² - (δ² / (4 c_t2)) |A₂|²`. -/
theorem law5_walkoff_gauge_square {c_t2 δ s_sign t : ℝ} (hct : 0 < c_t2)
    (hs : s_sign ^ 2 = 1) (A2_val A2_deriv : ℂ) :
    let θ := s_sign * δ / (2 * c_t2)
    let phase : ℂ := Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ))
    let A2_tilde := phase * A2_val
    let A2_tilde_deriv := phase * (A2_deriv + Complex.I * (θ : ℂ) * A2_val)
    Complex.normSq A2_tilde = Complex.normSq A2_val ∧
      c_t2 * Complex.normSq A2_deriv +
          (-Complex.I * ((s_sign * δ : ℝ) : ℂ) * star A2_val * A2_deriv).re =
        c_t2 * Complex.normSq A2_tilde_deriv -
          (δ ^ 2 / (4 * c_t2)) * Complex.normSq A2_val := by
  dsimp only
  set θ := s_sign * δ / (2 * c_t2)
  set phase : ℂ := Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ))
  have hphase_norm : Complex.normSq phase = 1 := by
    simp only [phase, Complex.normSq_eq_norm_sq]
    have hmul : Complex.I * ((θ * t : ℝ) : ℂ) = ((θ * t : ℝ) : ℂ) * Complex.I := mul_comm _ _
    rw [hmul, Complex.norm_exp_ofReal_mul_I, one_pow]
  constructor
  · rw [map_mul, hphase_norm, one_mul]
  · rw [map_mul, hphase_norm, one_mul]
    have hns : Complex.normSq (A2_deriv + Complex.I * (θ : ℂ) * A2_val) =
        Complex.normSq A2_deriv + θ ^ 2 * Complex.normSq A2_val +
          2 * (-Complex.I * (θ : ℂ) * star A2_val * A2_deriv).re := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hlin : (-Complex.I * ((s_sign * δ : ℝ) : ℂ) * star A2_val * A2_deriv).re =
        2 * c_t2 * (-Complex.I * (θ : ℂ) * star A2_val * A2_deriv).re := by
      have hsd : s_sign * δ = 2 * c_t2 * θ := by simp only [θ]; field_simp [hct.ne']
      rw [hsd]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hθ2 : c_t2 * θ ^ 2 = δ ^ 2 / (4 * c_t2) := by
      simp only [θ]; field_simp [hct.ne']; nlinarith [hs]
    rw [hns, hlin]
    linear_combination -Complex.normSq A2_val * hθ2

/-! ## 2. Step 2: Closed Form of Conservative 3D Constant `C₃ = S₃^(3/2)` -/

/-- Exact closed form `C₃ = S₃^(3/2) = 2 / (3^(3/4) π)` from Talenti's sharp 3D Sobolev constant
`S₃ = 3^(-1/2) (2 / π)^(2/3)`. -/
theorem law5_constC3_closed_form :
    constC3 = 2 / ((3 : ℝ) ^ ((3 / 4 : ℝ)) * Real.pi) := by
  unfold constC3 talentiS3
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 ≤ 2 / Real.pi := div_nonneg (by norm_num) hpi.le
  rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg h2pi _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_mul h2pi,
    show -(1 / 2 : ℝ) * (3 / 2 : ℝ) = -(3 / 4 : ℝ) by norm_num,
    show (2 / 3 : ℝ) * (3 / 2 : ℝ) = (1 : ℝ) by norm_num,
    Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  field_simp [hpi.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne']

/-! ## 3. Step 3: Coupled Cubic Bounds (`Γ₃` and `Γ₁`) via Symmetric & Asymmetric Branches -/

/-- Weighted AM–GM helper: for `M1, M2 ≥ 0` with `M1 + 2 M2 = M`, `M1² M2 ≤ (2 / 27) M³`. -/
lemma mass_cubic_amgm {M1 M2 M : ℝ} (h1 : 0 ≤ M1) (h2 : 0 ≤ M2) (hM : M1 + 2 * M2 = M) :
    M1 ^ 2 * M2 ≤ (2 / 27 : ℝ) * M ^ 3 := by
  have h := three_term_am_gm (by positivity : 0 ≤ M1 / 2) (by positivity : 0 ≤ M1 / 2) (by positivity : 0 ≤ 2 * M2)
  have hsum : M1 / 2 + M1 / 2 + 2 * M2 = M := by linarith
  have hprod : M1 / 2 * (M1 / 2) * (2 * M2) = M1 ^ 2 * M2 / 2 := by ring
  rw [hsum, hprod] at h
  have hcube := pow_le_pow_left₀ (by positivity) h 3
  rw [mul_pow, ← Real.rpow_natCast ((M1 ^ 2 * M2 / 2) ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
    Real.rpow_one] at hcube
  linarith

/-- Weighted AM–GM helper: for `K1, K2 ≥ 0` with `K1 + K2 = K`, `K1² K2 ≤ (4 / 27) K³`. -/
lemma kinetic_cubic_amgm {K1 K2 K : ℝ} (h1 : 0 ≤ K1) (h2 : 0 ≤ K2) (hK : K1 + K2 = K) :
    K1 ^ 2 * K2 ≤ (4 / 27 : ℝ) * K ^ 3 := by
  have h := three_term_am_gm (by positivity : 0 ≤ K1 / 2) (by positivity : 0 ≤ K1 / 2) h2
  have hsum : K1 / 2 + K1 / 2 + K2 = K := by linarith
  have hprod : K1 / 2 * (K1 / 2) * K2 = K1 ^ 2 * K2 / 4 := by ring
  rw [hsum, hprod] at h
  have hcube := pow_le_pow_left₀ (by positivity) h 3
  rw [mul_pow, ← Real.rpow_natCast ((K1 ^ 2 * K2 / 4) ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
    Real.rpow_one] at hcube
  linarith

/-- Step 3 (3D): Coupled cubic nonlinear bound `κ I_cubic ≤ Γ₃ M^(3/4) K^(3/4)` from
the rescaled Talenti–Hölder estimates (both symmetric and asymmetric branches). -/
theorem law5A_coupled_cubic_bound
    {κ J1 J2 M1 M2 M K1 K2 K I_cubic L3_1 L3_2 L4_1 : ℝ}
    (hκ : 0 < κ) (hJ1 : 0 < J1) (hJ2 : 0 < J2)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM : M1 + 2 * M2 = M)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK : K1 + K2 = K)
    (hL3_1 : 0 ≤ L3_1) (hL3_2 : 0 ≤ L3_2)
    (hI_sym : I_cubic ≤ L3_1 ^ 2 * L3_2)
    (hI_asym : I_cubic ≤ L4_1 ^ 2 * Real.sqrt M2)
    (hGN1 : L3_1 ^ 3 ≤ constC3 * J1 ^ (-(1 / 2 : ℝ)) * M1 ^ ((3 / 4 : ℝ)) * K1 ^ ((3 / 4 : ℝ)))
    (hGN2 : L3_2 ^ 3 ≤ constC3 * J2 ^ (-(1 / 2 : ℝ)) * M2 ^ ((3 / 4 : ℝ)) * K2 ^ ((3 / 4 : ℝ)))
    (hGN4 : L4_1 ^ 2 ≤ constC3 * J1 ^ (-(1 / 2 : ℝ)) * M1 ^ ((1 / 4 : ℝ)) * K1 ^ ((3 / 4 : ℝ))) :
    κ * I_cubic ≤ law5Gamma3 κ J1 J2 * M ^ ((3 / 4 : ℝ)) * K ^ ((3 / 4 : ℝ)) := by
  have hM_nn : 0 ≤ M := by linarith
  have hK_nn : 0 ≤ K := by linarith
  have hC3_pos : 0 < constC3 := by
    rw [law5_constC3_closed_form]; positivity [Real.pi_pos]
  unfold law5Gamma3
  rw [min_mul_of_nonneg _ _ (Real.rpow_nonneg hM_nn _),
    min_mul_of_nonneg _ _ (Real.rpow_nonneg hK_nn _)]
  apply le_min
  · -- Branch 1: Symmetric Hölder `L3_1² L3_2`
    have h1 : (L3_1 ^ 2 * L3_2) ^ 3 = (L3_1 ^ 3) ^ 2 * L3_2 ^ 3 := by ring
    have h2 : (L3_1 ^ 2 * L3_2) ^ 3 ≤
        constC3 ^ 3 * J1 ^ (-(1 : ℝ)) * J2 ^ (-(1 / 2 : ℝ)) *
          (M1 ^ 2 * M2) ^ ((3 / 4 : ℝ)) * (K1 ^ 2 * K2) ^ ((3 / 4 : ℝ)) := by
      rw [h1]
      have hsq := pow_le_pow_left₀ (pow_nonneg hL3_1 3) hGN1 2
      have hmul := mul_le_mul hsq hGN2 (pow_nonneg hL3_2 3) (by positivity)
      refine le_trans hmul ?_
      have heq :
          (constC3 * J1 ^ (-(1 / 2 : ℝ)) * M1 ^ ((3 / 4 : ℝ)) * K1 ^ ((3 / 4 : ℝ))) ^ 2 *
            (constC3 * J2 ^ (-(1 / 2 : ℝ)) * M2 ^ ((3 / 4 : ℝ)) * K2 ^ ((3 / 4 : ℝ))) =
          constC3 ^ 3 * J1 ^ (-(1 : ℝ)) * J2 ^ (-(1 / 2 : ℝ)) *
            (M1 ^ 2 * M2) ^ ((3 / 4 : ℝ)) * (K1 ^ 2 * K2) ^ ((3 / 4 : ℝ)) := by
        rw [Real.mul_rpow (sq_nonneg M1) hM2, Real.mul_rpow (sq_nonneg K1) hK2,
          show M1 ^ 2 = M1 ^ ((2 : ℝ)) from (Real.rpow_natCast M1 2).symm,
          show K1 ^ 2 = K1 ^ ((2 : ℝ)) from (Real.rpow_natCast K1 2).symm,
          ← Real.rpow_mul hM1, ← Real.rpow_mul hK1]
        have hJ : (J1 ^ (-(1 / 2 : ℝ))) ^ 2 = J1 ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hJ1.le]; norm_num
        have hM1p : (M1 ^ ((3 / 4 : ℝ))) ^ 2 = M1 ^ ((2 : ℝ) * (3 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM1]; congr 1; norm_num
        have hK1p : (K1 ^ ((3 / 4 : ℝ))) ^ 2 = K1 ^ ((2 : ℝ) * (3 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hK1]; congr 1; norm_num
        rw [mul_pow, mul_pow, mul_pow, hJ, hM1p, hK1p]
        ring
      exact le_of_eq heq
    have hM_am := Real.rpow_le_rpow (mul_nonneg (sq_nonneg M1) hM2)
      (mass_cubic_amgm hM1 hM2 hM) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hK_am := Real.rpow_le_rpow (mul_nonneg (sq_nonneg K1) hK2)
      (kinetic_cubic_amgm hK1 hK2 hK) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h3 : (L3_1 ^ 2 * L3_2) ^ 3 ≤
        (((2 : ℝ) ^ ((3 / 4 : ℝ)) / (3 * Real.sqrt 3)) * constC3 *
          J1 ^ (-(1 / 3 : ℝ)) * J2 ^ (-(1 / 6 : ℝ)) * M ^ ((3 / 4 : ℝ)) * K ^ ((3 / 4 : ℝ))) ^ 3 := by
      have hstep :
          constC3 ^ 3 * J1 ^ (-(1 : ℝ)) * J2 ^ (-(1 / 2 : ℝ)) *
            (M1 ^ 2 * M2) ^ ((3 / 4 : ℝ)) * (K1 ^ 2 * K2) ^ ((3 / 4 : ℝ)) ≤
          constC3 ^ 3 * J1 ^ (-(1 : ℝ)) * J2 ^ (-(1 / 2 : ℝ)) *
            ((2 / 27 : ℝ) * M ^ 3) ^ ((3 / 4 : ℝ)) * ((4 / 27 : ℝ) * K ^ 3) ^ ((3 / 4 : ℝ)) := by
        have hmk := mul_le_mul hM_am hK_am (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
        have hpref : 0 ≤ constC3 ^ 3 * J1 ^ (-(1 : ℝ)) * J2 ^ (-(1 / 2 : ℝ)) := by positivity
        have := mul_le_mul_of_nonneg_left hmk hpref
        linarith
      refine le_trans h2 (le_trans hstep (le_of_eq ?_))
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hM_nn 3),
        Real.mul_rpow (by norm_num) (pow_nonneg hK_nn 3),
        show M ^ 3 = M ^ ((3 : ℝ)) from (Real.rpow_natCast M 3).symm,
        show K ^ 3 = K ^ ((3 : ℝ)) from (Real.rpow_natCast K 3).symm,
        ← Real.rpow_mul hM_nn, ← Real.rpow_mul hK_nn]
      have hJ1p : (J1 ^ (-(1 / 3 : ℝ))) ^ 3 = J1 ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hJ1.le]; norm_num
      have hJ2p : (J2 ^ (-(1 / 6 : ℝ))) ^ 3 = J2 ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hJ2.le]; norm_num
      have hMp : (M ^ ((3 / 4 : ℝ))) ^ 3 = M ^ ((3 : ℝ) * (3 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nn]; congr 1; norm_num
      have hKp : (K ^ ((3 / 4 : ℝ))) ^ 3 = K ^ ((3 : ℝ) * (3 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK_nn]; congr 1; norm_num
      have hconst : ((2 / 27 : ℝ) ^ ((3 / 4 : ℝ))) * ((4 / 27 : ℝ) ^ ((3 / 4 : ℝ))) =
          ((2 : ℝ) ^ ((3 / 4 : ℝ)) / (3 * Real.sqrt 3)) ^ 3 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num),
          show (2 / 27 : ℝ) * (4 / 27 : ℝ) = (2 : ℝ) ^ (3 : ℕ) / (27 : ℝ) ^ (2 : ℕ) by norm_num,
          Real.div_rpow (by positivity) (by positivity),
          div_pow,
          ← Real.rpow_natCast ((2 : ℝ) ^ ((3 / 4 : ℝ))) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((3 : ℕ) : ℝ) * (3 / 4 : ℝ) = (3 / 4 : ℝ) * ((3 : ℕ) : ℝ) by ring]
        congr 1
        have h27 : ((27 : ℝ) ^ (2 : ℕ)) ^ ((3 / 4 : ℝ)) = 27 * Real.sqrt 27 := by
          rw [← Real.rpow_natCast (27 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 27),
            show ((2 : ℕ) : ℝ) * (3 / 4 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
            Real.rpow_add (by norm_num : (0 : ℝ) < 27), Real.rpow_one, Real.sqrt_eq_rpow]
        have h3s : (3 * Real.sqrt 3) ^ 3 = 27 * Real.sqrt 27 := by
          have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have h27s : Real.sqrt 27 = 3 * Real.sqrt 3 := by
            rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by norm_num)]
          have hcube3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
            rw [pow_succ, hsq3]
          rw [h27s, mul_pow, hcube3]
          ring
        rw [h27, h3s]
      simp only [mul_pow, hJ1p, hJ2p, hMp, hKp]
      rw [← hconst]
      ring
    have hcube_root : L3_1 ^ 2 * L3_2 ≤
        ((2 : ℝ) ^ ((3 / 4 : ℝ)) / (3 * Real.sqrt 3)) * constC3 *
          J1 ^ (-(1 / 3 : ℝ)) * J2 ^ (-(1 / 6 : ℝ)) * M ^ ((3 / 4 : ℝ)) * K ^ ((3 / 4 : ℝ)) := by
      by_contra hlt
      have hgt := lt_of_not_ge hlt
      have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
      linarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans hI_sym hcube_root) hκ.le
    linarith [show κ * (((2 : ℝ) ^ ((3 / 4 : ℝ)) / (3 * Real.sqrt 3)) * constC3 *
        J1 ^ (-(1 / 3 : ℝ)) * J2 ^ (-(1 / 6 : ℝ)) * M ^ ((3 / 4 : ℝ)) * K ^ ((3 / 4 : ℝ))) =
      ((2 : ℝ) ^ ((3 / 4 : ℝ)) / (3 * Real.sqrt 3)) * κ * constC3 *
        J1 ^ (-(1 / 3 : ℝ)) * J2 ^ (-(1 / 6 : ℝ)) * M ^ ((3 / 4 : ℝ)) * K ^ ((3 / 4 : ℝ)) by ring]
  · -- Branch 2: Asymmetric Hölder `L4_1² √M2`
    have hM_prod : M1 ^ ((1 / 4 : ℝ)) * Real.sqrt M2 ≤ (3 : ℝ) ^ (-(3 / 4 : ℝ)) * M ^ ((3 / 4 : ℝ)) := by
      have h4 : (M1 ^ ((1 / 4 : ℝ)) * Real.sqrt M2) ^ 4 = M1 * M2 ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (M1 ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hM1,
          show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
          show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hM2]
      have ham := three_term_am_gm hM1 hM2 hM2
      have hsum : M1 + M2 + M2 = M := by linarith
      rw [hsum] at ham
      have ham3 := pow_le_pow_left₀ (by positivity) ham 3
      rw [mul_pow, ← Real.rpow_natCast ((M1 * M2 * M2) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
        Real.rpow_one] at ham3
      have hM1M2 : M1 * M2 ^ 2 ≤ M ^ 3 / 27 := by nlinarith
      have h4_le : (M1 ^ ((1 / 4 : ℝ)) * Real.sqrt M2) ^ 4 ≤
          ((3 : ℝ) ^ (-(3 / 4 : ℝ)) * M ^ ((3 / 4 : ℝ))) ^ 4 := by
        rw [h4, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (-(3 / 4 : ℝ))) 4,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
          ← Real.rpow_natCast (M ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hM_nn,
          show -(3 / 4 : ℝ) * (4 : ℕ) = -(3 : ℝ) by norm_num,
          show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          show (3 : ℝ) ^ (3 : ℝ) = 27 by norm_num,
          show M ^ (3 : ℝ) = M ^ 3 from Real.rpow_natCast M 3]
        linarith
      by_contra hlt
      have hgt := lt_of_not_ge hlt
      have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 4 ≠ 0)
      linarith
    have hK_le : K1 ^ ((3 / 4 : ℝ)) ≤ K ^ ((3 / 4 : ℝ)) :=
      Real.rpow_le_rpow hK1 (by linarith) (by norm_num)
    have hstep1 : L4_1 ^ 2 * Real.sqrt M2 ≤
        constC3 * J1 ^ (-(1 / 2 : ℝ)) * (M1 ^ ((1 / 4 : ℝ)) * Real.sqrt M2) * K1 ^ ((3 / 4 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hGN4 (Real.sqrt_nonneg M2)
      linarith
    have hstep2 :
        constC3 * J1 ^ (-(1 / 2 : ℝ)) * (M1 ^ ((1 / 4 : ℝ)) * Real.sqrt M2) * K1 ^ ((3 / 4 : ℝ)) ≤
        constC3 * J1 ^ (-(1 / 2 : ℝ)) * ((3 : ℝ) ^ (-(3 / 4 : ℝ)) * M ^ ((3 / 4 : ℝ))) * K ^ ((3 / 4 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hM_prod (by positivity : 0 ≤ constC3 * J1 ^ (-(1 / 2 : ℝ)))
      exact mul_le_mul h1 hK_le (Real.rpow_nonneg hK1 _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (le_trans hI_asym (le_trans hstep1 hstep2)) hκ.le
    linarith [show κ * (constC3 * J1 ^ (-(1 / 2 : ℝ)) *
        ((3 : ℝ) ^ (-(3 / 4 : ℝ)) * M ^ ((3 / 4 : ℝ))) * K ^ ((3 / 4 : ℝ))) =
      (3 : ℝ) ^ (-(3 / 4 : ℝ)) * κ * constC3 * J1 ^ (-(1 / 2 : ℝ)) * M ^ ((3 / 4 : ℝ)) * K ^ ((3 / 4 : ℝ)) by ring]

/-! ## 4. Theorem 5A: 3D Coercivity Root, Young Ceiling, & Heisenberg–Weyl Floors -/

/-- Theorem 5 (5A) — Coercivity lower bound, unique upper root, Young closed-form ceiling,
and Heisenberg–Weyl duration & 3D light-bullet volume floors (Eqs. (46)–(47)). -/
theorem law5A_coercivity_and_floors
    {Γ3 M E_eff K_δ c_perp1 c_perp2 c_t1 c_t2 : ℝ}
    (hΓ : 0 < Γ3) (hM : 0 < M) (hK : 0 ≤ K_δ)
    (hcp1 : 0 < c_perp1) (hcp2 : 0 < c_perp2) (hct1 : 0 < c_t1) (hct2 : 0 < c_t2)
    (h_energy : law5Phi3 Γ3 M K_δ ≤ E_eff) :
    -(27 / 256 : ℝ) * Γ3 ^ 4 * M ^ 3 ≤ E_eff ∧
    (∃! K_root : ℝ, IsLaw5UpperRoot3 Γ3 M E_eff K_root) ∧
    (∀ K_root : ℝ, IsLaw5UpperRoot3 Γ3 M E_eff K_root →
      K_δ ≤ K_root ∧ K_root ≤ law5Kmax3Closed Γ3 M E_eff) ∧
    (∀ K_root : ℝ, IsLaw5UpperRoot3 Γ3 M E_eff K_root →
      ∀ K_x K_y K_t wx wy τ_MR : ℝ,
        0 ≤ K_x → 0 ≤ K_y → 0 ≤ K_t → K_x + K_y + K_t = K_δ →
        0 < wx → 0 < wy → 0 < τ_MR →
        let c_pmin := min c_perp1 ((1 / 2 : ℝ) * c_perp2)
        let c_tmin := min c_t1 ((1 / 2 : ℝ) * c_t2)
        -- Folland–Sitaram (1997) Thm 1.1 Heisenberg–Weyl uncertainty inequalities in H¹
        c_pmin * M / (4 * wx ^ 2) ≤ K_x →
        c_pmin * M / (4 * wy ^ 2) ≤ K_y →
        c_tmin * M / (4 * τ_MR ^ 2) ≤ K_t →
        (1 / 2 : ℝ) * Real.sqrt (c_tmin * M / K_root) ≤ τ_MR ∧
        (3 * Real.sqrt 3 / 8) * c_pmin * c_tmin ^ ((1 / 2 : ℝ)) *
            (M / K_root) ^ ((3 / 2 : ℝ)) ≤ wx * wy * τ_MR) := by
  set A := Γ3 * M ^ ((3 / 4 : ℝ))
  have hA_pos : 0 < A := mul_pos hΓ (Real.rpow_pos_of_pos hM _)
  have hA4 : A ^ 4 = Γ3 ^ 4 * M ^ 3 := by
    simp only [A, mul_pow]
    rw [← Real.rpow_natCast (M ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hM.le]
    norm_num
  -- Algebraic key: for any t ≥ 0, `t⁴ - A t³ ≥ -(27/256) A⁴` and `t⁴ - A t³ ≥ (1/2) t⁴ - (27/32) A⁴`
  have hpoly_lb : ∀ t : ℝ, 0 ≤ t → -(27 / 256 : ℝ) * A ^ 4 ≤ t ^ 4 - A * t ^ 3 := by
    intro t ht
    have hid : t ^ 4 - A * t ^ 3 + (27 / 256 : ℝ) * A ^ 4 =
        (t - (3 / 4 : ℝ) * A) ^ 2 * (t ^ 2 + (1 / 2 : ℝ) * A * t + (3 / 16 : ℝ) * A ^ 2) := by ring
    nlinarith [sq_nonneg (t - (3 / 4 : ℝ) * A), sq_nonneg t, sq_nonneg A, mul_nonneg hA_pos.le ht]
  have hpoly_young : ∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) * t ^ 4 - (27 / 32 : ℝ) * A ^ 4 ≤ t ^ 4 - A * t ^ 3 := by
    intro t ht
    have hid : t ^ 4 - A * t ^ 3 - ((1 / 2 : ℝ) * t ^ 4 - (27 / 32 : ℝ) * A ^ 4) =
        (1 / 2 : ℝ) * (t - (3 / 2 : ℝ) * A) ^ 2 * (t ^ 2 + A * t + (3 / 4 : ℝ) * A ^ 2) := by ring
    nlinarith [sq_nonneg (t - (3 / 2 : ℝ) * A), sq_nonneg t, sq_nonneg A, mul_nonneg hA_pos.le ht]
  have hphi_rew : ∀ K : ℝ, 0 ≤ K → law5Phi3 Γ3 M K = (K ^ ((1 / 4 : ℝ))) ^ 4 - A * (K ^ ((1 / 4 : ℝ))) ^ 3 := by
    intro K hKn
    unfold law5Phi3
    have h4 : (K ^ ((1 / 4 : ℝ))) ^ 4 = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hKn]; norm_num
    have h3 : (K ^ ((1 / 4 : ℝ))) ^ 3 = K ^ ((3 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hKn]; norm_num
    rw [h4, h3]
  have hE_lb : -(27 / 256 : ℝ) * Γ3 ^ 4 * M ^ 3 ≤ E_eff := by
    have h1 := hpoly_lb (K_δ ^ ((1 / 4 : ℝ))) (Real.rpow_nonneg hK _)
    rw [← hphi_rew K_δ hK, hA4] at h1
    linarith
  -- Strict monotonicity of `φ₃` on `[K_crit, ∞)` via exact polynomial factorization
  set t_crit := (3 / 4 : ℝ) * A
  set K_crit := ((3 / 4 : ℝ) * Γ3 * M ^ ((3 / 4 : ℝ))) ^ 4
  have hKcrit_eq : K_crit = t_crit ^ 4 := by simp only [K_crit, t_crit, A]; ring
  have hKcrit_pos : 0 < K_crit := by rw [hKcrit_eq]; exact pow_pos (by positivity) 4
  have hphi_strict : ∀ K1 K2 : ℝ, K_crit ≤ K1 → K1 < K2 → law5Phi3 Γ3 M K1 < law5Phi3 Γ3 M K2 := by
    intro K1 K2 hK1 hlt
    have hK1_nn : 0 ≤ K1 := le_trans hKcrit_pos.le hK1
    have hK2_nn : 0 ≤ K2 := le_trans hK1_nn hlt.le
    rw [hphi_rew K1 hK1_nn, hphi_rew K2 hK2_nn]
    set t1 := K1 ^ ((1 / 4 : ℝ))
    set t2 := K2 ^ ((1 / 4 : ℝ))
    have ht1_ge : t_crit ≤ t1 := by
      have h1 : t_crit = K_crit ^ ((1 / 4 : ℝ)) := by
        rw [hKcrit_eq, ← Real.rpow_natCast t_crit 4, ← Real.rpow_mul (by positivity : 0 ≤ t_crit)]
        norm_num
      rw [h1]; exact Real.rpow_le_rpow hKcrit_pos.le hK1 (by norm_num)
    have ht_lt : t1 < t2 := Real.rpow_lt_rpow hK1_nn hlt (by norm_num)
    have hfac : (t2 ^ 4 - A * t2 ^ 3) - (t1 ^ 4 - A * t1 ^ 3) =
        (t2 - t1) * ((t2 ^ 3 + t2 ^ 2 * t1 + t2 * t1 ^ 2 + t1 ^ 3) -
          A * (t2 ^ 2 + t2 * t1 + t1 ^ 2)) := by ring
    have hpos_br : 0 < (t2 ^ 3 + t2 ^ 2 * t1 + t2 * t1 ^ 2 + t1 ^ 3) -
        A * (t2 ^ 2 + t2 * t1 + t1 ^ 2) := by
      have ht1_pos : 0 < t1 := lt_of_lt_of_le (by positivity) ht1_ge
      have hA_le : A ≤ (4 / 3 : ℝ) * t1 := by simp only [t_crit] at ht1_ge; linarith
      have hq : 0 < t2 ^ 2 + t2 * t1 + t1 ^ 2 := by nlinarith
      have hdiff : (t2 ^ 3 + t2 ^ 2 * t1 + t2 * t1 ^ 2 + t1 ^ 3) -
          (4 / 3 : ℝ) * t1 * (t2 ^ 2 + t2 * t1 + t1 ^ 2) =
          (t2 - t1) * (t2 ^ 2 + (2 / 3 : ℝ) * t2 * t1 + (1 / 3 : ℝ) * t1 ^ 2) := by ring
      have h1 : 0 < (t2 - t1) * (t2 ^ 2 + (2 / 3 : ℝ) * t2 * t1 + (1 / 3 : ℝ) * t1 ^ 2) :=
        mul_pos (by linarith) (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_right hA_le hq.le]
    nlinarith [mul_pos (show 0 < t2 - t1 by linarith) hpos_br]
  have huniq : ∃! K_root : ℝ, IsLaw5UpperRoot3 Γ3 M E_eff K_root := by
    set K_hi := max K_crit (law5Kmax3Closed Γ3 M E_eff)
    have hcont : ContinuousOn (law5Phi3 Γ3 M) (Set.Icc K_crit K_hi) := by
      unfold law5Phi3
      exact continuousOn_id.sub (continuousOn_const.mul (Continuous.continuousOn (by fun_prop)))
    have hlo : law5Phi3 Γ3 M K_crit = -(27 / 256 : ℝ) * Γ3 ^ 4 * M ^ 3 := by
      rw [hphi_rew K_crit hKcrit_pos.le]
      have ht : K_crit ^ ((1 / 4 : ℝ)) = t_crit := by
        rw [hKcrit_eq, ← Real.rpow_natCast t_crit 4, ← Real.rpow_mul (by positivity : 0 ≤ t_crit)]
        norm_num
      rw [ht]
      have hpoly_val : t_crit ^ 4 - A * t_crit ^ 3 = -(27 / 256 : ℝ) * A ^ 4 := by
        simp only [t_crit]; ring
      rw [hpoly_val, hA4]; ring
    have hhi : E_eff ≤ law5Phi3 Γ3 M K_hi := by
      have hKhi_nn : 0 ≤ K_hi := le_trans hKcrit_pos.le (le_max_left _ _)
      have hy := hpoly_young (K_hi ^ ((1 / 4 : ℝ))) (Real.rpow_nonneg hKhi_nn _)
      have h4 : (K_hi ^ ((1 / 4 : ℝ))) ^ 4 = K_hi := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hKhi_nn]; norm_num
      rw [← hphi_rew K_hi hKhi_nn, h4, hA4] at hy
      have hle : law5Kmax3Closed Γ3 M E_eff ≤ K_hi := le_max_right _ _
      unfold law5Kmax3Closed at hle
      linarith
    obtain ⟨Kr, hKr_mem, hKr_eq⟩ := intermediate_value_Icc (le_max_left K_crit _) hcont ⟨by linarith, hhi⟩
    refine ⟨Kr, ⟨hKr_mem.1, hKr_eq⟩, ?_⟩
    intro K2 ⟨hK2_ge, hK2_eq⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hphi_strict K2 Kr hK2_ge hlt]
    · linarith [hphi_strict Kr K2 hKr_mem.1 hgt]
  have hK_bounds : ∀ K_root : ℝ, IsLaw5UpperRoot3 Γ3 M E_eff K_root →
      K_δ ≤ K_root ∧ K_root ≤ law5Kmax3Closed Γ3 M E_eff := by
    intro Kr ⟨hKr_ge, hKr_eq⟩
    have hKr_nn : 0 ≤ Kr := le_trans hKcrit_pos.le hKr_ge
    constructor
    · by_contra hgt
      have hlt : Kr < K_δ := lt_of_not_ge hgt
      linarith [hphi_strict Kr K_δ hKr_ge hlt]
    · have hy := hpoly_young (Kr ^ ((1 / 4 : ℝ))) (Real.rpow_nonneg hKr_nn _)
      have h4 : (Kr ^ ((1 / 4 : ℝ))) ^ 4 = Kr := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hKr_nn]; norm_num
      rw [← hphi_rew Kr hKr_nn, h4, hA4, hKr_eq] at hy
      unfold law5Kmax3Closed; linarith
  refine ⟨hE_lb, huniq, hK_bounds, ?_⟩
  intro Kr hKr K_x K_y K_t wx wy τ_MR hKx hKy hKt hKsum hwx hwy hτ
  dsimp only
  set c_pmin := min c_perp1 ((1 / 2 : ℝ) * c_perp2)
  set c_tmin := min c_t1 ((1 / 2 : ℝ) * c_t2)
  have hcp_pos : 0 < c_pmin := lt_min hcp1 (by positivity)
  have hct_pos : 0 < c_tmin := lt_min hct1 (by positivity)
  have hKr_pos : 0 < Kr := lt_of_lt_of_le hKcrit_pos hKr.1
  have hKδ_le : K_δ ≤ Kr := (hK_bounds Kr hKr).1
  intro hHW_x hHW_y hHW_t
  constructor
  · -- Duration floor `τ_MR ≥ (1/2) √(c_tmin * M / K_root)`
    have hKt_le : K_t ≤ Kr := by linarith
    have h1 : c_tmin * M / (4 * τ_MR ^ 2) ≤ Kr := le_trans hHW_t hKt_le
    have h2 : c_tmin * M / Kr ≤ 4 * τ_MR ^ 2 := by
      rw [div_le_iff₀ hKr_pos]
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    have h3 := Real.sqrt_le_sqrt h2
    have h4 : Real.sqrt (4 * τ_MR ^ 2) = 2 * τ_MR := by
      rw [show 4 * τ_MR ^ 2 = (2 * τ_MR) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    linarith
  · -- 3D volume floor via 3-term AM–GM on `K_x + K_y + K_t = K_δ ≤ K_root`
    have ham := three_term_am_gm hKx hKy hKt
    have hprod_K : (K_x * K_y * K_t) ^ ((1 / 3 : ℝ)) ≤ Kr / 3 := by linarith
    have hprod_K3 : K_x * K_y * K_t ≤ (Kr / 3) ^ 3 := by
      have h3 := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hprod_K 3
      rwa [← Real.rpow_natCast ((K_x * K_y * K_t) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
        Real.rpow_one] at h3
    have hprod_lb :
        (c_pmin * M / (4 * wx ^ 2)) * (c_pmin * M / (4 * wy ^ 2)) * (c_tmin * M / (4 * τ_MR ^ 2)) ≤
          (Kr / 3) ^ 3 := by
      have h12 := mul_le_mul hHW_x hHW_y (by positivity) hKx
      have h123 := mul_le_mul h12 hHW_t (by positivity) (mul_nonneg hKx hKy)
      exact le_trans h123 hprod_K3
    have hV2_lb : (27 / 64 : ℝ) * c_pmin ^ 2 * c_tmin * (M / Kr) ^ 3 ≤ (wx * wy * τ_MR) ^ 2 := by
      have hpos_V : 0 < 64 * (wx * wy * τ_MR) ^ 2 := by positivity
      have hlhs_rew :
          (c_pmin * M / (4 * wx ^ 2)) * (c_pmin * M / (4 * wy ^ 2)) * (c_tmin * M / (4 * τ_MR ^ 2)) =
            (c_pmin ^ 2 * c_tmin * M ^ 3) / (64 * (wx * wy * τ_MR) ^ 2) := by ring
      rw [hlhs_rew, div_le_iff₀ hpos_V] at hprod_lb
      have hdiv := div_le_div_of_nonneg_right hprod_lb (by positivity : 0 ≤ 64 * (Kr / 3) ^ 3)
      have hrew1 : c_pmin ^ 2 * c_tmin * M ^ 3 / (64 * (Kr / 3) ^ 3) =
          (27 / 64 : ℝ) * c_pmin ^ 2 * c_tmin * (M / Kr) ^ 3 := by
        field_simp [hKr_pos.ne']; ring
      have hrew2 : (Kr / 3) ^ 3 * (64 * (wx * wy * τ_MR) ^ 2) / (64 * (Kr / 3) ^ 3) =
          (wx * wy * τ_MR) ^ 2 := by
        field_simp [hKr_pos.ne']
      linarith
    have hsq := Real.sqrt_le_sqrt hV2_lb
    rw [Real.sqrt_sq (by positivity)] at hsq
    have hlhs_sqrt : Real.sqrt ((27 / 64 : ℝ) * c_pmin ^ 2 * c_tmin * (M / Kr) ^ 3) =
        (3 * Real.sqrt 3 / 8) * c_pmin * c_tmin ^ ((1 / 2 : ℝ)) * (M / Kr) ^ ((3 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq hcp_pos.le, Real.sqrt_eq_rpow c_tmin,
        Real.sqrt_eq_rpow ((M / Kr) ^ 3), ← Real.rpow_natCast (M / Kr) 3,
        ← Real.rpow_mul (div_nonneg hM.le hKr_pos.le),
        show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = (3 / 2 : ℝ) by norm_num]
      congr 1; congr 1; congr 1
      rw [Real.sqrt_div (by norm_num),
        show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [hlhs_sqrt] at hsq

/-- Theorem 5 (5A) — Individual component duration and 3D volume floors whenever `M_m > 0`
(Eq. (47) companion clause): `τ_{rms,m} ≥ (1/2) √(c_{t,m} M_m / K_root)` and
`w_{x,m} w_{y,m} τ_{rms,m} ≥ J_m (3 M_m / (4 K_root))^(3/2)`. -/
theorem law5A_component_floors
    {c_perp c_t M_m K_x K_y K_t K_root w_x w_y τ_rms : ℝ}
    (hcp : 0 < c_perp) (hct : 0 < c_t) (hMm : 0 < M_m) (hKr : 0 < K_root)
    (hKx : 0 ≤ K_x) (hKy : 0 ≤ K_y) (hKt : 0 ≤ K_t)
    (hKsum : K_x + K_y + K_t ≤ K_root)
    (hwx : 0 < w_x) (hwy : 0 < w_y) (hτ : 0 < τ_rms)
    (hHW_x : c_perp * M_m / (4 * w_x ^ 2) ≤ K_x)
    (hHW_y : c_perp * M_m / (4 * w_y ^ 2) ≤ K_y)
    (hHW_t : c_t * M_m / (4 * τ_rms ^ 2) ≤ K_t) :
    (1 / 2 : ℝ) * Real.sqrt (c_t * M_m / K_root) ≤ τ_rms ∧
      (c_perp * Real.sqrt c_t) * (3 * M_m / (4 * K_root)) ^ ((3 / 2 : ℝ)) ≤
        w_x * w_y * τ_rms := by
  constructor
  · have h1 : c_t * M_m / (4 * τ_rms ^ 2) ≤ K_root := le_trans hHW_t (by linarith)
    have h2 : c_t * M_m / K_root ≤ 4 * τ_rms ^ 2 := by
      rw [div_le_iff₀ hKr]; rw [div_le_iff₀ (by positivity)] at h1; linarith
    have h3 := Real.sqrt_le_sqrt h2
    have h4 : Real.sqrt (4 * τ_rms ^ 2) = 2 * τ_rms := by
      rw [show 4 * τ_rms ^ 2 = (2 * τ_rms) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    linarith
  · have ham := three_term_am_gm hKx hKy hKt
    have hprod_K : (K_x * K_y * K_t) ^ ((1 / 3 : ℝ)) ≤ K_root / 3 := by linarith
    have hprod_K3 : K_x * K_y * K_t ≤ (K_root / 3) ^ 3 := by
      have h3 := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hprod_K 3
      rwa [← Real.rpow_natCast ((K_x * K_y * K_t) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
        Real.rpow_one] at h3
    have hprod_lb :
        (c_perp * M_m / (4 * w_x ^ 2)) * (c_perp * M_m / (4 * w_y ^ 2)) *
          (c_t * M_m / (4 * τ_rms ^ 2)) ≤ (K_root / 3) ^ 3 := by
      have h12 := mul_le_mul hHW_x hHW_y (by positivity) hKx
      exact le_trans (mul_le_mul h12 hHW_t (by positivity) (mul_nonneg hKx hKy)) hprod_K3
    have hV2_lb : c_perp ^ 2 * c_t * (3 * M_m / (4 * K_root)) ^ 3 ≤ (w_x * w_y * τ_rms) ^ 2 := by
      have hpos_V : 0 < 64 * (w_x * w_y * τ_rms) ^ 2 := by positivity
      have hlhs : (c_perp * M_m / (4 * w_x ^ 2)) * (c_perp * M_m / (4 * w_y ^ 2)) *
          (c_t * M_m / (4 * τ_rms ^ 2)) =
          (c_perp ^ 2 * c_t * M_m ^ 3) / (64 * (w_x * w_y * τ_rms) ^ 2) := by ring
      rw [hlhs, div_le_iff₀ hpos_V] at hprod_lb
      have hdiv := div_le_div_of_nonneg_right hprod_lb (by positivity : 0 ≤ 64 * (K_root / 3) ^ 3)
      have hrew1 : c_perp ^ 2 * c_t * M_m ^ 3 / (64 * (K_root / 3) ^ 3) =
          c_perp ^ 2 * c_t * (3 * M_m / (4 * K_root)) ^ 3 := by
        field_simp [hKr.ne']; ring
      have hrew2 : (K_root / 3) ^ 3 * (64 * (w_x * w_y * τ_rms) ^ 2) / (64 * (K_root / 3) ^ 3) =
          (w_x * w_y * τ_rms) ^ 2 := by
        field_simp [hKr.ne']
      linarith
    have hsq := Real.sqrt_le_sqrt hV2_lb
    rw [Real.sqrt_sq (by positivity)] at hsq
    have hlhs_sqrt : Real.sqrt (c_perp ^ 2 * c_t * (3 * M_m / (4 * K_root)) ^ 3) =
        (c_perp * Real.sqrt c_t) * (3 * M_m / (4 * K_root)) ^ ((3 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcp.le,
        Real.sqrt_eq_rpow ((3 * M_m / (4 * K_root)) ^ 3),
        ← Real.rpow_natCast (3 * M_m / (4 * K_root)) 3,
        ← Real.rpow_mul (by positivity), show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = (3 / 2 : ℝ) by norm_num]
    rwa [hlhs_sqrt] at hsq

/-! ## 5. Theorem 5B: 1D Coupled Cubic Bound (`Γ₁`), Coercivity Root, Young Ceiling, & Duration Floor -/

/-- Step 3 (1D): Coupled cubic nonlinear bound `κ I_cubic ≤ Γ₁ M^(5/4) K^(1/4)` from
the 1D Sz.-Nagy / Weinstein Gagliardo–Nirenberg inequality and 1D Agmon inequality
`‖A₁‖_∞ ‖A₁‖₂ ≤ c_{t,1}^(-1/4) M₁^(3/4) K₁^(1/4)` (both symmetric and asymmetric branches). -/
theorem law5B_coupled_cubic_bound
    {κ ct1 ct2 M1 M2 M K1 K2 K I_cubic L3_1 L3_2 Linf_1 : ℝ}
    (hκ : 0 < κ) (hct1 : 0 < ct1) (hct2 : 0 < ct2)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM : M1 + 2 * M2 = M)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK : K1 + K2 = K)
    (hL3_1 : 0 ≤ L3_1) (hL3_2 : 0 ≤ L3_2)
    (hI_sym : I_cubic ≤ L3_1 ^ 2 * L3_2)
    (hI_asym : I_cubic ≤ Linf_1 * Real.sqrt M1 * Real.sqrt M2)
    (hGN1 : L3_1 ^ 3 ≤ constC1 * ct1 ^ (-(1 / 4 : ℝ)) * M1 ^ ((5 / 4 : ℝ)) * K1 ^ ((1 / 4 : ℝ)))
    (hGN2 : L3_2 ^ 3 ≤ constC1 * ct2 ^ (-(1 / 4 : ℝ)) * M2 ^ ((5 / 4 : ℝ)) * K2 ^ ((1 / 4 : ℝ)))
    (hAgmon : Linf_1 * Real.sqrt M1 ≤ ct1 ^ (-(1 / 4 : ℝ)) * M1 ^ ((3 / 4 : ℝ)) * K1 ^ ((1 / 4 : ℝ))) :
    κ * I_cubic ≤ law5Gamma1 κ ct1 ct2 * M ^ ((5 / 4 : ℝ)) * K ^ ((1 / 4 : ℝ)) := by
  have hM_nn : 0 ≤ M := by linarith
  have hK_nn : 0 ≤ K := by linarith
  have hC1_pos : 0 < constC1 := Real.rpow_pos_of_pos (by norm_num) _
  unfold law5Gamma1
  rw [min_mul_of_nonneg _ _ (Real.rpow_nonneg hM_nn _),
    min_mul_of_nonneg _ _ (Real.rpow_nonneg hK_nn _)]
  apply le_min
  · -- Branch 1: Symmetric 1D Hölder `L3_1² L3_2`
    have h1 : (L3_1 ^ 2 * L3_2) ^ 3 = (L3_1 ^ 3) ^ 2 * L3_2 ^ 3 := by ring
    have h2 : (L3_1 ^ 2 * L3_2) ^ 3 ≤
        constC1 ^ 3 * ct1 ^ (-(1 / 2 : ℝ)) * ct2 ^ (-(1 / 4 : ℝ)) *
          (M1 ^ 2 * M2) ^ ((5 / 4 : ℝ)) * (K1 ^ 2 * K2) ^ ((1 / 4 : ℝ)) := by
      rw [h1]
      have hsq := pow_le_pow_left₀ (pow_nonneg hL3_1 3) hGN1 2
      have hmul := mul_le_mul hsq hGN2 (pow_nonneg hL3_2 3) (by positivity)
      refine le_trans hmul (le_of_eq ?_)
      rw [Real.mul_rpow (sq_nonneg M1) hM2, Real.mul_rpow (sq_nonneg K1) hK2,
        show M1 ^ 2 = M1 ^ ((2 : ℝ)) from (Real.rpow_natCast M1 2).symm,
        show K1 ^ 2 = K1 ^ ((2 : ℝ)) from (Real.rpow_natCast K1 2).symm,
        ← Real.rpow_mul hM1, ← Real.rpow_mul hK1]
      have hc1 : (ct1 ^ (-(1 / 4 : ℝ))) ^ 2 = ct1 ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hct1.le]; norm_num
      have hM1p : (M1 ^ ((5 / 4 : ℝ))) ^ 2 = M1 ^ ((2 : ℝ) * (5 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM1]; congr 1; norm_num
      have hK1p : (K1 ^ ((1 / 4 : ℝ))) ^ 2 = K1 ^ ((2 : ℝ) * (1 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK1]; congr 1; norm_num
      rw [mul_pow, mul_pow, mul_pow, hc1, hM1p, hK1p]; ring
    have hM_am := Real.rpow_le_rpow (mul_nonneg (sq_nonneg M1) hM2)
      (mass_cubic_amgm hM1 hM2 hM) (by norm_num : (0 : ℝ) ≤ 5 / 4)
    have hK_am := Real.rpow_le_rpow (mul_nonneg (sq_nonneg K1) hK2)
      (kinetic_cubic_amgm hK1 hK2 hK) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h3 : (L3_1 ^ 2 * L3_2) ^ 3 ≤
        (((2 : ℝ) ^ ((7 / 12 : ℝ)) / (3 * Real.sqrt 3)) * constC1 *
          ct1 ^ (-(1 / 6 : ℝ)) * ct2 ^ (-(1 / 12 : ℝ)) * M ^ ((5 / 4 : ℝ)) * K ^ ((1 / 4 : ℝ))) ^ 3 := by
      have hstep :
          constC1 ^ 3 * ct1 ^ (-(1 / 2 : ℝ)) * ct2 ^ (-(1 / 4 : ℝ)) *
            (M1 ^ 2 * M2) ^ ((5 / 4 : ℝ)) * (K1 ^ 2 * K2) ^ ((1 / 4 : ℝ)) ≤
          constC1 ^ 3 * ct1 ^ (-(1 / 2 : ℝ)) * ct2 ^ (-(1 / 4 : ℝ)) *
            ((2 / 27 : ℝ) * M ^ 3) ^ ((5 / 4 : ℝ)) * ((4 / 27 : ℝ) * K ^ 3) ^ ((1 / 4 : ℝ)) := by
        have hmk := mul_le_mul hM_am hK_am (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
        have hpref : 0 ≤ constC1 ^ 3 * ct1 ^ (-(1 / 2 : ℝ)) * ct2 ^ (-(1 / 4 : ℝ)) := by positivity
        linarith [mul_le_mul_of_nonneg_left hmk hpref]
      refine le_trans h2 (le_trans hstep (le_of_eq ?_))
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hM_nn 3),
        Real.mul_rpow (by norm_num) (pow_nonneg hK_nn 3),
        show M ^ 3 = M ^ ((3 : ℝ)) from (Real.rpow_natCast M 3).symm,
        show K ^ 3 = K ^ ((3 : ℝ)) from (Real.rpow_natCast K 3).symm,
        ← Real.rpow_mul hM_nn, ← Real.rpow_mul hK_nn]
      have hct1p : (ct1 ^ (-(1 / 6 : ℝ))) ^ 3 = ct1 ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hct1.le]; norm_num
      have hct2p : (ct2 ^ (-(1 / 12 : ℝ))) ^ 3 = ct2 ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hct2.le]; norm_num
      have hMp : (M ^ ((5 / 4 : ℝ))) ^ 3 = M ^ ((3 : ℝ) * (5 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nn]; congr 1; norm_num
      have hKp : (K ^ ((1 / 4 : ℝ))) ^ 3 = K ^ ((3 : ℝ) * (1 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK_nn]; congr 1; norm_num
      have hconst : ((2 / 27 : ℝ) ^ ((5 / 4 : ℝ))) * ((4 / 27 : ℝ) ^ ((1 / 4 : ℝ))) =
          ((2 : ℝ) ^ ((7 / 12 : ℝ)) / (3 * Real.sqrt 3)) ^ 3 := by
        have h4r : (4 : ℝ) ^ ((1 / 4 : ℝ)) = (2 : ℝ) ^ ((1 / 2 : ℝ)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ ((2 : ℝ)) by norm_num,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; norm_num
        rw [Real.div_rpow (by norm_num) (by norm_num),
          Real.div_rpow (by norm_num) (by norm_num),
          div_mul_div_comm, h4r,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 27),
          show (5 / 4 : ℝ) + (1 / 2 : ℝ) = (7 / 4 : ℝ) by norm_num,
          show (5 / 4 : ℝ) + (1 / 4 : ℝ) = (3 / 2 : ℝ) by norm_num,
          div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (7 / 12 : ℝ)) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (7 / 12 : ℝ) * ((3 : ℕ) : ℝ) = (7 / 4 : ℝ) by norm_num]
        congr 1
        have h27 : (27 : ℝ) ^ ((3 / 2 : ℝ)) = 27 * Real.sqrt 27 := by
          rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
            Real.rpow_add (by norm_num : (0 : ℝ) < 27), Real.rpow_one, Real.sqrt_eq_rpow]
        have h3s : (3 * Real.sqrt 3) ^ 3 = 27 * Real.sqrt 27 := by
          have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have h27s : Real.sqrt 27 = 3 * Real.sqrt 3 := by
            rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by norm_num)]
          have hcube3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
          rw [h27s, mul_pow, hcube3]; ring
        rw [h27, h3s]
      simp only [mul_pow, hct1p, hct2p, hMp, hKp]
      rw [← hconst]; ring
    have hcube_root : L3_1 ^ 2 * L3_2 ≤
        ((2 : ℝ) ^ ((7 / 12 : ℝ)) / (3 * Real.sqrt 3)) * constC1 *
          ct1 ^ (-(1 / 6 : ℝ)) * ct2 ^ (-(1 / 12 : ℝ)) * M ^ ((5 / 4 : ℝ)) * K ^ ((1 / 4 : ℝ)) := by
      by_contra hlt
      have hgt := lt_of_not_ge hlt
      have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
      linarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans hI_sym hcube_root) hκ.le
    linarith [show κ * (((2 : ℝ) ^ ((7 / 12 : ℝ)) / (3 * Real.sqrt 3)) * constC1 *
        ct1 ^ (-(1 / 6 : ℝ)) * ct2 ^ (-(1 / 12 : ℝ)) * M ^ ((5 / 4 : ℝ)) * K ^ ((1 / 4 : ℝ))) =
      ((2 : ℝ) ^ ((7 / 12 : ℝ)) / (3 * Real.sqrt 3)) * κ * constC1 *
        ct1 ^ (-(1 / 6 : ℝ)) * ct2 ^ (-(1 / 12 : ℝ)) * M ^ ((5 / 4 : ℝ)) * K ^ ((1 / 4 : ℝ)) by ring]
  · -- Branch 2: Asymmetric 1D Agmon `Linf_1 √M1 √M2 ≤ ct1^(-1/4) (M1^(3/4) √M2) K1^(1/4)`
    have hM5 : M1 ^ 3 * M2 ^ 2 ≤ (27 / 3125 : ℝ) * M ^ 5 := by
      have hfac : (27 / 3125 : ℝ) * (M1 + 2 * M2) ^ 5 - M1 ^ 3 * M2 ^ 2 =
          (1 / 3125 : ℝ) * (M1 - 3 * M2) ^ 2 *
            (27 * M1 ^ 3 + 432 * M1 ^ 2 * M2 + 304 * M1 * M2 ^ 2 + 96 * M2 ^ 3) := by ring
      rw [← hM]
      have hq_nn : 0 ≤ 27 * M1 ^ 3 + 432 * M1 ^ 2 * M2 + 304 * M1 * M2 ^ 2 + 96 * M2 ^ 3 := by
        positivity
      nlinarith [sq_nonneg (M1 - 3 * M2)]
    have hM_prod : M1 ^ ((3 / 4 : ℝ)) * Real.sqrt M2 ≤
        ((3 : ℝ) ^ ((3 / 4 : ℝ)) / (5 : ℝ) ^ ((5 / 4 : ℝ))) * M ^ ((5 / 4 : ℝ)) := by
      have h4 : (M1 ^ ((3 / 4 : ℝ)) * Real.sqrt M2) ^ 4 = M1 ^ 3 * M2 ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (M1 ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hM1,
          show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℝ) by norm_num, Real.rpow_ofNat,
          show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hM2]
      have hrhs4 : (((3 : ℝ) ^ ((3 / 4 : ℝ)) / (5 : ℝ) ^ ((5 / 4 : ℝ))) * M ^ ((5 / 4 : ℝ))) ^ 4 =
          (27 / 3125 : ℝ) * M ^ 5 := by
        rw [mul_pow, div_pow,
          ← Real.rpow_natCast ((3 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
          ← Real.rpow_natCast ((5 : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
          ← Real.rpow_natCast (M ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul hM_nn,
          show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℝ) by norm_num,
          show (5 / 4 : ℝ) * (4 : ℕ) = (5 : ℝ) by norm_num,
          show (3 : ℝ) ^ (3 : ℝ) = 27 by norm_num,
          show (5 : ℝ) ^ (5 : ℝ) = 3125 by norm_num,
          Real.rpow_ofNat]
      by_contra hlt
      have hgt := lt_of_not_ge hlt
      have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 4 ≠ 0)
      linarith
    have hK_le : K1 ^ ((1 / 4 : ℝ)) ≤ K ^ ((1 / 4 : ℝ)) :=
      Real.rpow_le_rpow hK1 (by linarith) (by norm_num)
    have hstep1 : Linf_1 * Real.sqrt M1 * Real.sqrt M2 ≤
        ct1 ^ (-(1 / 4 : ℝ)) * (M1 ^ ((3 / 4 : ℝ)) * Real.sqrt M2) * K1 ^ ((1 / 4 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hAgmon (Real.sqrt_nonneg M2)
      linarith
    have hstep2 :
        ct1 ^ (-(1 / 4 : ℝ)) * (M1 ^ ((3 / 4 : ℝ)) * Real.sqrt M2) * K1 ^ ((1 / 4 : ℝ)) ≤
        ct1 ^ (-(1 / 4 : ℝ)) * (((3 : ℝ) ^ ((3 / 4 : ℝ)) / (5 : ℝ) ^ ((5 / 4 : ℝ))) * M ^ ((5 / 4 : ℝ))) *
          K ^ ((1 / 4 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hM_prod (by positivity : 0 ≤ ct1 ^ (-(1 / 4 : ℝ)))
      exact mul_le_mul h1 hK_le (Real.rpow_nonneg hK1 _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (le_trans hI_asym (le_trans hstep1 hstep2)) hκ.le
    linarith [show κ * (ct1 ^ (-(1 / 4 : ℝ)) *
        (((3 : ℝ) ^ ((3 / 4 : ℝ)) / (5 : ℝ) ^ ((5 / 4 : ℝ))) * M ^ ((5 / 4 : ℝ))) * K ^ ((1 / 4 : ℝ))) =
      ((3 : ℝ) ^ ((3 / 4 : ℝ)) / (5 : ℝ) ^ ((5 / 4 : ℝ))) * κ * ct1 ^ (-(1 / 4 : ℝ)) *
        M ^ ((5 / 4 : ℝ)) * K ^ ((1 / 4 : ℝ)) by ring]

/-- Theorem 5 (5B) — Individual component duration floor whenever `M_m > 0`
(Eq. (48) companion clause): `τ_{rms,m} ≥ (1/2) √(c_{t,m} M_m / K_root)`. -/
theorem law5B_component_floor
    {c_t M_m K_m K_root τ_rms : ℝ}
    (_hct : 0 < c_t) (_hMm : 0 < M_m) (hKr : 0 < K_root)
    (hKm_le : K_m ≤ K_root) (hτ : 0 < τ_rms)
    (hHW_t : c_t * M_m / (4 * τ_rms ^ 2) ≤ K_m) :
    (1 / 2 : ℝ) * Real.sqrt (c_t * M_m / K_root) ≤ τ_rms := by
  have h1 : c_t * M_m / (4 * τ_rms ^ 2) ≤ K_root := le_trans hHW_t hKm_le
  have h2 : c_t * M_m / K_root ≤ 4 * τ_rms ^ 2 := by
    rw [div_le_iff₀ hKr]; rw [div_le_iff₀ (by positivity)] at h1; linarith
  have h3 := Real.sqrt_le_sqrt h2
  have h4 : Real.sqrt (4 * τ_rms ^ 2) = 2 * τ_rms := by
    rw [show 4 * τ_rms ^ 2 = (2 * τ_rms) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  linarith

/-- Theorem 5 (5B) — 1D coercivity energy lower bound, unique upper root, closed-form Young
kinetic ceiling, and Heisenberg–Weyl duration floor (Eq. (48)). -/
theorem law5B_coercivity_and_floor
    {Γ1 M E_eff K_δ c_t1 c_t2 : ℝ}
    (hΓ : 0 < Γ1) (hM : 0 < M) (hK : 0 ≤ K_δ) (hct1 : 0 < c_t1) (hct2 : 0 < c_t2)
    (h_energy : law5Phi1 Γ1 M K_δ ≤ E_eff) :
    -(3 * (2 : ℝ) ^ ((1 / 3 : ℝ)) / 8) * Γ1 ^ ((4 / 3 : ℝ)) * M ^ ((5 / 3 : ℝ)) ≤ E_eff ∧
    (∃! K_root : ℝ, IsLaw5UpperRoot1 Γ1 M E_eff K_root) ∧
    (∀ K_root : ℝ, IsLaw5UpperRoot1 Γ1 M E_eff K_root →
      K_δ ≤ K_root ∧ K_root ≤ law5Kmax1Closed Γ1 M E_eff) ∧
    (∀ K_root : ℝ, IsLaw5UpperRoot1 Γ1 M E_eff K_root →
      ∀ τ_MR : ℝ, 0 < τ_MR →
        let c_tmin := min c_t1 ((1 / 2 : ℝ) * c_t2)
        c_tmin * M / (4 * τ_MR ^ 2) ≤ K_δ →
        (1 / 2 : ℝ) * Real.sqrt (c_tmin * M / K_root) ≤ τ_MR) := by
  set A := Γ1 * M ^ ((5 / 4 : ℝ))
  have hA_pos : 0 < A := mul_pos hΓ (Real.rpow_pos_of_pos hM _)
  set t_crit := (A / 4) ^ ((1 / 3 : ℝ))
  have htcrit_pos : 0 < t_crit := Real.rpow_pos_of_pos (by positivity) _
  have htcrit3 : t_crit ^ 3 = A / 4 := by
    simp only [t_crit, ← Real.rpow_natCast ((A / 4) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity : 0 ≤ A / 4)]; norm_num
  have hA43 : A ^ ((4 / 3 : ℝ)) = Γ1 ^ ((4 / 3 : ℝ)) * M ^ ((5 / 3 : ℝ)) := by
    simp only [A, Real.mul_rpow hΓ.le (Real.rpow_nonneg hM.le _),
      ← Real.rpow_mul hM.le, show (5 / 4 : ℝ) * (4 / 3 : ℝ) = (5 / 3 : ℝ) by norm_num]
  -- Exact polynomial identities in `t = K^(1/4)` using `A = 4 t_crit³`!
  have hpoly_lb : ∀ t : ℝ, 0 ≤ t → -3 * t_crit ^ 4 ≤ t ^ 4 - A * t := by
    intro t ht
    have hA_eq : A = 4 * t_crit ^ 3 := by linarith [htcrit3]
    rw [hA_eq]
    have hid : t ^ 4 - 4 * t_crit ^ 3 * t + 3 * t_crit ^ 4 =
        (t - t_crit) ^ 2 * (t ^ 2 + 2 * t_crit * t + 3 * t_crit ^ 2) := by ring
    nlinarith [sq_nonneg (t - t_crit), sq_nonneg t, sq_nonneg t_crit, mul_nonneg htcrit_pos.le ht]
  -- Young bound: `t⁴ - A t ≥ (1/2) t⁴ - (3 / (4 · 2^(1/3))) A^(4/3)`
  -- Let `s = (A / 2)^(1/3)` so `A = 2 s³`, then `(1/2) t⁴ - 2 s³ t + (3/2) s⁴ = (1/2)(t - s)²(t² + 2st + 3s²) ≥ 0`!
  set s_y := (A / 2) ^ ((1 / 3 : ℝ))
  have hsy_pos : 0 < s_y := Real.rpow_pos_of_pos (by positivity) _
  have hsy3 : s_y ^ 3 = A / 2 := by
    simp only [s_y, ← Real.rpow_natCast ((A / 2) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity : 0 ≤ A / 2)]; norm_num
  have hpoly_young : ∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) * t ^ 4 - (3 / 2 : ℝ) * s_y ^ 4 ≤ t ^ 4 - A * t := by
    intro t ht
    have hA_eq : A = 2 * s_y ^ 3 := by linarith [hsy3]
    rw [hA_eq]
    have hid : (t ^ 4 - 2 * s_y ^ 3 * t) - ((1 / 2 : ℝ) * t ^ 4 - (3 / 2 : ℝ) * s_y ^ 4) =
        (1 / 2 : ℝ) * (t - s_y) ^ 2 * (t ^ 2 + 2 * s_y * t + 3 * s_y ^ 2) := by ring
    nlinarith [sq_nonneg (t - s_y), sq_nonneg t, sq_nonneg s_y, mul_nonneg hsy_pos.le ht]
  have htcrit4_eq : 3 * t_crit ^ 4 =
      (3 * (2 : ℝ) ^ ((1 / 3 : ℝ)) / 8) * Γ1 ^ ((4 / 3 : ℝ)) * M ^ ((5 / 3 : ℝ)) := by
    have h1 : t_crit ^ 4 = (A / 4) ^ ((4 / 3 : ℝ)) := by
      simp only [t_crit, ← Real.rpow_natCast ((A / 4) ^ (1 / 3 : ℝ)) 4,
        ← Real.rpow_mul (by positivity : 0 ≤ A / 4)]
      congr 1; norm_num
    rw [h1, Real.div_rpow hA_pos.le (by norm_num), hA43]
    have h4p : (4 : ℝ) ^ ((4 / 3 : ℝ)) = 8 / (2 : ℝ) ^ ((1 / 3 : ℝ)) := by
      have h2p : (2 : ℝ) ^ ((1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      rw [eq_div_iff h2p, show (4 : ℝ) = (2 : ℝ) ^ ((2 : ℝ)) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [h4p]
    have h2p : (2 : ℝ) ^ ((1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [h2p]
  have hsy4_eq : 3 * s_y ^ 4 =
      (3 / (2 : ℝ) ^ ((4 / 3 : ℝ))) * Γ1 ^ ((4 / 3 : ℝ)) * M ^ ((5 / 3 : ℝ)) := by
    have h1 : s_y ^ 4 = (A / 2) ^ ((4 / 3 : ℝ)) := by
      simp only [s_y, ← Real.rpow_natCast ((A / 2) ^ (1 / 3 : ℝ)) 4,
        ← Real.rpow_mul (by positivity : 0 ≤ A / 2)]
      congr 1; norm_num
    rw [h1, Real.div_rpow hA_pos.le (by norm_num), hA43]; ring
  have hphi_rew : ∀ K : ℝ, 0 ≤ K → law5Phi1 Γ1 M K = (K ^ ((1 / 4 : ℝ))) ^ 4 - A * (K ^ ((1 / 4 : ℝ))) := by
    intro K hKn
    unfold law5Phi1
    have h4 : (K ^ ((1 / 4 : ℝ))) ^ 4 = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hKn]; norm_num
    rw [h4]
  have hE_lb : -(3 * (2 : ℝ) ^ ((1 / 3 : ℝ)) / 8) * Γ1 ^ ((4 / 3 : ℝ)) * M ^ ((5 / 3 : ℝ)) ≤ E_eff := by
    have h1 := hpoly_lb (K_δ ^ ((1 / 4 : ℝ))) (Real.rpow_nonneg hK _)
    rw [← hphi_rew K_δ hK] at h1
    linarith [htcrit4_eq]
  set K_crit := ((1 / 4 : ℝ) * Γ1 * M ^ ((5 / 4 : ℝ))) ^ ((4 / 3 : ℝ))
  have hKcrit_eq : K_crit = t_crit ^ 4 := by
    simp only [K_crit, t_crit, ← Real.rpow_natCast ((A / 4) ^ (1 / 3 : ℝ)) 4,
      ← Real.rpow_mul (by positivity : 0 ≤ A / 4)]
    congr 1
    · simp only [A]; ring
    · norm_num
  have hKcrit_pos : 0 < K_crit := by rw [hKcrit_eq]; exact pow_pos htcrit_pos 4
  have hphi_strict : ∀ K1 K2 : ℝ, K_crit ≤ K1 → K1 < K2 → law5Phi1 Γ1 M K1 < law5Phi1 Γ1 M K2 := by
    intro K1 K2 hK1 hlt
    have hK1_nn : 0 ≤ K1 := le_trans hKcrit_pos.le hK1
    have hK2_nn : 0 ≤ K2 := le_trans hK1_nn hlt.le
    rw [hphi_rew K1 hK1_nn, hphi_rew K2 hK2_nn]
    set t1 := K1 ^ ((1 / 4 : ℝ))
    set t2 := K2 ^ ((1 / 4 : ℝ))
    have ht1_ge : t_crit ≤ t1 := by
      have h1 : t_crit = K_crit ^ ((1 / 4 : ℝ)) := by
        rw [hKcrit_eq, ← Real.rpow_natCast t_crit 4, ← Real.rpow_mul htcrit_pos.le]; norm_num
      rw [h1]; exact Real.rpow_le_rpow hKcrit_pos.le hK1 (by norm_num)
    have ht_lt : t1 < t2 := Real.rpow_lt_rpow hK1_nn hlt (by norm_num)
    have hfac : (t2 ^ 4 - A * t2) - (t1 ^ 4 - A * t1) =
        (t2 - t1) * (t2 ^ 3 + t2 ^ 2 * t1 + t2 * t1 ^ 2 + t1 ^ 3 - A) := by ring
    have ht1_pos : 0 < t1 := lt_of_lt_of_le htcrit_pos ht1_ge
    have ht1_3 : A / 4 ≤ t1 ^ 3 := by
      rw [← htcrit3]; exact pow_le_pow_left₀ htcrit_pos.le ht1_ge 3
    have hpos_br : 0 < t2 ^ 3 + t2 ^ 2 * t1 + t2 * t1 ^ 2 + t1 ^ 3 - A := by
      have h1 : t1 ^ 3 < t2 ^ 3 := pow_lt_pow_left₀ ht_lt ht1_pos.le (by norm_num)
      have h2 : t1 ^ 3 < t2 ^ 2 * t1 := by nlinarith [pow_lt_pow_left₀ ht_lt ht1_pos.le (by norm_num : 2 ≠ 0)]
      have h3 : t1 ^ 3 < t2 * t1 ^ 2 := by nlinarith [sq_pos_of_pos ht1_pos]
      linarith
    nlinarith [mul_pos (show 0 < t2 - t1 by linarith) hpos_br]
  have huniq : ∃! K_root : ℝ, IsLaw5UpperRoot1 Γ1 M E_eff K_root := by
    set K_hi := max K_crit (law5Kmax1Closed Γ1 M E_eff)
    have hcont : ContinuousOn (law5Phi1 Γ1 M) (Set.Icc K_crit K_hi) := by
      unfold law5Phi1
      exact continuousOn_id.sub (continuousOn_const.mul (Continuous.continuousOn (by fun_prop)))
    have hlo : law5Phi1 Γ1 M K_crit = -3 * t_crit ^ 4 := by
      rw [hphi_rew K_crit hKcrit_pos.le]
      have ht : K_crit ^ ((1 / 4 : ℝ)) = t_crit := by
        rw [hKcrit_eq, ← Real.rpow_natCast t_crit 4, ← Real.rpow_mul htcrit_pos.le]; norm_num
      rw [ht]; linarith [show A * t_crit = 4 * t_crit ^ 4 by nlinarith [htcrit3]]
    have hhi : E_eff ≤ law5Phi1 Γ1 M K_hi := by
      have hKhi_nn : 0 ≤ K_hi := le_trans hKcrit_pos.le (le_max_left _ _)
      have hy := hpoly_young (K_hi ^ ((1 / 4 : ℝ))) (Real.rpow_nonneg hKhi_nn _)
      have h4 : (K_hi ^ ((1 / 4 : ℝ))) ^ 4 = K_hi := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hKhi_nn]; norm_num
      rw [← hphi_rew K_hi hKhi_nn, h4] at hy
      have hle : law5Kmax1Closed Γ1 M E_eff ≤ K_hi := le_max_right _ _
      unfold law5Kmax1Closed at hle
      linarith [hsy4_eq]
    obtain ⟨Kr, hKr_mem, hKr_eq⟩ := intermediate_value_Icc (le_max_left K_crit _) hcont
      ⟨by linarith [htcrit4_eq], hhi⟩
    refine ⟨Kr, ⟨hKr_mem.1, hKr_eq⟩, ?_⟩
    intro K2 ⟨hK2_ge, hK2_eq⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hphi_strict K2 Kr hK2_ge hlt]
    · linarith [hphi_strict Kr K2 hKr_mem.1 hgt]
  have hK_bounds : ∀ K_root : ℝ, IsLaw5UpperRoot1 Γ1 M E_eff K_root →
      K_δ ≤ K_root ∧ K_root ≤ law5Kmax1Closed Γ1 M E_eff := by
    intro Kr ⟨hKr_ge, hKr_eq⟩
    have hKr_nn : 0 ≤ Kr := le_trans hKcrit_pos.le hKr_ge
    constructor
    · by_contra hgt
      have hlt : Kr < K_δ := lt_of_not_ge hgt
      linarith [hphi_strict Kr K_δ hKr_ge hlt]
    · have hy := hpoly_young (Kr ^ ((1 / 4 : ℝ))) (Real.rpow_nonneg hKr_nn _)
      have h4 : (Kr ^ ((1 / 4 : ℝ))) ^ 4 = Kr := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hKr_nn]; norm_num
      rw [← hphi_rew Kr hKr_nn, h4, hKr_eq] at hy
      unfold law5Kmax1Closed; linarith [hsy4_eq]
  refine ⟨hE_lb, huniq, hK_bounds, ?_⟩
  intro Kr hKr τ_MR hτ
  dsimp only
  set c_tmin := min c_t1 ((1 / 2 : ℝ) * c_t2)
  have hct_pos : 0 < c_tmin := lt_min hct1 (by positivity)
  have hKr_pos : 0 < Kr := lt_of_lt_of_le hKcrit_pos hKr.1
  have hKδ_le : K_δ ≤ Kr := (hK_bounds Kr hKr).1
  intro hHW_t
  have h1 : c_tmin * M / (4 * τ_MR ^ 2) ≤ Kr := le_trans hHW_t hKδ_le
  have h2 : c_tmin * M / Kr ≤ 4 * τ_MR ^ 2 := by
    rw [div_le_iff₀ hKr_pos]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have h3 := Real.sqrt_le_sqrt h2
  have h4 : Real.sqrt (4 * τ_MR ^ 2) = 2 * τ_MR := by
    rw [show 4 * τ_MR ^ 2 = (2 * τ_MR) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  linarith

/-! ## 6. Theorem 5C: Exact (3+1)D Stationary Light-Bullet 2:1 Pohozaev–Virial Equipartition -/

/-- Theorem 5 (5C): At zero walk-off (`δ = 0`), any nontrivial stationary `(3+1)`D light bullet
obeying the Nehari and localized transverse/temporal Pohozaev identities satisfies exact 2:1
equipartition `K_⊥ = 2 K_t`, `K_⊥ + K_t = μ M₁ + (2μ + Δk) M₂`, `I₃ = (4/3)(K_⊥ + K_t)`,
and `H = -(1/3)(K_⊥ + K_t) + Δk M₂` (Eq. (49)). -/
theorem law5C_pohozaev_virial (S : StationaryLightBulletData) :
    S.K_perp = 2 * S.K_t ∧
      S.K_perp + S.K_t = S.μ * S.M1 + (2 * S.μ + S.Δk) * S.M2 ∧
      S.I3 = (4 / 3 : ℝ) * (S.K_perp + S.K_t) ∧
      S.K_perp + S.K_t + S.Δk * S.M2 - S.I3 = -(1 / 3 : ℝ) * (S.K_perp + S.K_t) + S.Δk * S.M2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [S.h_nehari, S.h_pohozaev_perp, S.h_pohozaev_t]

end QuadraticOpticsLaws
