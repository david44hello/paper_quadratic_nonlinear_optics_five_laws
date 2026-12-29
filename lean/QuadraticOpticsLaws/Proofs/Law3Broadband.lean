-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuadraticOpticsLaws.Proofs.Helpers
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# QuadraticOpticsLaws.Proofs.Law3Broadband

Complete Lean 4 proofs of Theorem 3 (Law 3) and Corollary 1 of
*Five Laws Cap How Well Passive Quadratic Crystals Convert, Squeeze and Compress Light*
(Goel 2026, version 1):
- Hermitian effective loss tensor decomposition `ε_eff(ω̃_m) = ε'' + (Δω/ω_m) ε'` (Eq. (30));
- Strict positivity of `broadbandDrad` for all `a, b > 0` with `δ_bw < 1` (including `ab ≥ 1`);
- Exact closed-form sharp ceiling `η_BW^sharp` (Eq. (32)), relaxed closed-form ceiling
  `η_BW^closed` (Eq. (33)), strict sub-unity `< 1`, and delay-compensated inequality (Eq. (31));
- Explicit algebraic sharpness witness saturating Eqs. (34)–(36) at `η = η_BW^sharp`;
- Narrow-bandwidth limit `a, b → 0`, lossless CMT modal attainment, causal-Ohmic equipartition
  bound `4 |g|² / (Δω + 2 α)² ≤ Λ_BW`, and nonzero-`Δω` magnetic-energy non-attainment;
- Corollary 1: exact `intervalIntegral` evaluation of `L_eff^fwd(α₁, α₂, L)` (both `2 α₁ ≠ α₂`
  and `2 α₁ = α₂`) and the lossy forward 3D waveguide QPM area bound.
-/

@[expose] public section

namespace QuadraticOpticsLaws

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-! ## 1. Effective Loss Tensor Decomposition (Eq. (30)) -/

/-- Exact decomposition of `epsEff ω_m Δω eps` into Hermitian absorptive and reactive parts:
`epsEff ω_m Δω eps = eps'' + (Δω / ω_m) • eps'`. -/
theorem law3_epsEff_decomp {ω_m Δω : ℝ} (hω : ω_m ≠ 0) (eps : Matrix (Fin 3) (Fin 3) ℂ) :
    let eps_re : Matrix (Fin 3) (Fin 3) ℂ := ((1 / 2 : ℝ) : ℂ) • (eps + epsᴴ)
    let eps_im : Matrix (Fin 3) (Fin 3) ℂ := ((1 : ℂ) / (2 * Complex.I)) • (eps - epsᴴ)
    epsEff ω_m Δω eps = eps_im + ((Δω / ω_m : ℝ) : ℂ) • eps_re := by
  intro eps_re eps_im
  ext i j
  simp only [eps_re, eps_im, epsEff, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, star_mul', star_add, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  set e1 : ℂ := eps i j
  set e2 : ℂ := (starRingEnd ℂ) (eps j i)
  have hωc : (ω_m : ℂ) ≠ 0 := by exact_mod_cast hω
  have hIc : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  push_cast
  field_simp [hωc, hIc]
  ring

/-! ## 2. Discriminant Positivity & Scalar Optimization (Steps 4–5) -/

/-- For all `Λ ≥ 0` and `a, b > 0` with `δ_bw = ((a + b) / 2) √Λ < 1`,
both `broadbandDrad Λ a b > 0` and `2 + (1 - a b) Λ > 1 > 0` (including `ab ≥ 1`). -/
lemma law3_discriminant_pos {Λ a b : ℝ} (hΛ : 0 ≤ Λ) (ha : 0 < a) (hb : 0 < b)
    (hδ : deltaBW Λ a b < 1) :
    0 < broadbandDrad Λ a b ∧ 1 < 2 + (1 - a * b) * Λ := by
  have hab_pos : 0 < a + b := add_pos ha hb
  have hδ_nn : 0 ≤ deltaBW Λ a b := by
    unfold deltaBW; exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hδ2 : deltaBW Λ a b ^ 2 = ((a + b) / 2) ^ 2 * Λ := by
    unfold deltaBW; rw [mul_pow, Real.sq_sqrt hΛ]
  have hδ2_lt1 : deltaBW Λ a b ^ 2 < 1 := by nlinarith
  -- Identity: D_rad = (1 - δ_bw^2)(1 + Λ) + δ_bw^2 (a - b)^2 / (a + b)^2
  have hDrad_id : broadbandDrad Λ a b =
      (1 - deltaBW Λ a b ^ 2) * (1 + Λ) +
        deltaBW Λ a b ^ 2 * ((a - b) ^ 2 / (a + b) ^ 2) := by
    unfold broadbandDrad
    rw [hδ2]
    field_simp [hab_pos.ne']
    ring
  have hDrad_pos : 0 < broadbandDrad Λ a b := by
    rw [hDrad_id]
    have h1 : 0 < (1 - deltaBW Λ a b ^ 2) * (1 + Λ) := mul_pos (by linarith) (by linarith)
    have h2 : 0 ≤ deltaBW Λ a b ^ 2 * ((a - b) ^ 2 / (a + b) ^ 2) := by positivity
    linarith
  -- Since a*b ≤ ((a + b)/2)^2, a*b*Λ ≤ δ_bw^2 < 1, hence 2 + (1 - a*b)*Λ > 1 + Λ ≥ 1
  have hab_le : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have habΛ : a * b * Λ < 1 := by nlinarith [mul_le_mul_of_nonneg_right hab_le hΛ, hδ2]
  exact ⟨hDrad_pos, by linarith⟩

/-- Core scalar balance-and-disk optimization for Law 3 (Steps 4–5):
any `(η, φ_s, φ_c, φ_rad_s, I, R)` satisfying Eqs. (34)–(36) with `δ_bw < 1` obeys
`η < 1`, `η ≤ etaBWSharp Λ a b`, and `η ≤ etaBWClosed Λ a b < 1`. -/
lemma law3_scalar_balance_bounds {Λ a b η φ_s φ_c φ_rad_s I R : ℝ}
    (hΛ : 0 ≤ Λ) (ha : 0 < a) (hb : 0 < b) (hδ : deltaBW Λ a b < 1)
    (hη : 0 ≤ η) (hφs : 0 ≤ φ_s) (hφc : 0 ≤ φ_c) (hφr : 0 ≤ φ_rad_s)
    (hbal_c : η + φ_c = I + a * R)
    (hbal_s : 1 - φ_rad_s - φ_s = I - b * R)
    (hdisk : I ^ 2 + R ^ 2 ≤ Λ * φ_s * φ_c) :
    η < 1 ∧ η ≤ etaBWSharp Λ a b ∧ η ≤ etaBWClosed Λ a b ∧ etaBWClosed Λ a b < 1 := by
  have hδ_nn : 0 ≤ deltaBW Λ a b := by
    unfold deltaBW; exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hclosed_lt1 : etaBWClosed Λ a b < 1 := by
    unfold etaBWClosed
    have hden_pos : 0 < Real.sqrt (1 + (1 + a ^ 2) * Λ) + 1 - 2 * deltaBW Λ a b := by
      have h1 : 1 ≤ Real.sqrt (1 + (1 + a ^ 2) * Λ) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + (1 + a ^ 2) * Λ) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
      linarith
    rw [div_lt_one hden_pos]
    linarith
  -- Degenerate case Λ = 0 or φ_s = 0 or φ_c = 0 gives η = 0
  by_cases hdeg : Λ = 0 ∨ φ_s = 0 ∨ φ_c = 0
  · have hIR0 : I ^ 2 + R ^ 2 ≤ 0 := by
      rcases hdeg with rfl | rfl | rfl <;> simpa using hdisk
    have hI0 : I = 0 := by nlinarith [sq_nonneg I, sq_nonneg R]
    have hR0 : R = 0 := by nlinarith [sq_nonneg I, sq_nonneg R]
    have hη0 : η = 0 := by rw [hI0, hR0] at hbal_c; linarith
    have ⟨hDrad_pos, hden_gt1⟩ := law3_discriminant_pos hΛ ha hb hδ
    have hsharp_nn : 0 ≤ etaBWSharp Λ a b := by
      unfold etaBWSharp
      exact div_nonneg (by positivity) (by linarith [Real.sqrt_nonneg (broadbandDrad Λ a b)])
    have hclosed_nn : 0 ≤ etaBWClosed Λ a b := by
      unfold etaBWClosed
      have h1 : 1 ≤ Real.sqrt (1 + (1 + a ^ 2) * Λ) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + (1 + a ^ 2) * Λ) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
      exact div_nonneg (by linarith) (by linarith)
    rw [hη0]
    exact ⟨by norm_num, hsharp_nn, hclosed_nn, hclosed_lt1⟩
  push Not at hdeg
  obtain ⟨hΛ_ne, hφs_ne, hφc_ne⟩ := hdeg
  have hΛ_pos : 0 < Λ := lt_of_le_of_ne hΛ (Ne.symm hΛ_ne)
  have hφs_pos : 0 < φ_s := lt_of_le_of_ne hφs (Ne.symm hφs_ne)
  have hφc_pos : 0 < φ_c := lt_of_le_of_ne hφc (Ne.symm hφc_ne)
  have hS_pos : 0 < φ_s + φ_c := add_pos hφs_pos hφc_pos
  -- Step 4a: η < 1 and S = φ_s + φ_c ≤ (1 - η) / (1 - δ_bw)
  have hR_le : R ≤ Real.sqrt (Λ * φ_s * φ_c) := by
    have hR2 : R ^ 2 ≤ Λ * φ_s * φ_c := by nlinarith [sq_nonneg I]
    calc R ≤ |R| := le_abs_self R
      _ = Real.sqrt (R ^ 2) := (Real.sqrt_sq_eq_abs R).symm
      _ ≤ Real.sqrt (Λ * φ_s * φ_c) := Real.sqrt_le_sqrt hR2
  have hamgm_S : 2 * Real.sqrt (φ_s * φ_c) ≤ φ_s + φ_c := by
    have hsq : 0 ≤ (Real.sqrt φ_s - Real.sqrt φ_c) ^ 2 := sq_nonneg _
    rw [Real.sqrt_mul hφs_pos.le]
    nlinarith [Real.sq_sqrt hφs_pos.le, Real.sq_sqrt hφc_pos.le]
  have haRb : (a + b) * R ≤ deltaBW Λ a b * (φ_s + φ_c) := by
    have hrew : Real.sqrt (Λ * φ_s * φ_c) = Real.sqrt Λ * Real.sqrt (φ_s * φ_c) := by
      rw [mul_assoc, Real.sqrt_mul hΛ_pos.le]
    calc (a + b) * R
        ≤ (a + b) * (Real.sqrt Λ * Real.sqrt (φ_s * φ_c)) := by
            rw [← hrew]; exact mul_le_mul_of_nonneg_left hR_le (by linarith)
      _ = ((a + b) / 2 * Real.sqrt Λ) * (2 * Real.sqrt (φ_s * φ_c)) := by ring
      _ ≤ deltaBW Λ a b * (φ_s + φ_c) :=
            mul_le_mul_of_nonneg_left hamgm_S hδ_nn
  have hsum_bal : η + (φ_s + φ_c) ≤ 1 + deltaBW Λ a b * (φ_s + φ_c) := by linarith
  have hS_bound : (1 - deltaBW Λ a b) * (φ_s + φ_c) ≤ 1 - η := by linarith
  have hη_lt1 : η < 1 := by
    have hpos : 0 < (1 - deltaBW Λ a b) * (φ_s + φ_c) := mul_pos (by linarith) hS_pos
    linarith
  -- Step 4b: Relaxed closed-form ceiling `η ≤ etaBWClosed Λ a b` (AM–GM, no trig!)
  have hclosed : η ≤ etaBWClosed Λ a b := by
    set μ := Real.sqrt ((1 + a ^ 2) * Λ)
    set s := Real.sqrt (1 + (1 + a ^ 2) * Λ)
    have hμ_sq : μ ^ 2 = (1 + a ^ 2) * Λ := Real.sq_sqrt (by positivity)
    have hs_sq : s ^ 2 = 1 + (1 + a ^ 2) * Λ := Real.sq_sqrt (by positivity)
    have hs_ge1 : 1 ≤ s :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ s := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
    have hcs_IR : I + a * R ≤ μ * Real.sqrt (φ_s * φ_c) := by
      have hsq : (I + a * R) ^ 2 ≤ (1 + a ^ 2) * (I ^ 2 + R ^ 2) := by
        nlinarith [sq_nonneg (a * I - R)]
      have hsq2 : (I + a * R) ^ 2 ≤ (1 + a ^ 2) * Λ * (φ_s * φ_c) := by
        have := mul_le_mul_of_nonneg_left hdisk (by positivity : 0 ≤ 1 + a ^ 2)
        linarith
      calc I + a * R ≤ |I + a * R| := le_abs_self _
        _ = Real.sqrt ((I + a * R) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((1 + a ^ 2) * Λ * (φ_s * φ_c)) := Real.sqrt_le_sqrt hsq2
        _ = μ * Real.sqrt (φ_s * φ_c) := Real.sqrt_mul (by positivity) _
    -- Key AM–GM: 2 μ √(φ_s φ_c) ≤ (s - 1) φ_s + (s + 1) φ_c
    have hamgm_μ : 2 * μ * Real.sqrt (φ_s * φ_c) ≤ (s - 1) * φ_s + (s + 1) * φ_c := by
      have hsq_nn : 0 ≤ (Real.sqrt ((s - 1) * φ_s) - Real.sqrt ((s + 1) * φ_c)) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt ((s - 1) * φ_s) * Real.sqrt ((s + 1) * φ_c) =
          μ * Real.sqrt (φ_s * φ_c) := by
        rw [← Real.sqrt_mul (mul_nonneg (by linarith) hφs_pos.le)]
        have hrew : (s - 1) * φ_s * ((s + 1) * φ_c) = ((1 + a ^ 2) * Λ) * (φ_s * φ_c) := by
          nlinarith [hs_sq]
        rw [hrew, Real.sqrt_mul (by positivity)]
      have h1 : Real.sqrt ((s - 1) * φ_s) ^ 2 = (s - 1) * φ_s :=
        Real.sq_sqrt (mul_nonneg (by linarith) hφs_pos.le)
      have h2 : Real.sqrt ((s + 1) * φ_c) ^ 2 = (s + 1) * φ_c :=
        Real.sq_sqrt (mul_nonneg (by linarith) hφc_pos.le)
      nlinarith
    have hη_le_S : 2 * η ≤ (s - 1) * (φ_s + φ_c) := by linarith
    have h1mδ : 0 < 1 - deltaBW Λ a b := by linarith
    have hmul : 2 * (1 - deltaBW Λ a b) * η ≤ (s - 1) * (1 - η) := by
      have h1 := mul_le_mul_of_nonneg_left hη_le_S h1mδ.le
      have h2 := mul_le_mul_of_nonneg_left hS_bound (by linarith : 0 ≤ s - 1)
      linarith
    have hden_pos : 0 < s + 1 - 2 * deltaBW Λ a b := by linarith
    unfold etaBWClosed
    rw [le_div_iff₀ hden_pos]
    linarith
  -- Step 5: Exact algebraically sharp quadratic ceiling `η ≤ etaBWSharp Λ a b`
  have hsharp : η ≤ etaBWSharp Λ a b := by
    have hcomb : φ_c + η * φ_s + η * φ_rad_s = (1 - η) * I + (a + b * η) * R := by
      linear_combination hbal_c - η * hbal_s
    have hlhs_ge : 2 * Real.sqrt (η * φ_s * φ_c) ≤ φ_c + η * φ_s := by
      have hsq_nn : 0 ≤ (Real.sqrt φ_c - Real.sqrt (η * φ_s)) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt φ_c ^ 2 = φ_c := Real.sq_sqrt hφc_pos.le
      have h2 : Real.sqrt (η * φ_s) ^ 2 = η * φ_s := Real.sq_sqrt (mul_nonneg hη hφs_pos.le)
      have hprod : Real.sqrt φ_c * Real.sqrt (η * φ_s) = Real.sqrt (η * φ_s * φ_c) := by
        rw [← Real.sqrt_mul hφc_pos.le]; congr 1; ring
      nlinarith
    have hlhs_le_rhs : 2 * Real.sqrt (η * φ_s * φ_c) ≤ (1 - η) * I + (a + b * η) * R := by
      nlinarith [mul_nonneg hη hφr]
    have hsq_quad : 4 * (η * φ_s * φ_c) ≤
        ((1 - η) ^ 2 + (a + b * η) ^ 2) * (Λ * φ_s * φ_c) := by
      have h1 : (2 * Real.sqrt (η * φ_s * φ_c)) ^ 2 ≤ ((1 - η) * I + (a + b * η) * R) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlhs_le_rhs 2
      have h2 : ((1 - η) * I + (a + b * η) * R) ^ 2 ≤
          ((1 - η) ^ 2 + (a + b * η) ^ 2) * (I ^ 2 + R ^ 2) := by
        nlinarith [sq_nonneg ((a + b * η) * I - (1 - η) * R)]
      have h3 := mul_le_mul_of_nonneg_left hdisk (by positivity : 0 ≤ (1 - η) ^ 2 + (a + b * η) ^ 2)
      have hsq_s : (2 * Real.sqrt (η * φ_s * φ_c)) ^ 2 = 4 * (η * φ_s * φ_c) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    -- Cancel φ_s * φ_c > 0 to get Q(η) ≥ 0
    have hQ : 0 ≤ (1 + b ^ 2) * Λ * η ^ 2 - 2 * (2 + (1 - a * b) * Λ) * η + (1 + a ^ 2) * Λ := by
      have hprod_pos : 0 < φ_s * φ_c := mul_pos hφs_pos hφc_pos
      have hcancel : 4 * η ≤ ((1 - η) ^ 2 + (a + b * η) ^ 2) * Λ := by
        have hrew1 : 4 * (η * φ_s * φ_c) = (4 * η) * (φ_s * φ_c) := by ring
        have hrew2 : ((1 - η) ^ 2 + (a + b * η) ^ 2) * (Λ * φ_s * φ_c) =
            (((1 - η) ^ 2 + (a + b * η) ^ 2) * Λ) * (φ_s * φ_c) := by ring
        exact le_of_mul_le_mul_right (by linarith) hprod_pos
      linarith
    -- Factor Q(η) = (1 + b²) Λ (η - η_-)(η - η_+) where η_- = etaBWSharp and η_+ > 1 > η
    have ⟨hDrad_pos, hB_gt1⟩ := law3_discriminant_pos hΛ ha hb hδ
    set A := (1 + b ^ 2) * Λ
    set B := 2 + (1 - a * b) * Λ
    set R_rad := Real.sqrt (broadbandDrad Λ a b)
    have hA_pos : 0 < A := by positivity
    have hR_pos : 0 < R_rad := Real.sqrt_pos.mpr hDrad_pos
    have hR_sq : R_rad ^ 2 = broadbandDrad Λ a b := Real.sq_sqrt hDrad_pos.le
    have hB_sq_diff : B ^ 2 - 4 * R_rad ^ 2 = (1 + a ^ 2) * (1 + b ^ 2) * Λ ^ 2 := by
      rw [hR_sq]; unfold broadbandDrad; simp only [B]; ring
    set η_minus := (B - 2 * R_rad) / A
    set η_plus := (B + 2 * R_rad) / A
    have hηm_eq : η_minus = etaBWSharp Λ a b := by
      have hden_pos : 0 < B + 2 * R_rad := by linarith
      change (B - 2 * R_rad) / A = (1 + a ^ 2) * Λ / (B + 2 * R_rad)
      rw [div_eq_div_iff hA_pos.ne' hden_pos.ne']
      calc (B - 2 * R_rad) * (B + 2 * R_rad)
          = B ^ 2 - 4 * R_rad ^ 2 := by ring
        _ = (1 + a ^ 2) * (1 + b ^ 2) * Λ ^ 2 := hB_sq_diff
        _ = (1 + a ^ 2) * Λ * A := by simp only [A]; ring
    have hQ_fac : A * η ^ 2 - 2 * B * η + (1 + a ^ 2) * Λ =
        A * (η - η_minus) * (η - η_plus) := by
      have h1 : A * (η - η_minus) * (η - η_plus) =
          A * η ^ 2 - 2 * B * η + (B ^ 2 - 4 * R_rad ^ 2) / A := by
        simp only [η_minus, η_plus]; field_simp [hA_pos.ne']; ring
      rw [h1, hB_sq_diff]
      have h2 : (1 + a ^ 2) * (1 + b ^ 2) * Λ ^ 2 / A = (1 + a ^ 2) * Λ := by
        simp only [A]; field_simp [hΛ_pos.ne']
      rw [h2]
    -- Show η_+ > 1 since Q(1) = 4(δ_bw^2 - 1) < 0
    have hQ1_neg : A * (1 - η_minus) * (1 - η_plus) < 0 := by
      have hδ2 : deltaBW Λ a b ^ 2 = ((a + b) / 2) ^ 2 * Λ := by
        unfold deltaBW; rw [mul_pow, Real.sq_sqrt hΛ]
      have hδ2_lt1 : deltaBW Λ a b ^ 2 < 1 := by
        have hsq1 : deltaBW Λ a b * deltaBW Λ a b < 1 * 1 :=
          mul_lt_mul'' hδ hδ hδ_nn hδ_nn
        simpa only [sq, one_mul] using hsq1
      have hval : A * (1 - η_minus) * (1 - η_plus) =
          A * 1 ^ 2 - 2 * B * 1 + (1 + a ^ 2) * Λ := by
        have h1 : A * (1 - η_minus) * (1 - η_plus) =
            A * 1 ^ 2 - 2 * B * 1 + (B ^ 2 - 4 * R_rad ^ 2) / A := by
          simp only [η_minus, η_plus]; field_simp [hA_pos.ne']; ring
        rw [h1, hB_sq_diff]
        have h2 : (1 + a ^ 2) * (1 + b ^ 2) * Λ ^ 2 / A = (1 + a ^ 2) * Λ := by
          simp only [A]; field_simp [hΛ_pos.ne']
        rw [h2]
      have hval2 : A * 1 ^ 2 - 2 * B * 1 + (1 + a ^ 2) * Λ = 4 * (((a + b) / 2) ^ 2 * Λ - 1) := by
        simp only [A, B]; ring
      rw [hval, hval2, ← hδ2]
      linarith
    have hηm_lt_ηp : η_minus < η_plus := by
      simp only [η_minus, η_plus]
      exact div_lt_div_of_pos_right (by linarith) hA_pos
    have h1_lt_ηp : 1 < η_plus := by
      by_contra h
      have hle : η_plus ≤ 1 := le_of_not_gt h
      have h1 : 0 ≤ 1 - η_plus := by linarith
      have h2 : 0 ≤ 1 - η_minus := by linarith
      have hnn : 0 ≤ A * (1 - η_minus) * (1 - η_plus) :=
        mul_nonneg (mul_nonneg hA_pos.le h2) h1
      linarith [hQ1_neg, hnn]
    rw [← hηm_eq]
    by_contra hgt
    have hpos1 : 0 < η - η_minus := by linarith
    have hneg2 : η - η_plus < 0 := by linarith
    have hneg_prod : A * (η - η_minus) * (η - η_plus) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hA_pos hpos1) hneg2
    rw [hQ_fac] at hQ
    linarith [hQ, hneg_prod]
  exact ⟨hη_lt1, hsharp, hclosed, hclosed_lt1⟩

/-- Theorem 3 (Step 5): Explicit algebraic sharpness witness saturating the balance-and-disk
system Eqs. (34)–(36) at `η = etaBWSharp Λ a b`, proving both algebraic sharpness and
`etaBWSharp Λ a b ≤ etaBWClosed Λ a b < 1`. -/
theorem law3_algebraic_sharpness_witness {Λ a b : ℝ}
    (hΛ : 0 < Λ) (ha : 0 < a) (hb : 0 < b) (hδ : deltaBW Λ a b < 1) :
    let η := etaBWSharp Λ a b
    ∃ φ_s φ_c I R : ℝ,
      0 < φ_s ∧ 0 < φ_c ∧
      η + φ_c = I + a * R ∧
      1 - φ_s = I - b * R ∧
      I ^ 2 + R ^ 2 = Λ * φ_s * φ_c ∧
      0 < η ∧ η ≤ etaBWClosed Λ a b ∧ etaBWClosed Λ a b < 1 := by
  dsimp only
  have ⟨hDrad_pos, hB_gt1⟩ := law3_discriminant_pos hΛ.le ha hb hδ
  set R_rad := Real.sqrt (broadbandDrad Λ a b)
  have hR_pos : 0 < R_rad := Real.sqrt_pos.mpr hDrad_pos
  have hR_sq : R_rad ^ 2 = broadbandDrad Λ a b := Real.sq_sqrt hDrad_pos.le
  set η := etaBWSharp Λ a b
  have hη_pos : 0 < η := by
    unfold η etaBWSharp
    exact div_pos (by positivity) (by linarith)
  have hQ_zero : (1 + b ^ 2) * Λ * η ^ 2 - 2 * (2 + (1 - a * b) * Λ) * η + (1 + a ^ 2) * Λ = 0 := by
    set B := 2 + (1 - a * b) * Λ
    have hB_sq_diff : B ^ 2 - 4 * R_rad ^ 2 = (1 + a ^ 2) * (1 + b ^ 2) * Λ ^ 2 := by
      rw [hR_sq]; unfold broadbandDrad; simp only [B]; ring
    have hden_pos : 0 < B + 2 * R_rad := by linarith
    have hη_def : η = (1 + a ^ 2) * Λ / (B + 2 * R_rad) := rfl
    have hη_alt : (1 + b ^ 2) * Λ * η = B - 2 * R_rad := by
      rw [hη_def]; field_simp [hden_pos.ne']; nlinarith [hB_sq_diff]
    have h2 : (1 + b ^ 2) * Λ * η ^ 2 - 2 * B * η + (1 + a ^ 2) * Λ =
        η * ((1 + b ^ 2) * Λ * η - 2 * B) + (1 + a ^ 2) * Λ := by ring
    rw [h2, hη_alt, hη_def]
    field_simp [hden_pos.ne']
    ring
  have h4η : 4 * η = Λ * ((1 - η) ^ 2 + (a + b * η) ^ 2) := by linarith
  -- Key identity for `1 - η` and `2 R_rad`:
  -- `(1 - η) * 2 = Λ * (1 - η) * ...`: verify directly `(2 + (1-ab)Λ - (1+b²)Λ η) = 2 R_rad`
  have hlin_R : 2 + (1 - a * b) * Λ - (1 + b ^ 2) * Λ * η = 2 * R_rad := by
    have hB_sq_diff : (2 + (1 - a * b) * Λ) ^ 2 - 4 * R_rad ^ 2 =
        (1 + a ^ 2) * (1 + b ^ 2) * Λ ^ 2 := by
      rw [hR_sq]; unfold broadbandDrad; ring
    have hden_pos : 0 < 2 + (1 - a * b) * Λ + 2 * R_rad := by linarith
    have hη_def : η = (1 + a ^ 2) * Λ / (2 + (1 - a * b) * Λ + 2 * R_rad) := rfl
    rw [hη_def]
    field_simp [hden_pos.ne']
    nlinarith [hB_sq_diff]
  set φ_s := 1 / R_rad
  set φ_c := η * φ_s
  set I := (Λ * φ_s / 2) * (1 - η)
  set R := (Λ * φ_s / 2) * (a + b * η)
  have hφs_pos : 0 < φ_s := div_pos one_pos hR_pos
  have hφc_pos : 0 < φ_c := mul_pos hη_pos hφs_pos
  have hdisk : I ^ 2 + R ^ 2 = Λ * φ_s * φ_c := by
    simp only [I, R, φ_c]
    have h1 : (Λ * φ_s / 2 * (1 - η)) ^ 2 + (Λ * φ_s / 2 * (a + b * η)) ^ 2 =
        (Λ * φ_s ^ 2 / 4) * (Λ * ((1 - η) ^ 2 + (a + b * η) ^ 2)) := by ring
    rw [h1, ← h4η]; ring
  have hbal_s : 1 - φ_s = I - b * R := by
    simp only [I, R, φ_s]
    have h1 : Λ * (1 / R_rad) / 2 * (1 - η) - b * (Λ * (1 / R_rad) / 2 * (a + b * η)) =
        ((1 - a * b) * Λ - (1 + b ^ 2) * Λ * η) / (2 * R_rad) := by
      field_simp [hR_pos.ne']; ring
    rw [h1]
    field_simp [hR_pos.ne']
    linarith [hlin_R]
  have hbal_c : η + φ_c = I + a * R := by
    simp only [I, R, φ_c, φ_s]
    have h1 : Λ * (1 / R_rad) / 2 * (1 - η) + a * (Λ * (1 / R_rad) / 2 * (a + b * η)) =
        ((1 + a ^ 2) * Λ - (1 - a * b) * Λ * η) / (2 * R_rad) := by
      field_simp [hR_pos.ne']; ring
    rw [h1]
    field_simp [hR_pos.ne']
    -- Need `2 * η * R_rad + 2 * η = (1 + a^2) * Λ - (1 - ab) * Λ * η`
    -- Since `2 * R_rad = 2 + (1-ab)Λ - (1+b²)Λ η`, LHS = 2 η + (1-ab)Λ η - (1+b²)Λ η^2 + 2 η
    -- Wait: LHS = η * (2 R_rad + 2) = η * (4 + (1-ab)Λ - (1+b²)Λ η) = (1+a²)Λ - (1-ab)Λ η by hQ_zero!
    nlinarith [hlin_R, hQ_zero]
  have hbounds := law3_scalar_balance_bounds hΛ.le ha hb hδ hη_pos.le hφs_pos.le hφc_pos.le
    le_rfl hbal_c (by linarith [hbal_s]) hdisk.le
  exact ⟨φ_s, φ_c, I, R, hφs_pos, hφc_pos, hbal_c, hbal_s, hdisk, hη_pos, hbounds.2.2.1, hbounds.2.2.2⟩

/-! ## 3. Full 3D Maxwell Broadband Coherent SFG/QFC Theorem (Theorem 3) -/

/-- Theorem 3 (Law 3): Closed-form causal complex-frequency 3D broadband coherent SFG/QFC
ceilings (Eqs. (31)–(33)) on `BroadbandSFGData`, including delay compensation `exp(2 Δω τ_min)`. -/
theorem law3_broadband_ceilings (B : BroadbandSFGData)
    (Λ_BW : ℝ) (hΛ : 0 ≤ Λ_BW)
    (hδ : deltaBW Λ_BW (B.Δω / B.ω_c) (B.Δω / B.ω_s) < 1)
    (h_int_prod : IntegrableOn
      (fun r => Real.sqrt (B.eps_eff_s_min r) * vNorm (B.E_s r) *
        (Real.sqrt (B.eps_eff_c_min r) * vNorm (B.E_c r))) B.Ω_NL)
    (h_mat : ∀ r ∈ B.Ω_NL,
      matOpNorm (B.G_p r) ^ 2 ≤ Λ_BW * B.eps_eff_s_min r * B.eps_eff_c_min r) :
    let a := B.Δω / B.ω_c
    let b := B.Δω / B.ω_s
    B.η_c ≤ etaBWSharp Λ_BW a b ∧
      etaBWSharp Λ_BW a b ≤ etaBWClosed Λ_BW a b ∧
      etaBWClosed Λ_BW a b < 1 := by
  dsimp only
  set a := B.Δω / B.ω_c
  set b := B.Δω / B.ω_s
  have ha : 0 < a := div_pos B.hΔω B.hω_c
  have hb : 0 < b := div_pos B.hΔω B.hω_s
  set c0 := B.ε₀ / (2 * B.ℏ)
  have hc0 : 0 < c0 := by positivity [B.hε₀, B.hℏ]
  set Z : ℂ := -(c0 : ℂ) * ∫ r in B.Ω_NL, matBilinForm (B.G_p r) (B.E_c r) (B.E_s r)
  set φ_s := (B.Δω * B.μ₀ / (2 * B.ℏ * B.ω_s)) * (∫ r in B.Ω_dev, vNormSq (B.H_s r)) +
    c0 * (∫ r in B.Ω_dev, (matQuadForm (epsEff B.ω_s B.Δω (B.eps_s r)) (B.E_s r)).re) + B.φ_wall_s
  set φ_c := (B.Δω * B.μ₀ / (2 * B.ℏ * B.ω_c)) * (∫ r in B.Ω_dev, vNormSq (B.H_c r)) +
    c0 * (∫ r in B.Ω_dev, (matQuadForm (epsEff B.ω_c B.Δω (B.eps_c r)) (B.E_c r)).re) + B.φ_wall_c
  have hEs_min_nn : ∀ r ∈ B.Ω_dev, 0 ≤ B.eps_eff_s_min r := fun r hr =>
    le_trans hb.le (B.h_pass_s.1 r hr)
  have hEc_min_nn : ∀ r ∈ B.Ω_dev, 0 ≤ B.eps_eff_c_min r := fun r hr =>
    le_trans ha.le (B.h_pass_c.1 r hr)
  have hφs_lb : c0 * ∫ r in B.Ω_NL, B.eps_eff_s_min r * vNormSq (B.E_s r) ≤ φ_s := by
    have hHs_nn : 0 ≤ (B.Δω * B.μ₀ / (2 * B.ℏ * B.ω_s)) * (∫ r in B.Ω_dev, vNormSq (B.H_s r)) :=
      mul_nonneg (by positivity [B.hΔω, B.hμ₀, B.hℏ, B.hω_s])
        (setIntegral_nonneg B.hΩ_dev_meas (fun r _ => vNormSq_nonneg _))
    have h1 : ∫ r in B.Ω_NL, B.eps_eff_s_min r * vNormSq (B.E_s r) ≤
        ∫ r in B.Ω_NL, (matQuadForm (epsEff B.ω_s B.Δω (B.eps_s r)) (B.E_s r)).re :=
      setIntegral_mono_on B.h_int_Es_min (B.h_int_Es.mono_set B.hΩ_sub) B.hΩ_NL_meas
        (fun r hr => B.h_pass_s.2 r (B.hΩ_sub hr) (B.E_s r))
    have h2 : ∫ r in B.Ω_NL, (matQuadForm (epsEff B.ω_s B.Δω (B.eps_s r)) (B.E_s r)).re ≤
        ∫ r in B.Ω_dev, (matQuadForm (epsEff B.ω_s B.Δω (B.eps_s r)) (B.E_s r)).re := by
      refine setIntegral_mono_set B.h_int_Es ?_ (Filter.Eventually.of_forall (fun r hr => B.hΩ_sub hr))
      filter_upwards [ae_restrict_mem B.hΩ_dev_meas] with r hr
      exact le_trans (mul_nonneg (hEs_min_nn r hr) (vNormSq_nonneg _)) (B.h_pass_s.2 r hr (B.E_s r))
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) hc0.le
    linarith [B.hφ_wall_s]
  have hφc_lb : c0 * ∫ r in B.Ω_NL, B.eps_eff_c_min r * vNormSq (B.E_c r) ≤ φ_c := by
    have hHc_nn : 0 ≤ (B.Δω * B.μ₀ / (2 * B.ℏ * B.ω_c)) * (∫ r in B.Ω_dev, vNormSq (B.H_c r)) :=
      mul_nonneg (by positivity [B.hΔω, B.hμ₀, B.hℏ, B.hω_c])
        (setIntegral_nonneg B.hΩ_dev_meas (fun r _ => vNormSq_nonneg _))
    have h1 : ∫ r in B.Ω_NL, B.eps_eff_c_min r * vNormSq (B.E_c r) ≤
        ∫ r in B.Ω_NL, (matQuadForm (epsEff B.ω_c B.Δω (B.eps_c r)) (B.E_c r)).re :=
      setIntegral_mono_on B.h_int_Ec_min (B.h_int_Ec.mono_set B.hΩ_sub) B.hΩ_NL_meas
        (fun r hr => B.h_pass_c.2 r (B.hΩ_sub hr) (B.E_c r))
    have h2 : ∫ r in B.Ω_NL, (matQuadForm (epsEff B.ω_c B.Δω (B.eps_c r)) (B.E_c r)).re ≤
        ∫ r in B.Ω_dev, (matQuadForm (epsEff B.ω_c B.Δω (B.eps_c r)) (B.E_c r)).re := by
      refine setIntegral_mono_set B.h_int_Ec ?_ (Filter.Eventually.of_forall (fun r hr => B.hΩ_sub hr))
      filter_upwards [ae_restrict_mem B.hΩ_dev_meas] with r hr
      exact le_trans (mul_nonneg (hEc_min_nn r hr) (vNormSq_nonneg _)) (B.h_pass_c.2 r hr (B.E_c r))
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) hc0.le
    linarith [B.hφ_wall_c]
  have hIs_nn : 0 ≤ ∫ r in B.Ω_NL, B.eps_eff_s_min r * vNormSq (B.E_s r) :=
    setIntegral_nonneg B.hΩ_NL_meas (fun r hr => mul_nonneg (hEs_min_nn r (B.hΩ_sub hr)) (vNormSq_nonneg _))
  have hIc_nn : 0 ≤ ∫ r in B.Ω_NL, B.eps_eff_c_min r * vNormSq (B.E_c r) :=
    setIntegral_nonneg B.hΩ_NL_meas (fun r hr => mul_nonneg (hEc_min_nn r (B.hΩ_sub hr)) (vNormSq_nonneg _))
  have hφs_nn : 0 ≤ φ_s := le_trans (mul_nonneg hc0.le hIs_nn) hφs_lb
  have hφc_nn : 0 ≤ φ_c := le_trans (mul_nonneg hc0.le hIc_nn) hφc_lb
  -- Disk bound: Z.im^2 + Z.re^2 = ‖Z‖^2 ≤ Λ_BW * φ_s * φ_c
  have hdisk : Z.im ^ 2 + Z.re ^ 2 ≤ Λ_BW * φ_s * φ_c := by
    have hZnorm : Z.im ^ 2 + Z.re ^ 2 = ‖Z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hZnorm]
    have h1 : ‖Z‖ ≤ c0 * ∫ r in B.Ω_NL, matOpNorm (B.G_p r) * vNorm (B.E_s r) * vNorm (B.E_c r) := by
      simp only [Z, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
      apply mul_le_mul_of_nonneg_left _ hc0.le
      refine le_trans (norm_integral_le_integral_norm _)
        (setIntegral_mono_on B.h_int_Z.norm B.h_int_Z_bound B.hΩ_NL_meas ?_)
      intro r _
      have hb' := matBilinForm_le_opNorm (B.G_p r) (B.E_c r) (B.E_s r)
      linarith
    set f : Space3 → ℝ := fun r => Real.sqrt (B.eps_eff_s_min r) * vNorm (B.E_s r)
    set g : Space3 → ℝ := fun r => Real.sqrt (B.eps_eff_c_min r) * vNorm (B.E_c r)
    have hpoint : ∀ r ∈ B.Ω_NL,
        matOpNorm (B.G_p r) * vNorm (B.E_s r) * vNorm (B.E_c r) ≤
          Real.sqrt Λ_BW * (f r * g r) := by
      intro r hr
      have hs := hEs_min_nn r (B.hΩ_sub hr)
      have hc := hEc_min_nn r (B.hΩ_sub hr)
      have hsq : matOpNorm (B.G_p r) ≤
          Real.sqrt Λ_BW * Real.sqrt (B.eps_eff_s_min r) * Real.sqrt (B.eps_eff_c_min r) := by
        rw [← Real.sqrt_mul hΛ, ← Real.sqrt_mul (mul_nonneg hΛ hs)]
        calc matOpNorm (B.G_p r)
            = Real.sqrt (matOpNorm (B.G_p r) ^ 2) := (Real.sqrt_sq (matOpNorm_nonneg _)).symm
          _ ≤ Real.sqrt (Λ_BW * B.eps_eff_s_min r * B.eps_eff_c_min r) := Real.sqrt_le_sqrt (h_mat r hr)
      calc matOpNorm (B.G_p r) * vNorm (B.E_s r) * vNorm (B.E_c r)
          = matOpNorm (B.G_p r) * (vNorm (B.E_s r) * vNorm (B.E_c r)) := by ring
        _ ≤ (Real.sqrt Λ_BW * Real.sqrt (B.eps_eff_s_min r) * Real.sqrt (B.eps_eff_c_min r)) *
              (vNorm (B.E_s r) * vNorm (B.E_c r)) :=
              mul_le_mul_of_nonneg_right hsq (mul_nonneg (vNorm_nonneg _) (vNorm_nonneg _))
        _ = Real.sqrt Λ_BW * (f r * g r) := by simp only [f, g]; ring
    have hint_le :
        ∫ r in B.Ω_NL, matOpNorm (B.G_p r) * vNorm (B.E_s r) * vNorm (B.E_c r) ≤
          Real.sqrt Λ_BW * ∫ r in B.Ω_NL, f r * g r := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on B.h_int_Z_bound (h_int_prod.const_mul _) B.hΩ_NL_meas hpoint
    have hf2 : Integrable (fun r => f r ^ 2) (volume.restrict B.Ω_NL) := by
      refine B.h_int_Es_min.congr ?_
      filter_upwards [ae_restrict_mem B.hΩ_NL_meas] with r hr
      simp only [f, mul_pow, Real.sq_sqrt (hEs_min_nn r (B.hΩ_sub hr)), vNorm_sq]
    have hg2 : Integrable (fun r => g r ^ 2) (volume.restrict B.Ω_NL) := by
      refine B.h_int_Ec_min.congr ?_
      filter_upwards [ae_restrict_mem B.hΩ_NL_meas] with r hr
      simp only [g, mul_pow, Real.sq_sqrt (hEc_min_nn r (B.hΩ_sub hr)), vNorm_sq]
    have hcs := integral_mul_sq_le hf2 hg2 h_int_prod
    have hf2_eq : ∫ r in B.Ω_NL, f r ^ 2 = ∫ r in B.Ω_NL, B.eps_eff_s_min r * vNormSq (B.E_s r) :=
      setIntegral_congr_fun B.hΩ_NL_meas (fun r hr => by
        simp only [f, mul_pow, Real.sq_sqrt (hEs_min_nn r (B.hΩ_sub hr)), vNorm_sq])
    have hg2_eq : ∫ r in B.Ω_NL, g r ^ 2 = ∫ r in B.Ω_NL, B.eps_eff_c_min r * vNormSq (B.E_c r) :=
      setIntegral_congr_fun B.hΩ_NL_meas (fun r hr => by
        simp only [g, mul_pow, Real.sq_sqrt (hEc_min_nn r (B.hΩ_sub hr)), vNorm_sq])
    rw [hf2_eq, hg2_eq] at hcs
    have hZ_le : ‖Z‖ ≤ (c0 * Real.sqrt Λ_BW) * ∫ r in B.Ω_NL, f r * g r := by
      have ht := le_trans h1 (mul_le_mul_of_nonneg_left hint_le hc0.le)
      linarith
    have hZ_sq : ‖Z‖ ^ 2 ≤ (c0 * Real.sqrt Λ_BW) ^ 2 * (∫ r in B.Ω_NL, f r * g r) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg Z) hZ_le 2
    calc ‖Z‖ ^ 2
        ≤ (c0 * Real.sqrt Λ_BW) ^ 2 *
            ((∫ r in B.Ω_NL, B.eps_eff_s_min r * vNormSq (B.E_s r)) *
             (∫ r in B.Ω_NL, B.eps_eff_c_min r * vNormSq (B.E_c r))) :=
            le_trans hZ_sq (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
      _ = Λ_BW * (c0 * ∫ r in B.Ω_NL, B.eps_eff_s_min r * vNormSq (B.E_s r)) *
            (c0 * ∫ r in B.Ω_NL, B.eps_eff_c_min r * vNormSq (B.E_c r)) := by
            rw [mul_pow, Real.sq_sqrt hΛ]; ring
      _ ≤ Λ_BW * φ_s * φ_c :=
            mul_le_mul (mul_le_mul_of_nonneg_left hφs_lb hΛ) hφc_lb
              (mul_nonneg hc0.le hIc_nn) (mul_nonneg hΛ hφs_nn)
  have hZre : Z.re = -(c0 * (∫ r in B.Ω_NL, matBilinForm (B.G_p r) (B.E_c r) (B.E_s r)).re) := by
    simp [Z]
  have hZim : Z.im = -(c0 * (∫ r in B.Ω_NL, matBilinForm (B.G_p r) (B.E_c r) (B.E_s r)).im) := by
    simp [Z]
  have hbal_c : (B.η_c + B.φ_rad_c_other) + φ_c = Z.im + a * Z.re := by
    rw [hZim, hZre]; linarith [B.h_bal_c]
  have hbal_s : 1 - B.φ_rad_s - φ_s = Z.im - b * Z.re := by
    rw [hZim, hZre]; linarith [B.h_bal_s]
  have hbounds := law3_scalar_balance_bounds hΛ ha hb hδ
    (add_nonneg B.hη_c B.hφ_rad_c_other) hφs_nn hφc_nn B.hφ_rad_s hbal_c hbal_s hdisk
  have hηc_le : B.η_c ≤ etaBWSharp Λ_BW a b := by linarith [B.hφ_rad_c_other, hbounds.2.1]
  have hsharp_le_closed : etaBWSharp Λ_BW a b ≤ etaBWClosed Λ_BW a b := by
    by_cases hΛ0 : Λ_BW = 0
    · subst hΛ0; simp [etaBWSharp, etaBWClosed]
    · have hΛ_pos : 0 < Λ_BW := lt_of_le_of_ne hΛ (Ne.symm hΛ0)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hle, _⟩ :=
        law3_algebraic_sharpness_witness hΛ_pos ha hb hδ
      exact hle
  exact ⟨hηc_le, hsharp_le_closed, hbounds.2.2.2⟩

/-! ## 4. Step 6: Narrowband Limit, Lossless CMT Modal Attainment, Causal-Ohmic & Magnetic Exclusion -/

/-- Narrowband limit (`a = b = 0`): both `etaBWSharp` and `etaBWClosed` reduce to `etaCeiling Λ`. -/
theorem law3_narrowband_limit {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    etaBWSharp Λ 0 0 = etaCeiling Λ ∧ etaBWClosed Λ 0 0 = etaCeiling Λ := by
  set s := Real.sqrt (1 + Λ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 + Λ := Real.sq_sqrt (by linarith)
  constructor
  · unfold etaBWSharp broadbandDrad etaCeiling
    have hden1 : 0 < 2 + Λ + 2 * s := by linarith
    have hden2 : 0 < s + 1 := by linarith
    have hrew : 1 + (1 - (0 : ℝ) * 0) * Λ - (1 / 4 : ℝ) * (0 + 0) ^ 2 * Λ ^ 2 = 1 + Λ := by ring
    rw [hrew]
    change ((1 + (0 : ℝ) ^ 2) * Λ) / (2 + (1 - 0 * 0) * Λ + 2 * s) = (s - 1) / (s + 1)
    field_simp [hden1.ne', hden2.ne']
    nlinarith [hs_sq]
  · unfold etaBWClosed deltaBW etaCeiling
    simp

/-- Lossless single-mode SFG coupled-mode (CMT) attainment at optimal port coupling
`κ_es = κ_ec = √(Δω² + |g|²)`: `|S₂₁(i Δω)|² = etaCeiling (|g|² / Δω²)`. -/
theorem law3_cmt_modal_attainment {Δω : ℝ} (hΔ : 0 < Δω) (g : ℂ) :
    let g2 := Complex.normSq g
    let κ := Real.sqrt (Δω ^ 2 + g2)
    let S21 : ℂ := (-2 * Complex.I * g * (κ : ℂ)) / ((((κ + Δω) ^ 2 + g2 : ℝ) : ℂ))
    Complex.normSq S21 = etaCeiling (g2 / Δω ^ 2) := by
  dsimp only
  set g2 := Complex.normSq g
  have hg2_nn : 0 ≤ g2 := Complex.normSq_nonneg g
  set κ := Real.sqrt (Δω ^ 2 + g2)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  have hκ_sq : κ ^ 2 = Δω ^ 2 + g2 := Real.sq_sqrt (by positivity)
  have hsqrt_id : Real.sqrt (1 + g2 / Δω ^ 2) = κ / Δω := by
    rw [show 1 + g2 / Δω ^ 2 = (Δω ^ 2 + g2) / Δω ^ 2 by field_simp [hΔ.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq hΔ.le]
  rw [map_div₀, map_mul, map_mul, map_mul, Complex.normSq_neg, Complex.normSq_ofNat,
    Complex.normSq_I, Complex.normSq_ofReal, Complex.normSq_ofReal]
  unfold etaCeiling
  rw [hsqrt_id]
  have hden1 : (κ + Δω) ^ 2 + g2 ≠ 0 := by positivity
  have hden2 : κ / Δω + 1 ≠ 0 := by positivity
  have hg2_eq : g2 = κ ^ 2 - Δω ^ 2 := by linarith [hκ_sq]
  have hrew : 2 * 2 * 1 * g2 * (κ * κ) / (((κ + Δω) ^ 2 + g2) * ((κ + Δω) ^ 2 + g2)) =
      (4 * g2 * κ ^ 2) / ((κ + Δω) ^ 2 + g2) ^ 2 := by ring
  change 2 * 2 * 1 * g2 * (κ * κ) / (((κ + Δω) ^ 2 + g2) * ((κ + Δω) ^ 2 + g2)) =
      (κ / Δω - 1) / (κ / Δω + 1)
  have hden_eq : (κ + Δω) ^ 2 + (κ ^ 2 - Δω ^ 2) = 2 * κ * (κ + Δω) := by ring
  have hκΔ : κ + Δω ≠ 0 := by positivity
  rw [hrew, hg2_eq, hden_eq]
  field_simp [hΔ.ne', hκ_pos.ne', hκΔ]
  ring

/-- Exact nonzero finite-bandwidth 3D Maxwell magnetic-energy exclusion:
if `Δω > 0`, `μ₀ > 0`, and `φ_c` attains the lower bound `(ε₀/(2ℏ)) ∫_{Ω_NL} ε_{eff,c,min} |E_c|²`
with zero excess, then the magnetic stored energy `∫_{Ω_dev} |H_c|² dV` vanishes. -/
theorem law3_magnetic_exclusion (B : BroadbandSFGData)
    (h_eq :
      (B.Δω * B.μ₀ / (2 * B.ℏ * B.ω_c)) * (∫ r in B.Ω_dev, vNormSq (B.H_c r)) +
        (B.ε₀ / (2 * B.ℏ)) * (∫ r in B.Ω_dev, (matQuadForm (epsEff B.ω_c B.Δω (B.eps_c r)) (B.E_c r)).re) +
        B.φ_wall_c =
      (B.ε₀ / (2 * B.ℏ)) * ∫ r in B.Ω_NL, B.eps_eff_c_min r * vNormSq (B.E_c r)) :
    ∫ r in B.Ω_dev, vNormSq (B.H_c r) = 0 := by
  have hEc_min_nn : ∀ r ∈ B.Ω_dev, 0 ≤ B.eps_eff_c_min r := fun r hr =>
    le_trans (div_nonneg B.hΔω.le B.hω_c.le) (B.h_pass_c.1 r hr)
  have h1 : ∫ r in B.Ω_NL, B.eps_eff_c_min r * vNormSq (B.E_c r) ≤
      ∫ r in B.Ω_dev, (matQuadForm (epsEff B.ω_c B.Δω (B.eps_c r)) (B.E_c r)).re := by
    refine le_trans
      (setIntegral_mono_on B.h_int_Ec_min (B.h_int_Ec.mono_set B.hΩ_sub) B.hΩ_NL_meas
        (fun r hr => B.h_pass_c.2 r (B.hΩ_sub hr) (B.E_c r)))
      (setIntegral_mono_set B.h_int_Ec ?_ (Filter.Eventually.of_forall (fun r hr => B.hΩ_sub hr)))
    filter_upwards [ae_restrict_mem B.hΩ_dev_meas] with r hr
    exact le_trans (mul_nonneg (hEc_min_nn r hr) (vNormSq_nonneg _)) (B.h_pass_c.2 r hr (B.E_c r))
  have hc0 : 0 < B.ε₀ / (2 * B.ℏ) := by positivity [B.hε₀, B.hℏ]
  have hH_coeff : 0 < B.Δω * B.μ₀ / (2 * B.ℏ * B.ω_c) := by positivity [B.hΔω, B.hμ₀, B.hℏ, B.hω_c]
  have hH_nn : 0 ≤ ∫ r in B.Ω_dev, vNormSq (B.H_c r) :=
    setIntegral_nonneg B.hΩ_dev_meas (fun r _ => vNormSq_nonneg _)
  have hE_le := mul_le_mul_of_nonneg_left h1 hc0.le
  have hH_le0 : (B.Δω * B.μ₀ / (2 * B.ℏ * B.ω_c)) * (∫ r in B.Ω_dev, vNormSq (B.H_c r)) ≤ 0 := by
    linarith [B.hφ_wall_c]
  exact le_antisymm (nonpos_of_mul_nonpos_right hH_le0 hH_coeff) hH_nn

/-! ## 5. Corollary 1: 3D Lossy-Waveguide QPM Area Bound -/

/-- Exact evaluation of the lossy forward QPM effective length integral:
`∫ z in [0, L], exp(-2 α₁ z - α₂ (L - z)) dz = qpmLeffFwd α₁ α₂ L` (both `2 α₁ = α₂` and `2 α₁ ≠ α₂`). -/
theorem cor1_qpmLeffFwd_eq_integral {α1 α2 L : ℝ} (hL : 0 < L) :
    ∫ z in Set.Icc (0 : ℝ) L, Real.exp (-2 * α1 * z - α2 * (L - z)) =
      qpmLeffFwd α1 α2 L := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
  unfold qpmLeffFwd
  split_ifs with heq
  · have hconst : ∀ z : ℝ, Real.exp (-2 * α1 * z - α2 * (L - z)) = Real.exp (-α2 * L) := by
      intro z; congr 1; rw [← heq]; ring
    simp only [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  · set c : ℝ := α2 - 2 * α1
    have hc_ne : c ≠ 0 := by intro h; apply heq; linarith
    let F : ℝ → ℝ := fun z => Real.exp (c * z - α2 * L) / c
    have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt F (Real.exp (-2 * α1 * z - α2 * (L - z))) z := by
      intro z _
      have hlin : HasDerivAt (fun t : ℝ => c * t - α2 * L) c z := by
        simpa using ((hasDerivAt_id z).const_mul c).sub_const (α2 * L)
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (c * t - α2 * L))
          (Real.exp (c * z - α2 * L) * c) z := hlin.exp
      have hdiv := hexp.div_const c
      have hsimp : Real.exp (c * z - α2 * L) * c / c = Real.exp (-2 * α1 * z - α2 * (L - z)) := by
        rw [mul_div_cancel_right₀ _ hc_ne]
        congr 1; simp only [c]; ring
      rwa [hsimp] at hdiv
    have hint : IntervalIntegrable (fun z : ℝ => Real.exp (-2 * α1 * z - α2 * (L - z))) volume 0 L :=
      (Continuous.intervalIntegrable (by fun_prop) 0 L)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, c]
    have h1 : (α2 - 2 * α1) * L - α2 * L = -2 * α1 * L := by ring
    have h2 : (α2 - 2 * α1) * 0 - α2 * L = -α2 * L := by ring
    rw [h1, h2]
    have hneg_ne : 2 * α1 - α2 ≠ 0 := fun h => heq (by linarith)
    field_simp [hc_ne, hneg_ne]
    ring

/-- Corollary 1: 3D lossy-waveguide QPM area bound from Plancherel's identity (Rudin Thm 9.13)
and `|f(z)| ≤ 1`:
`∫_{-∞}^∞ η_norm(Δβ) d(Δβ) ≤ 2π η_{norm,max}^{(0)} L_eff^fwd(α₁, α₂, L) / L²`,
reducing with exact equality to `2π η_{norm,max}^{(0)} / L` in the lossless uniform case. -/
theorem cor1_lossy_qpm_area_bound {η0 α1 α2 L : ℝ} (hη0 : 0 ≤ η0) (hL : 0 < L)
    (f : ℝ → ℂ) (hf_le : ∀ z ∈ Set.Icc (0 : ℝ) L, ‖f z‖ ≤ 1)
    (hf_int : IntegrableOn
      (fun z => ‖f z‖ ^ 2 * Real.exp (-2 * α1 * z - α2 * (L - z))) (Set.Icc (0 : ℝ) L))
    -- Plancherel identity in `Δβ` for `g(z) = 1_{[0,L]}(z) f(z) exp(-(α₁ z + α₂(L-z)/2))` (Rudin 1987, Thm 9.13).
    (h_plancherel :
      ∫ Δβ : ℝ, ‖∫ z in Set.Icc (0 : ℝ) L,
        f z * Complex.exp ((-(α1 * z + (1 / 2 : ℝ) * α2 * (L - z)) : ℝ) +
          Complex.I * ((Δβ * z : ℝ) : ℂ))‖ ^ 2 =
      2 * Real.pi * ∫ z in Set.Icc (0 : ℝ) L,
        ‖f z‖ ^ 2 * Real.exp (-2 * α1 * z - α2 * (L - z))) :
    (∫ Δβ : ℝ, qpmEtaNorm η0 α1 α2 L f Δβ) ≤
      2 * Real.pi * η0 * qpmLeffFwd α1 α2 L / L ^ 2 ∧
    ((α1 = 0 ∧ α2 = 0 ∧ ∀ z ∈ Set.Icc (0 : ℝ) L, ‖f z‖ = 1) →
      (∫ Δβ : ℝ, qpmEtaNorm η0 α1 α2 L f Δβ) = 2 * Real.pi * η0 / L) := by
  have hint_exp : IntegrableOn (fun z => Real.exp (-2 * α1 * z - α2 * (L - z))) (Set.Icc (0 : ℝ) L) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hrew_lhs : (∫ Δβ : ℝ, qpmEtaNorm η0 α1 α2 L f Δβ) =
      (η0 / L ^ 2) * (2 * Real.pi * ∫ z in Set.Icc (0 : ℝ) L,
        ‖f z‖ ^ 2 * Real.exp (-2 * α1 * z - α2 * (L - z))) := by
    unfold qpmEtaNorm
    rw [integral_const_mul, h_plancherel]
  constructor
  · rw [hrew_lhs, ← cor1_qpmLeffFwd_eq_integral hL]
    have hmono : ∫ z in Set.Icc (0 : ℝ) L, ‖f z‖ ^ 2 * Real.exp (-2 * α1 * z - α2 * (L - z)) ≤
        ∫ z in Set.Icc (0 : ℝ) L, Real.exp (-2 * α1 * z - α2 * (L - z)) := by
      refine setIntegral_mono_on hf_int hint_exp measurableSet_Icc (fun z hz => ?_)
      have hsq : ‖f z‖ ^ 2 ≤ 1 := by nlinarith [hf_le z hz, norm_nonneg (f z)]
      have hexp_pos := Real.exp_pos (-2 * α1 * z - α2 * (L - z))
      nlinarith
    have hconst_nn : 0 ≤ (η0 / L ^ 2) * (2 * Real.pi) := by positivity [Real.pi_pos]
    have hmul := mul_le_mul_of_nonneg_left hmono hconst_nn
    linarith [show (η0 / L ^ 2) * (2 * Real.pi * ∫ z in Set.Icc (0 : ℝ) L,
        ‖f z‖ ^ 2 * Real.exp (-2 * α1 * z - α2 * (L - z))) =
      ((η0 / L ^ 2) * (2 * Real.pi)) * ∫ z in Set.Icc (0 : ℝ) L,
        ‖f z‖ ^ 2 * Real.exp (-2 * α1 * z - α2 * (L - z)) by ring,
      show ((η0 / L ^ 2) * (2 * Real.pi)) * ∫ z in Set.Icc (0 : ℝ) L,
        Real.exp (-2 * α1 * z - α2 * (L - z)) =
      2 * Real.pi * η0 * (∫ z in Set.Icc (0 : ℝ) L,
        Real.exp (-2 * α1 * z - α2 * (L - z))) / L ^ 2 by ring]
  · rintro ⟨rfl, rfl, hf1⟩
    rw [hrew_lhs]
    have heq_int : ∫ z in Set.Icc (0 : ℝ) L, ‖f z‖ ^ 2 * Real.exp (-2 * 0 * z - 0 * (L - z)) = L := by
      have hcongr : ∫ z in Set.Icc (0 : ℝ) L, ‖f z‖ ^ 2 * Real.exp (-2 * 0 * z - 0 * (L - z)) =
          ∫ _z in Set.Icc (0 : ℝ) L, (1 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Icc (fun z hz => ?_)
        simp [hf1 z hz]
      rw [hcongr, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
      simp
    rw [heq_int]
    field_simp [hL.ne']

end QuadraticOpticsLaws
