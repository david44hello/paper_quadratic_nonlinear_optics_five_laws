-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuadraticOpticsLaws.Proofs.Helpers
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# QuadraticOpticsLaws.Inputs.Witness

Concrete compiled non-vacuous witnesses demonstrating that EVERY core structure
in `QuadraticOpticsLaws.Defs` is simultaneously satisfiable by nontrivial,
nonzero physical configurations:
- Law 1: `witnessSHGMaxwell` (`P_in = 3 > 0, P_rad2 = 1 > 0`) and `witnessQFCMaxwell`
  (`Φ_in_s = 3 > 0, Φ_rad_c = 3/2 > 0`);
- Law 2: `witnessDegenerateOPO` (`P_rad = 2 > 0`), `witnessDegenerateQED` (attaining
  `ΔX_out² = 1/3 < 1` at `γ_can = 2, n_th = 0`), and `witnessNonDegenerateEPR` (attaining
  equal-weight EPR floor `V_EPR = 1/3 < 1` at `γ_ND = 2, v_s = v_i = 1`);
- Law 3: `witnessBroadbandSFG` (`η_c = 1/2 > 0, Δω = 1/4 > 0`);
- Law 4: `witnessWaveguideMode` (`ζ = 1/4 ∈ (0, 1/2), P_z = 3/8 > 0, ℰ = 1 > 0`) and
  `witnessWaveguideBranch` (`WaveguideMaxwellBranch 1`: `ℰ = 1 > 0, P_z = 1/2 > 0, v_g = 1 > 0`);
- Law 5: `witnessEnvelope1D` (nonzero 1D Gaussian pair, `mrMass1 = 3 √(π/2) > 0`),
  `witnessEnvelope3D` (nonzero 3D Gaussian pair, `mrMass3 = 3 (√(π/2))³ > 0`),
  `witnessLightBullet` (`K_perp = 4, K_t = 2, I_3 = 8`), and `witnessLightBulletPDE`
  (type consistency of `StationaryLightBulletPDEData`).
-/

@[expose] public section

namespace QuadraticOpticsLaws

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-- Unit cube `[0, 1]³ ⊂ ℝ³` with Lebesgue volume `1`. -/
def unitCube3 : Set Space3 :=
  Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)

lemma unitCube3_measurable : MeasurableSet unitCube3 :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

lemma unitCube3_volume : volume unitCube3 = 1 := by
  unfold unitCube3
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

lemma setIntegral_const_unitCube3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) : (∫ _r in unitCube3, c) = c := by
  rw [MeasureTheory.setIntegral_const, Measure.real, unitCube3_volume, ENNReal.toReal_one, one_smul]

/-- Unit square `[0, 1]² ⊂ ℝ²` with Lebesgue area `1`. -/
def unitSquare2 : Set Space2 :=
  Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)

lemma unitSquare2_measurable : MeasurableSet unitSquare2 :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

lemma unitSquare2_volume : volume unitSquare2 = 1 := by
  unfold unitSquare2
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

lemma setIntegral_const_unitSquare2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) : (∫ _r in unitSquare2, c) = c := by
  rw [MeasureTheory.setIntegral_const, Measure.real, unitSquare2_volume, ENNReal.toReal_one, one_smul]

/-! ## 1. Law 1 Non-Vacuous Witnesses (`SHGMaxwellData` & `QFCMaxwellData`) -/

/-- Constant `e₀ = ![1, 0, 0]` field vector. -/
def vecE0 : Vec3 := ![1, 0, 0]

/-- Constant `i e₀ = ![I, 0, 0]` quadrature-phased field vector. -/
def vecIE0 : Vec3 := ![Complex.I, 0, 0]

lemma vNormSq_vecE0 : vNormSq vecE0 = 1 := by
  simp [vNormSq, vecE0, Fin.sum_univ_three]

lemma vNormSq_vecIE0 : vNormSq vecIE0 = 1 := by
  simp [vNormSq, vecIE0, Fin.sum_univ_three]

/-- Simple rank-1 real susceptibility tensor `χ_{000} = 4`, all other entries `0`. -/
def rank1Chi2 : Fin 3 → Fin 3 → Fin 3 → ℂ :=
  fun k i j => if k = 0 ∧ i = 0 ∧ j = 0 then (4 : ℂ) else 0

/-- Concrete non-vacuous witness for `SHGMaxwellData` on `unitCube3` with
`P_in = 3, P_rad2 = 1, P_abs1 = 1/2, P_abs2 = 1, P_1to2 = 2 > 0`. -/
noncomputable def witnessSHGMaxwell : SHGMaxwellData where
  ω := 1
  ε₀ := 1
  hω := zero_lt_one
  hε₀ := zero_lt_one
  Ω := unitCube3
  Ω_NL := unitCube3
  hΩ_meas := unitCube3_measurable
  hΩ_NL_meas := unitCube3_measurable
  hΩ_sub := Set.Subset.rfl
  eps1_im := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℂ)
  eps2_im := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℂ)
  eps1_min := fun _ => 1
  eps2_min := fun _ => 1
  h_eps1 := ⟨fun _ _ => zero_le_one, fun _ _ u => by simp [matQuadForm, vInner_self]⟩
  h_eps2 := ⟨fun _ _ => zero_le_one, fun _ _ u => by simp [matQuadForm, vInner_self]⟩
  chi2_fwd := fun _ => rank1Chi2
  chi2_rev := fun _ => rank1Chi2
  h_perm := ⟨fun _ _ k i j => by simp only [rank1Chi2]; split_ifs <;> simp_all,
    fun _ _ k i j => by simp only [rank1Chi2]; split_ifs <;> simp_all⟩
  E1 := fun _ => vecE0
  E2 := fun _ => vecIE0
  P_in := 3
  P_rad1 := 1 / 2
  P_rad2 := 1
  P_TPA1 := 0
  hP_in := by norm_num
  hP_rad1 := by norm_num
  hP_rad2 := by norm_num
  hP_TPA1 := le_rfl
  h_int_abs1 := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_abs2 := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_eps1_norm := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_eps2_norm := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_nl_fwd := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_nl_bound := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_poynting1 := by
    unfold shgPabs1 shgP1to2
    rw [setIntegral_const_unitCube3, setIntegral_const_unitCube3]
    have hq1 : (matQuadForm (1 : Matrix (Fin 3) (Fin 3) ℂ) vecE0).re = 1 := by
      simp [matQuadForm, vInner_self, vNormSq_vecE0]
    have hnl : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        rank1Chi2 i k j * star (vecE0 i) * star (vecE0 j) * vecIE0 k).im = 4 := by
      simp [rank1Chi2, vecE0, vecIE0, Fin.sum_univ_three]
    rw [hq1, hnl]; norm_num
  h_poynting2 := by
    unfold shgPabs2 shgP2from1
    rw [setIntegral_const_unitCube3, setIntegral_const_unitCube3]
    have hq2 : (matQuadForm (1 : Matrix (Fin 3) (Fin 3) ℂ) vecIE0).re = 1 := by
      simp [matQuadForm, vInner_self, vNormSq_vecIE0]
    have hnl : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        rank1Chi2 k i j * star (vecIE0 k) * vecE0 i * vecE0 j).im = -4 := by
      simp [rank1Chi2, vecE0, vecIE0, Fin.sum_univ_three]
    rw [hq2, hnl]; norm_num

lemma witnessSHGMaxwell_nontrivial :
    0 < witnessSHGMaxwell.P_in ∧ 0 < witnessSHGMaxwell.P_rad2 := by
  simp [witnessSHGMaxwell]

/-- Concrete non-vacuous witness for `QFCMaxwellData` on `unitCube3` with
`Φ_in_s = 3, Φ_rad_c = 3/2, Φ_rad_s = 1/2`. -/
noncomputable def witnessQFCMaxwell : QFCMaxwellData where
  ε₀ := 1
  ℏ := 1
  hε₀ := zero_lt_one
  hℏ := zero_lt_one
  Ω := unitCube3
  Ω_NL := unitCube3
  hΩ_meas := unitCube3_measurable
  hΩ_NL_meas := unitCube3_measurable
  hΩ_sub := Set.Subset.rfl
  eps_s_im := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℂ)
  eps_c_im := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℂ)
  eps_s_min := fun _ => 1
  eps_c_min := fun _ => 1
  h_eps_s := ⟨fun _ _ => zero_le_one, fun _ _ u => by simp [matQuadForm, vInner_self]⟩
  h_eps_c := ⟨fun _ _ => zero_le_one, fun _ _ u => by simp [matQuadForm, vInner_self]⟩
  G_p := fun _ => (4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  E_s := fun _ => vecE0
  E_c := fun _ => vecIE0
  Φ_in_s := 3
  Φ_rad_s := 1 / 2
  Φ_rad_c := 3 / 2
  hΦ_in_s := by norm_num
  hΦ_rad_s := by norm_num
  hΦ_rad_c := by norm_num
  h_int_s := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_c := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_s_min := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_c_min := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_cross := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_cross_bound := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_bal_s := by
    rw [setIntegral_const_unitCube3, setIntegral_const_unitCube3]
    have hq : (matQuadForm (1 : Matrix (Fin 3) (Fin 3) ℂ) vecE0).re = 1 := by
      simp [matQuadForm, vInner_self, vNormSq_vecE0]
    have hb : (matBilinForm ((4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) vecIE0 vecE0).im = -4 := by
      simp [matBilinForm, vInner, Matrix.mulVec, dotProduct, vecE0, vecIE0, Fin.sum_univ_three]
    rw [hq, hb]; norm_num
  h_bal_c := by
    rw [setIntegral_const_unitCube3, setIntegral_const_unitCube3]
    have hq : (matQuadForm (1 : Matrix (Fin 3) (Fin 3) ℂ) vecIE0).re = 1 := by
      simp [matQuadForm, vInner_self, vNormSq_vecIE0]
    have hb : (matBilinForm ((4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) vecIE0 vecE0).im = -4 := by
      simp [matBilinForm, vInner, Matrix.mulVec, dotProduct, vecE0, vecIE0, Fin.sum_univ_three]
    rw [hq, hb]; norm_num

lemma witnessQFCMaxwell_nontrivial :
    0 < witnessQFCMaxwell.Φ_in_s ∧ 0 < witnessQFCMaxwell.Φ_rad_c := by
  simp [witnessQFCMaxwell]

/-! ## 2. Law 2 Non-Vacuous Witnesses (`DegenerateOPOContinuum`, `CanonicalDegenerateQED`, `CanonicalNonDegenerateEPR`) -/

/-- Concrete non-vacuous oscillating witness for `DegenerateOPOContinuum` on `unitCube3`
with `k0 = 1, P_rad = 2 > 0, G_p = 2 I₃, ε'' = I₃` (above threshold `γ_mat = 2 > 1`). -/
noncomputable def witnessDegenerateOPO : DegenerateOPOContinuum where
  k0 := 1
  hk0 := zero_lt_one
  Ω := unitCube3
  Ω_NL := unitCube3
  hΩ_meas := unitCube3_measurable
  hΩ_NL_meas := unitCube3_measurable
  hΩ_sub := Set.Subset.rfl
  eps_im := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℂ)
  G_p := fun _ => (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  h_eps_real_symm := fun _ _ => ⟨by
    ext i j; simp only [matConj, Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h], Matrix.isHermitian_one,
    fun u => by simp [matQuadForm, vInner_self, vNormSq_nonneg]⟩
  h_Gp_symm := fun _ _ => by simp [Matrix.transpose_smul, Matrix.transpose_one]
  u := fun _ => vecIE0
  v := fun _ => vecE0
  P_rad := 2
  hP_rad := by norm_num
  h_int_abs_u := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_abs_v := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_abs_u_NL := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_abs_v_NL := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_param := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_homog_balance := by
    rw [setIntegral_const_unitCube3, setIntegral_const_unitCube3]
    have hu : (matQuadForm (1 : Matrix (Fin 3) (Fin 3) ℂ) vecIE0).re = 1 := by
      simp [matQuadForm, vInner_self, vNormSq_vecIE0]
    have hv : (matQuadForm (1 : Matrix (Fin 3) (Fin 3) ℂ) vecE0).re = 1 := by
      simp [matQuadForm, vInner_self, vNormSq_vecE0]
    have hb : (matBilinForm ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) vecIE0 vecE0).im = -2 := by
      simp [matBilinForm, vInner, Matrix.mulVec, dotProduct, vecE0, vecIE0, Fin.sum_univ_three]
    rw [hu, hv, hb]; norm_num

lemma witnessDegenerateOPO_nontrivial : 0 < witnessDegenerateOPO.P_rad := by
  simp [witnessDegenerateOPO]

/-- Concrete 1-mode witness for `CanonicalDegenerateQED 1 1` with `κ_i = 1, g = 2, κ_e = 3`,
achieving exact squeezing floor `ΔX_out² = 1/3 = (2·0 + 1)/(1 + 2) < 1`. -/
noncomputable def witnessDegenerateQED : CanonicalDegenerateQED 1 1 where
  H0 := 0
  W := Matrix.of (fun _ _ => (Real.sqrt 3 : ℂ))
  B_abs := 1
  G := Matrix.of (fun _ _ => (2 : ℂ) * Complex.I)
  hH0 := Matrix.isHermitian_zero
  hB_abs_herm := Matrix.isHermitian_one
  hB_abs_psd := fun x => by simp [matQuadForm, vInner_self, vNormSq_nonneg]
  hG_symm := by ext i j; fin_cases i; fin_cases j; rfl
  h_range := fun x hx => by
    have hx0 : x = 0 := by simpa using hx
    rw [hx0]; simp
  γ_can := 2
  hγ_can := by norm_num
  h_whitened := fun x y => by
    have hB1 : (matQuadForm (1 : Matrix (Fin 1) (Fin 1) ℂ) x).re = Complex.normSq (x 0) := by
      simp [matQuadForm, vInner_self, vNormSq]
    have hB2 : (matQuadForm (matConj (1 : Matrix (Fin 1) (Fin 1) ℂ)) y).re = Complex.normSq (y 0) := by
      rw [matQuadForm_conj_re]; simp [matQuadForm, vInner_self, vNormSq, vecConj]
    rw [hB1, hB2, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hval : matBilinForm (Matrix.of (fun _ _ : Fin 1 => (2 : ℂ) * Complex.I)) x y =
        star (x 0) * ((2 : ℂ) * Complex.I * y 0) := by
      simp [matBilinForm, vInner, Matrix.mulVec, dotProduct]
    rw [hval, norm_mul, norm_mul, norm_mul, Complex.star_def, Complex.norm_conj,
      Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  q1 := fun _ => 1
  q2 := fun _ => 1
  hq_unit := by simp [vNormSq]
  u := fun _ => ((Real.sqrt 6 / 6 : ℝ) : ℂ)
  v := fun _ => ((Real.sqrt 6 / 6 : ℝ) : ℂ)
  h_adj1 := by
    ext i; fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_zero, sub_zero,
      Complex.star_def, Complex.conj_ofReal]
    have h1eq : (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 := Matrix.one_apply_eq 0
    have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h6 : (Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℂ) * 1) = (Real.sqrt 6 : ℂ) := by
      rw [mul_one, ← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
    have hI2 : Complex.I * ((2 : ℂ) * Complex.I) = -2 := by
      calc Complex.I * ((2 : ℂ) * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, h1eq, h3, h6]
    calc (3 + 1) * ((Real.sqrt 6 / 6 : ℝ) : ℂ) -
          Complex.I * ((2 : ℂ) * Complex.I * ((Real.sqrt 6 / 6 : ℝ) : ℂ))
        = (4 - Complex.I * ((2 : ℂ) * Complex.I)) * ((Real.sqrt 6 / 6 : ℝ) : ℂ) := by ring
      _ = 6 * ((Real.sqrt 6 / 6 : ℝ) : ℂ) := by rw [hI2]; ring
      _ = (Real.sqrt 6 : ℂ) := by push_cast; ring
  h_adj2 := by
    ext i; fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.zero_apply, matConj,
      Complex.star_def, Complex.conj_ofReal, map_mul, map_ofNat, Complex.conj_I, map_zero]
    have h1eq : (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 := Matrix.one_apply_eq 0
    have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h6 : (Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℂ) * 1) = (Real.sqrt 6 : ℂ) := by
      rw [mul_one, ← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
    have hI2 : Complex.I * (2 * -Complex.I) = 2 := by
      calc Complex.I * (2 * -Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = 2 := by rw [Complex.I_mul_I]; ring
    rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, h1eq, map_one, h3, h6]
    calc Complex.I * (2 * -Complex.I * ((Real.sqrt 6 / 6 : ℝ) : ℂ)) +
          (3 + 1 + Complex.I * 0) * ((Real.sqrt 6 / 6 : ℝ) : ℂ)
        = (Complex.I * (2 * -Complex.I) + 4) * ((Real.sqrt 6 / 6 : ℝ) : ℂ) := by ring
      _ = 6 * ((Real.sqrt 6 / 6 : ℝ) : ℂ) := by rw [hI2]; ring
      _ = (Real.sqrt 6 : ℂ) := by push_cast; ring

/-- The concrete witness `witnessDegenerateQED` strictly beats vacuum noise (`1/3 < 1`)
and saturates the Law 2B floor `(2 · 0 + 1) / (1 + 2) = 1 / 3`. -/
theorem witnessDegenerateQED_attains_squeezing :
    degQEDVariance witnessDegenerateQED 1 1 = 1 / 3 := by
  unfold degQEDVariance degQEDPrefl degQEDPabs witnessDegenerateQED
  have h1 : (Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℂ) * ((Real.sqrt 6 / 6 : ℝ) : ℂ)) = 1 := by
    have h23 : (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) = (Real.sqrt 6 : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
    calc (Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℂ) * ((Real.sqrt 6 / 6 : ℝ) : ℂ))
        = ((Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ)) * ((Real.sqrt 6 / 6 : ℝ) : ℂ) := by ring
      _ = (Real.sqrt 6 : ℂ) * ((Real.sqrt 6 / 6 : ℝ) : ℂ) := by rw [h23]
      _ = (((Real.sqrt 6 * Real.sqrt 6 / 6 : ℝ) : ℂ)) := by push_cast; ring
      _ = 1 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsq6 : (Real.sqrt 6 / 6) * (Real.sqrt 6 / 6) = (1 / 6 : ℝ) := by
    have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  simp only [vNormSq, Fin.sum_univ_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.of_apply, Complex.star_def, Complex.conj_ofReal, h1, sub_self, map_zero,
    matQuadForm, vInner, Matrix.one_apply_eq, matConj, map_one, one_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  linarith [hsq6]

/-- Concrete 1-mode witness for `CanonicalNonDegenerateEPR 1 1 1 1` with `φ = π/4, γ_ND = 2`,
strictly beating the Duan–Simon separability bound (`V_EPR = 1/3 < 1`). -/
noncomputable def witnessNonDegenerateEPR : CanonicalNonDegenerateEPR 1 1 1 1 where
  H0_s := 0
  H0_i := 0
  W_s := Matrix.of (fun _ _ => (Real.sqrt 3 : ℂ))
  W_i := Matrix.of (fun _ _ => (Real.sqrt 3 : ℂ))
  B_abs_s := 1
  B_abs_i := 1
  G_si := Matrix.of (fun _ _ => (2 : ℂ) * Complex.I)
  hH0_s := Matrix.isHermitian_zero
  hH0_i := Matrix.isHermitian_zero
  hB_s_herm := Matrix.isHermitian_one
  hB_i_herm := Matrix.isHermitian_one
  hB_s_psd := fun x => by simp [matQuadForm, vInner_self, vNormSq_nonneg]
  hB_i_psd := fun y => by simp [matQuadForm, vInner_self, vNormSq_nonneg]
  h_range_s := fun x hx => by
    have hx0 : x = 0 := by simpa using hx
    rw [hx0]; simp
  h_range_i := fun y hy => by
    have hy0 : y = 0 := by simpa using hy
    rw [hy0]; simp
  γ_ND := 2
  hγ_ND := by norm_num
  h_whitened := fun x y => by
    have hB1 : (matQuadForm (1 : Matrix (Fin 1) (Fin 1) ℂ) x).re = Complex.normSq (x 0) := by
      simp [matQuadForm, vInner_self, vNormSq]
    have hB2 : (matQuadForm (matConj (1 : Matrix (Fin 1) (Fin 1) ℂ)) y).re = Complex.normSq (y 0) := by
      rw [matQuadForm_conj_re]; simp [matQuadForm, vInner_self, vNormSq, vecConj]
    rw [hB1, hB2, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hval : matBilinForm (Matrix.of (fun _ _ : Fin 1 => (2 : ℂ) * Complex.I)) x y =
        star (x 0) * ((2 : ℂ) * Complex.I * y 0) := by
      simp [matBilinForm, vInner, Matrix.mulVec, dotProduct]
    rw [hval, norm_mul, norm_mul, norm_mul, Complex.star_def, Complex.norm_conj,
      Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  φ := Real.pi / 4
  q_s := fun _ => ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  q_i := fun _ => ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  hqs := by
    rw [Real.cos_pi_div_four]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [vNormSq, Fin.sum_univ_one, Complex.normSq_ofReal]
    nlinarith
  hqi := by
    rw [Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [vNormSq, Fin.sum_univ_one, Complex.normSq_ofReal]
    nlinarith
  u_s := fun _ => ((Real.sqrt 3 / 6 : ℝ) : ℂ)
  v_i := fun _ => ((Real.sqrt 3 / 6 : ℝ) : ℂ)
  h_adj_s := by
    ext i; fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_zero, sub_zero,
      Complex.star_def, Complex.conj_ofReal]
    have h1eq : (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 := Matrix.one_apply_eq 0
    have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h2 : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 := by
      push_cast
      have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      linear_combination (1 / 2 : ℂ) * this
    have hI2 : Complex.I * ((2 : ℂ) * Complex.I) = -2 := by
      calc Complex.I * ((2 : ℂ) * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, h1eq, h3]
    calc (3 + 1) * ((Real.sqrt 3 / 6 : ℝ) : ℂ) -
          Complex.I * ((2 : ℂ) * Complex.I * ((Real.sqrt 3 / 6 : ℝ) : ℂ))
        = (4 - Complex.I * ((2 : ℂ) * Complex.I)) * ((Real.sqrt 3 / 6 : ℝ) : ℂ) := by ring
      _ = 6 * ((Real.sqrt 3 / 6 : ℝ) : ℂ) := by rw [hI2]; ring
      _ = (Real.sqrt 3 : ℂ) * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) := by
          rw [h2, mul_one]; push_cast; ring
      _ = (Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) := by ring
  h_adj_i := by
    ext i; fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.zero_apply, matConj,
      Complex.star_def, Complex.conj_ofReal, map_mul, map_ofNat, Complex.conj_I, map_zero]
    have h1eq : (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 := Matrix.one_apply_eq 0
    have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h2 : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 := by
      push_cast
      have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      linear_combination (1 / 2 : ℂ) * this
    have hI2 : Complex.I * (2 * -Complex.I) = 2 := by
      calc Complex.I * (2 * -Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = 2 := by rw [Complex.I_mul_I]; ring
    rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, h1eq, map_one, h3]
    calc Complex.I * (2 * -Complex.I * ((Real.sqrt 3 / 6 : ℝ) : ℂ)) +
          (3 + 1 + Complex.I * 0) * ((Real.sqrt 3 / 6 : ℝ) : ℂ)
        = (Complex.I * (2 * -Complex.I) + 4) * ((Real.sqrt 3 / 6 : ℝ) : ℂ) := by ring
      _ = 6 * ((Real.sqrt 3 / 6 : ℝ) : ℂ) := by rw [hI2]; ring
      _ = (Real.sqrt 3 : ℂ) * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) := by
          rw [h2, mul_one]; push_cast; ring
      _ = (Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) := by ring

/-- `witnessNonDegenerateEPR` strictly beats the Duan–Simon separability bound (`1/3 < 1`)
and saturates the Law 2C equal-weight floor `(1 + 1) / (2 · (1 + 2)) = 1/3`. -/
theorem witnessNonDegenerateEPR_attains_epr :
    ndEPRVarCaseII witnessNonDegenerateEPR 1 1 = 1 / 3 := by
  unfold ndEPRVarCaseII ndEPR_Rs ndEPR_Ri ndEPR_As ndEPR_Ai witnessNonDegenerateEPR
  have h1 : (Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℂ) * ((Real.sqrt 3 / 6 : ℝ) : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    push_cast
    linear_combination ((Real.sqrt 2 : ℂ) / 6) * h3
  have hsq3 : (Real.sqrt 3 / 6) * (Real.sqrt 3 / 6) = (1 / 12 : ℝ) := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  simp only [vNormSq, Fin.sum_univ_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.of_apply, Complex.star_def, Complex.conj_ofReal, h1, sub_self, map_zero,
    matQuadForm, vInner, Matrix.one_apply_eq, matConj, map_one, one_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  linarith [hsq3]

/-! ## 3. Law 3 Non-Vacuous Witness (`BroadbandSFGData`) -/

private lemma epsEff_one_quarter :
    epsEff 1 (1 / 4) (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  simp only [epsEff, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, mul_one, Complex.star_def, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    have hI : (2 : ℂ) * Complex.I ≠ 0 := by
      intro hz; have := congrArg Complex.im hz; norm_num at this
    push_cast
    field_simp [hI]
    ring
  · simp [h, Ne.symm h]

private lemma matQuadForm_smul_one_re (c : ℝ) (u : Vec3) :
    (matQuadForm ((c : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) u).re = c * vNormSq u := by
  have h1 : ((c : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec u = (c : ℂ) • u := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  unfold matQuadForm
  rw [h1, vInner_smul_right, vInner_self, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Concrete non-vacuous witness for `BroadbandSFGData` on `unitCube3` with
`ω_s = ω_c = 1, Δω = 1/4, η_c = 1/2 > 0, ε_s = ε_c = I₃`. -/
noncomputable def witnessBroadbandSFG : BroadbandSFGData where
  ω_s := 1
  ω_c := 1
  Δω := 1 / 4
  ε₀ := 1
  μ₀ := 1
  ℏ := 1
  hω_s := zero_lt_one
  hω_c := zero_lt_one
  hΔω := by norm_num
  hε₀ := zero_lt_one
  hμ₀ := zero_lt_one
  hℏ := zero_lt_one
  Ω_dev := unitCube3
  Ω_NL := unitCube3
  hΩ_dev_meas := unitCube3_measurable
  hΩ_NL_meas := unitCube3_measurable
  hΩ_sub := Set.Subset.rfl
  eps_s := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℂ)
  eps_c := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℂ)
  eps_eff_s_min := fun _ => 1 / 4
  eps_eff_c_min := fun _ => 1 / 4
  h_pass_s := ⟨fun _ _ => by norm_num, fun _ _ u => by
    rw [epsEff_one_quarter, matQuadForm_smul_one_re]⟩
  h_pass_c := ⟨fun _ _ => by norm_num, fun _ _ u => by
    rw [epsEff_one_quarter, matQuadForm_smul_one_re]⟩
  G_p := fun _ => ((7 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  E_s := fun _ => vecE0
  E_c := fun _ => vecIE0
  H_s := fun _ => 0
  H_c := fun _ => 0
  η_c := 1 / 2
  φ_rad_c_other := 1 / 4
  φ_rad_s := 0
  φ_wall_s := 0
  φ_wall_c := 0
  hη_c := by norm_num
  hφ_rad_c_other := by norm_num
  hφ_rad_s := le_rfl
  hφ_wall_s := le_rfl
  hφ_wall_c := le_rfl
  h_int_Hs := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_Hc := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_Es := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_Ec := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_Es_min := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_Ec_min := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_Z := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_int_Z_bound := integrableOn_const (by rw [unitCube3_volume]; exact ENNReal.one_ne_top)
  h_bal_c := by
    rw [setIntegral_const_unitCube3, setIntegral_const_unitCube3, setIntegral_const_unitCube3]
    have hEc : (matQuadForm (epsEff 1 (1 / 4) (1 : Matrix (Fin 3) (Fin 3) ℂ)) vecIE0).re = 1 / 4 := by
      rw [epsEff_one_quarter, matQuadForm_smul_one_re, vNormSq_vecIE0, mul_one]
    have hZ : matBilinForm (((7 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) vecIE0 vecE0 =
        -((7 / 4 : ℝ) : ℂ) * Complex.I := by
      simp [matBilinForm, vInner, Matrix.mulVec, dotProduct, vecE0, vecIE0, Fin.sum_univ_three]
      ring
    rw [hEc, hZ]; simp [vNormSq]; norm_num
  h_bal_s := by
    rw [setIntegral_const_unitCube3, setIntegral_const_unitCube3, setIntegral_const_unitCube3]
    have hEs : (matQuadForm (epsEff 1 (1 / 4) (1 : Matrix (Fin 3) (Fin 3) ℂ)) vecE0).re = 1 / 4 := by
      rw [epsEff_one_quarter, matQuadForm_smul_one_re, vNormSq_vecE0, mul_one]
    have hZ : matBilinForm (((7 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) vecIE0 vecE0 =
        -((7 / 4 : ℝ) : ℂ) * Complex.I := by
      simp [matBilinForm, vInner, Matrix.mulVec, dotProduct, vecE0, vecIE0, Fin.sum_univ_three]
      ring
    rw [hEs, hZ]; simp [vNormSq]; norm_num

lemma witnessBroadbandSFG_nontrivial :
    0 < witnessBroadbandSFG.η_c ∧ 0 < witnessBroadbandSFG.Δω := by
  simp [witnessBroadbandSFG]

/-! ## 4. Law 4 Non-Vacuous Witness (`WaveguideModeData 1`) -/

/-- Indicator vector field supported on `unitSquare2`: `e = ![√3/2, 0, 1/2]`, `h = ![0, √3/2, 1/2]`.
Satisfies `|e|² = |h|² = 1`, `|e_z|² = |h_z|² = 1/4`, `(e × h*)_z = 3/4`, `ζ = 1/4`, `β = 2/3, ω = 1`. -/
noncomputable def wgVecE : Vec3 := ![((Real.sqrt 3 / 2 : ℝ) : ℂ), 0, (1 / 2 : ℂ)]
noncomputable def wgVecH : Vec3 := ![0, ((Real.sqrt 3 / 2 : ℝ) : ℂ), (1 / 2 : ℂ)]

noncomputable def wgFieldE (r : Space2) : Vec3 :=
  letI := Classical.propDecidable (r ∈ unitSquare2)
  if r ∈ unitSquare2 then wgVecE else (0 : Vec3)

noncomputable def wgFieldH (r : Space2) : Vec3 :=
  letI := Classical.propDecidable (r ∈ unitSquare2)
  if r ∈ unitSquare2 then wgVecH else (0 : Vec3)

lemma wgVecE_normSq : vNormSq wgVecE = 1 := by
  have h3 : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 3 / 4 := by
    have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3); nlinarith
  have hhalf : Complex.normSq ((1 / 2 : ℂ)) = 1 / 4 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.normSq_ofReal]; norm_num
  simp only [vNormSq, wgVecE, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.normSq_ofReal, map_zero]
  change (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) + 0 + Complex.normSq (1 / 2 : ℂ) = 1
  linarith [h3, hhalf]

lemma wgVecH_normSq : vNormSq wgVecH = 1 := by
  have h3 : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 3 / 4 := by
    have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3); nlinarith
  have hhalf : Complex.normSq ((1 / 2 : ℂ)) = 1 / 4 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.normSq_ofReal]; norm_num
  simp only [vNormSq, wgVecH, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.normSq_ofReal, map_zero]
  change 0 + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) + Complex.normSq (1 / 2 : ℂ) = 1
  linarith [h3, hhalf]

private lemma wg_normSq_E_eq :
    (fun r : Space2 => (1 : ℝ) * vNormSq (wgFieldE r)) = unitSquare2.indicator (fun _ => (1 : ℝ)) := by
  ext r; unfold wgFieldE
  by_cases hr : r ∈ unitSquare2
  · simp [hr, wgVecE_normSq]
  · simp [hr, vNormSq]

private lemma wg_normSq_H_eq :
    (fun r : Space2 => (1 : ℝ) * vNormSq (wgFieldH r)) = unitSquare2.indicator (fun _ => (1 : ℝ)) := by
  ext r; unfold wgFieldH
  by_cases hr : r ∈ unitSquare2
  · simp [hr, wgVecH_normSq]
  · simp [hr, vNormSq]

private lemma wg_Ez_eq :
    (fun r : Space2 => (1 : ℝ) * Complex.normSq (vecLong (wgFieldE r))) =
      unitSquare2.indicator (fun _ => (1 / 4 : ℝ)) := by
  ext r; unfold wgFieldE
  by_cases hr : r ∈ unitSquare2
  · simp only [hr, ↓reduceIte, Set.indicator_of_mem, one_mul, vecLong, wgVecE]
    change Complex.normSq (1 / 2 : ℂ) = 1 / 4
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.normSq_ofReal]; norm_num
  · simp [hr, vecLong]

private lemma wg_Hz_eq :
    (fun r : Space2 => (1 : ℝ) * Complex.normSq (vecLong (wgFieldH r))) =
      unitSquare2.indicator (fun _ => (1 / 4 : ℝ)) := by
  ext r; unfold wgFieldH
  by_cases hr : r ∈ unitSquare2
  · simp only [hr, ↓reduceIte, Set.indicator_of_mem, one_mul, vecLong, wgVecH]
    change Complex.normSq (1 / 2 : ℂ) = 1 / 4
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.normSq_ofReal]; norm_num
  · simp [hr, vecLong]

private lemma wg_Pz_eq :
    (fun r : Space2 => (poyntingZDensity (wgFieldE r) (wgFieldH r)).re) =
      unitSquare2.indicator (fun _ => (3 / 4 : ℝ)) := by
  have h3 : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 3 / 4 := by
    have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3); nlinarith
  have hpz : (poyntingZDensity wgVecE wgVecH).re = 3 / 4 := by
    simp [poyntingZDensity, wgVecE, wgVecH, h3]
  ext r; unfold wgFieldE wgFieldH
  by_cases hr : r ∈ unitSquare2
  · simp [hr, hpz]
  · simp [hr, poyntingZDensity]

/-- Concrete non-vacuous forward-mode witness for `WaveguideModeData 1` on `unitSquare2`
with `ℰ = 1 > 0, ζ = 1/4 ∈ (0, 1/2), P_z = 3/8 > 0`. -/
noncomputable def witnessWaveguideMode : WaveguideModeData 1 where
  c_light := 1
  ε₀ := 1
  μ₀ := 1
  ω := 1
  β := 2 / 3
  hc := zero_lt_one
  hε₀ := zero_lt_one
  hμ₀ := zero_lt_one
  hω := zero_lt_one
  hβ := by norm_num
  hc_rel := by norm_num
  Ω_reg := fun _ => unitSquare2
  h_reg_meas := fun _ => unitSquare2_measurable
  n_reg := fun _ => 1
  n_g_reg := fun _ => 1
  hn_reg := fun _ => zero_lt_one
  hn_g_reg := fun _ => zero_lt_one
  eps_fn := fun _ => 1
  e := wgFieldE
  h := wgFieldH
  heps_nonneg := fun _ => zero_le_one
  h_reg_int := fun _ => by
    have hcongr : IntegrableOn (fun _ : Space2 => (1 : ℝ)) unitSquare2 :=
      integrableOn_const (by rw [unitSquare2_volume]; exact ENNReal.one_ne_top)
    exact hcongr.congr_fun (fun r hr => by simp [wgFieldE, hr, wgVecE_normSq]) unitSquare2_measurable
  h_partition_E := by
    rw [wg_normSq_E_eq, MeasureTheory.integral_indicator unitSquare2_measurable,
      setIntegral_const_unitSquare2]
    have hset : ∫ r in unitSquare2, vNormSq (wgFieldE r) = 1 := by
      have hcongr : ∫ r in unitSquare2, vNormSq (wgFieldE r) = ∫ _r in unitSquare2, (1 : ℝ) :=
        setIntegral_congr_fun unitSquare2_measurable
          (fun r hr => by simp [wgFieldE, hr, wgVecE_normSq])
      rw [hcongr]
      exact setIntegral_const_unitSquare2 (1 : ℝ)
    simp [hset]
  h_int_E := by
    rw [wg_normSq_E_eq]
    exact (integrableOn_const (by rw [unitSquare2_volume]; exact ENNReal.one_ne_top)).integrable_indicator
      unitSquare2_measurable
  h_int_H := by
    rw [wg_normSq_H_eq]
    exact (integrableOn_const (by rw [unitSquare2_volume]; exact ENNReal.one_ne_top)).integrable_indicator
      unitSquare2_measurable
  h_int_Ez := by
    rw [wg_Ez_eq]
    exact (integrableOn_const (by rw [unitSquare2_volume]; exact ENNReal.one_ne_top)).integrable_indicator
      unitSquare2_measurable
  h_int_Hz := by
    rw [wg_Hz_eq]
    exact (integrableOn_const (by rw [unitSquare2_volume]; exact ENNReal.one_ne_top)).integrable_indicator
      unitSquare2_measurable
  h_int_Pz := by
    rw [wg_Pz_eq]
    exact (integrableOn_const (by rw [unitSquare2_volume]; exact ENNReal.one_ne_top)).integrable_indicator
      unitSquare2_measurable
  h_E_pos := by
    rw [wg_normSq_E_eq, MeasureTheory.integral_indicator unitSquare2_measurable,
      setIntegral_const_unitSquare2]
    exact zero_lt_one
  h_equipartition := by rw [wg_normSq_E_eq, wg_normSq_H_eq]
  h_poynting_E := by
    have hfnHt : (fun r : Space2 => (1 : ℝ) * vNormSq (vecTransverse (wgFieldH r))) =
        unitSquare2.indicator (fun _ => (3 / 4 : ℝ)) := by
      ext r; unfold wgFieldH
      by_cases hr : r ∈ unitSquare2
      · simp [hr, vecTransverse, wgVecH, vNormSq, Fin.sum_univ_three]; norm_num
      · simp [hr, vecTransverse, vNormSq, Fin.sum_univ_three]
    rw [wg_Pz_eq, hfnHt, wg_Ez_eq,
      MeasureTheory.integral_indicator unitSquare2_measurable,
      MeasureTheory.integral_indicator unitSquare2_measurable,
      setIntegral_const_unitSquare2, setIntegral_const_unitSquare2]
    norm_num
  h_poynting_H := by
    have hfnEt : (fun r : Space2 => (1 : ℝ) * vNormSq (vecTransverse (wgFieldE r))) =
        unitSquare2.indicator (fun _ => (3 / 4 : ℝ)) := by
      ext r; unfold wgFieldE
      by_cases hr : r ∈ unitSquare2
      · simp [hr, vecTransverse, wgVecE, vNormSq, Fin.sum_univ_three]; norm_num
      · simp [hr, vecTransverse, vNormSq, Fin.sum_univ_three]
    rw [wg_Pz_eq, hfnEt, wg_Hz_eq,
      MeasureTheory.integral_indicator unitSquare2_measurable,
      MeasureTheory.integral_indicator unitSquare2_measurable,
      setIntegral_const_unitSquare2, setIntegral_const_unitSquare2]
    norm_num

theorem witnessWaveguideMode_zeta :
    wgZetaLong witnessWaveguideMode = 1 / 4 ∧ wgPoyntingPower witnessWaveguideMode = 3 / 8 := by
  have hE : wgElectricEnergy witnessWaveguideMode = 1 := by
    unfold wgElectricEnergy witnessWaveguideMode
    rw [wg_normSq_E_eq, MeasureTheory.integral_indicator unitSquare2_measurable,
      setIntegral_const_unitSquare2]
  constructor
  · unfold wgZetaLong
    rw [hE]
    change ((∫ r : Space2, (1 : ℝ) * Complex.normSq (vecLong (wgFieldE r))) +
      (∫ r : Space2, (1 : ℝ) * Complex.normSq (vecLong (wgFieldH r)))) / (2 * 1) = 1 / 4
    rw [wg_Ez_eq, wg_Hz_eq,
      MeasureTheory.integral_indicator unitSquare2_measurable,
      setIntegral_const_unitSquare2]
    norm_num
  · unfold wgPoyntingPower
    change (1 / 2 : ℝ) * (∫ r : Space2, (poyntingZDensity (wgFieldE r) (wgFieldH r)).re) = 3 / 8
    rw [wg_Pz_eq, MeasureTheory.integral_indicator unitSquare2_measurable,
      setIntegral_const_unitSquare2]
    norm_num

/-! ## 5. Law 5C Non-Vacuous Stationary Light-Bullet Witness -/

/-- Concrete nonzero stationary `(3+1)`D light-bullet witness `(K_⊥ = 4, K_t = 2, I₃ = 8)`. -/
def witnessLightBullet : StationaryLightBulletData where
  K_perp := 4
  K_t := 2
  M1 := 3
  M2 := 1
  I3 := 8
  μ := 1
  Δk := 1
  h_nehari := by norm_num
  h_pohozaev_perp := by norm_num
  h_pohozaev_t := by norm_num

lemma witnessLightBullet_nontrivial :
    0 < witnessLightBullet.K_perp ∧ 0 < witnessLightBullet.K_t ∧ 0 < witnessLightBullet.I3 := by
  simp [witnessLightBullet]

/-! ## 6. Law 4 Non-Vacuous Branch Witness (`WaveguideMaxwellBranch 1`) -/

def temVecE : Vec3 := ![1, 0, 0]
def temVecH : Vec3 := ![0, 1, 0]

noncomputable def temFieldE (r : Space2) : Vec3 :=
  letI := Classical.propDecidable (r ∈ unitSquare2)
  if r ∈ unitSquare2 then temVecE else 0

noncomputable def temFieldH (r : Space2) : Vec3 :=
  letI := Classical.propDecidable (r ∈ unitSquare2)
  if r ∈ unitSquare2 then temVecH else 0

lemma temVecE_normSq : vNormSq temVecE = 1 := by
  simp [vNormSq, temVecE, Fin.sum_univ_three]

lemma temVecH_normSq : vNormSq temVecH = 1 := by
  simp [vNormSq, temVecH, Fin.sum_univ_three]

lemma tem_normSq_E_eq :
    (fun r : Space2 => (1 : ℝ) * vNormSq (temFieldE r)) = unitSquare2.indicator (fun _ => (1 : ℝ)) := by
  ext r; unfold temFieldE
  by_cases hr : r ∈ unitSquare2
  · simp [hr, temVecE_normSq]
  · simp [hr, vNormSq]

lemma tem_normSq_H_eq :
    (fun r : Space2 => (1 : ℝ) * vNormSq (temFieldH r)) = unitSquare2.indicator (fun _ => (1 : ℝ)) := by
  ext r; unfold temFieldH
  by_cases hr : r ∈ unitSquare2
  · simp [hr, temVecH_normSq]
  · simp [hr, vNormSq]

lemma tem_Pz_eq :
    (fun r : Space2 => poyntingZDensity (temFieldE r) (temFieldH r)) =
      unitSquare2.indicator (fun _ => (1 : ℂ)) := by
  ext r; unfold temFieldE temFieldH
  by_cases hr : r ∈ unitSquare2
  · simp [hr, poyntingZDensity, temVecE, temVecH]
  · simp [hr, poyntingZDensity]

/-- Concrete non-vacuous algebraic (uninterpreted zero-curl) witness for `WaveguideMaxwellBranch 1`
with `c = ε₀ = μ₀ = n = 1`, `ω(β) = β`, `v_g = 1 > 0`, `ℰ = 1 > 0`, `P_z = 1/2 > 0`, `ζ = 0`. -/
noncomputable def witnessWaveguideBranch : WaveguideMaxwellBranch 1 where
  c_light := 1
  ε₀ := 1
  μ₀ := 1
  β := 1
  hc := zero_lt_one
  hε₀ := zero_lt_one
  hμ₀ := zero_lt_one
  hβ := zero_lt_one
  hc_rel := by norm_num
  ω_fn := id
  v_g := 1
  hω_pos := zero_lt_one
  hω_deriv := hasDerivAt_id 1
  Ω_reg := fun _ => Set.univ
  h_reg_meas := fun _ => MeasurableSet.univ
  h_reg_disj := fun l₁ l₂ hne => absurd (Subsingleton.elim l₁ l₂) hne
  h_reg_cover := by ext r; simp
  n_reg_fn := fun _ _ => 1
  n_reg_deriv := fun _ => 0
  hn_reg_deriv := fun _ => hasDerivAt_const _ _
  hn_reg_pos := fun _ => zero_lt_one
  hng_reg_pos := fun _ => by norm_num
  eps_branch := fun _ _ => 1
  h_eps_reg := fun _ _ _ _ => by norm_num
  e_branch := fun _ => temFieldE
  h_branch := fun _ => temFieldH
  curl_e_branch := fun _ _ => 0
  curl_h_branch := fun _ _ => 0
  de := fun _ => 0
  dh := fun _ => 0
  dcurl_e := fun _ => 0
  dcurl_h := fun _ => 0
  h_de := fun _ _ => hasDerivAt_const _ _
  h_dh := fun _ _ => hasDerivAt_const _ _
  h_dcurl_e := fun _ _ => hasDerivAt_const _ _
  h_dcurl_h := fun _ _ => hasDerivAt_const _ _
  h_maxwell_E := fun b r => by
    ext i; unfold temFieldE temFieldH
    by_cases hr : r ∈ unitSquare2
    · fin_cases i <;> simp [hr, zCross, temVecE, temVecH]
    · fin_cases i <;> simp [hr, zCross]
  h_maxwell_H := fun b r => by
    ext i; unfold temFieldE temFieldH
    by_cases hr : r ∈ unitSquare2
    · fin_cases i <;> simp [hr, zCross, temVecE, temVecH]
    · fin_cases i <;> simp [hr, zCross]
  h_curl_duality := by simp [vInner]
  h_curl_duality_de := by simp [vInner]
  h_curl_duality_dh := by simp [vInner]
  h_div_E := by simp [vInner, vecTransverse, vecLong, Fin.sum_univ_three]
  h_div_H := by simp [vInner, vecTransverse, vecLong, Fin.sum_univ_three]
  h_reg_int := fun _ => by
    rw [integrableOn_univ]
    have h1 : (fun r : Space2 => vNormSq (temFieldE r)) =
        unitSquare2.indicator (fun _ => (1 : ℝ)) := by
      simpa only [one_mul] using tem_normSq_E_eq
    rw [h1]
    exact (integrableOn_const (by rw [unitSquare2_volume]; exact ENNReal.one_ne_top)).integrable_indicator
      unitSquare2_measurable
  h_int_E := by
    rw [tem_normSq_E_eq]
    exact (integrableOn_const (by rw [unitSquare2_volume]; exact ENNReal.one_ne_top)).integrable_indicator
      unitSquare2_measurable
  h_int_H := by
    rw [tem_normSq_H_eq]
    exact (integrableOn_const (by rw [unitSquare2_volume]; exact ENNReal.one_ne_top)).integrable_indicator
      unitSquare2_measurable
  h_int_Et := by
    have h1 : (fun r : Space2 => (1 : ℝ) * vNormSq (vecTransverse (temFieldE r))) =
        unitSquare2.indicator (fun _ => (1 : ℝ)) := by
      ext r; unfold temFieldE
      by_cases hr : r ∈ unitSquare2
      · simp [hr, vecTransverse, temVecE, vNormSq, Fin.sum_univ_three]
      · simp [hr, vecTransverse, vNormSq, Fin.sum_univ_three]
    rw [h1]
    exact (integrableOn_const (by rw [unitSquare2_volume]; exact ENNReal.one_ne_top)).integrable_indicator
      unitSquare2_measurable
  h_int_Ht := by
    have h1 : (fun r : Space2 => (1 : ℝ) * vNormSq (vecTransverse (temFieldH r))) =
        unitSquare2.indicator (fun _ => (1 : ℝ)) := by
      ext r; unfold temFieldH
      by_cases hr : r ∈ unitSquare2
      · simp [hr, vecTransverse, temVecH, vNormSq, Fin.sum_univ_three]
      · simp [hr, vecTransverse, vNormSq, Fin.sum_univ_three]
    rw [h1]
    exact (integrableOn_const (by rw [unitSquare2_volume]; exact ENNReal.one_ne_top)).integrable_indicator
      unitSquare2_measurable
  h_int_Ez := by
    have h0 : (fun r : Space2 => (1 : ℝ) * Complex.normSq (vecLong (temFieldE r))) = 0 := by
      ext r; unfold temFieldE; by_cases hr : r ∈ unitSquare2 <;> simp [hr, vecLong, temVecE]
    rw [h0]; exact integrable_zero _ _ _
  h_int_Hz := by
    have h0 : (fun r : Space2 => (1 : ℝ) * Complex.normSq (vecLong (temFieldH r))) = 0 := by
      ext r; unfold temFieldH; by_cases hr : r ∈ unitSquare2 <;> simp [hr, vecLong, temVecH]
    rw [h0]; exact integrable_zero _ _ _
  h_int_Pz_c := by
    rw [tem_Pz_eq]
    exact (integrableOn_const (by rw [unitSquare2_volume]; exact ENNReal.one_ne_top)).integrable_indicator
      unitSquare2_measurable
  h_int_h_curle := by simp [vInner]
  h_int_ht_curlet := by simp [vInner, vecTransverse, Fin.sum_univ_three]
  h_int_et_curlht := by simp [vInner, vecTransverse, Fin.sum_univ_three]
  h_int_h_dcurle := by simp [vInner]
  h_int_e_dcurlh := by simp [vInner]
  h_int_h_zc_de := by simp [vInner, zCross, Fin.sum_univ_three]
  h_int_e_zc_dh := by simp [vInner, zCross, Fin.sum_univ_three]
  h_int_h_dh := by simp [vInner]
  h_int_e_de := by simp [vInner]
  h_E_pos := by
    rw [tem_normSq_E_eq, MeasureTheory.integral_indicator unitSquare2_measurable,
      setIntegral_const_unitSquare2]
    exact zero_lt_one

theorem witnessWaveguideBranch_nontrivial :
    wgbElectricEnergy witnessWaveguideBranch = 1 ∧
      wgbPoyntingPower witnessWaveguideBranch = 1 / 2 ∧
      witnessWaveguideBranch.v_g = 1 := by
  refine ⟨?_, ?_, rfl⟩
  · unfold wgbElectricEnergy witnessWaveguideBranch
    rw [tem_normSq_E_eq, MeasureTheory.integral_indicator unitSquare2_measurable,
      setIntegral_const_unitSquare2]
  · unfold wgbPoyntingPower witnessWaveguideBranch
    have hre : (fun r : Space2 => (poyntingZDensity (temFieldE r) (temFieldH r)).re) =
        unitSquare2.indicator (fun _ => (1 : ℝ)) := by
      ext r; rw [show poyntingZDensity (temFieldE r) (temFieldH r) =
        unitSquare2.indicator (fun _ => (1 : ℂ)) r from congrFun tem_Pz_eq r]
      by_cases hr : r ∈ unitSquare2 <;> simp [hr]
    rw [hre, MeasureTheory.integral_indicator unitSquare2_measurable,
      setIntegral_const_unitSquare2]
    norm_num

/-! ## 7. Law 5 Function-Level Non-Vacuous Witnesses (`Envelope1DData`, `Envelope3DData`, `StationaryLightBulletPDEData`) -/

noncomputable def gauss1 (t : ℝ) : ℂ :=
  ((Real.exp (-(t ^ 2)) : ℝ) : ℂ)

noncomputable def dgauss1 (t : ℝ) : ℂ :=
  (((-2 * t * Real.exp (-(t ^ 2))) : ℝ) : ℂ)

lemma hasDerivAt_gauss1 (t : ℝ) : HasDerivAt gauss1 (dgauss1 t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2)) (-2 * t) t := by
    have h := (hasDerivAt_pow 2 t).neg
    convert h using 1; ring
  have h2 := h1.exp
  have h3 := h2.ofReal_comp
  have hfun : (fun y : ℝ => (Real.exp (-(y ^ 2)) : ℂ)) = gauss1 := rfl
  have hval : ((Real.exp (-(t ^ 2)) * (-2 * t) : ℝ) : ℂ) = dgauss1 t := by
    unfold dgauss1; push_cast; ring
  rwa [hfun, hval] at h3

lemma normSq_gauss1 (t : ℝ) : Complex.normSq (gauss1 t) = Real.exp (-2 * t ^ 2) := by
  rw [gauss1, Complex.normSq_ofReal, ← Real.exp_add]; congr 1; ring

lemma norm_gauss1 (t : ℝ) : ‖gauss1 t‖ = Real.exp (-(t ^ 2)) := by
  rw [gauss1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma integrable_gauss1_pow (k : ℕ) (hk : 0 < k) :
    Integrable (fun t : ℝ => ‖gauss1 t‖ ^ k) := by
  have heq : (fun t : ℝ => ‖gauss1 t‖ ^ k) = (fun t : ℝ => Real.exp (-(k : ℝ) * t ^ 2)) := by
    ext t; rw [norm_gauss1, ← Real.exp_natCast_mul]; congr 1; ring
  rw [heq]
  exact integrable_exp_neg_mul_sq (by exact_mod_cast hk)

lemma integrable_dgauss1_sq :
    Integrable (fun t : ℝ => Complex.normSq (dgauss1 t)) := by
  have hdom : Integrable (fun t : ℝ => 4 * Real.exp (-1 * t ^ 2)) :=
    (integrable_exp_neg_mul_sq zero_lt_one).const_mul 4
  refine hdom.mono' ?_ (Filter.Eventually.of_forall (fun t => ?_))
  · have hmeas : Continuous (fun t : ℝ => Complex.normSq (dgauss1 t)) := by
      unfold dgauss1; fun_prop
    exact hmeas.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _), dgauss1, Complex.normSq_ofReal]
    have hmul : (-2 * t * Real.exp (-(t ^ 2))) * (-2 * t * Real.exp (-(t ^ 2))) =
        4 * t ^ 2 * Real.exp (-2 * t ^ 2) := by
      have : Real.exp (-(t ^ 2)) * Real.exp (-(t ^ 2)) = Real.exp (-2 * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (-2 * t * Real.exp (-(t ^ 2))) * (-2 * t * Real.exp (-(t ^ 2)))
          = 4 * t ^ 2 * (Real.exp (-(t ^ 2)) * Real.exp (-(t ^ 2))) := by ring
        _ = 4 * t ^ 2 * Real.exp (-2 * t ^ 2) := by rw [this]
    rw [hmul]
    have hbound : t ^ 2 ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
    have h1 : t ^ 2 * Real.exp (-2 * t ^ 2) ≤ Real.exp (t ^ 2) * Real.exp (-2 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    rw [← Real.exp_add, show t ^ 2 + -2 * t ^ 2 = -1 * t ^ 2 by ring] at h1
    linarith

lemma integrable_gauss1_dgauss1 :
    Integrable (fun t : ℝ => ‖gauss1 t‖ * ‖dgauss1 t‖) := by
  have hdom : Integrable (fun t : ℝ => 2 * Real.exp (-1 * t ^ 2)) :=
    (integrable_exp_neg_mul_sq zero_lt_one).const_mul 2
  refine hdom.mono' ?_ (Filter.Eventually.of_forall (fun t => ?_))
  · have hmeas : Continuous (fun t : ℝ => ‖gauss1 t‖ * ‖dgauss1 t‖) := by
      unfold gauss1 dgauss1; fun_prop
    exact hmeas.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      norm_gauss1, dgauss1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(t ^ 2)) * (2 * |t| * Real.exp (-(t ^ 2))) =
        2 * |t| * Real.exp (-2 * t ^ 2) := by
      have : Real.exp (-(t ^ 2)) * Real.exp (-(t ^ 2)) = Real.exp (-2 * t ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(t ^ 2)) * (2 * |t| * Real.exp (-(t ^ 2)))
          = 2 * |t| * (Real.exp (-(t ^ 2)) * Real.exp (-(t ^ 2))) := by ring
        _ = 2 * |t| * Real.exp (-2 * t ^ 2) := by rw [this]
    rw [hexp]
    have habs : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have hbound : |t| ≤ Real.exp (t ^ 2) := le_trans habs (by linarith [Real.add_one_le_exp (t ^ 2)])
    have h1 : |t| * Real.exp (-2 * t ^ 2) ≤ Real.exp (t ^ 2) * Real.exp (-2 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    rw [← Real.exp_add, show t ^ 2 + -2 * t ^ 2 = -1 * t ^ 2 by ring] at h1
    linarith

lemma l2Mass1_gauss1 : l2Mass1 gauss1 = Real.sqrt (Real.pi / 2) := by
  unfold l2Mass1
  rw [show (fun t : ℝ => Complex.normSq (gauss1 t)) = (fun t : ℝ => Real.exp (-2 * t ^ 2)) from
    funext normSq_gauss1]
  exact integral_gaussian 2

/-- Concrete nonzero 1D Gaussian envelope witness for `Envelope1DData` with
`mrMass1 = 3 √(π/2) > 0`. -/
noncomputable def witnessEnvelope1D : Envelope1DData where
  c_t1 := 1
  c_t2 := 1
  σ := 1
  δ := 0
  Δk := 0
  κ := 1
  hct1 := zero_lt_one
  hct2 := zero_lt_one
  hσ := by norm_num
  hκ := zero_lt_one
  A1 := gauss1
  A2 := gauss1
  dA1t := dgauss1
  dA2t := dgauss1
  h_dA1t := hasDerivAt_gauss1
  h_dA2t := hasDerivAt_gauss1
  h_int_A1_l2 := by
    rw [show (fun t : ℝ => Complex.normSq (gauss1 t)) = (fun t : ℝ => Real.exp (-2 * t ^ 2)) from
      funext normSq_gauss1]
    exact integrable_exp_neg_mul_sq (by norm_num)
  h_int_A2_l2 := by
    rw [show (fun t : ℝ => Complex.normSq (gauss1 t)) = (fun t : ℝ => Real.exp (-2 * t ^ 2)) from
      funext normSq_gauss1]
    exact integrable_exp_neg_mul_sq (by norm_num)
  h_int_A1_l3 := integrable_gauss1_pow 3 (by norm_num)
  h_int_A2_l3 := integrable_gauss1_pow 3 (by norm_num)
  h_int_dA1t := integrable_dgauss1_sq
  h_int_dA2t := integrable_dgauss1_sq
  h_int_walkoff := by
    have h0 : (fun t : ℝ => (-Complex.I * ((0 : ℝ) : ℂ) * star (gauss1 t) * dgauss1 t).re) = 0 := by
      ext t; simp
    rw [h0]; exact integrable_zero _ _ _
  h_int_cubic := by
    have heq : (fun t : ℝ => Complex.normSq (gauss1 t) * ‖gauss1 t‖) =
        (fun t : ℝ => ‖gauss1 t‖ ^ (3 : ℕ)) := by
      ext t; rw [Complex.normSq_eq_norm_sq]; ring
    rw [heq]; exact integrable_gauss1_pow 3 (by norm_num)
  h_int_cubic_re := by
    have heq : (fun t : ℝ => (gauss1 t ^ 2 * star (gauss1 t)).re) =
        (fun t : ℝ => ‖gauss1 t‖ ^ (3 : ℕ)) := by
      ext t; rw [norm_gauss1, gauss1]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      ring
    rw [heq]; exact integrable_gauss1_pow 3 (by norm_num)
  h_int_A1_dA1 := integrable_gauss1_dgauss1
  h_int_A1_A2 := by
    have heq : (fun t : ℝ => ‖gauss1 t‖ * ‖gauss1 t‖) = (fun t : ℝ => Real.exp (-2 * t ^ 2)) := by
      ext t; rw [norm_gauss1, ← Real.exp_add]; congr 1; ring
    rw [heq]; exact integrable_exp_neg_mul_sq (by norm_num)
  hM_pos := by
    unfold mrMass1
    rw [l2Mass1_gauss1]
    positivity [Real.pi_pos]

theorem witnessEnvelope1D_nontrivial :
    0 < mrMass1 witnessEnvelope1D.A1 witnessEnvelope1D.A2 :=
  witnessEnvelope1D.hM_pos

/-- Product integrability & integral on `Space3 = Fin 3 → ℝ` for separable functions. -/
lemma integrable_and_integral_fin3_prod {f0 f1 f2 : ℝ → ℝ}
    (h0 : Integrable f0) (h1 : Integrable f1) (h2 : Integrable f2) :
    Integrable (fun ξ : Space3 => f0 (ξ 0) * f1 (ξ 1) * f2 (ξ 2)) ∧
      (∫ ξ : Space3, f0 (ξ 0) * f1 (ξ 1) * f2 (ξ 2)) =
        (∫ x : ℝ, f0 x) * (∫ y : ℝ, f1 y) * (∫ t : ℝ, f2 t) := by
  set e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  set e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  set e2 := MeasurableEquiv.funUnique (Fin 1) ℝ
  have mp0 : MeasurePreserving e0 volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have mp1 : MeasurePreserving e1 volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have mp2 : MeasurePreserving e2 volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hf2_fin1 : Integrable (fun z : Fin 1 → ℝ => f2 (z 0)) :=
    (mp2.integrable_comp_emb e2.measurableEmbedding).mpr h2
  have h12_prod : Integrable (fun p : ℝ × (Fin 1 → ℝ) => f1 p.1 * f2 (p.2 0)) := by
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod hf2_fin1
  have h12 : Integrable (fun y : Fin 2 → ℝ => f1 (y 0) * f2 (y 1)) := by
    have h := (mp1.integrable_comp_emb e1.measurableEmbedding).mpr h12_prod
    refine h.congr (Filter.Eventually.of_forall (fun y => ?_))
    simp [e1, Fin.tail]
  have h012_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => f0 p.1 * (f1 (p.2 0) * f2 (p.2 1))) := by
    rw [Measure.volume_eq_prod]
    exact h0.mul_prod h12
  have h012 : Integrable (fun ξ : Space3 => f0 (ξ 0) * f1 (ξ 1) * f2 (ξ 2)) := by
    have h := (mp0.integrable_comp_emb e0.measurableEmbedding).mpr h012_prod
    refine h.congr (Filter.Eventually.of_forall (fun ξ => ?_))
    simp [e0, Fin.tail, mul_assoc]
  refine ⟨h012, ?_⟩
  have hi2 : (∫ z : Fin 1 → ℝ, f2 (z 0)) = ∫ t : ℝ, f2 t :=
    mp2.integral_comp' (g := f2)
  have hi12 : (∫ y : Fin 2 → ℝ, f1 (y 0) * f2 (y 1)) = (∫ y : ℝ, f1 y) * (∫ t : ℝ, f2 t) := by
    have hstep := mp1.integral_comp' (g := fun p : ℝ × (Fin 1 → ℝ) => f1 p.1 * f2 (p.2 0))
    have hfun : (fun y : Fin 2 → ℝ => f1 (y 0) * f2 (y 1)) =
        (fun y : Fin 2 → ℝ => f1 (e1 y).1 * f2 ((e1 y).2 0)) := by ext y; simp [e1, Fin.tail]
    rw [hfun, hstep, Measure.volume_eq_prod]
    rw [integral_prod_mul (f := f1) (g := fun z : Fin 1 → ℝ => f2 (z 0)), hi2]
  have hstep0 := mp0.integral_comp' (g := fun p : ℝ × (Fin 2 → ℝ) => f0 p.1 * (f1 (p.2 0) * f2 (p.2 1)))
  have hfun0 : (fun ξ : Space3 => f0 (ξ 0) * f1 (ξ 1) * f2 (ξ 2)) =
      (fun ξ : Space3 => f0 (e0 ξ).1 * (f1 ((e0 ξ).2 0) * f2 ((e0 ξ).2 1))) := by
    ext ξ; simp [e0, Fin.tail, mul_assoc]
  rw [hfun0, hstep0, Measure.volume_eq_prod]
  rw [integral_prod_mul (f := f0) (g := fun y : Fin 2 → ℝ => f1 (y 0) * f2 (y 1)), hi12, mul_assoc]

noncomputable def gauss3 (ξ : Space3) : ℂ :=
  gauss1 (ξ 0) * gauss1 (ξ 1) * gauss1 (ξ 2)

noncomputable def dgauss3x (ξ : Space3) : ℂ :=
  dgauss1 (ξ 0) * gauss1 (ξ 1) * gauss1 (ξ 2)

noncomputable def dgauss3y (ξ : Space3) : ℂ :=
  gauss1 (ξ 0) * dgauss1 (ξ 1) * gauss1 (ξ 2)

noncomputable def dgauss3t (ξ : Space3) : ℂ :=
  gauss1 (ξ 0) * gauss1 (ξ 1) * dgauss1 (ξ 2)

lemma gauss3_int_pow (k : ℕ) (hk : 0 < k) :
    Integrable (fun ξ : Space3 => ‖gauss3 ξ‖ ^ k) := by
  have heq : (fun ξ : Space3 => ‖gauss3 ξ‖ ^ k) =
      (fun ξ : Space3 => (‖gauss1 (ξ 0)‖ ^ k) * (‖gauss1 (ξ 1)‖ ^ k) * (‖gauss1 (ξ 2)‖ ^ k)) := by
    ext ξ; simp only [gauss3, norm_mul, mul_pow]
  rw [heq]
  exact (integrable_and_integral_fin3_prod (integrable_gauss1_pow k hk)
    (integrable_gauss1_pow k hk) (integrable_gauss1_pow k hk)).1

lemma gauss3_int_l2 : Integrable (fun ξ : Space3 => Complex.normSq (gauss3 ξ)) := by
  have heq : (fun ξ : Space3 => Complex.normSq (gauss3 ξ)) =
      (fun ξ : Space3 => ‖gauss3 ξ‖ ^ (2 : ℕ)) := by
    ext ξ; exact Complex.normSq_eq_norm_sq _
  rw [heq]; exact gauss3_int_pow 2 (by norm_num)

/-- Concrete nonzero 3D Gaussian envelope witness for `Envelope3DData` with
`mrMass3 = 3 (√(π/2))³ > 0`. -/
noncomputable def witnessEnvelope3D : Envelope3DData where
  c_perp1 := 1
  c_perp2 := 1
  c_t1 := 1
  c_t2 := 1
  δ := 0
  Δk := 0
  κ := 1
  hcp1 := zero_lt_one
  hcp2 := zero_lt_one
  hct1 := zero_lt_one
  hct2 := zero_lt_one
  hκ := zero_lt_one
  A1 := gauss3
  A2 := gauss3
  dA1x := dgauss3x
  dA1y := dgauss3y
  dA1t := dgauss3t
  dA2x := dgauss3x
  dA2y := dgauss3y
  dA2t := dgauss3t
  h_dA1x := fun ξ => by
    have h := ((hasDerivAt_gauss1 (ξ 0)).mul_const (gauss1 (ξ 1))).mul_const (gauss1 (ξ 2))
    have hfun : (fun s : ℝ => gauss1 s * gauss1 (ξ 1) * gauss1 (ξ 2)) =
        (fun s : ℝ => gauss3 (Function.update ξ 0 s)) := by ext s; simp [gauss3]
    rwa [hfun] at h
  h_dA1y := fun ξ => by
    have h := ((hasDerivAt_gauss1 (ξ 1)).const_mul (gauss1 (ξ 0))).mul_const (gauss1 (ξ 2))
    have hfun : (fun s : ℝ => gauss1 (ξ 0) * gauss1 s * gauss1 (ξ 2)) =
        (fun s : ℝ => gauss3 (Function.update ξ 1 s)) := by ext s; simp [gauss3]
    rwa [hfun] at h
  h_dA1t := fun ξ => by
    have h := (hasDerivAt_gauss1 (ξ 2)).const_mul (gauss1 (ξ 0) * gauss1 (ξ 1))
    have hfun : (fun s : ℝ => gauss1 (ξ 0) * gauss1 (ξ 1) * gauss1 s) =
        (fun s : ℝ => gauss3 (Function.update ξ 2 s)) := by ext s; simp [gauss3]
    rwa [hfun] at h
  h_dA2x := fun ξ => by
    have h := ((hasDerivAt_gauss1 (ξ 0)).mul_const (gauss1 (ξ 1))).mul_const (gauss1 (ξ 2))
    have hfun : (fun s : ℝ => gauss1 s * gauss1 (ξ 1) * gauss1 (ξ 2)) =
        (fun s : ℝ => gauss3 (Function.update ξ 0 s)) := by ext s; simp [gauss3]
    rwa [hfun] at h
  h_dA2y := fun ξ => by
    have h := ((hasDerivAt_gauss1 (ξ 1)).const_mul (gauss1 (ξ 0))).mul_const (gauss1 (ξ 2))
    have hfun : (fun s : ℝ => gauss1 (ξ 0) * gauss1 s * gauss1 (ξ 2)) =
        (fun s : ℝ => gauss3 (Function.update ξ 1 s)) := by ext s; simp [gauss3]
    rwa [hfun] at h
  h_dA2t := fun ξ => by
    have h := (hasDerivAt_gauss1 (ξ 2)).const_mul (gauss1 (ξ 0) * gauss1 (ξ 1))
    have hfun : (fun s : ℝ => gauss1 (ξ 0) * gauss1 (ξ 1) * gauss1 s) =
        (fun s : ℝ => gauss3 (Function.update ξ 2 s)) := by ext s; simp [gauss3]
    rwa [hfun] at h
  h_int_A1_l2 := gauss3_int_l2
  h_int_A2_l2 := gauss3_int_l2
  h_int_A1_l3 := gauss3_int_pow 3 (by norm_num)
  h_int_A2_l3 := gauss3_int_pow 3 (by norm_num)
  h_int_A1_l4 := gauss3_int_pow 4 (by norm_num)
  h_int_A1_l6 := gauss3_int_pow 6 (by norm_num)
  h_int_A2_l6 := gauss3_int_pow 6 (by norm_num)
  h_int_dA1x := by
    have heq : (fun ξ : Space3 => Complex.normSq (dgauss3x ξ)) =
        (fun ξ : Space3 => Complex.normSq (dgauss1 (ξ 0)) *
          Complex.normSq (gauss1 (ξ 1)) * Complex.normSq (gauss1 (ξ 2))) := by
      ext ξ; simp [dgauss3x]
    rw [heq]
    have h2 : Integrable (fun t : ℝ => Complex.normSq (gauss1 t)) := by
      rw [show (fun t : ℝ => Complex.normSq (gauss1 t)) = (fun t : ℝ => Real.exp (-2 * t ^ 2)) from
        funext normSq_gauss1]
      exact integrable_exp_neg_mul_sq (by norm_num)
    exact (integrable_and_integral_fin3_prod integrable_dgauss1_sq h2 h2).1
  h_int_dA1y := by
    have heq : (fun ξ : Space3 => Complex.normSq (dgauss3y ξ)) =
        (fun ξ : Space3 => Complex.normSq (gauss1 (ξ 0)) *
          Complex.normSq (dgauss1 (ξ 1)) * Complex.normSq (gauss1 (ξ 2))) := by
      ext ξ; simp [dgauss3y]
    rw [heq]
    have h2 : Integrable (fun t : ℝ => Complex.normSq (gauss1 t)) := by
      rw [show (fun t : ℝ => Complex.normSq (gauss1 t)) = (fun t : ℝ => Real.exp (-2 * t ^ 2)) from
        funext normSq_gauss1]
      exact integrable_exp_neg_mul_sq (by norm_num)
    exact (integrable_and_integral_fin3_prod h2 integrable_dgauss1_sq h2).1
  h_int_dA1t := by
    have heq : (fun ξ : Space3 => Complex.normSq (dgauss3t ξ)) =
        (fun ξ : Space3 => Complex.normSq (gauss1 (ξ 0)) *
          Complex.normSq (gauss1 (ξ 1)) * Complex.normSq (dgauss1 (ξ 2))) := by
      ext ξ; simp [dgauss3t]
    rw [heq]
    have h2 : Integrable (fun t : ℝ => Complex.normSq (gauss1 t)) := by
      rw [show (fun t : ℝ => Complex.normSq (gauss1 t)) = (fun t : ℝ => Real.exp (-2 * t ^ 2)) from
        funext normSq_gauss1]
      exact integrable_exp_neg_mul_sq (by norm_num)
    exact (integrable_and_integral_fin3_prod h2 h2 integrable_dgauss1_sq).1
  h_int_dA2x := by
    have heq : (fun ξ : Space3 => Complex.normSq (dgauss3x ξ)) =
        (fun ξ : Space3 => Complex.normSq (dgauss1 (ξ 0)) *
          Complex.normSq (gauss1 (ξ 1)) * Complex.normSq (gauss1 (ξ 2))) := by
      ext ξ; simp [dgauss3x]
    rw [heq]
    have h2 : Integrable (fun t : ℝ => Complex.normSq (gauss1 t)) := by
      rw [show (fun t : ℝ => Complex.normSq (gauss1 t)) = (fun t : ℝ => Real.exp (-2 * t ^ 2)) from
        funext normSq_gauss1]
      exact integrable_exp_neg_mul_sq (by norm_num)
    exact (integrable_and_integral_fin3_prod integrable_dgauss1_sq h2 h2).1
  h_int_dA2y := by
    have heq : (fun ξ : Space3 => Complex.normSq (dgauss3y ξ)) =
        (fun ξ : Space3 => Complex.normSq (gauss1 (ξ 0)) *
          Complex.normSq (dgauss1 (ξ 1)) * Complex.normSq (gauss1 (ξ 2))) := by
      ext ξ; simp [dgauss3y]
    rw [heq]
    have h2 : Integrable (fun t : ℝ => Complex.normSq (gauss1 t)) := by
      rw [show (fun t : ℝ => Complex.normSq (gauss1 t)) = (fun t : ℝ => Real.exp (-2 * t ^ 2)) from
        funext normSq_gauss1]
      exact integrable_exp_neg_mul_sq (by norm_num)
    exact (integrable_and_integral_fin3_prod h2 integrable_dgauss1_sq h2).1
  h_int_dA2t := by
    have heq : (fun ξ : Space3 => Complex.normSq (dgauss3t ξ)) =
        (fun ξ : Space3 => Complex.normSq (gauss1 (ξ 0)) *
          Complex.normSq (gauss1 (ξ 1)) * Complex.normSq (dgauss1 (ξ 2))) := by
      ext ξ; simp [dgauss3t]
    rw [heq]
    have h2 : Integrable (fun t : ℝ => Complex.normSq (gauss1 t)) := by
      rw [show (fun t : ℝ => Complex.normSq (gauss1 t)) = (fun t : ℝ => Real.exp (-2 * t ^ 2)) from
        funext normSq_gauss1]
      exact integrable_exp_neg_mul_sq (by norm_num)
    exact (integrable_and_integral_fin3_prod h2 h2 integrable_dgauss1_sq).1
  h_int_walkoff := by
    have h0 : (fun ξ : Space3 => (-Complex.I * ((0 : ℝ) : ℂ) * star (gauss3 ξ) * dgauss3t ξ).re) = 0 := by
      ext ξ; simp
    rw [h0]; exact integrable_zero _ _ _
  h_int_cubic := by
    have heq : (fun ξ : Space3 => Complex.normSq (gauss3 ξ) * ‖gauss3 ξ‖) =
        (fun ξ : Space3 => ‖gauss3 ξ‖ ^ (3 : ℕ)) := by
      ext ξ; rw [Complex.normSq_eq_norm_sq]; ring
    rw [heq]; exact gauss3_int_pow 3 (by norm_num)
  h_int_cubic_re := by
    have heq : (fun ξ : Space3 => (gauss3 ξ ^ 2 * star (gauss3 ξ)).re) =
        (fun ξ : Space3 => ‖gauss3 ξ‖ ^ (3 : ℕ)) := by
      ext ξ
      have hg3 : gauss3 ξ = ((Real.exp (-(ξ 0 ^ 2)) * Real.exp (-(ξ 1 ^ 2)) * Real.exp (-(ξ 2 ^ 2)) : ℝ) : ℂ) := by
        unfold gauss3 gauss1; push_cast; rfl
      rw [hg3, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (by positivity [Real.exp_pos])]
      ring
    rw [heq]; exact gauss3_int_pow 3 (by norm_num)
  hM_pos := by
    have h2 : Integrable (fun t : ℝ => Complex.normSq (gauss1 t)) := by
      rw [show (fun t : ℝ => Complex.normSq (gauss1 t)) = (fun t : ℝ => Real.exp (-2 * t ^ 2)) from
        funext normSq_gauss1]
      exact integrable_exp_neg_mul_sq (by norm_num)
    have hmass : l2Mass3 gauss3 = Real.sqrt (Real.pi / 2) ^ 3 := by
      unfold l2Mass3
      have heq : (fun ξ : Space3 => Complex.normSq (gauss3 ξ)) =
          (fun ξ : Space3 => Complex.normSq (gauss1 (ξ 0)) *
            Complex.normSq (gauss1 (ξ 1)) * Complex.normSq (gauss1 (ξ 2))) := by
        ext ξ; simp [gauss3]
      rw [heq, (integrable_and_integral_fin3_prod h2 h2 h2).2,
        show (∫ x : ℝ, Complex.normSq (gauss1 x)) = Real.sqrt (Real.pi / 2) from l2Mass1_gauss1]
      ring
    unfold mrMass3
    rw [hmass]
    positivity [Real.pi_pos]

theorem witnessEnvelope3D_nontrivial :
    0 < mrMass3 witnessEnvelope3D.A1 witnessEnvelope3D.A2 :=
  witnessEnvelope3D.hM_pos

/-- Compiled type-consistency witness for `StationaryLightBulletPDEData` (the zero solution
`u₁ = u₂ = 0`; nontrivial 3D stationary quadratic light bullets have no elementary closed form
and are computed numerically in Section 8 of the paper, while `witnessLightBullet` checks the
nonzero algebraic Pohozaev–Virial triple `K_⊥ = 4, K_t = 2, I₃ = 8`). -/
def witnessLightBulletPDE : StationaryLightBulletPDEData where
  c_perp1 := 1
  c_perp2 := 1
  c_t1 := 1
  c_t2 := 1
  κ := 1
  μ := 1
  Δk := 1
  u1 := 0
  u2 := 0
  du1 := fun _ => 0
  du2 := fun _ => 0
  d2u1 := fun _ _ => 0
  d2u2 := fun _ _ => 0
  h_du1 := fun _ _ => hasDerivAt_const _ _
  h_du2 := fun _ _ => hasDerivAt_const _ _
  h_d2u1 := fun _ _ _ => hasDerivAt_const _ _
  h_d2u2 := fun _ _ _ => hasDerivAt_const _ _
  h_sym1 := fun _ _ _ => rfl
  h_sym2 := fun _ _ _ => rfl
  h_pde1 := fun _ => by simp
  h_pde2 := fun _ => by simp
  h_int_u1 := by simp
  h_int_u2 := by simp
  h_int_du1 := fun _ => by simp
  h_int_du2 := fun _ => by simp
  h_int_cubic_re := by simp
  h_int_neh1_F := fun _ => by simp
  h_int_neh2_F := fun _ => by simp
  h_int_neh1_d := fun _ => by simp
  h_int_neh2_d := fun _ => by simp
  h_int_x_u1 := fun _ => by simp
  h_int_x_u2 := fun _ => by simp
  h_int_x_u1_du1 := fun _ => by simp
  h_int_x_u2_du2 := fun _ => by simp
  h_int_x_du1 := fun _ _ => by simp
  h_int_x_du2 := fun _ _ => by simp
  h_int_x_cross1 := fun _ _ => by simp
  h_int_x_cross2 := fun _ _ => by simp
  h_int_x_d2u1 := fun _ _ => by simp
  h_int_x_d2u2 := fun _ _ => by simp
  h_int_x_mix1 := fun _ _ => by simp
  h_int_x_mix2 := fun _ _ => by simp
  h_int_x_cubic := fun _ => by simp
  h_int_x_dcubic1 := fun _ => by simp
  h_int_x_dcubic2 := fun _ => by simp

lemma witnessLightBulletPDE_consistent :
    witnessLightBulletPDE.κ = 1 ∧ witnessLightBulletPDE.μ = 1 :=
  ⟨rfl, rfl⟩

end QuadraticOpticsLaws
