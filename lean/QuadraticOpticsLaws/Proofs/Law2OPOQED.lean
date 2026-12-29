-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuadraticOpticsLaws.Proofs.Helpers

/-!
# QuadraticOpticsLaws.Proofs.Law2OPOQED

Complete Lean 4 proofs of Theorem 2 (Laws 2A, 2B, 2C) of
*Five Laws Cap How Well Passive Quadratic Crystals Convert, Squeeze and Compress Light*
(Goel 2026, version 1):
- (2A) Full-wave 3D reciprocal degenerate OPO oscillation threshold `γ_max ≥ 1`
  (with isotropic Takagi-norm identification `matTakagiRadius G_p = matOpNorm G_p`
  proved directly in `Helpers.lean`);
- (2B) Canonical multi-port degenerate Bogoliubov–Maxwell squeezing floors (Case I & Case II),
  exact adjoint balance `P_refl + P_abs = 1 - P_param`, thermal extinction at `γ_can = 2 n_th`,
  compatible spatial realization bridge (`γ_can ≤ γ_max`), and single-mode resonant OPO
  optima (`κ_e* = κ_i + g`) & thermal threshold comparisons;
- (2C) Canonical multi-port non-degenerate two-frequency Duan–Simon EPR entanglement floors
  (equal-weight Case II and arbitrary-weight Case I & Case II with singularity-free `F`),
  plus compatible spatial realization bridge (`γ_ND ≤ γ_mat_ND` and both range inclusions).
-/

@[expose] public section

namespace QuadraticOpticsLaws

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-! ## 1. Law 2A: Full-Wave 3D Degenerate OPO Oscillation Threshold -/

/-- Isotropic local gain-to-loss identification via Autonne–Takagi numerical radius:
when `ε'' = ε_scalar • I` (`ε_scalar > 0`) and `G_pᵀ = G_p`,
`sup_{|u|=1} |uᵀ G_p u| / ε_scalar = ‖G_p‖_op / ε_scalar`. -/
theorem law2A_isotropic_takagi_ratio (G_p : Matrix (Fin 3) (Fin 3) ℂ) (hG : G_pᵀ = G_p)
    {ε_scalar : ℝ} (_hε : 0 < ε_scalar) :
    matTakagiRadius G_p / ε_scalar = matOpNorm G_p / ε_scalar := by
  rw [matTakagiRadius_eq_matOpNorm G_p hG]

/-- Theorem 2 (2A): Full-wave 3D reciprocal degenerate OPO oscillation threshold floor.
Starting from the single-vector Takagi local gain-to-loss bound Eq. (14)
`‖uᵀ G_p(r) u‖ ≤ γ_max Re(u† ε''(r) u)` on `Ω_NL` (deriving the two-vector anisotropic
whitened bilinear bound via `symBilin_le_of_symQuad_le`):
(1) `|P_param| ≤ γ_max P_abs`;
(2) if `γ_max < 1`, then `P_rad = 0` and `P_abs = 0`;
(3) if `0 < P_rad + P_abs`, then `1 ≤ γ_max`;
(4) if `0 < P_rad`, then strictly `1 < γ_max`. -/
theorem law2A_opo_threshold (O : DegenerateOPOContinuum)
    (γ_max : ℝ) (hγ : 0 ≤ γ_max)
    (h_int_prod : IntegrableOn
      (fun r => Real.sqrt (matQuadForm (O.eps_im r) (O.u r)).re *
        Real.sqrt (matQuadForm (O.eps_im r) (O.v r)).re) O.Ω_NL)
    (h_local : ∀ r ∈ O.Ω_NL, ∀ u : Vec3,
      ‖matSymQuad (O.G_p r) u‖ ≤ γ_max * (matQuadForm (O.eps_im r) u).re) :
    let P_abs := O.k0 ^ 2 * ∫ r in O.Ω,
      ((matQuadForm (O.eps_im r) (O.u r)).re + (matQuadForm (O.eps_im r) (O.v r)).re)
    let P_param := 2 * O.k0 ^ 2 * (∫ r in O.Ω_NL, matBilinForm (O.G_p r) (O.u r) (O.v r)).im
    |P_param| ≤ γ_max * P_abs ∧
      (γ_max < 1 → O.P_rad = 0 ∧ P_abs = 0) ∧
      (0 < O.P_rad + P_abs → 1 ≤ γ_max) ∧
      (0 < O.P_rad → 1 < γ_max) := by
  dsimp only
  set I_u := ∫ r in O.Ω_NL, (matQuadForm (O.eps_im r) (O.u r)).re
  set I_v := ∫ r in O.Ω_NL, (matQuadForm (O.eps_im r) (O.v r)).re
  set P_abs := O.k0 ^ 2 * ∫ r in O.Ω,
    ((matQuadForm (O.eps_im r) (O.u r)).re + (matQuadForm (O.eps_im r) (O.v r)).re)
  set P_param := 2 * O.k0 ^ 2 * (∫ r in O.Ω_NL, matBilinForm (O.G_p r) (O.u r) (O.v r)).im
  have hIu_nn : 0 ≤ I_u :=
    setIntegral_nonneg O.hΩ_NL_meas (fun r hr => (O.h_eps_real_symm r (O.hΩ_sub hr)).2.2 (O.u r))
  have hIv_nn : 0 ≤ I_v :=
    setIntegral_nonneg O.hΩ_NL_meas (fun r hr => (O.h_eps_real_symm r (O.hΩ_sub hr)).2.2 (O.v r))
  have h_sum_le : I_u + I_v ≤
      ∫ r in O.Ω, ((matQuadForm (O.eps_im r) (O.u r)).re + (matQuadForm (O.eps_im r) (O.v r)).re) := by
    rw [← integral_add O.h_int_abs_u_NL O.h_int_abs_v_NL]
    refine setIntegral_mono_set (O.h_int_abs_u.add O.h_int_abs_v) ?_
      (Filter.Eventually.of_forall (fun r hr => O.hΩ_sub hr))
    filter_upwards [ae_restrict_mem O.hΩ_meas] with r hr
    exact add_nonneg ((O.h_eps_real_symm r hr).2.2 (O.u r)) ((O.h_eps_real_symm r hr).2.2 (O.v r))
  have hPabs_nn : 0 ≤ P_abs :=
    mul_nonneg (sq_nonneg O.k0) (le_trans (add_nonneg hIu_nn hIv_nn) h_sum_le)
  have hParam_le : |P_param| ≤ γ_max * P_abs := by
    have h1 : |P_param| ≤ 2 * O.k0 ^ 2 * ‖∫ r in O.Ω_NL, matBilinForm (O.G_p r) (O.u r) (O.v r)‖ := by
      simp only [P_param, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * O.k0 ^ 2)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)
    set f : Space3 → ℝ := fun r => Real.sqrt (matQuadForm (O.eps_im r) (O.u r)).re
    set g : Space3 → ℝ := fun r => Real.sqrt (matQuadForm (O.eps_im r) (O.v r)).re
    have h2 : ‖∫ r in O.Ω_NL, matBilinForm (O.G_p r) (O.u r) (O.v r)‖ ≤
        γ_max * ∫ r in O.Ω_NL, f r * g r := by
      rw [← integral_const_mul]
      refine le_trans (norm_integral_le_integral_norm _)
        (setIntegral_mono_on O.h_int_param.norm (h_int_prod.const_mul γ_max) O.hΩ_NL_meas ?_)
      intro r hr
      have hconj : ∀ w : Vec3, (matQuadForm (O.eps_im r) (vecConj w)).re =
          (matQuadForm (O.eps_im r) w).re := by
        intro w
        have heq := (O.h_eps_real_symm r (O.hΩ_sub hr)).1
        conv_lhs => rw [heq]
        rw [matQuadForm_conj_re]
        have hvv : vecConj (vecConj w) = w := by ext i; simp [vecConj]
        rw [hvv]
      have hl := symBilin_le_of_symQuad_le (O.G_p r) (O.eps_im r) γ_max
        (O.h_Gp_symm r hr) hconj (O.h_eps_real_symm r (O.hΩ_sub hr)).2.2 hγ
        (h_local r hr) (O.u r) (O.v r)
      simp only [f, g]; linarith
    have hf2 : Integrable (fun r => f r ^ 2) (volume.restrict O.Ω_NL) := by
      refine O.h_int_abs_u_NL.congr ?_
      filter_upwards [ae_restrict_mem O.hΩ_NL_meas] with r hr
      exact (Real.sq_sqrt ((O.h_eps_real_symm r (O.hΩ_sub hr)).2.2 (O.u r))).symm
    have hg2 : Integrable (fun r => g r ^ 2) (volume.restrict O.Ω_NL) := by
      refine O.h_int_abs_v_NL.congr ?_
      filter_upwards [ae_restrict_mem O.hΩ_NL_meas] with r hr
      exact (Real.sq_sqrt ((O.h_eps_real_symm r (O.hΩ_sub hr)).2.2 (O.v r))).symm
    have hcs := integral_mul_sq_le hf2 hg2 h_int_prod
    have hf2_eq : ∫ r in O.Ω_NL, f r ^ 2 = I_u :=
      setIntegral_congr_fun O.hΩ_NL_meas (fun r hr =>
        Real.sq_sqrt ((O.h_eps_real_symm r (O.hΩ_sub hr)).2.2 (O.u r)))
    have hg2_eq : ∫ r in O.Ω_NL, g r ^ 2 = I_v :=
      setIntegral_congr_fun O.hΩ_NL_meas (fun r hr =>
        Real.sq_sqrt ((O.h_eps_real_symm r (O.hΩ_sub hr)).2.2 (O.v r)))
    rw [hf2_eq, hg2_eq] at hcs
    have hfg_nn : 0 ≤ ∫ r in O.Ω_NL, f r * g r :=
      setIntegral_nonneg O.hΩ_NL_meas (fun r _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hamgm : 2 * ∫ r in O.Ω_NL, f r * g r ≤ I_u + I_v := by
      have hsq_le : (2 * ∫ r in O.Ω_NL, f r * g r) ^ 2 ≤ (I_u + I_v) ^ 2 := by
        nlinarith [sq_nonneg (I_u - I_v), hcs]
      nlinarith [add_nonneg hIu_nn hIv_nn, hfg_nn]
    calc |P_param|
        ≤ 2 * O.k0 ^ 2 * (γ_max * ∫ r in O.Ω_NL, f r * g r) :=
            le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = γ_max * O.k0 ^ 2 * (2 * ∫ r in O.Ω_NL, f r * g r) := by ring
      _ ≤ γ_max * O.k0 ^ 2 * (I_u + I_v) :=
            mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ ≤ γ_max * P_abs := by
            have h3 := mul_le_mul_of_nonneg_left h_sum_le (by positivity : 0 ≤ γ_max * O.k0 ^ 2)
            simpa only [P_abs, mul_assoc] using h3
  have hbal_ge : O.P_rad + (1 - γ_max) * P_abs ≤ 0 := by
    have hneg : -γ_max * P_abs ≤ P_param := by
      have := (abs_le.mp hParam_le).1; linarith
    linarith [O.h_homog_balance]
  refine ⟨hParam_le, ?_, ?_, ?_⟩
  · intro hlt
    have h1mg : 0 < 1 - γ_max := by linarith
    have hterm : 0 ≤ (1 - γ_max) * P_abs := mul_nonneg h1mg.le hPabs_nn
    have hPr0 : O.P_rad = 0 := by linarith [O.hP_rad]
    have hPa0 : P_abs = 0 := by nlinarith [O.hP_rad]
    exact ⟨hPr0, hPa0⟩
  · intro hpos
    by_contra hlt
    have hlt' : γ_max < 1 := lt_of_not_ge hlt
    have h1mg : 0 < 1 - γ_max := by linarith
    nlinarith [O.hP_rad, hPabs_nn]
  · intro hPr_pos
    by_contra hle
    have hle' : γ_max ≤ 1 := le_of_not_gt hle
    have h1mg : 0 ≤ 1 - γ_max := by linarith
    nlinarith [hPabs_nn]

/-! ## 2. Law 2B: Canonical Multi-Port Macroscopic-QED Squeezing Floors -/

/-- Exact adjoint Bogoliubov–Maxwell balance Eq. (27):
`P_refl + P_abs = 1 - 2 Im(u† G v)` directly from the matrix equations Eq. (25),
canceling `H₀` (Hermitian) and `W Wᴴ` identically with zero external assumptions. -/
theorem law2B_adjoint_balance {N M : ℕ} (S : CanonicalDegenerateQED N M) :
    degQEDPrefl S + degQEDPabs S = 1 - 2 * (matBilinForm S.G S.u S.v).im := by
  unfold degQEDPrefl degQEDPabs
  -- Expand both reflection norms using `vNormSq_sub_expand`
  have hR1 : vNormSq ((Real.sqrt 2 : ℂ) • (S.Wᴴ.mulVec S.u) - S.q1) =
      2 * (matQuadForm (S.W * S.Wᴴ) S.u).re + vNormSq S.q1 -
        2 * (vInner S.u ((Real.sqrt 2 : ℂ) • (S.W.mulVec S.q1))).re := by
    rw [vNormSq_sub_expand, vNormSq_smul, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hquad : (matQuadForm (S.W * S.Wᴴ) S.u).re = vNormSq (S.Wᴴ.mulVec S.u) := by
      have h1 : matQuadForm (S.W * S.Wᴴ) S.u = (vNormSq (S.Wᴴ.mulVec S.u) : ℂ) := by
        rw [matQuadForm, ← Matrix.mulVec_mulVec, vInner_mulVec_right, vInner_self]
      rw [h1, Complex.ofReal_re]
    have hcross : (vInner ((Real.sqrt 2 : ℂ) • (S.Wᴴ.mulVec S.u)) S.q1).re =
        (vInner S.u ((Real.sqrt 2 : ℂ) • (S.W.mulVec S.q1))).re := by
      rw [vInner_smul_left, vInner_smul_right, vInner_mulVec_left,
        Matrix.conjTranspose_conjTranspose]
      simp
    rw [hquad, hcross]
  have hR2 : vNormSq ((Real.sqrt 2 : ℂ) • (S.Wᵀ.mulVec S.v) - S.q2) =
      2 * (matQuadForm (matConj (S.W * S.Wᴴ)) S.v).re + vNormSq S.q2 -
        2 * (vInner S.v ((Real.sqrt 2 : ℂ) • ((matConj S.W).mulVec S.q2))).re := by
    rw [vNormSq_sub_expand, vNormSq_smul, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hWT : (matConj S.W)ᴴ = S.Wᵀ := by
      ext i j; simp [matConj, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hconj_mul : matConj (S.W * S.Wᴴ) = matConj S.W * S.Wᵀ := by
      ext i j
      simp only [matConj, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.transpose_apply, star_sum, star_mul', star_star]
    have hquad : (matQuadForm (matConj (S.W * S.Wᴴ)) S.v).re = vNormSq (S.Wᵀ.mulVec S.v) := by
      have h1 : matQuadForm (matConj (S.W * S.Wᴴ)) S.v = (vNormSq (S.Wᵀ.mulVec S.v) : ℂ) := by
        rw [matQuadForm, hconj_mul, ← Matrix.mulVec_mulVec, vInner_mulVec_right, hWT, vInner_self]
      rw [h1, Complex.ofReal_re]
    have hcross : (vInner ((Real.sqrt 2 : ℂ) • (S.Wᵀ.mulVec S.v)) S.q2).re =
        (vInner S.v ((Real.sqrt 2 : ℂ) • ((matConj S.W).mulVec S.q2))).re := by
      rw [vInner_smul_left, vInner_smul_right, ← hWT, vInner_mulVec_left,
        Matrix.conjTranspose_conjTranspose]
      simp
    rw [hquad, hcross]
  -- Pair row 1 with `u` and row 2 with `v`
  have hrow1 : (vInner S.u ((Real.sqrt 2 : ℂ) • (S.W.mulVec S.q1))).re =
      (matQuadForm (S.W * S.Wᴴ) S.u).re + (matQuadForm S.B_abs S.u).re +
        (matBilinForm S.G S.u S.v).im := by
    rw [← S.h_adj1, vInner_sub_right, Matrix.sub_mulVec, Matrix.add_mulVec,
      vInner_sub_right, vInner_add_right, Matrix.smul_mulVec, vInner_smul_right, vInner_smul_right]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub]
    have him0 : (matQuadForm S.H0 S.u).im = 0 := matQuadForm_hermitian_im S.hH0 S.u
    change (matQuadForm (S.W * S.Wᴴ) S.u).re + (matQuadForm S.B_abs S.u).re -
        -(matQuadForm S.H0 S.u).im - -(matBilinForm S.G S.u S.v).im = _
    rw [him0]; ring
  have hrow2 : (vInner S.v ((Real.sqrt 2 : ℂ) • ((matConj S.W).mulVec S.q2))).re =
      (matQuadForm (matConj (S.W * S.Wᴴ)) S.v).re + (matQuadForm (matConj S.B_abs) S.v).re +
        (matBilinForm S.G S.u S.v).im := by
    rw [← S.h_adj2, vInner_add_right, Matrix.add_mulVec, Matrix.add_mulVec,
      vInner_add_right, vInner_add_right, Matrix.smul_mulVec, vInner_smul_right, vInner_smul_right]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub]
    have hH0_conj : (matConj S.H0).IsHermitian := by
      ext i j
      have hij := congrFun (congrFun S.hH0.eq i) j
      simp only [Matrix.conjTranspose_apply, matConj, Matrix.of_apply] at hij ⊢
      have := congrArg star hij
      simpa [star_star] using this
    have him0 : (matQuadForm (matConj S.H0) S.v).im = 0 := matQuadForm_hermitian_im hH0_conj S.v
    -- Complex symmetry `Gᵀ = G` gives `v† G* u = conj(u† G v)`, hence `-Im(v† G* u) = +Im(u† G v)`
    have hG_conj_symm : matBilinForm (matConj S.G) S.v S.u = star (matBilinForm S.G S.u S.v) := by
      have hG_adj : (matConj S.G)ᴴ = S.G := by
        ext i j
        have hij := congrFun (congrFun S.hG_symm j) i
        simp only [Matrix.conjTranspose_apply, matConj, Matrix.of_apply, star_star]
        exact hij.symm
      rw [matBilinForm, matBilinForm, ← vInner_conj_symm, vInner_mulVec_left, hG_adj]
    have himG : (matBilinForm (matConj S.G) S.v S.u).im = -(matBilinForm S.G S.u S.v).im := by
      rw [hG_conj_symm, Complex.star_def, Complex.conj_im]
    change -(matBilinForm (matConj S.G) S.v S.u).im +
        ((matQuadForm (matConj (S.W * S.Wᴴ)) S.v).re + (matQuadForm (matConj S.B_abs) S.v).re +
          -(matQuadForm (matConj S.H0) S.v).im) = _
    rw [him0, himG]; ring
  rw [hR1, hR2, hrow1, hrow2]
  linarith [S.hq_unit]

/-- Theorem 2 (2B): Canonical multi-port macroscopic-QED squeezing floors (Case I & Case II)
and stability-constrained thermal extinction boundary `γ_can = 2 n_th`. -/
theorem law2B_squeezing_floors {N M : ℕ} (S : CanonicalDegenerateQED N M)
    {n_th : ℝ} (hnth : 0 ≤ n_th) :
    degQEDVariance S 1 (2 * n_th + 1) ≥
        (if S.γ_can ≤ 2 * n_th then 1 else (2 * n_th + 1) / (1 + S.γ_can)) ∧
      degQEDVariance S (2 * n_th + 1) (2 * n_th + 1) ≥ (2 * n_th + 1) / (1 + S.γ_can) ∧
      (degQEDVariance S 1 (2 * n_th + 1) < 1 → 2 * n_th < S.γ_can) ∧
      (degQEDVariance S (2 * n_th + 1) (2 * n_th + 1) < 1 → 2 * n_th < S.γ_can) := by
  set Pr := degQEDPrefl S
  set Pa := degQEDPabs S
  set Pp := 2 * (matBilinForm S.G S.u S.v).im
  have hbal : Pr + Pa = 1 - Pp := law2B_adjoint_balance S
  have hPr_nn : 0 ≤ Pr := by
    unfold Pr degQEDPrefl
    exact div_nonneg (add_nonneg (vNormSq_nonneg _) (vNormSq_nonneg _)) (by norm_num)
  have hau : 0 ≤ (matQuadForm S.B_abs S.u).re := S.hB_abs_psd S.u
  have hav : 0 ≤ (matQuadForm (matConj S.B_abs) S.v).re := by
    rw [matQuadForm_conj_re]; exact S.hB_abs_psd (vecConj S.v)
  have hPa_nn : 0 ≤ Pa := add_nonneg hau hav
  have hPp_le : |Pp| ≤ S.γ_can * Pa := by
    have h1 : |Pp| ≤ 2 * ‖matBilinForm S.G S.u S.v‖ := by
      simp only [Pp, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)
    have h2 := S.h_whitened S.u S.v
    have hamgm : 2 * (Real.sqrt (matQuadForm S.B_abs S.u).re *
        Real.sqrt (matQuadForm (matConj S.B_abs) S.v).re) ≤ Pa := by
      have hsq : 0 ≤ (Real.sqrt (matQuadForm S.B_abs S.u).re -
          Real.sqrt (matQuadForm (matConj S.B_abs) S.v).re) ^ 2 := sq_nonneg _
      have hu2 : Real.sqrt (matQuadForm S.B_abs S.u).re ^ 2 = (matQuadForm S.B_abs S.u).re :=
        Real.sq_sqrt hau
      have hv2 : Real.sqrt (matQuadForm (matConj S.B_abs) S.v).re ^ 2 =
          (matQuadForm (matConj S.B_abs) S.v).re := Real.sq_sqrt hav
      simp only [Pa, degQEDPabs]; nlinarith
    calc |Pp| ≤ 2 * (S.γ_can * Real.sqrt (matQuadForm S.B_abs S.u).re *
            Real.sqrt (matQuadForm (matConj S.B_abs) S.v).re) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = S.γ_can * (2 * (Real.sqrt (matQuadForm S.B_abs S.u).re *
            Real.sqrt (matQuadForm (matConj S.B_abs) S.v).re)) := by ring
      _ ≤ S.γ_can * Pa := mul_le_mul_of_nonneg_left hamgm S.hγ_can
  have h1mPr : 1 - Pr ≤ (1 + S.γ_can) * Pa := by
    have hPp_ub : Pp ≤ S.γ_can * Pa := (abs_le.mp hPp_le).2
    linarith
  have h1pg_pos : 0 < 1 + S.γ_can := by linarith [S.hγ_can]
  have hPa_lb : (1 - Pr) / (1 + S.γ_can) ≤ Pa := by
    rw [div_le_iff₀ h1pg_pos]; linarith
  -- Case II bound: `Pr + Pa ≥ (1 + γ_can)⁻¹`
  have hCaseII : (2 * n_th + 1) / (1 + S.γ_can) ≤ degQEDVariance S (2 * n_th + 1) (2 * n_th + 1) := by
    have hsum : 1 ≤ (1 + S.γ_can) * (Pr + Pa) := by nlinarith [S.hγ_can, hPr_nn]
    have hsum_div : 1 / (1 + S.γ_can) ≤ Pr + Pa := by
      rw [div_le_iff₀ h1pg_pos]; linarith
    unfold degQEDVariance
    have hmul := mul_le_mul_of_nonneg_left hsum_div (by linarith : 0 ≤ 2 * n_th + 1)
    have hrhs : (2 * n_th + 1) * (1 / (1 + S.γ_can)) = (2 * n_th + 1) / (1 + S.γ_can) := by ring
    linarith
  -- Case I bound
  have hCaseI : (if S.γ_can ≤ 2 * n_th then 1 else (2 * n_th + 1) / (1 + S.γ_can)) ≤
      degQEDVariance S 1 (2 * n_th + 1) := by
    unfold degQEDVariance
    split_ifs with hle
    · by_cases hPr1 : 1 ≤ Pr
      · nlinarith [hPa_nn]
      · have h1mPr_nn : 0 ≤ 1 - Pr := by linarith
        have hratio : 1 ≤ (2 * n_th + 1) / (1 + S.γ_can) := by
          rw [le_div_iff₀ h1pg_pos]; linarith
        have hstep : (2 * n_th + 1) * Pa ≥ ((2 * n_th + 1) / (1 + S.γ_can)) * (1 - Pr) := by
          have := mul_le_mul_of_nonneg_left hPa_lb (by linarith : 0 ≤ 2 * n_th + 1)
          linarith [show (2 * n_th + 1) * ((1 - Pr) / (1 + S.γ_can)) =
            ((2 * n_th + 1) / (1 + S.γ_can)) * (1 - Pr) by ring]
        nlinarith
    · have hlt_g : 2 * n_th < S.γ_can := lt_of_not_ge hle
      have hratio : (2 * n_th + 1) / (1 + S.γ_can) < 1 := by
        rw [div_lt_one h1pg_pos]; linarith
      by_cases hPr1 : 1 ≤ Pr
      · nlinarith [hPa_nn]
      · have hstep : (2 * n_th + 1) * Pa ≥ ((2 * n_th + 1) / (1 + S.γ_can)) * (1 - Pr) := by
          have := mul_le_mul_of_nonneg_left hPa_lb (by linarith : 0 ≤ 2 * n_th + 1)
          linarith [show (2 * n_th + 1) * ((1 - Pr) / (1 + S.γ_can)) =
            ((2 * n_th + 1) / (1 + S.γ_can)) * (1 - Pr) by ring]
        nlinarith [hPr_nn]
  refine ⟨hCaseI, hCaseII, ?_, ?_⟩
  · intro hlt
    by_contra hle
    have hle' : S.γ_can ≤ 2 * n_th := le_of_not_gt hle
    simp only [hle', ↓reduceIte] at hCaseI; linarith
  · intro hlt
    by_contra hle
    have hle' : S.γ_can ≤ 2 * n_th := le_of_not_gt hle
    have hge : 1 ≤ (2 * n_th + 1) / (1 + S.γ_can) := by rw [le_div_iff₀ h1pg_pos]; linarith
    linarith

/-- Theorem 2 (2B) — Compatible spatial realization bridge:
if `u† G v = ∫_{Ω_NL} (T u)† G_p (T̄ v)` and `B_abs ⪰ T† ε'' T` with local gain bound `γ_max`,
then both the global range condition `ker(B_abs) ⊆ ker(Gᴴ)` and the whitened bound
`‖u† G v‖ ≤ γ_max √(u† B_abs u) √(v† B_abs* v)` (hence `γ_can ≤ γ_max`) hold automatically. -/
theorem law2B_spatial_realization_bridge {N : ℕ}
    (Ω_NL : Set Space3) (hΩ : MeasurableSet Ω_NL)
    (eps_im G_p : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (h_eps_real : ∀ r ∈ Ω_NL, ∀ u : Vec3, 0 ≤ (matQuadForm (eps_im r) u).re)
    (h_Gp_symm : ∀ r ∈ Ω_NL, (G_p r)ᵀ = G_p r)
    (B_abs G : Matrix (Fin N) (Fin N) ℂ)
    (T : (Fin N → ℂ) → Space3 → Vec3)
    (γ_max : ℝ) (hγ : 0 ≤ γ_max)
    (h_G_rep : ∀ x y : Fin N → ℂ,
      matBilinForm G x y = ∫ r in Ω_NL, matBilinForm (G_p r) (T x r) (vecConj (T (vecConj y) r)))
    (h_B_lb : ∀ x : Fin N → ℂ,
      ∫ r in Ω_NL, (matQuadForm (eps_im r) (T x r)).re ≤ (matQuadForm B_abs x).re)
    (h_int_quad : ∀ x : Fin N → ℂ, IntegrableOn (fun r => (matQuadForm (eps_im r) (T x r)).re) Ω_NL)
    (h_int_G : ∀ x y : Fin N → ℂ,
      IntegrableOn (fun r => matBilinForm (G_p r) (T x r) (vecConj (T (vecConj y) r))) Ω_NL)
    (h_int_prod : ∀ x y : Fin N → ℂ,
      IntegrableOn (fun r =>
        Real.sqrt (matQuadForm (eps_im r) (T x r)).re *
        Real.sqrt (matQuadForm (eps_im r) (vecConj (T (vecConj y) r))).re) Ω_NL)
    (h_eps_conj : ∀ r ∈ Ω_NL, ∀ u : Vec3,
      (matQuadForm (eps_im r) (vecConj u)).re = (matQuadForm (eps_im r) u).re)
    (h_local : ∀ r ∈ Ω_NL, ∀ u : Vec3,
      ‖matSymQuad (G_p r) u‖ ≤ γ_max * (matQuadForm (eps_im r) u).re) :
    (∀ x y : Fin N → ℂ,
      ‖matBilinForm G x y‖ ≤ γ_max *
        Real.sqrt (matQuadForm B_abs x).re * Real.sqrt (matQuadForm (matConj B_abs) y).re) ∧
    (∀ x : Fin N → ℂ, B_abs.mulVec x = 0 → Gᴴ.mulVec x = 0) := by
  have hbound : ∀ x y : Fin N → ℂ,
      ‖matBilinForm G x y‖ ≤ γ_max *
        Real.sqrt (matQuadForm B_abs x).re * Real.sqrt (matQuadForm (matConj B_abs) y).re := by
    intro x y
    rw [h_G_rep x y]
    set f : Space3 → ℝ := fun r => Real.sqrt (matQuadForm (eps_im r) (T x r)).re
    set g : Space3 → ℝ := fun r => Real.sqrt (matQuadForm (eps_im r) (vecConj (T (vecConj y) r))).re
    have h1 : ‖∫ r in Ω_NL, matBilinForm (G_p r) (T x r) (vecConj (T (vecConj y) r))‖ ≤
        γ_max * ∫ r in Ω_NL, f r * g r := by
      rw [← integral_const_mul]
      refine le_trans (norm_integral_le_integral_norm _)
        (setIntegral_mono_on (h_int_G x y).norm ((h_int_prod x y).const_mul γ_max) hΩ ?_)
      intro r hr
      have hl := symBilin_le_of_symQuad_le (G_p r) (eps_im r) γ_max
        (h_Gp_symm r hr) (h_eps_conj r hr) (h_eps_real r hr) hγ
        (h_local r hr) (T x r) (vecConj (T (vecConj y) r))
      simp only [f, g]; linarith
    have hf2 : Integrable (fun r => f r ^ 2) (volume.restrict Ω_NL) := by
      refine (h_int_quad x).congr ?_
      filter_upwards [ae_restrict_mem hΩ] with r hr
      exact (Real.sq_sqrt (h_eps_real r hr (T x r))).symm
    have hg2 : Integrable (fun r => g r ^ 2) (volume.restrict Ω_NL) := by
      refine (h_int_quad (vecConj y)).congr ?_
      filter_upwards [ae_restrict_mem hΩ] with r hr
      rw [← h_eps_conj r hr (T (vecConj y) r)]
      exact (Real.sq_sqrt (h_eps_real r hr _)).symm
    have hcs := integral_mul_sq_le hf2 hg2 (h_int_prod x y)
    have hf2_eq : ∫ r in Ω_NL, f r ^ 2 = ∫ r in Ω_NL, (matQuadForm (eps_im r) (T x r)).re :=
      setIntegral_congr_fun hΩ (fun r hr => Real.sq_sqrt (h_eps_real r hr _))
    have hg2_eq : ∫ r in Ω_NL, g r ^ 2 =
        ∫ r in Ω_NL, (matQuadForm (eps_im r) (T (vecConj y) r)).re :=
      setIntegral_congr_fun hΩ (fun r hr => by
        rw [Real.sq_sqrt (h_eps_real r hr _), h_eps_conj r hr])
    rw [hf2_eq, hg2_eq] at hcs
    have hfg_nn : 0 ≤ ∫ r in Ω_NL, f r * g r :=
      setIntegral_nonneg hΩ (fun r _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hIx_nn : 0 ≤ ∫ r in Ω_NL, (matQuadForm (eps_im r) (T x r)).re :=
      setIntegral_nonneg hΩ (fun r hr => h_eps_real r hr _)
    have hIy_nn : 0 ≤ ∫ r in Ω_NL, (matQuadForm (eps_im r) (T (vecConj y) r)).re :=
      setIntegral_nonneg hΩ (fun r hr => h_eps_real r hr _)
    have hcs_sqrt : ∫ r in Ω_NL, f r * g r ≤
        Real.sqrt (∫ r in Ω_NL, (matQuadForm (eps_im r) (T x r)).re) *
        Real.sqrt (∫ r in Ω_NL, (matQuadForm (eps_im r) (T (vecConj y) r)).re) := by
      rw [← Real.sqrt_sq hfg_nn, ← Real.sqrt_mul hIx_nn]
      exact Real.sqrt_le_sqrt hcs
    have hBx := Real.sqrt_le_sqrt (h_B_lb x)
    have hBy : Real.sqrt (∫ r in Ω_NL, (matQuadForm (eps_im r) (T (vecConj y) r)).re) ≤
        Real.sqrt (matQuadForm (matConj B_abs) y).re := by
      rw [matQuadForm_conj_re]; exact Real.sqrt_le_sqrt (h_B_lb (vecConj y))
    calc ‖∫ r in Ω_NL, matBilinForm (G_p r) (T x r) (vecConj (T (vecConj y) r))‖
        ≤ γ_max * (Real.sqrt (∫ r in Ω_NL, (matQuadForm (eps_im r) (T x r)).re) *
            Real.sqrt (∫ r in Ω_NL, (matQuadForm (eps_im r) (T (vecConj y) r)).re)) :=
            le_trans h1 (mul_le_mul_of_nonneg_left hcs_sqrt hγ)
      _ ≤ γ_max * (Real.sqrt (matQuadForm B_abs x).re * Real.sqrt (matQuadForm (matConj B_abs) y).re) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hBx hBy (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hγ
      _ = γ_max * Real.sqrt (matQuadForm B_abs x).re * Real.sqrt (matQuadForm (matConj B_abs) y).re := by ring
  refine ⟨hbound, ?_⟩
  intro x hx
  have hqx : matQuadForm B_abs x = 0 := by simp [matQuadForm, hx, vInner]
  have hzero : ∀ y : Fin N → ℂ, vInner (Gᴴ.mulVec x) y = 0 := by
    intro y
    have hb := hbound x y
    rw [hqx, Complex.zero_re, Real.sqrt_zero, mul_zero, zero_mul] at hb
    have hnorm0 : ‖matBilinForm G x y‖ = 0 := le_antisymm hb (norm_nonneg _)
    have hbil0 : matBilinForm G x y = 0 := norm_eq_zero.mp hnorm0
    rw [matBilinForm, vInner_mulVec_right] at hbil0
    exact hbil0
  have hv0 : vNormSq (Gᴴ.mulVec x) = 0 := by
    have h1 := hzero (Gᴴ.mulVec x)
    rw [vInner_self] at h1
    exact Complex.ofReal_eq_zero.mp h1
  exact vNormSq_eq_zero.mp hv0

/-- Theorem 2 (2B) — Single-mode resonant OPO exact identities, optimal outcoupling
`κ_e* = κ_i + g`, threshold comparisons, and Case I sub-regimes. -/
theorem law2B_single_mode_opo_optima {κ_i g n_th : ℝ}
    (hκ : 0 < κ_i) (hg : 0 ≤ g) (hnth : 0 ≤ n_th) :
    let r := g / κ_i
    let κ_e_opt := κ_i + g
    (κ_e_opt + κ_i - g = 2 * κ_i) ∧
    (singleModeOPOVarI κ_e_opt κ_i g n_th = (2 * n_th + 1) / (1 + r)) ∧
    (singleModeOPOVarII κ_e_opt κ_i g n_th = (2 * n_th + 1) / (1 + r)) ∧
    (∀ κ_e : ℝ, 0 ≤ κ_e →
      singleModeOPOVarI κ_e κ_i g n_th =
        1 + 4 * κ_e * (2 * n_th * κ_i - g) / (κ_e + κ_i + g) ^ 2) ∧
    (1 < r →
      singleModeThresholdI r n_th - (2 * n_th + 1) / (1 + r) = (r - 2 * n_th) / (r ^ 2 * (1 + r)) ∧
      singleModeThresholdII r n_th - (2 * n_th + 1) / (1 + r) = (2 * n_th + 1) / (r * (1 + r))) := by
  dsimp only
  set r := g / κ_i
  have hr_nn : 0 ≤ r := div_nonneg hg hκ.le
  have h1pr_ne : (1 + r : ℝ) ≠ 0 := by linarith
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · unfold singleModeOPOVarI
    have hden_ne : (κ_i + g + κ_i + g : ℝ) ≠ 0 := by linarith
    simp only [r]; field_simp [hκ.ne', hden_ne, h1pr_ne]; ring
  · unfold singleModeOPOVarII
    have hden_ne : (κ_i + g + κ_i + g : ℝ) ≠ 0 := by linarith
    simp only [r]; field_simp [hκ.ne', hden_ne, h1pr_ne]; ring
  · intro κ_e hκe
    unfold singleModeOPOVarI
    have hden_ne : (κ_e + κ_i + g : ℝ) ≠ 0 := by linarith
    field_simp [hden_ne]; ring
  · intro hr1
    have hr_pos : 0 < r := by linarith
    unfold singleModeThresholdI singleModeThresholdII
    constructor
    · field_simp [hr_pos.ne', h1pr_ne]; ring
    · field_simp [hr_pos.ne', h1pr_ne]; ring

/-! ## 3. Law 2C: Canonical Multi-Port Non-Degenerate Two-Mode EPR Floors -/

/-- Exact block adjoint identities Eq. (29) for the non-degenerate two-frequency
Bogoliubov–Maxwell system: `R_s + A_s = cos² φ - P_param / 2` and
`R_i + A_i = sin² φ - P_param / 2`, where `P_param = 4 Im(u_s† G_si v_i)`. -/
theorem law2C_adjoint_balances {Ns Ms Ni Mi : ℕ}
    (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi) :
    let P_param := 4 * (matBilinForm S.G_si S.u_s S.v_i).im
    ndEPR_Rs S + ndEPR_As S = Real.cos S.φ ^ 2 - P_param / 2 ∧
    ndEPR_Ri S + ndEPR_Ai S = Real.sin S.φ ^ 2 - P_param / 2 := by
  dsimp only
  unfold ndEPR_Rs ndEPR_Ri ndEPR_As ndEPR_Ai
  have hRs : vNormSq ((Real.sqrt 2 : ℂ) • (S.W_sᴴ.mulVec S.u_s) - S.q_s) =
      2 * (matQuadForm (S.W_s * S.W_sᴴ) S.u_s).re + Real.cos S.φ ^ 2 -
        2 * (vInner S.u_s ((Real.sqrt 2 : ℂ) • (S.W_s.mulVec S.q_s))).re := by
    rw [vNormSq_sub_expand, vNormSq_smul, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), S.hqs]
    have hq : (matQuadForm (S.W_s * S.W_sᴴ) S.u_s).re = vNormSq (S.W_sᴴ.mulVec S.u_s) := by
      have h1 : matQuadForm (S.W_s * S.W_sᴴ) S.u_s = (vNormSq (S.W_sᴴ.mulVec S.u_s) : ℂ) := by
        rw [matQuadForm, ← Matrix.mulVec_mulVec, vInner_mulVec_right, vInner_self]
      rw [h1, Complex.ofReal_re]
    have hc : (vInner ((Real.sqrt 2 : ℂ) • (S.W_sᴴ.mulVec S.u_s)) S.q_s).re =
        (vInner S.u_s ((Real.sqrt 2 : ℂ) • (S.W_s.mulVec S.q_s))).re := by
      rw [vInner_smul_left, vInner_smul_right, vInner_mulVec_left,
        Matrix.conjTranspose_conjTranspose]
      simp
    rw [hq, hc]
  have hRi : vNormSq ((Real.sqrt 2 : ℂ) • (S.W_iᵀ.mulVec S.v_i) - S.q_i) =
      2 * (matQuadForm (matConj (S.W_i * S.W_iᴴ)) S.v_i).re + Real.sin S.φ ^ 2 -
        2 * (vInner S.v_i ((Real.sqrt 2 : ℂ) • ((matConj S.W_i).mulVec S.q_i))).re := by
    rw [vNormSq_sub_expand, vNormSq_smul, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), S.hqi]
    have hWT : (matConj S.W_i)ᴴ = S.W_iᵀ := by
      ext i j; simp [matConj, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hcm : matConj (S.W_i * S.W_iᴴ) = matConj S.W_i * S.W_iᵀ := by
      ext i j
      simp only [matConj, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.transpose_apply, star_sum, star_mul', star_star]
    have hq : (matQuadForm (matConj (S.W_i * S.W_iᴴ)) S.v_i).re = vNormSq (S.W_iᵀ.mulVec S.v_i) := by
      have h1 : matQuadForm (matConj (S.W_i * S.W_iᴴ)) S.v_i = (vNormSq (S.W_iᵀ.mulVec S.v_i) : ℂ) := by
        rw [matQuadForm, hcm, ← Matrix.mulVec_mulVec, vInner_mulVec_right, hWT, vInner_self]
      rw [h1, Complex.ofReal_re]
    have hc : (vInner ((Real.sqrt 2 : ℂ) • (S.W_iᵀ.mulVec S.v_i)) S.q_i).re =
        (vInner S.v_i ((Real.sqrt 2 : ℂ) • ((matConj S.W_i).mulVec S.q_i))).re := by
      rw [vInner_smul_left, vInner_smul_right, ← hWT, vInner_mulVec_left,
        Matrix.conjTranspose_conjTranspose]
      simp
    rw [hq, hc]
  have hrow_s : (vInner S.u_s ((Real.sqrt 2 : ℂ) • (S.W_s.mulVec S.q_s))).re =
      (matQuadForm (S.W_s * S.W_sᴴ) S.u_s).re + (matQuadForm S.B_abs_s S.u_s).re +
        (matBilinForm S.G_si S.u_s S.v_i).im := by
    rw [← S.h_adj_s, vInner_sub_right, Matrix.sub_mulVec, Matrix.add_mulVec,
      vInner_sub_right, vInner_add_right, Matrix.smul_mulVec, vInner_smul_right, vInner_smul_right]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub]
    have him0 : (matQuadForm S.H0_s S.u_s).im = 0 := matQuadForm_hermitian_im S.hH0_s S.u_s
    change (matQuadForm (S.W_s * S.W_sᴴ) S.u_s).re + (matQuadForm S.B_abs_s S.u_s).re -
        -(matQuadForm S.H0_s S.u_s).im - -(matBilinForm S.G_si S.u_s S.v_i).im = _
    rw [him0]; ring
  have hrow_i : (vInner S.v_i ((Real.sqrt 2 : ℂ) • ((matConj S.W_i).mulVec S.q_i))).re =
      (matQuadForm (matConj (S.W_i * S.W_iᴴ)) S.v_i).re + (matQuadForm (matConj S.B_abs_i) S.v_i).re +
        (matBilinForm S.G_si S.u_s S.v_i).im := by
    rw [← S.h_adj_i, vInner_add_right, Matrix.add_mulVec, Matrix.add_mulVec,
      vInner_add_right, vInner_add_right, Matrix.smul_mulVec, vInner_smul_right, vInner_smul_right]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub]
    have hH0_conj : (matConj S.H0_i).IsHermitian := by
      ext i j
      have hij := congrFun (congrFun S.hH0_i.eq i) j
      simp only [Matrix.conjTranspose_apply, matConj, Matrix.of_apply] at hij ⊢
      have := congrArg star hij
      simpa [star_star] using this
    have him0 : (matQuadForm (matConj S.H0_i) S.v_i).im = 0 := matQuadForm_hermitian_im hH0_conj S.v_i
    have hG_adj : vInner S.v_i (S.G_siᴴ.mulVec S.u_s) = star (matBilinForm S.G_si S.u_s S.v_i) := by
      rw [matBilinForm, ← vInner_conj_symm, vInner_mulVec_left, Matrix.conjTranspose_conjTranspose]
    have himG : (vInner S.v_i (S.G_siᴴ.mulVec S.u_s)).im = -(matBilinForm S.G_si S.u_s S.v_i).im := by
      rw [hG_adj, Complex.star_def, Complex.conj_im]
    change -(vInner S.v_i (S.G_siᴴ.mulVec S.u_s)).im +
        ((matQuadForm (matConj (S.W_i * S.W_iᴴ)) S.v_i).re +
          (matQuadForm (matConj S.B_abs_i) S.v_i).re +
          -(matQuadForm (matConj S.H0_i) S.v_i).im) = _
    rw [him0, himG]; ring
  constructor <;> linarith

/-- Key algebraic identity for the singularity-free thermal EPR floor `F(γ; v_s, v_i)`:
`F ≤ min(v_s, v_i)` and `(v_s - F)(v_i - F) = γ² F²`, hence
`F * (a + b + 2 γ √(a b)) ≤ v_s a + v_i b` for all `a, b ≥ 0`. -/
lemma eprFloorF_properties {γ v_s v_i : ℝ} (hγ : 0 ≤ γ) (hvs : 0 < v_s) (hvi : 0 < v_i) :
    0 < eprFloorF γ v_s v_i ∧
    eprFloorF γ v_s v_i ≤ v_s ∧
    eprFloorF γ v_s v_i ≤ v_i ∧
    (v_s - eprFloorF γ v_s v_i) * (v_i - eprFloorF γ v_s v_i) = γ ^ 2 * eprFloorF γ v_s v_i ^ 2 ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      eprFloorF γ v_s v_i * (a + b + 2 * γ * Real.sqrt (a * b)) ≤ v_s * a + v_i * b) := by
  set D := Real.sqrt ((v_s - v_i) ^ 2 + 4 * γ ^ 2 * v_s * v_i)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = (v_s - v_i) ^ 2 + 4 * γ ^ 2 * v_s * v_i :=
    Real.sq_sqrt (by positivity)
  have hden_pos : 0 < v_s + v_i + D := by linarith
  set F := eprFloorF γ v_s v_i
  have hF_def : F = 2 * v_s * v_i / (v_s + v_i + D) := rfl
  have hF_pos : 0 < F := div_pos (by positivity) hden_pos
  have hD_ge_abs : |v_s - v_i| ≤ D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg γ, mul_pos hvs hvi])
  have hF_le_vs : F ≤ v_s := by
    rw [hF_def, div_le_iff₀ hden_pos]
    have h1 : v_i - v_s ≤ D := by
      have hneg : -(v_s - v_i) ≤ |v_s - v_i| := neg_le_abs (v_s - v_i)
      linarith
    nlinarith
  have hF_le_vi : F ≤ v_i := by
    rw [hF_def, div_le_iff₀ hden_pos]
    have h1 : v_s - v_i ≤ D := le_trans (le_abs_self _) hD_ge_abs
    nlinarith
  have hquad : (v_s - F) * (v_i - F) = γ ^ 2 * F ^ 2 := by
    rw [hF_def]
    field_simp [hden_pos.ne']
    nlinarith [hD_sq]
  refine ⟨hF_pos, hF_le_vs, hF_le_vi, hquad, ?_⟩
  intro a b ha hb
  have h1 : 0 ≤ v_s - F := by linarith
  have h2 : 0 ≤ v_i - F := by linarith
  have hsq : 0 ≤ (Real.sqrt ((v_s - F) * a) - Real.sqrt ((v_i - F) * b)) ^ 2 := sq_nonneg _
  have hprod : Real.sqrt ((v_s - F) * a) * Real.sqrt ((v_i - F) * b) =
      γ * F * Real.sqrt (a * b) := by
    rw [← Real.sqrt_mul (mul_nonneg h1 ha)]
    have hrew : (v_s - F) * a * ((v_i - F) * b) = (γ * F) ^ 2 * (a * b) := by
      calc (v_s - F) * a * ((v_i - F) * b)
          = ((v_s - F) * (v_i - F)) * (a * b) := by ring
        _ = (γ ^ 2 * F ^ 2) * (a * b) := by rw [hquad]
        _ = (γ * F) ^ 2 * (a * b) := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hγ hF_pos.le)]
  have hsq1 : Real.sqrt ((v_s - F) * a) ^ 2 = (v_s - F) * a := Real.sq_sqrt (mul_nonneg h1 ha)
  have hsq2 : Real.sqrt ((v_i - F) * b) ^ 2 = (v_i - F) * b := Real.sq_sqrt (mul_nonneg h2 hb)
  nlinarith

/-- Equal-temperature reduction of `eprFloorF`: `F(γ; v, v) = v / (1 + γ)`. -/
theorem eprFloorF_eq_temp {γ v : ℝ} (hγ : 0 ≤ γ) (hv : 0 < v) :
    eprFloorF γ v v = v / (1 + γ) := by
  unfold eprFloorF
  have hrad : Real.sqrt ((v - v) ^ 2 + 4 * γ ^ 2 * v * v) = 2 * γ * v := by
    have h1 : (v - v) ^ 2 + 4 * γ ^ 2 * v * v = (2 * γ * v) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by positivity)]
  rw [hrad]
  have hden1 : 0 < v + v + 2 * γ * v := by nlinarith
  have hden2 : 0 < 1 + γ := by linarith
  field_simp [hden1.ne', hden2.ne']; ring

/-- Theorem 2 (2C): Non-degenerate two-mode Duan–Simon EPR entanglement floors
(Eqs. (22)–(23)) for equal-weight Case II (`φ = π/4`) and arbitrary-weight Case I & Case II. -/
theorem law2C_epr_floors {Ns Ms Ni Mi : ℕ}
    (S : CanonicalNonDegenerateEPR Ns Ms Ni Mi)
    {v_s v_i : ℝ} (hvs : 1 ≤ v_s) (hvi : 1 ≤ v_i) :
    (S.φ = Real.pi / 4 →
      (v_s + v_i) / (2 * (1 + S.γ_ND)) ≤ ndEPRVarCaseII S v_s v_i) ∧
    min 1 (eprFloorF S.γ_ND v_s v_i) ≤ ndEPRVarCaseI S v_s v_i ∧
    eprFloorF S.γ_ND v_s v_i ≤ ndEPRVarCaseII S v_s v_i := by
  set Rs := ndEPR_Rs S
  set Ri := ndEPR_Ri S
  set As := ndEPR_As S
  set Ai := ndEPR_Ai S
  set Pp := 4 * (matBilinForm S.G_si S.u_s S.v_i).im
  have ⟨hbal_s, hbal_i⟩ := law2C_adjoint_balances S
  have hRs_nn : 0 ≤ Rs := vNormSq_nonneg _
  have hRi_nn : 0 ≤ Ri := vNormSq_nonneg _
  have hAs_nn : 0 ≤ As := mul_nonneg (by norm_num) (S.hB_s_psd S.u_s)
  have hAi_nn : 0 ≤ Ai := by
    unfold Ai ndEPR_Ai; rw [matQuadForm_conj_re]
    exact mul_nonneg (by norm_num) (S.hB_i_psd (vecConj S.v_i))
  have hPp_le : |Pp| ≤ 2 * S.γ_ND * Real.sqrt (As * Ai) := by
    have h1 : |Pp| ≤ 4 * ‖matBilinForm S.G_si S.u_s S.v_i‖ := by
      simp only [Pp, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)
    have h2 := S.h_whitened S.u_s S.v_i
    have hsqrt_id : 2 * (Real.sqrt (matQuadForm S.B_abs_s S.u_s).re *
        Real.sqrt (matQuadForm (matConj S.B_abs_i) S.v_i).re) = Real.sqrt (As * Ai) := by
      have hqs : 0 ≤ (matQuadForm S.B_abs_s S.u_s).re := S.hB_s_psd S.u_s
      have hqi : 0 ≤ (matQuadForm (matConj S.B_abs_i) S.v_i).re := by
        rw [matQuadForm_conj_re]; exact S.hB_i_psd (vecConj S.v_i)
      rw [← Real.sqrt_mul hqs]
      have hrew : As * Ai = (2 : ℝ) ^ 2 * ((matQuadForm S.B_abs_s S.u_s).re *
          (matQuadForm (matConj S.B_abs_i) S.v_i).re) := by
        simp only [As, Ai, ndEPR_As, ndEPR_Ai]; ring
      rw [hrew, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc |Pp|
        ≤ 4 * (S.γ_ND * Real.sqrt (matQuadForm S.B_abs_s S.u_s).re *
            Real.sqrt (matQuadForm (matConj S.B_abs_i) S.v_i).re) :=
            le_trans h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = 2 * S.γ_ND * (2 * (Real.sqrt (matQuadForm S.B_abs_s S.u_s).re *
            Real.sqrt (matQuadForm (matConj S.B_abs_i) S.v_i).re)) := by ring
      _ = 2 * S.γ_ND * Real.sqrt (As * Ai) := by rw [hsqrt_id]
  have hPp_ub : Pp ≤ 2 * S.γ_ND * Real.sqrt (As * Ai) := (abs_le.mp hPp_le).2
  have htot : (Rs + Ri) + As + Ai + Pp = 1 := by
    have htrig : Real.cos S.φ ^ 2 + Real.sin S.φ ^ 2 = 1 := Real.cos_sq_add_sin_sq S.φ
    linarith
  have hvs_pos : 0 < v_s := by linarith
  have hvi_pos : 0 < v_i := by linarith
  have ⟨hF_pos, hF_vs, hF_vi, _, hF_ineq⟩ :=
    eprFloorF_properties S.hγ_ND hvs_pos hvi_pos
  set F := eprFloorF S.γ_ND v_s v_i
  set R := Rs + Ri
  have hR_nn : 0 ≤ R := add_nonneg hRs_nn hRi_nn
  have h1mR_le : 1 - R ≤ As + Ai + 2 * S.γ_ND * Real.sqrt (As * Ai) := by linarith
  have hF_bound : F * (1 - R) ≤ v_s * As + v_i * Ai := by
    calc F * (1 - R)
        ≤ F * (As + Ai + 2 * S.γ_ND * Real.sqrt (As * Ai)) :=
            mul_le_mul_of_nonneg_left h1mR_le hF_pos.le
      _ ≤ v_s * As + v_i * Ai := hF_ineq As Ai hAs_nn hAi_nn
  refine ⟨?_, ?_, ?_⟩
  · -- Equal-weight `φ = π/4` Case II bound Eq. (22)
    intro hphi
    have hcos : Real.cos S.φ ^ 2 = (1 / 2 : ℝ) := by
      rw [hphi, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsin : Real.sin S.φ ^ 2 = (1 / 2 : ℝ) := by
      rw [hphi, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hVeq : ndEPRVarCaseII S v_s v_i = ((v_s + v_i) / 2) * (1 - Pp) := by
      unfold ndEPRVarCaseII; rw [hbal_s, hbal_i, hcos, hsin]; ring
    have hamgm : 2 * Real.sqrt (As * Ai) ≤ As + Ai := by
      have hsq : 0 ≤ (Real.sqrt As - Real.sqrt Ai) ^ 2 := sq_nonneg _
      rw [Real.sqrt_mul hAs_nn]
      nlinarith [Real.sq_sqrt hAs_nn, Real.sq_sqrt hAi_nn]
    have hAsAi_le : As + Ai ≤ 1 - Pp := by linarith
    have hPp_self : Pp ≤ S.γ_ND * (1 - Pp) := by
      calc Pp ≤ 2 * S.γ_ND * Real.sqrt (As * Ai) := hPp_ub
        _ = S.γ_ND * (2 * Real.sqrt (As * Ai)) := by ring
        _ ≤ S.γ_ND * (As + Ai) := mul_le_mul_of_nonneg_left hamgm S.hγ_ND
        _ ≤ S.γ_ND * (1 - Pp) := mul_le_mul_of_nonneg_left hAsAi_le S.hγ_ND
    have h1pg : 0 < 1 + S.γ_ND := by linarith [S.hγ_ND]
    have h1mPp : 1 / (1 + S.γ_ND) ≤ 1 - Pp := by
      rw [div_le_iff₀ h1pg]; linarith
    rw [hVeq]
    have hmul := mul_le_mul_of_nonneg_left h1mPp (by linarith : 0 ≤ (v_s + v_i) / 2)
    have hrew : ((v_s + v_i) / 2) * (1 / (1 + S.γ_ND)) = (v_s + v_i) / (2 * (1 + S.γ_ND)) := by
      field_simp [h1pg.ne']
    linarith
  · -- Case I arbitrary weight
    unfold ndEPRVarCaseI
    by_cases hR1 : R ≤ 1
    · have h1 : min 1 F ≤ R + F * (1 - R) := by
        rcases le_total 1 F with h1F | hF1
        · rw [min_eq_left h1F]; nlinarith
        · rw [min_eq_right hF1]; nlinarith
      linarith
    · have h1 : min 1 F ≤ 1 := min_le_left 1 F
      have h2 : 0 ≤ v_s * As + v_i * Ai := by nlinarith
      linarith
  · -- Case II arbitrary weight
    unfold ndEPRVarCaseII
    have hR_term : F * R ≤ v_s * Rs + v_i * Ri := by nlinarith
    linarith

/-- Theorem 2 (2C) — Compatible spatial realization bridge for non-degenerate two-frequency OPOs:
if `x† G_si y = ∫_{Ω_NL} (T_s x)† G_p (T̄_i y)`, `B_abs_s ⪰ T_s† ε''_s T_s`, `B_abs_i ⪰ T_i† ε''_i T_i`,
and `‖G_p(r)‖_op ≤ γ_mat_ND √(ε''_{s,min}(r) ε''_{i,min}(r))` on `Ω_NL`, then Bochner integral
Cauchy–Schwarz proves the global whitened gain bound `γ_ND ≤ γ_mat_ND` AND both global range
inclusions `ker(B_abs_s) ⊆ ker(G_siᴴ)` and `ker(B_abs_i) ⊆ ker(G_siᵀᴴ)` (Appendix B.6). -/
theorem law2C_spatial_realization_bridge {Ns Ni : ℕ}
    (Ω_NL : Set Space3) (hΩ : MeasurableSet Ω_NL)
    (eps_im_s eps_im_i G_p : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (eps_s_min eps_i_min : Space3 → ℝ)
    (h_eps_s : HasLowerAbsEigenvalue Ω_NL eps_im_s eps_s_min)
    (h_eps_i : HasLowerAbsEigenvalue Ω_NL eps_im_i eps_i_min)
    (h_eps_i_conj : ∀ r ∈ Ω_NL, ∀ u : Vec3,
      (matQuadForm (eps_im_i r) (vecConj u)).re = (matQuadForm (eps_im_i r) u).re)
    (B_abs_s : Matrix (Fin Ns) (Fin Ns) ℂ) (B_abs_i : Matrix (Fin Ni) (Fin Ni) ℂ)
    (G_si : Matrix (Fin Ns) (Fin Ni) ℂ)
    (T_s : (Fin Ns → ℂ) → Space3 → Vec3) (T_i : (Fin Ni → ℂ) → Space3 → Vec3)
    (γ_mat_ND : ℝ) (hγ : 0 ≤ γ_mat_ND)
    (h_G_rep : ∀ x : Fin Ns → ℂ, ∀ y : Fin Ni → ℂ,
      matBilinForm G_si x y =
        ∫ r in Ω_NL, matBilinForm (G_p r) (T_s x r) (vecConj (T_i (vecConj y) r)))
    (h_Bs_lb : ∀ x : Fin Ns → ℂ,
      ∫ r in Ω_NL, (matQuadForm (eps_im_s r) (T_s x r)).re ≤ (matQuadForm B_abs_s x).re)
    (h_Bi_lb : ∀ y : Fin Ni → ℂ,
      ∫ r in Ω_NL, (matQuadForm (eps_im_i r) (T_i y r)).re ≤ (matQuadForm B_abs_i y).re)
    (h_int_quad_s : ∀ x : Fin Ns → ℂ,
      IntegrableOn (fun r => (matQuadForm (eps_im_s r) (T_s x r)).re) Ω_NL)
    (h_int_quad_i : ∀ y : Fin Ni → ℂ,
      IntegrableOn (fun r => (matQuadForm (eps_im_i r) (T_i y r)).re) Ω_NL)
    (h_int_G : ∀ x : Fin Ns → ℂ, ∀ y : Fin Ni → ℂ,
      IntegrableOn (fun r => matBilinForm (G_p r) (T_s x r) (vecConj (T_i (vecConj y) r))) Ω_NL)
    (h_int_prod : ∀ x : Fin Ns → ℂ, ∀ y : Fin Ni → ℂ,
      IntegrableOn (fun r =>
        Real.sqrt (matQuadForm (eps_im_s r) (T_s x r)).re *
        Real.sqrt (matQuadForm (eps_im_i r) (vecConj (T_i (vecConj y) r))).re) Ω_NL)
    (h_local_ND : ∀ r ∈ Ω_NL,
      matOpNorm (G_p r) ≤ γ_mat_ND * Real.sqrt (eps_s_min r * eps_i_min r)) :
    (∀ x : Fin Ns → ℂ, B_abs_s.mulVec x = 0 → G_siᴴ.mulVec x = 0) ∧
    (∀ y : Fin Ni → ℂ, B_abs_i.mulVec y = 0 → (G_siᵀ)ᴴ.mulVec y = 0) ∧
    (∀ x : Fin Ns → ℂ, ∀ y : Fin Ni → ℂ,
      ‖matBilinForm G_si x y‖ ≤ γ_mat_ND *
        Real.sqrt (matQuadForm B_abs_s x).re * Real.sqrt (matQuadForm (matConj B_abs_i) y).re) := by
  have h_eps_s_nn : ∀ r ∈ Ω_NL, ∀ u : Vec3, 0 ≤ (matQuadForm (eps_im_s r) u).re :=
    fun r hr u => le_trans (mul_nonneg (h_eps_s.1 r hr) (vNormSq_nonneg u)) (h_eps_s.2 r hr u)
  have h_eps_i_nn : ∀ r ∈ Ω_NL, ∀ u : Vec3, 0 ≤ (matQuadForm (eps_im_i r) u).re :=
    fun r hr u => le_trans (mul_nonneg (h_eps_i.1 r hr) (vNormSq_nonneg u)) (h_eps_i.2 r hr u)
  have h_spatial : ∀ x : Fin Ns → ℂ, ∀ y : Fin Ni → ℂ,
      ‖matBilinForm G_si x y‖ ≤ γ_mat_ND *
        Real.sqrt (matQuadForm B_abs_s x).re * Real.sqrt (matQuadForm (matConj B_abs_i) y).re := by
    intro x y
    rw [h_G_rep x y]
    set f : Space3 → ℝ := fun r => Real.sqrt (matQuadForm (eps_im_s r) (T_s x r)).re
    set g : Space3 → ℝ := fun r =>
      Real.sqrt (matQuadForm (eps_im_i r) (vecConj (T_i (vecConj y) r))).re
    have h1 : ‖∫ r in Ω_NL, matBilinForm (G_p r) (T_s x r) (vecConj (T_i (vecConj y) r))‖ ≤
        γ_mat_ND * ∫ r in Ω_NL, f r * g r := by
      rw [← integral_const_mul]
      refine le_trans (norm_integral_le_integral_norm _)
        (setIntegral_mono_on (h_int_G x y).norm ((h_int_prod x y).const_mul γ_mat_ND) hΩ ?_)
      intro r hr
      set u := T_s x r
      set v := vecConj (T_i (vecConj y) r)
      have hes : 0 ≤ eps_s_min r := h_eps_s.1 r hr
      have hei : 0 ≤ eps_i_min r := h_eps_i.1 r hr
      have hfu : Real.sqrt (eps_s_min r) * vNorm u ≤ f r := by
        rw [vNorm, ← Real.sqrt_mul hes]
        exact Real.sqrt_le_sqrt (h_eps_s.2 r hr u)
      have hgv : Real.sqrt (eps_i_min r) * vNorm v ≤ g r := by
        rw [vNorm, ← Real.sqrt_mul hei]
        exact Real.sqrt_le_sqrt (h_eps_i.2 r hr v)
      have hop := matBilinForm_le_opNorm (G_p r) u v
      have hloc := h_local_ND r hr
      rw [Real.sqrt_mul hes] at hloc
      have hmul1 : matOpNorm (G_p r) * vNorm u * vNorm v ≤
          γ_mat_ND * (Real.sqrt (eps_s_min r) * vNorm u) * (Real.sqrt (eps_i_min r) * vNorm v) := by
        have hstep := mul_le_mul_of_nonneg_right hloc (mul_nonneg (vNorm_nonneg u) (vNorm_nonneg v))
        linarith
      have hmul2 :
          (Real.sqrt (eps_s_min r) * vNorm u) * (Real.sqrt (eps_i_min r) * vNorm v) ≤ f r * g r :=
        mul_le_mul hfu hgv (mul_nonneg (Real.sqrt_nonneg _) (vNorm_nonneg _)) (Real.sqrt_nonneg _)
      calc ‖matBilinForm (G_p r) u v‖
          ≤ matOpNorm (G_p r) * vNorm u * vNorm v := hop
        _ ≤ γ_mat_ND * ((Real.sqrt (eps_s_min r) * vNorm u) * (Real.sqrt (eps_i_min r) * vNorm v)) := by
            linarith
        _ ≤ γ_mat_ND * (f r * g r) := mul_le_mul_of_nonneg_left hmul2 hγ
    have hf2 : Integrable (fun r => f r ^ 2) (volume.restrict Ω_NL) := by
      refine (h_int_quad_s x).congr ?_
      filter_upwards [ae_restrict_mem hΩ] with r hr
      exact (Real.sq_sqrt (h_eps_s_nn r hr (T_s x r))).symm
    have hg2 : Integrable (fun r => g r ^ 2) (volume.restrict Ω_NL) := by
      refine (h_int_quad_i (vecConj y)).congr ?_
      filter_upwards [ae_restrict_mem hΩ] with r hr
      rw [← h_eps_i_conj r hr (T_i (vecConj y) r)]
      exact (Real.sq_sqrt (h_eps_i_nn r hr _)).symm
    have hcs := integral_mul_sq_le hf2 hg2 (h_int_prod x y)
    have hf2_eq : ∫ r in Ω_NL, f r ^ 2 = ∫ r in Ω_NL, (matQuadForm (eps_im_s r) (T_s x r)).re :=
      setIntegral_congr_fun hΩ (fun r hr => Real.sq_sqrt (h_eps_s_nn r hr _))
    have hg2_eq : ∫ r in Ω_NL, g r ^ 2 =
        ∫ r in Ω_NL, (matQuadForm (eps_im_i r) (T_i (vecConj y) r)).re :=
      setIntegral_congr_fun hΩ (fun r hr => by
        rw [Real.sq_sqrt (h_eps_i_nn r hr _), h_eps_i_conj r hr])
    rw [hf2_eq, hg2_eq] at hcs
    have hfg_nn : 0 ≤ ∫ r in Ω_NL, f r * g r :=
      setIntegral_nonneg hΩ (fun r _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hIx_nn : 0 ≤ ∫ r in Ω_NL, (matQuadForm (eps_im_s r) (T_s x r)).re :=
      setIntegral_nonneg hΩ (fun r hr => h_eps_s_nn r hr _)
    have hcs_sqrt : ∫ r in Ω_NL, f r * g r ≤
        Real.sqrt (∫ r in Ω_NL, (matQuadForm (eps_im_s r) (T_s x r)).re) *
        Real.sqrt (∫ r in Ω_NL, (matQuadForm (eps_im_i r) (T_i (vecConj y) r)).re) := by
      rw [← Real.sqrt_sq hfg_nn, ← Real.sqrt_mul hIx_nn]
      exact Real.sqrt_le_sqrt hcs
    have hBx := Real.sqrt_le_sqrt (h_Bs_lb x)
    have hBy : Real.sqrt (∫ r in Ω_NL, (matQuadForm (eps_im_i r) (T_i (vecConj y) r)).re) ≤
        Real.sqrt (matQuadForm (matConj B_abs_i) y).re := by
      rw [matQuadForm_conj_re]; exact Real.sqrt_le_sqrt (h_Bi_lb (vecConj y))
    calc ‖∫ r in Ω_NL, matBilinForm (G_p r) (T_s x r) (vecConj (T_i (vecConj y) r))‖
        ≤ γ_mat_ND * (Real.sqrt (∫ r in Ω_NL, (matQuadForm (eps_im_s r) (T_s x r)).re) *
            Real.sqrt (∫ r in Ω_NL, (matQuadForm (eps_im_i r) (T_i (vecConj y) r)).re)) :=
            le_trans h1 (mul_le_mul_of_nonneg_left hcs_sqrt hγ)
      _ ≤ γ_mat_ND * (Real.sqrt (matQuadForm B_abs_s x).re *
            Real.sqrt (matQuadForm (matConj B_abs_i) y).re) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hBx hBy (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hγ
      _ = γ_mat_ND * Real.sqrt (matQuadForm B_abs_s x).re *
            Real.sqrt (matQuadForm (matConj B_abs_i) y).re := by ring
  refine ⟨?_, ?_, h_spatial⟩
  · intro x hx
    have hq : (matQuadForm B_abs_s x).re = 0 := by
      unfold matQuadForm; rw [hx, vInner]; simp
    have h0 : ∀ y : Fin Ni → ℂ, vInner (G_siᴴ.mulVec x) y = 0 := by
      intro y
      have hle := h_spatial x y
      rw [hq, Real.sqrt_zero, mul_zero, zero_mul] at hle
      have hbil : matBilinForm G_si x y = 0 := norm_le_zero_iff.mp hle
      have hrel : matBilinForm G_si x y = vInner (G_siᴴ.mulVec x) y := by
        unfold matBilinForm
        exact vInner_mulVec_right G_si x y
      rw [← hrel]; exact hbil
    have hself := h0 (G_siᴴ.mulVec x)
    rw [vInner_self] at hself
    exact vNormSq_eq_zero.mp (Complex.ofReal_eq_zero.mp hself)
  · intro y hy
    have hq : (matQuadForm (matConj B_abs_i) (vecConj y)).re = 0 := by
      rw [matQuadForm_conj_re]
      have hvv : vecConj (vecConj y) = y := by ext i; simp [vecConj]
      rw [hvv]
      unfold matQuadForm; rw [hy, vInner]; simp
    have h0 : ∀ x : Fin Ns → ℂ, vInner x (G_si.mulVec (vecConj y)) = 0 := by
      intro x
      have hle := h_spatial x (vecConj y)
      rw [hq, Real.sqrt_zero, mul_zero] at hle
      exact norm_le_zero_iff.mp hle
    have hself := h0 (G_si.mulVec (vecConj y))
    rw [vInner_self] at hself
    have hgv0 : G_si.mulVec (vecConj y) = 0 := vNormSq_eq_zero.mp (Complex.ofReal_eq_zero.mp hself)
    -- `(G_siᵀ)ᴴ * y = matConj(G_si) * y = vecConj(G_si * vecConj(y)) = 0`
    ext i
    have hi := congrFun hgv0 i
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Pi.zero_apply, vecConj] at hi ⊢
    have hconj := congrArg star hi
    simpa [map_sum, map_mul] using hconj

end QuadraticOpticsLaws
