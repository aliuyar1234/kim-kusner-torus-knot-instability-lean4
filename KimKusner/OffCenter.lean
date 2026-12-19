module

public import KimKusner.Sectors

/-! An exact comparison integral bounds all positive terms off center. -/

@[expose] public noncomputable section
namespace KimKusner.Weights
open Real Set MeasureTheory intervalIntegral

variable (r : Weights) {φ : ℝ}

private lemma phase_identity (φ z : ℝ) :
    (r.a*cos z + r.b*cos (z+φ))^2 + (r.a*sin z + r.b*sin (z+φ))^2 =
    1-(2*r.s*sin (φ/2))^2 := by
  have he := cos_sub (z+φ) z
  rw [add_sub_cancel_left] at he
  rw [mul_pow, mul_pow, r.s_sq, sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
  linear_combination r.a^2*sin_sq_add_cos_sq z + r.b^2*sin_sq_add_cos_sq (z+φ) -
    2*r.a*r.b*he + (r.a+r.b+1)*r.hs

private lemma phase_derivative {f g c : ℝ} (hc : 0 < c) (hs : f^2+g^2 = 1-c^2) :
    1+2*(1/(1+(g/(1+c-f))^2)*((f*(1+c-f)-g*(- -g))/(1+c-f)^2)) = c*(1/(1-f)) := by
  have hf : 0 < 1-f := by nlinarith [sq_nonneg g]
  have hd : 0 < 1+c-f := by linarith
  field_simp
  linear_combination -(1+c-f)*hs

theorem inv_int (hφ : 0 < φ) (hφ' : φ < 2*π) :
    IntervalIntegrable (fun z => 1/r.d φ z) volume (-r.T) r.T := by
  apply ContinuousOn.intervalIntegrable_of_Icc r.T_ord
  exact continuousOn_const.div (r.continuous_d φ).continuousOn
    (fun z hz => (r.d_pos hφ hφ' z (abs_le.mpr hz)).ne')

theorem inv_inner (hφ : 0 < φ) (hφ' : φ < 2*π) :
    (∫ z in -π..π, 1/r.d φ z) ≤ π/(r.s*sin (φ/2)) := by
  let f (z : ℝ) := r.a*cos z+r.b*cos (z+φ)
  let g (z : ℝ) := r.a*sin z+r.b*sin (z+φ)
  let c := 2*r.s*sin (φ/2)
  let F (z : ℝ) := z+2*arctan (g z/(1+c-f z))
  have hsin := sin_pos_of_pos_of_lt_pi (half_pos hφ) (by linarith)
  have hs := r.s_pos
  have hc : 0 < c := by unfold c; positivity
  have hid (z : ℝ) : f z ^ 2 + g z ^ 2 = 1-c^2 := r.phase_identity φ z
  have hf (z : ℝ) : 0 < 1-f z := by nlinarith [hid z, sq_nonneg (g z)]
  have hder (z : ℝ) (_ : z ∈ uIcc (-π) π) : HasDerivAt F (c*(1/(1-f z))) z := by
    have hidz := hasDerivAt_id' z
    have hf' : HasDerivAt f (-g z) z := by
      refine (((hasDerivAt_cos z).const_mul r.a).fun_add
        ((hidz.add_const φ).cos.const_mul r.b)).congr_deriv ?_
      unfold g; ring
    have hg' : HasDerivAt g (f z) z := by
      refine (((hasDerivAt_sin z).const_mul r.a).fun_add
        ((hidz.add_const φ).sin.const_mul r.b)).congr_deriv ?_
      unfold f; ring
    have hn : 1+c-f z ≠ 0 := by linarith [hf z]
    exact (hidz.fun_add ((hg'.fun_div (hf'.const_sub (1+c)) hn).arctan.const_mul 2)).congr_deriv
      (phase_derivative hc (hid z))
  have hi : IntervalIntegrable (fun z => 1/(1-f z)) volume (-π) π := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div (by unfold f; fun_prop) (fun z _ => (hf z).ne')
  have hft := integral_eq_sub_of_hasDerivAt hder (hi.const_mul c)
  have he : F π - F (-π) = 2*π := by
    simp [F, f, g, cos_add, sin_add]; ring
  rw [he, intervalIntegral.integral_const_mul] at hft
  apply (integral_mono_on (neg_le_self pi_pos.le) (r.inside (r.inv_int hφ hφ')) hi ?_).trans
  · apply le_of_mul_le_mul_left _ hc
    rw [hft]; unfold c; field_simp; exact le_rfl
  · intro z hz
    apply div_le_div_of_nonneg_left zero_le_one (hf z)
    have h := scaled_ge r.hh r.hh' ((abs_le.mpr hz).trans r.T_ge)
    have h₁ := mul_le_mul_of_nonneg_left h r.ha.le
    unfold f d chord at *; linarith [r.hs]

theorem inv_bound (hφ : 0 < φ) (hφ' : φ < 2*π) :
    r.s^3*(∫ z in -r.T..r.T, 1/r.d φ z) ≤ π/(4*sin (φ/2)) + 4/9 := by
  have ha := r.ha
  have hs := r.s_pos
  have ht := sin_pos_of_pos_of_lt_pi (half_pos hφ) (by linarith)
  have ho (z : ℝ) (h₁ : π ≤ |z|) (hz : |z| ≤ r.T) :
      1/r.d φ z ≤ 1/r.a * (1 / scaled r.h z) := by
    have hu := scaled_pos r.hh hz (abs_pos.mp (pi_pos.trans_le h₁))
    rw [div_mul_div_comm, one_mul]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos ha hu) (r.d_lower _ _)
  have h := (r.split_outer (by positivity) (r.inv_int hφ hφ') ho).trans
    (add_le_add (r.inv_inner hφ hφ') le_rfl)
  apply (mul_le_mul_of_nonneg_left h (pow_pos hs 3).le).trans
  rw [mul_add]
  apply add_le_add
  · field_simp; nlinarith [r.s_le]
  · rw [show r.s^3*(4*(1/r.a)/π) = r.s^3/r.a*(4/π) by ring]
    have h₁ : 4/π ≤ 4/3 := by gcongr; exact pi_gt_three.le
    exact (mul_le_mul r.s_cube h₁ (by positivity) (by norm_num)).trans (by norm_num)

theorem off_int (hφ : 0 < φ) (hφ' : φ < 2*π) (ψ : ℝ) :
    IntervalIntegrable (r.station φ) volume (-r.T) r.T ∧
    IntervalIntegrable (r.quad φ ψ) volume (-r.T) r.T ∧
    IntervalIntegrable (r.penalty φ ψ) volume (-r.T) r.T := by
  have hn (z : ℝ) (hz : z ∈ Icc (-r.T) r.T) := (r.d_pos hφ hφ' z (abs_le.mpr hz)).ne'
  refine ⟨?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable_of_Icc r.T_ord
  all_goals
    first | unfold station S | unfold quad H | unfold penalty d
    unfold scaled chord
    fun_prop (disch := first
      | exact hn
      | exact fun z hz => pow_ne_zero _ (hn z hz)
      | exact fun _ _ => pow_ne_zero _ r.hh.ne')

theorem off (hφ : 0 < φ) (hφ' : φ < 2*π) (ψ : ℝ) :
    r.s^3*(∫ z in -r.T..r.T, r.shifted φ ψ z) ≤
    17/4*(π/(4*sin (φ/2)) + 4/9) - r.s^3*(∫ z in -r.T..r.T, r.penalty φ ψ z) := by
  obtain ⟨h₁,h₂,h₃⟩ := r.off_int hφ hφ' ψ
  have hg : IntervalIntegrable (r.shifted φ ψ) volume (-r.T) r.T := h₂.add (h₁.const_mul _)
  have hi := (r.inv_int hφ hφ').const_mul (17/4)
  have h := integral_mono_on r.T_ord hg (hi.sub h₃) (fun z hz =>
    off_bound r.ha r.hb r.hs r.m_pos.le r.m_le r.l_le (scaled_nonneg _ _) (chord_nonneg _)
      (chord_nonneg _) (chord_two _) (r.d_pos hφ hφ' z (abs_le.mpr hz)))
  rw [intervalIntegral.integral_sub hi h₃, intervalIntegral.integral_const_mul] at h
  apply (mul_le_mul_of_nonneg_left h (pow_pos r.s_pos 3).le).trans
  rw [mul_sub, mul_left_comm (r.s^3)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (r.inv_bound hφ hφ') (by norm_num)) le_rfl

end KimKusner.Weights
