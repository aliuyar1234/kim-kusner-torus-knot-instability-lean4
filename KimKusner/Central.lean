module

public import KimKusner.Sectors

/-! The central sector. Real division assigns zero at z=0; that single value is immaterial. -/

@[expose] public noncomputable section
namespace KimKusner.Weights
open Real Set MeasureTheory intervalIntegral

variable (r : Weights) {z : ℝ}

private lemma central_d (hz : |z| ≤ r.T) :
    chord z ≤ r.d 0 z ∧ r.d 0 z ≤ scaled r.h z := by
  have huv := scaled_ge r.hh r.hh' hz
  rw [d, add_zero]
  constructor
  · nlinarith [r.ha, congrArg (· * chord z) r.hs]
  · nlinarith [r.hb, congrArg (· * scaled r.h z) r.hs]

lemma central_shifted (hz : |z| ≤ r.T) :
    r.shifted 0 0 z ≤ 4*r.a*r.station 0 z + 2*r.h^2/(3*r.a) := by
  have ha := r.ha
  by_cases hn : z = 0
  · simp [hn, shifted, quad, station, H, S, scaled, chord]; positivity
  have hu := scaled_pos r.hh hz hn
  have hd := (mul_pos ha hu).trans_le (r.d_lower 0 z)
  have hw := mode_bounds r.hh r.hl hz
  have hw' : chord (r.l*z) ≤ 1 := by
    apply hw.2.trans
    rw [scaled, mul_div_cancel₀ _ (pow_ne_zero 2 r.hh.ne')]
    linarith [chord_two (r.h*z)]
  have hl := (mul_le_mul_of_nonneg_left (r.central_d hz).2 (sq_nonneg r.l)).trans hw.1
  have hw₂ : 4*chord (r.l*z)/(3*r.d 0 z) ≤ 2*r.h^2/(3*r.a) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hw.2 ha.le,
      mul_le_mul_of_nonneg_left (r.d_lower 0 z) (sq_nonneg r.h)]
  rw [d, add_zero] at hd hl hw₂
  change G r.a r.b r.m r.l (scaled r.h z) (chord (z+0)) (chord (r.l*z+0)) ≤ _
  rw [add_zero, add_zero, station, add_zero, S, ← mul_div_assoc]
  exact (central_bound ha r.hb r.hs r.m_pos.le r.m_le (chord_nonneg _)
    (scaled_ge r.hh r.hh' hz) (chord_nonneg _) hw' hl hd).trans (add_le_add le_rfl hw₂)

private lemma bounded_int {f : ℝ → ℝ} (C : ℝ) (hf : Measurable f)
    (h : ∀ z : ℝ, |z| ≤ r.T → |f z| ≤ C) : IntervalIntegrable f volume (-r.T) r.T := by
  apply (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable
  apply ae_restrict_of_forall_mem measurableSet_uIoc
  intro z hz
  have ht := uIoc_subset_uIcc hz
  rw [uIcc_of_le r.T_ord] at ht
  simpa only [Real.norm_eq_abs] using h z (abs_le.mpr ht)

/-- A coarse two-sided bound suffices for integrability, including at the diagonal. -/
private lemma diagonal (hz : |z| ≤ r.T) :
    0 ≤ r.station 0 z ∧ r.station 0 z ≤ π^4/(96*r.a^2) ∧ -(π^4/(96*r.a^2)) ≤ r.quad 0 0 z := by
  have ha := r.ha
  have hb := r.hb
  have hv := chord_nonneg z
  have huv := scaled_ge r.hh r.hh' hz
  have hs : 0 ≤ r.station 0 z := by
    rw [station, add_zero, S]; exact div_nonneg (sub_nonneg.mpr huv) (sq_nonneg _)
  refine ⟨hs, ?_⟩
  by_cases hn : z = 0
  · simp [hn, station, quad, H, S, scaled, chord]; positivity
  have hu := scaled_pos r.hh hz hn
  have hd := (mul_pos ha hu).trans_le (r.d_lower 0 z)
  have hgap : z^4/24 / (r.d 0 z)^2 ≤ π^4/(96*r.a^2) := by
    have h₁ := (mul_le_mul_of_nonneg_left (scaled_lower r.hh hz) ha.le).trans (r.d_lower 0 z)
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    field_simp at h₂ ⊢
    linarith
  constructor
  · apply le_trans _ hgap
    rw [station, S, d, add_zero]
    exact div_le_div_of_nonneg_right (by linarith [scaled_sq r.hh z, chord_quartic z])
      (sq_nonneg _)
  · have hw := chord_nonneg (r.l*z)
    have hw' : 0 ≤ 4-chord (r.l*z) := by linarith [chord_two (r.l*z)]
    have hm := r.m_pos
    have hl : r.l^2 ≤ 1 := by nlinarith [sq_le_sq.mpr (r.l_le.trans (le_abs_self _))]
    have hh := (chord_quartic z).trans (r.central_d hz).1
    have hg : -(z^4/24 / (r.d 0 z)^2) ≤ r.l^2/r.d 0 z - chord (r.l*z)/(r.d 0 z)^2 := by
      field_simp
      linarith only [chord_sq (z*r.l), mul_le_mul_of_nonneg_left hh (sq_nonneg r.l),
        mul_le_mul_of_nonneg_right hl (show 0 ≤ z^4 by positivity)]
    apply (neg_le_neg hgap).trans
    rw [quad, H, add_zero, add_zero]
    rw [d, add_zero] at hg hd ⊢
    refine hg.trans ?_
    rw [add_sub_assoc]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem central_int : IntervalIntegrable (r.station 0) volume (-r.T) r.T ∧
    IntervalIntegrable (r.quad 0 0) volume (-r.T) r.T := by
  let C := π^4/(96*r.a^2)
  constructor
  · apply r.bounded_int C (by unfold station S scaled chord; fun_prop)
    intro z hz
    rw [abs_of_nonneg (r.diagonal hz).1]; exact (r.diagonal hz).2.1
  · let c := 4*r.m*(r.a-r.b)
    let M := 2*r.h^2/(3*r.a)
    apply r.bounded_int ((4*r.a+|c|+1)*C+M) (by unfold quad H scaled chord; fun_prop)
    intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := r.diagonal hz
    have ha := r.ha
    have hC : 0 ≤ C := h₁.trans h₂
    have hM : 0 ≤ M := by unfold M; positivity
    have hg : r.quad 0 0 z + c*r.station 0 z ≤ 4*r.a*r.station 0 z + M := r.central_shifted hz
    apply abs_le.mpr
    constructor
    · have h₄ : C ≤ (4*r.a+|c|+1)*C := le_mul_of_one_le_left hC (by linarith [abs_nonneg c])
      exact (neg_le_neg (h₄.trans (le_add_of_nonneg_right hM))).trans h₃
    · have h₄ := mul_le_mul_of_nonneg_right (neg_le_abs c) h₁
      have h₅ := mul_le_mul_of_nonneg_left (show r.station 0 z ≤ C from h₂)
        (show 0 ≤ 4*r.a+|c| by positivity)
      linarith only [hg, h₄, h₅, hC]

private lemma station_le (hz : |z| ≤ r.T) (hn : z ≠ 0) :
    r.station 0 z ≤ (scaled r.h z - chord z)/(r.a*scaled r.h z)^2 := by
  have h := pow_le_pow_left₀ (mul_pos r.ha (scaled_pos r.hh hz hn)).le (r.d_lower 0 z) 2
  rw [d, add_zero] at h
  rw [station, add_zero, S]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (scaled_ge r.hh r.hh' hz))
    (pow_pos (mul_pos r.ha (scaled_pos r.hh hz hn)) 2) h

theorem central_station : (∫ z in -r.T..r.T, r.station 0 z) ≤
    2*π*(3/(8*r.a^2)) + 4*(1/r.a^2)/π := by
  have ha := r.ha
  have hi := r.central_int.1
  have ho (z : ℝ) (h₁ : π ≤ |z|) (hz : |z| ≤ r.T) :
      r.station 0 z ≤ 1/r.a^2*(1 / scaled r.h z) := by
    have hn := abs_pos.mp (pi_pos.trans_le h₁)
    have hu := scaled_pos r.hh hz hn
    apply (r.station_le hz hn).trans
    field_simp; linarith [chord_nonneg z]
  apply (r.split_outer (by positivity) hi ho).trans
  apply add_le_add_left
  have hb (z : ℝ) (hz : z ∈ Icc (-π) π) : r.station 0 z ≤ 3/(8*r.a^2) := by
    have h₁ := abs_le.mpr hz
    have h₂ := h₁.trans r.T_ge
    by_cases hn : z = 0
    · simp [hn, station, S, scaled, chord]; positivity
    have hu := scaled_pos r.hh h₂ hn
    apply (r.station_le h₂ hn).trans
    field_simp; linarith [inner_gap r.hh r.hh' h₁]
  have h := integral_mono_on (neg_le_self pi_pos.le) (r.inside hi)
    (intervalIntegrable_const (c := 3/(8*r.a^2))) hb
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] at h
  exact h

theorem central : r.s^3*(∫ z in -r.T..r.T, r.shifted 0 0 z) < 7 := by
  have ha := r.ha
  have hh := r.hh
  have hs := r.s_pos
  obtain ⟨hi,hj⟩ := r.central_int
  have hg : IntervalIntegrable (r.shifted 0 0) volume (-r.T) r.T := hj.add (hi.const_mul _)
  have hi' := hi.const_mul (4*r.a)
  have hc := intervalIntegrable_const (μ := volume) (a := -r.T) (b := r.T)
    (c := 2*r.h^2/(3*r.a))
  have h := integral_mono_on r.T_ord hg (hi'.add hc) (fun _ hz => r.central_shifted (abs_le.mpr hz))
  rw [intervalIntegral.integral_add hi' hc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at h
  have h₁ := add_le_add (mul_le_mul_of_nonneg_left r.central_station
    (show 0 ≤ 4*r.a by positivity)) (le_refl ((r.T- -r.T)*(2*r.h^2/(3*r.a))))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.trans h₁) (pow_pos hs 3).le) ?_
  calc
    _ = r.s^3/r.a*(3*π+16/π+4*π/3*r.h) := by unfold T; field_simp; ring
    _ ≤ 1/3*(3*π+16/π+4*π/3*1) := by
      have := r.s_cube; have := r.hh'; gcongr
    _ < 7 := by
      have h₂ : 16/π < 16/3 := by gcongr; exact pi_gt_three
      linarith [pi_lt_d2]

end KimKusner.Weights
