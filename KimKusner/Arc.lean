module

public import KimKusner.Variation

/-! Integrate the difference between the reference circle and the shorter-arc kernel.
Here `s θ` is the speed at the point with parameter `x + θ`, for fixed `x`. -/

@[expose] public noncomputable section
namespace KimKusner.Arc
open Real Set MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

def total (s : ℝ → ℝ) := ∫ θ in -π..π, s θ
def along (s : ℝ → ℝ) (θ : ℝ) := ∫ t in 0..θ, s t
def shorter (s : ℝ → ℝ) (θ : ℝ) := min |along s θ| (total s - |along s θ|)
def correction (s : ℝ → ℝ) (θ : ℝ) := 1/(2*chord θ) - s 0*s θ/(shorter s θ)^2

private def invSq (L w : ℝ) := 1/(min w (L-w))^2
private def J (L w : ℝ) := 2/L + ∫ u in w..L/2, invSq L u
private def P (L w : ℝ) := if 0 < w then J L w else -J L (-w)

variable {L w θ : ℝ} {s : ℝ → ℝ}

private lemma J_deriv (hw : w ∈ Ioo 0 L) : HasDerivAt (J L) (-invSq L w) w := by
  have hc (u : ℝ) (hu : u ∈ Ioo 0 L) : ContinuousAt (invSq L) u := by
    have h := lt_min hu.1 (sub_pos.mpr hu.2)
    exact continuousAt_const.div (by fun_prop) (pow_ne_zero _ h.ne')
  have hi : IntervalIntegrable (invSq L) volume w (L/2) := by
    have hp := hw.1.trans hw.2
    have hs := ordConnected_Ioo.uIcc_subset hw (show L/2 ∈ Ioo 0 L from ⟨half_pos hp,half_lt_self hp⟩)
    exact ContinuousOn.intervalIntegrable (fun u hu => (hc u (hs hu)).continuousWithinAt)
  exact (integral_hasDerivAt_left hi (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hc w hw)
    (hc w hw)).const_add _

private lemma P_deriv (hw : w ≠ 0) (hw' : |w| < L) :
    HasDerivAt (P L) (-invSq L |w|) w := by
  rcases hw.lt_or_gt with h|h
  · rw [abs_of_neg h] at hw' ⊢
    have hd := ((J_deriv ⟨neg_pos.mpr h,hw'⟩).comp w (hasDerivAt_id' w).neg).neg
    simp only [mul_neg_one, neg_neg] at hd
    exact hd.congr_of_eventuallyEq (by filter_upwards [gt_mem_nhds h] with u hu using ite_eq_right hu.not_gt)
  · rw [abs_of_pos h] at hw' ⊢
    exact (J_deriv ⟨h,hw'⟩).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds h] with u hu; simp [P,hu])

private lemma J_small (hw : 0 < w) (hw' : w ≤ L/2) : J L w = 1/w := by
  have hd (u : ℝ) (hu : u ∈ uIcc w (L/2)) : HasDerivAt (fun x => -x⁻¹) (invSq L u) u := by
    rw [uIcc_of_le hw'] at hu
    have he := ((hasDerivAt_id' u).inv (hw.trans_le hu.1).ne').neg
    rw [invSq, min_eq_left (by linarith [hu.2] : u ≤ L-u)]
    simp only [neg_div, neg_neg] at he
    exact he
  have hi : IntervalIntegrable (invSq L) volume w (L/2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hw'
    intro u hu
    have h := lt_min (hw.trans_le hu.1) (by linarith [hu.2] : 0 < L-u)
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.div (by fun_prop) (pow_ne_zero 2 h.ne')
  rw [J,integral_eq_sub_of_hasDerivAt hd hi, inv_div, one_div]; ring

private lemma P_small (hw : w ≠ 0) (hw' : |w| ≤ L/2) : P L w = 1/w := by
  rcases hw.lt_or_gt with h|h
  · rw [abs_of_neg h] at hw'
    rw [P, ite_eq_right h.not_gt, J_small (neg_pos.mpr h) hw', div_neg, neg_neg]
  · rw [abs_of_pos h] at hw'
    rw [P, ite_eq_left h, J_small h hw']

private lemma P_jump (hw : w ∈ Ioo 0 L) : P L w - P L (w-L) = 4/L := by
  have he : (∫ u in (L-w)..L/2, invSq L u) = -(∫ u in w..L/2, invSq L u) := by
    have h := integral_comp_sub_left (invSq L) L (a := L/2) (b := w)
    rw [show L-L/2 = L/2 by ring] at h
    rw [← integral_symm, ← h]
    simp only [invSq,sub_sub_cancel, min_comm (L-_)]
  rw [P, ite_eq_left hw.1, P, ite_eq_right (sub_neg.mpr hw.2).not_gt, neg_sub, J, J, he]; ring

private lemma along_deriv (hs : ContDiff ℝ ∞ s) (θ : ℝ) : HasDerivAt (along s) (s θ) θ :=
  integral_hasDerivAt_right (hs.continuous.intervalIntegrable _ _)
    (hs.continuous.stronglyMeasurableAtFilter _ _) hs.continuous.continuousAt

private lemma smooth_slope {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    ContDiffAt ℝ ∞ (dslope f 0) 0 := by
  have h : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => f y.2) (0,0) :=
    hf.fun_comp (f := Prod.snd) (0,0) contDiffAt_snd
  exact (smooth_dslope (f := fun _ : ℝ => f) h h).fun_comp (f := fun z => (0,z)) 0 (by fun_prop)

private def numerator (s : ℝ → ℝ) (θ : ℝ) := s 0/dslope (along s) 0 θ - cos (θ/2)/sinc (θ/2)

private def primitive (s : ℝ → ℝ) (θ : ℝ) := if θ = 0 then deriv (numerator s) 0 else
  s 0*P (total s) (along s θ) - cos (θ/2)/(2*sin (θ/2))

private lemma zero (hs : ContDiff ℝ ∞ s) (hp : ∀ t, 0 < s t) (ht : 0 < total s) :
    ContDiffAt ℝ ∞ (primitive s) 0 := by
  have hw : ContDiff ℝ ∞ (along s) := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (along_deriv hs t).differentiableAt, by rwa [show deriv (along s) = s from
      funext fun t => (along_deriv hs t).deriv]⟩
  have hn : dslope (along s) 0 0 = s 0 := (dslope_same _ _).trans (along_deriv hs _).deriv
  have hg : ContDiffAt ℝ ∞ (numerator s) 0 := by
    refine (contDiffAt_const.div (smooth_slope hw.contDiffAt) (hn ▸ (hp 0).ne')).sub ?_
    exact ContDiffAt.fun_div (by fun_prop) (by fun_prop) (by simp)
  have he : numerator s 0 = 0 := by rw [numerator, hn]; simp [(hp 0).ne']
  have hw₀ : along s 0 = 0 := by simp [along]
  have hm := strictMono_of_hasDerivAt_pos (along_deriv hs) hp
  apply (smooth_slope hg).congr_of_eventuallyEq
  filter_upwards [hw.continuous.abs.continuousAt.eventually (gt_mem_nhds (by simpa [hw₀] using
    (half_pos ht) : |along s 0| < total s/2))] with t ht
  by_cases h : t = 0
  · simp [primitive,h]
  have hn' : along s t ≠ 0 := hw₀ ▸ hm.injective.ne h
  rw [primitive, ite_eq_right h, P_small hn' (le_of_lt ht), dslope_of_ne _ h, slope_def_field, he,
    numerator, dslope_of_ne _ h, slope_def_field, hw₀, sinc_of_ne_zero (by positivity : t/2 ≠ 0)]
  simp only [sub_zero]; field_simp

private lemma away (hs : ContDiff ℝ ∞ s) (hn : θ ≠ 0) (hw : along s θ ≠ 0)
    (hw' : |along s θ| < total s) (ht : sin (θ/2) ≠ 0) :
    HasDerivAt (primitive s) (correction s θ) θ := by
  have hx := (hasDerivAt_id' θ).div_const 2
  have hc := hx.cos.fun_div (hx.sin.const_mul 2) (mul_ne_zero two_ne_zero ht)
  have hp := ((P_deriv hw hw').comp θ (along_deriv hs θ)).const_mul (s 0)
  refine ((hp.fun_sub hc).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_ne_nhds hn] with t h using ite_eq_right h
  · rw [correction, invSq, chord_half, shorter]
    have hd := lt_min (abs_pos.mpr hw) (sub_pos.mpr hw')
    field_simp
    linear_combination (min |along s θ| (total s - |along s θ|))^2 * sin_sq_add_cos_sq (θ/2)

theorem integral_correction (hs : ContDiff ℝ ∞ s) (hp : ∀ t, 0 < s t) :
    IntervalIntegrable (correction s) volume (-π) π ∧
    (∫ θ in -π..π, correction s θ) = 4*s 0/total s := by
  have hw := strictMono_of_hasDerivAt_pos (along_deriv hs) hp
  have hc : Continuous (along s) := continuous_iff_continuousAt.mpr fun t => (along_deriv hs t).continuousAt
  have hw₀ : along s 0 = 0 := by simp [along]
  have hm : along s (-π) < 0 := (hw (neg_lt_zero.mpr pi_pos)).trans_eq hw₀
  have hM : 0 < along s π := hw₀.symm.trans_lt (hw pi_pos)
  have hsum : along s (-π) = along s π-total s := by
    unfold along total
    rw [integral_symm (a := -π) (b := 0), ← integral_add_adjacent_intervals
      (hs.continuous.intervalIntegrable (-π) 0) (hs.continuous.intervalIntegrable 0 π)]; ring
  have hL : 0 < total s := by linarith
  have hπ := neg_le_self pi_pos.le
  have ha (t : ℝ) (hu : t ∈ Icc (-π) π) (hn : t ≠ 0) :
      HasDerivAt (primitive s) (correction s t) t ∧ ContinuousAt (deriv (primitive s)) t := by
    have hn' : along s t ≠ 0 := hw₀ ▸ hw.injective.ne hn
    have hw' : |along s t| < total s := abs_lt.mpr
      ⟨by linarith [hw.monotone hu.1],by linarith [hw.monotone hu.2]⟩
    have hd := chord_pos (abs_le.mpr hu) hn
    have ht : sin (t/2) ≠ 0 := by rw [chord_half] at hd; exact fun h => by simp [h] at hd
    refine ⟨away hs hn hn' hw' ht,?_⟩
    have h₁ : 0 < shorter s t := lt_min (abs_pos.mpr hn') (sub_pos.mpr hw')
    have h₂ : ContinuousAt (correction s) t := by
      have := hs.continuous
      unfold correction shorter
      apply ContinuousAt.sub
      · exact continuousAt_const.div (by unfold chord; fun_prop) (mul_ne_zero two_ne_zero hd.ne')
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 h₁.ne')
    apply h₂.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hn,hc.continuousAt.eventually_ne hn',
      hc.abs.continuousAt.eventually (gt_mem_nhds hw'),
      (show ContinuousAt (fun z => sin (z/2)) t by fun_prop).eventually_ne ht]
      with z hz hz' hz'' hz''' using (away hs hz hz' hz'' hz''').deriv
  have hf (t : ℝ) (hu : t ∈ uIcc (-π) π) :
      DifferentiableAt ℝ (primitive s) t ∧ ContinuousAt (deriv (primitive s)) t := by
    by_cases h : t = 0
    · subst t; have h := zero hs hp hL
      exact ⟨h.differentiableAt (by simp),(h.derivWithin (m := 0) (by simp)).continuousAt⟩
    rw [uIcc_of_le hπ] at hu
    exact ⟨(ha t hu h).1.differentiableAt,(ha t hu h).2⟩
  have hi : IntervalIntegrable (deriv (primitive s)) volume (-π) π :=
    ContinuousOn.intervalIntegrable (fun _ hu => (hf _ hu).2.continuousWithinAt)
  have he : ∀ᵐ t : ℝ, t ∈ uIoc (-π) π → deriv (primitive s) t = correction s t := by
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff]] with t ht
    rw [uIoc_of_le hπ]; exact fun hu => (ha _ (Ioc_subset_Icc_self hu) ht).1.deriv
  refine ⟨hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr he),?_⟩
  rw [← integral_congr_ae he,integral_deriv_eq_sub (fun t ht => (hf t ht).1) hi,
    primitive,ite_eq_right pi_pos.ne',primitive,ite_eq_right (neg_lt_zero.mpr pi_pos).ne, hsum,
    neg_div, cos_neg, cos_pi_div_two,zero_div,zero_div,sub_zero,sub_zero,← mul_sub,
    P_jump (show along s π ∈ Ioo 0 (total s) from ⟨hM,by linarith⟩)]
  ring

end KimKusner.Arc
