module

public import KimKusner.Kernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FunProp

/-! Parameters and integrals in the variable z. `φ, ψ` are the two strand phases. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set MeasureTheory intervalIntegral

lemma chord_quartic (x : ℝ) : x^2/2 - x^4/24 ≤ chord x := by
  unfold chord; linarith [cos_le_one_sub_sq_div_two_add_pow_four x]

lemma scaled_pos {h z : ℝ} (hh : 0 < h) (hz : |z| ≤ π/h) (hne : z ≠ 0) :
    0 < scaled h z := lt_of_lt_of_le (by positivity) (scaled_lower hh hz)

lemma sin_sub_nonneg {x : ℝ} (hx : 0 < x) (hx' : x ≤ π/2) :
    0 ≤ sin x - x*cos x := by
  rcases hx'.eq_or_lt with rfl|h
  · simp
  have hc := cos_pos_of_mem_Ioo (show x ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith, h⟩)
  have ht := le_tan hx.le h
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
  exact sub_nonneg.mpr ht

lemma cot_bound {x : ℝ} (hx : 0 < x) (hx' : x ≤ π/2) :
    3*x*cos x ≤ (3-x^2)*sin x := by
  let f (y : ℝ) := (3-y^2)*sin y - 3*y*cos y
  have hder (y : ℝ) : HasDerivAt f (y*(sin y-y*cos y)) y := by
    refine ((((hasDerivAt_pow 2 y).const_sub 3).fun_mul (hasDerivAt_sin y)).fun_sub
      (((hasDerivAt_id' y).const_mul 3).fun_mul (hasDerivAt_cos y))).congr_deriv ?_
    norm_num; ring
  have hmono : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun y => y*(sin y-y*cos y)) (by unfold f; fun_prop)
    · exact fun y _ => (hder y).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun y hy => mul_nonneg hy.1.le (sin_sub_nonneg hy.1 (hy.2.le.trans hx'))
  have hi := hmono (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx.le
  simpa [f] using hi

variable {h R : ℝ}

lemma outer_int (hh : 0 < h) (hR : 0 < R) (ht : R ≤ π/h) :
    IntervalIntegrable (fun z => 1 / scaled h z) volume R (π/h) := by
  apply ContinuousOn.intervalIntegrable_of_Icc ht
  have hn (z : ℝ) (hz : z ∈ Icc R (π/h)) : scaled h z ≠ 0 := by
    have hp := hR.trans_le hz.1
    exact (scaled_pos hh (by rw [abs_of_pos hp]; exact hz.2) hp.ne').ne'
  exact continuousOn_const.div (by unfold scaled chord; fun_prop) hn

/-- Uniform also for the omitted part of the small-p certificate (R = 8π). -/
theorem outer_integral (hh : 0 < h) (hR : 0 < R) (ht : R ≤ π/h) :
    (∫ z in R..π/h, 1 / scaled h z) ≤ 2/R*(1-(h*R)^2/12) := by
  let f (z : ℝ) := -h * (cos (h*z/2) / sin (h*z/2))
  have hdom (z : ℝ) (hz : z ∈ Icc R (π/h)) : 0 < h*z/2 ∧ h*z/2 ≤ π/2 := by
    constructor
    · have := hR.trans_le hz.1; positivity
    · linarith [(le_div_iff₀ hh).mp hz.2]
  have hsin (z : ℝ) (hz : z ∈ Icc R (π/h)) : 0 < sin (h*z/2) :=
    sin_pos_of_pos_of_lt_pi (hdom z hz).1 ((hdom z hz).2.trans_lt (by linarith [pi_pos]))
  have hder (z : ℝ) (hz : z ∈ uIcc R (π/h)) : HasDerivAt f (1 / scaled h z) z := by
    rw [uIcc_of_le ht] at hz
    have hy := hsin z hz
    have hd := ((hasDerivAt_id' z).const_mul h).div_const 2
    refine ((hd.cos.fun_div hd.sin hy.ne').const_mul (-h)).congr_deriv ?_
    rw [scaled, chord_half, ← mul_assoc (cos _) (cos _) _, ← sq, cos_sq']
    field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt hder (outer_int hh hR ht)]
  unfold f
  rw [mul_div_cancel₀ _ hh.ne', cos_pi_div_two, zero_div, mul_zero, zero_sub, neg_mul, neg_neg]
  have he := hdom R (left_mem_Icc.mpr ht)
  have hy := hsin R (left_mem_Icc.mpr ht)
  field_simp
  linarith [cot_bound he.1 he.2]

/-- The hypotheses are intentionally independent of the winding numbers. -/
structure Weights where
  a : ℝ
  b : ℝ
  h : ℝ
  l : ℝ
  ha : 0 < a
  hb : 0 < b
  hs : a + b = 1
  hh : 0 < h
  hh' : h ≤ 1
  hl : |l| ≤ h/2

namespace Weights
variable (r : Weights)

def m := r.a+r.b*r.h^2
def s := √(r.a*r.b)
def T := π/r.h
def d (φ z : ℝ) := r.a*scaled r.h z + r.b*chord (z+φ)
def station (φ z : ℝ) := S r.a r.b (scaled r.h z) (chord (z+φ))
def quad (φ ψ z : ℝ) := H r.a r.b r.m r.l (scaled r.h z) (chord (z+φ)) (chord (r.l*z+ψ))
def shifted (φ ψ z : ℝ) := r.quad φ ψ z + 4*r.m*(r.a-r.b)*r.station φ z
def penalty (φ ψ z : ℝ) := chord (r.l*z+ψ) / (r.d φ z)^2

theorem m_pos : 0 < r.m := by have := r.ha; have := r.hb; unfold m; positivity
theorem m_le : r.m ≤ 1 := by
  have h₁ : r.h^2 ≤ 1 := by nlinarith [r.hh, r.hh']
  unfold m; nlinarith [r.hs, mul_le_mul_of_nonneg_left h₁ r.hb.le]
theorem l_le : |r.l| ≤ 1/2 := by linarith [r.hl, r.hh']
theorem s_pos : 0 < r.s := by have := r.ha; have := r.hb; unfold s; positivity
theorem s_sq : r.s^2 = r.a*r.b := sq_sqrt (mul_pos r.ha r.hb).le
theorem s_le : r.s ≤ 1/2 := by
  nlinarith [r.s_sq, sq_nonneg (r.a-r.b), congrArg (· ^ 2) r.hs]
theorem s_cube : r.s^3/r.a ≤ 1/3 := by
  have ha := r.ha
  have hb := r.hb
  have he : r.s^3/r.a = r.b*r.s := by rw [pow_succ, r.s_sq]; field_simp
  have hsq : (r.b*r.s)^2 ≤ 27/256 := by
    rw [mul_pow, r.s_sq, show r.a = 1-r.b by linarith [r.hs]]
    have hn : 0 ≤ (4*r.b-3)^2*(16*r.b^2+8*r.b+3) := by positivity
    linarith
  rw [he]; nlinarith
theorem T_ge : π ≤ r.T := by
  rw [T, le_div_iff₀ r.hh]; exact mul_le_of_le_one_right pi_pos.le r.hh'
theorem T_pos : 0 < r.T := pi_pos.trans_le r.T_ge
theorem T_ord : -r.T ≤ r.T := neg_le_self r.T_pos.le

theorem d_lower (φ z : ℝ) : r.a * scaled r.h z ≤ r.d φ z :=
  le_add_of_nonneg_right (mul_nonneg r.hb.le (chord_nonneg _))

theorem d_pos {φ : ℝ} (hφ : 0 < φ) (hφ' : φ < 2*π) (z : ℝ) (hz : |z| ≤ r.T) :
    0 < r.d φ z := by
  by_cases he : z = 0
  · subst z
    have hv : 0 < chord φ := by
      rw [chord_half]; have := sin_pos_of_pos_of_lt_pi (half_pos hφ) (by linarith); positivity
    rw [d, zero_add]; exact add_pos_of_nonneg_of_pos
      (mul_nonneg r.ha.le (scaled_nonneg _ _)) (mul_pos r.hb hv)
  · exact (mul_pos r.ha (scaled_pos r.hh hz he)).trans_le (r.d_lower _ _)

theorem continuous_d (φ : ℝ) : Continuous (r.d φ) := by unfold d scaled chord; fun_prop

theorem inside {f : ℝ → ℝ} (hi : IntervalIntegrable f volume (-r.T) r.T) :
    IntervalIntegrable f volume (-π) π := by
  apply hi.mono_set
  rw [uIcc_of_le r.T_ord, uIcc_of_le (neg_le_self pi_pos.le)]
  exact Icc_subset_Icc (neg_le_neg r.T_ge) r.T_ge

/-- Reduce to the central two-π interval when the outer integrand is at most C/u. -/
theorem split_outer {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hi : IntervalIntegrable f volume (-r.T) r.T)
    (ho : ∀ z : ℝ, π ≤ |z| → |z| ≤ r.T → f z ≤ C*(1 / scaled r.h z)) :
    (∫ z in -r.T..r.T, f z) ≤ (∫ z in -π..π, f z) + 4*C/π := by
  have ht := r.T_ge
  have ht' := neg_le_neg ht
  have hm := neg_le_self pi_pos.le
  have h₁ : IntervalIntegrable f volume (-r.T) (-π) := by
    apply hi.mono_set
    rw [uIcc_of_le r.T_ord, uIcc_of_le ht']
    exact Icc_subset_Icc le_rfl (hm.trans ht)
  have h₂ := r.inside hi
  have h₃ : IntervalIntegrable f volume π r.T := by
    apply hi.mono_set
    rw [uIcc_of_le r.T_ord, uIcc_of_le ht]
    exact Icc_subset_Icc (ht'.trans hm) le_rfl
  let g (z : ℝ) := C*(1 / scaled r.h z)
  have hg : IntervalIntegrable g volume π r.T := (outer_int r.hh pi_pos ht).const_mul C
  have hg' : IntervalIntegrable g volume (-r.T) (-π) := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht'
    have hn (z : ℝ) (hz : z ∈ Icc (-r.T) (-π)) : scaled r.h z ≠ 0 := by
      have hn := hz.2.trans_lt (neg_lt_zero.mpr pi_pos)
      exact (scaled_pos r.hh (by rw [abs_of_neg hn]; exact neg_le.mp hz.1) hn.ne).ne'
    apply continuousOn_const.mul
    exact continuousOn_const.div (by unfold scaled chord; fun_prop) hn
  have hneg : (∫ z in -r.T..(-π), g z) = ∫ z in π..r.T, g z := by
    rw [← integral_comp_neg (a := π) (b := r.T)]
    simp [g, scaled, chord]
  have hg₂ : (∫ z in π..r.T, g z) ≤ C*(2/π) := by
    unfold g T; rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hC
    exact (outer_integral r.hh pi_pos ht).trans
      (mul_le_of_le_one_right (by positivity) (by linarith [sq_nonneg (r.h*π)]))
  have hr := integral_mono_on ht h₃ hg (fun z hz => by
    apply ho <;> rw [abs_of_pos (pi_pos.trans_le hz.1)]
    · exact hz.1
    · exact hz.2)
  have hl := integral_mono_on ht' h₁ hg' (fun z hz => by
    apply ho <;> rw [abs_of_neg (hz.2.trans_lt (neg_lt_zero.mpr pi_pos))]
    · exact le_neg.mpr hz.2
    · exact neg_le.mp hz.1)
  rw [← integral_add_adjacent_intervals (h₁.trans h₂) h₃,
      ← integral_add_adjacent_intervals h₁ h₂, show 4*C/π = 2*(C*(2/π)) by ring]
  linarith only [hl, hr, hneg, hg₂]

end Weights
end KimKusner
