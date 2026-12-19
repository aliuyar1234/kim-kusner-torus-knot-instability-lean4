module

public import KimKusner.OffCenter

/-! Contribution of the five-width window about the nearest approach of two strands. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set MeasureTheory intervalIntegral

private def bump (A B y : ℝ) := (2-(A*y-B)^2/2)/(1+y^2)^2

private theorem bump_int (A B : ℝ) : IntervalIntegrable (bump A B) volume (-5) 5 := by
  apply Continuous.intervalIntegrable
  unfold bump; fun_prop (disch := intro; positivity)

private theorem bump_integral (A B : ℝ) :
    (∫ y in (-5 : ℝ)..5, bump A B y) =
      (2-B^2/2)*(arctan 5+5/26) - A^2/2*(arctan 5-5/26) := by
  let c := 2-B^2/2-A^2/2
  let d := 2-B^2/2+A^2/2
  let F (y : ℝ) := (c*arctan y + (d*y-A*B)/(1+y^2))/2
  have hder (y : ℝ) (_ : y ∈ uIcc (-5 : ℝ) 5) : HasDerivAt F (bump A B y) y := by
    have hnum := ((hasDerivAt_id' y).const_mul d).sub_const (A*B)
    have hden := (hasDerivAt_pow 2 y).const_add 1
    have hn : 1+y^2 ≠ 0 := by positivity
    refine ((((hasDerivAt_arctan y).const_mul c).fun_add
      (hnum.fun_div hden hn)).div_const 2).congr_deriv ?_
    unfold bump c d; norm_num; field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt hder (bump_int A B)]
  unfold F c d; rw [arctan_neg]; ring

private theorem bump_lower {A B : ℝ} (hA : |A| ≤ π/20) (hB : |B| ≤ π/5) :
    88/1000*π^3 < ∫ y in (-5 : ℝ)..5, bump A B y := by
  rw [bump_integral]
  have hp : π^2 < 10 := by nlinarith [pi_pos, pi_lt_d2]
  have ha : A^2 ≤ 1/40 := by nlinarith [sq_le_sq.mpr (hA.trans (le_abs_self _))]
  have hb : B^2 ≤ 2/5 := by nlinarith [sq_le_sq.mpr (hB.trans (le_abs_self _))]
  have hl : π/2-1/130 ≤ arctan 5+5/26 := by
    have h := arctan_le_self (by norm_num : (0 : ℝ) ≤ 5⁻¹)
    rw [arctan_inv_of_pos (by norm_num : (0 : ℝ) < 5)] at h
    linarith
  have h₁ := mul_le_mul (show 9/5 ≤ 2-B^2/2 by linarith) hl
    (by linarith [pi_gt_three]) (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (show arctan 5-5/26 ≤ π/2 by
    linarith [arctan_lt_pi_div_two 5]) (show 0 ≤ A^2/2 by positivity)
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right ha pi_pos.le,
    mul_lt_mul_of_pos_right hp pi_pos, pi_gt_three]

namespace Weights
variable (r : Weights) {χ ψ : ℝ}

private lemma window_den (χ y : ℝ) :
    r.d χ (r.s*χ*y-r.b*χ) ≤ (r.s*χ)^2/2*(1+y^2) := by
  let z := r.s*χ*y-r.b*χ
  have h := add_le_add (mul_le_mul_of_nonneg_left (scaled_sq r.hh z) r.ha.le)
    (mul_le_mul_of_nonneg_left (chord_sq (z+χ)) r.hb.le)
  apply h.trans
  have he : r.a*z^2+r.b*(z+χ)^2 = (z+r.b*χ)^2+r.a*r.b*χ^2 := by
    linear_combination (z^2-r.b*χ^2)*r.hs
  rw [show z+r.b*χ = r.s*χ*y by unfold z; ring, ← r.s_sq] at he
  linarith

private lemma point_lower (y : ℝ) (hd : 0 < r.d χ (r.s*χ*y-r.b*χ)) :
    bump (r.l*(r.s*χ)) (π-ψ+r.l*r.b*χ) y ≤
      (r.s*χ)^4/4*r.penalty χ ψ (r.s*χ*y-r.b*χ) := by
  let z := r.s*χ*y-r.b*χ
  let v := r.l*(r.s*χ)*y-(π-ψ+r.l*r.b*χ)
  have hw : 2-v^2/2 ≤ chord (r.l*z+ψ) := by
    rw [chord, show r.l*z+ψ = v+π by unfold z v; ring, cos_add_pi]
    linarith [one_sub_sq_div_two_le_cos (x := v)]
  apply (div_le_div_of_nonneg_right hw (sq_nonneg (1+y^2))).trans
  change _ ≤ (r.s*χ)^4/4*(chord (r.l*z+ψ) / (r.d χ z)^2)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (pow_pos hd 2)]
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le (r.window_den χ y) 2)
    (chord_nonneg (r.l*z+ψ))
  unfold z at *; linarith only [h]

theorem penalty_nonneg (φ ψ z : ℝ) : 0 ≤ r.penalty φ ψ z :=
  div_nonneg (chord_nonneg _) (sq_nonneg _)

/-- This bound is for a single sector. Reflection will give a second copy. -/
theorem window (hχ : 0 < χ) (hχ' : χ ≤ π/5) (hψ : |π-ψ| ≤ χ/2) :
    88/1000*π^3 < (r.s*χ)^3/4*(∫ z in -r.T..r.T, r.penalty χ ψ z) := by
  let σ := r.s*χ
  let A := r.l*σ
  let B := π-ψ+r.l*r.b*χ
  have hb := r.hb
  have hb' : r.b ≤ 1 := by linarith [r.ha, r.hs]
  have hσ : 0 < σ := mul_pos r.s_pos hχ
  have hσ' : σ ≤ π/10 := by
    have he := mul_le_mul r.s_le hχ' hχ.le (by norm_num)
    unfold σ; linarith
  have hχ₂ : χ < 2*π := by linarith [pi_pos]
  have ha : |A| ≤ π/20 := by
    rw [show A = r.l*σ from rfl, abs_mul, abs_of_pos hσ]
    linarith [mul_le_mul r.l_le hσ' hσ.le (by norm_num)]
  have hc : |B| ≤ π/5 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos hχ]
    have h₁ : |r.l| * r.b ≤ 1/2 := (mul_le_of_le_one_right (abs_nonneg _) hb').trans r.l_le
    linarith [mul_le_mul_of_nonneg_right h₁ hχ.le]
  have hdom (y : ℝ) (hy : y ∈ Icc (-5 : ℝ) 5) : |σ*y-r.b*χ| ≤ r.T := by
    apply (abs_sub _ _).trans
    rw [abs_mul σ y, abs_mul r.b χ, abs_of_pos hσ, abs_of_pos hb, abs_of_pos hχ]
    have h₁ := mul_le_mul hσ' (abs_le.mpr hy) (abs_nonneg _) (by positivity)
    linarith [mul_le_of_le_one_left hχ.le hb', r.T_ge]
  have hd (y : ℝ) (hy : y ∈ Icc (-5 : ℝ) 5) := r.d_pos hχ hχ₂ _ (hdom y hy)
  have hi : IntervalIntegrable (fun y => r.penalty χ ψ (σ*y-r.b*χ)) volume (-5 : ℝ) 5 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    have hden : Continuous (fun y => r.d χ (σ*y-r.b*χ)) := (r.continuous_d χ).comp (by fun_prop)
    exact ContinuousOn.div (by unfold chord; fun_prop) (hden.pow 2).continuousOn
      (fun y hy => pow_ne_zero 2 (hd y hy).ne')
  have hj := integral_mono_on (by norm_num : (-5 : ℝ) ≤ 5) (bump_int A B)
    (hi.const_mul (σ^4/4)) (fun y hy => r.point_lower y (hd y hy))
  have hi' := (r.off_int hχ hχ₂ ψ).2.2
  have hm := integral_mono_interval
    (abs_le.mp (hdom (-5) (by constructor <;> norm_num))).1
    (by linarith : σ*(-5)-r.b*χ ≤ σ*5-r.b*χ)
    (abs_le.mp (hdom 5 (by constructor <;> norm_num))).2
    (ae_of_all _ (r.penalty_nonneg χ ψ)) hi'
  rw [← smul_integral_comp_mul_sub (r.penalty χ ψ) σ (r.b*χ), smul_eq_mul] at hm
  rw [intervalIntegral.integral_const_mul] at hj
  refine (bump_lower ha hc).trans_le (hj.trans ?_)
  rw [show σ^4/4 = σ^3/4*σ by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end Weights
end KimKusner
