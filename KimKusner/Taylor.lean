module

public import KimKusner.Variation

/-! Scalar Taylor coefficients at ε = 0. The last entry multiplies ε², not ε²/2. -/

@[expose] public noncomputable section
namespace KimKusner.Path
open Real Filter Topology
open scoped ContDiff

structure Taylor (f : ℝ → ℝ) (a b c : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f 0
  value : f 0 = a
  first : HasDerivAt f b 0
  second : HasDerivAt (deriv f) (2*c) 0

namespace Taylor
variable {f g : ℝ → ℝ} {a b c x y z : ℝ}

theorem coeff (h : Taylor f a b c) (ha : a = x) (hb : b = y) (hc : c = z) : Taylor f x y z :=
  ha ▸ hb ▸ hc ▸ h

private theorem local_diff (h : Taylor f a b c) : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f t :=
  (h.smooth.eventually (by simp)).mono fun _ ht => ht.differentiableAt (by norm_num)

private theorem exists_coeff (h : ContDiffAt ℝ 2 f 0) : ∃ b c, Taylor f (f 0) b c := by
  refine ⟨deriv f 0, deriv (deriv f) 0/2,h,rfl,(h.differentiableAt (by norm_num)).hasDerivAt,?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact ((h.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt

private theorem unique (h : Taylor f a b c) (j : Taylor g x y z) (he : f =ᶠ[𝓝 0] g) :
    b = y ∧ c = z := by
  have h₁ := he.deriv_eq
  have h₂ := he.deriv.deriv_eq
  rw [h.first.deriv, j.first.deriv] at h₁
  rw [h.second.deriv, j.second.deriv] at h₂
  exact ⟨h₁,by linarith⟩

theorem add (h : Taylor f a b c) (j : Taylor g x y z) :
    Taylor (fun t => f t + g t) (a+x) (b+y) (c+z) := by
  refine ⟨h.smooth.add j.smooth, by rw [h.value, j.value], h.first.fun_add j.first, ?_⟩
  rw [mul_add]
  apply (h.second.fun_add j.second).congr_of_eventuallyEq
  filter_upwards [h.local_diff, j.local_diff] with t ht jt using deriv_add ht jt

theorem mul (h : Taylor f a b c) (j : Taylor g x y z) :
    Taylor (fun t => f t * g t) (a*x) (b*x+a*y) (c*x+b*y+a*z) := by
  refine ⟨h.smooth.mul j.smooth, by rw [h.value, j.value], ?_, ?_⟩
  · simpa only [h.value,j.value] using h.first.fun_mul j.first
  · have h₂ := (h.second.fun_mul j.first).fun_add (h.first.fun_mul j.second)
    rw [h.value, j.value, h.first.deriv, j.first.deriv] at h₂
    apply (h₂.congr_deriv (show _ = 2*(c*x+b*y+a*z) by ring)).congr_of_eventuallyEq
    filter_upwards [h.local_diff, j.local_diff] with t ht jt using deriv_mul ht jt

theorem sq (h : Taylor f a b c) : Taylor (fun t => (f t)^2) (a^2) (2*a*b) (2*a*c+b^2) := by
  simp only [_root_.sq]
  exact (h.mul h).coeff rfl (by ring) (by ring)

theorem root (h : Taylor f a b c) (ha : 0 < a) :
    Taylor (fun t => √(f t)) (√a) (b/(2*√a)) ((c-(b/(2*√a))^2)/(2*√a)) := by
  have hp : 0 < f 0 := h.value.symm ▸ ha
  obtain ⟨u,v,H⟩ := exists_coeff (h.smooth.sqrt hp.ne')
  rw [h.value] at H
  have he : (fun t => √(f t)^2) =ᶠ[𝓝 0] f := by
    filter_upwards [h.first.continuousAt.eventually (lt_mem_nhds hp)] with t ht using sq_sqrt ht.le
  obtain ⟨h₁,h₂⟩ := H.sq.unique h he
  have hu : u = b/(2*√a) := by rw [← h₁, mul_div_cancel_left₀ _ (by positivity)]
  refine H.coeff rfl hu ?_
  rw [← hu, eq_div_iff (by positivity)]; linarith

theorem div (h : Taylor f a b c) (j : Taylor g x y z) (hx : 0 < x) :
    Taylor (fun t => f t / g t) (a/x) ((b-(a/x)*y)/x)
      ((c-((b-(a/x)*y)/x)*y-(a/x)*z)/x) := by
  have hp : 0 < g 0 := j.value.symm ▸ hx
  obtain ⟨u,v,H⟩ := exists_coeff (h.smooth.fun_div j.smooth hp.ne')
  rw [h.value,j.value] at H
  have he : (fun t => f t/g t*g t) =ᶠ[𝓝 0] f := by
    filter_upwards [j.first.continuousAt.eventually_ne hp.ne'] with t ht using div_mul_cancel₀ _ ht
  obtain ⟨h₁,h₂⟩ := (H.mul j).unique h he
  have hu : u = (b-a/x*y)/x := by rw [eq_div_iff hx.ne']; linarith
  refine H.coeff rfl hu ?_
  rw [← hu, eq_div_iff hx.ne']; linarith

theorem const (a : ℝ) : Taylor (fun _ => a) a 0 0 := by
  refine ⟨contDiffAt_const, rfl, hasDerivAt_const _ _, ?_⟩
  rw [show deriv (fun _ : ℝ => a) = fun _ => 0 from funext fun _ => deriv_const _ _, mul_zero]
  exact hasDerivAt_const _ _

theorem line (b : ℝ) : Taylor (fun t => t*b) 0 b 0 := by
  have hd (t : ℝ) : HasDerivAt (fun x => x*b) b t := by simpa using (hasDerivAt_id' t).mul_const b
  refine ⟨by fun_prop, zero_mul _, hd 0, ?_⟩
  rw [show deriv (fun x => x*b) = fun _ => b from funext fun t => (hd t).deriv, mul_zero]
  exact hasDerivAt_const _ _

theorem cosine (a b : ℝ) : Taylor (fun t => cos (a+t*b)) (cos a) (-sin a*b) (-cos a*b^2/2) := by
  have hd (t : ℝ) : HasDerivAt (fun x => a+x*b) b t := by
    simpa using ((hasDerivAt_id' t).mul_const b).const_add a
  refine ⟨by fun_prop, by simp, by simpa using (hd 0).cos, ?_⟩
  rw [show deriv (fun x => cos (a+x*b)) = fun t => -sin (a+t*b)*b from funext fun t =>
    (hd t).cos.deriv]
  apply ((hd 0).sin.neg.mul_const b).congr_deriv; simp; ring

theorem sine (a b : ℝ) : Taylor (fun t => sin (a+t*b)) (sin a) (cos a*b) (-sin a*b^2/2) := by
  have hd (t : ℝ) : HasDerivAt (fun x => a+x*b) b t := by
    simpa using ((hasDerivAt_id' t).mul_const b).const_add a
  refine ⟨by fun_prop, by simp, by simpa using (hd 0).sin, ?_⟩
  rw [show deriv (fun x => sin (a+x*b)) = fun t => cos (a+t*b)*b from funext fun t =>
    (hd t).sin.deriv]
  apply ((hd 0).cos.mul_const b).congr_deriv; simp; ring

end Taylor
end KimKusner.Path
