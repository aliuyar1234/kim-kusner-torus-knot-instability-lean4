module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith

/-! Two operations for the regularized energy: smooth division in the separation
variable and differentiation of a compact integral in the variation parameter. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a b z : ℝ} {x : X} {f : X → ℝ → ℝ}

omit [NormedSpace ℝ X] in
private lemma tube {s : Set (X × ℝ)} (hs : IsOpen s) (h : ∀ t ∈ Icc a b, (x,t) ∈ s) :
    ∃ u, IsOpen u ∧ x ∈ u ∧ u ×ˢ Icc a b ⊆ s := by
  obtain ⟨u,v,hu,_,hx,hv,he⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    isCompact_Icc hs (show {x} ×ˢ Icc a b ⊆ s by
      rintro ⟨y,t⟩ ⟨hy,ht⟩; change y = x at hy; subst y; exact h t ht)
  exact ⟨u,hu,hx rfl,(prod_mono_right hv).trans he⟩

private lemma smooth_tube {n : ℕ∞ω} (hn : n ≠ ∞)
    (h : ∀ t ∈ Icc a b, ContDiffAt ℝ n f.uncurry (x,t)) :
    ∃ u, IsOpen u ∧ x ∈ u ∧ ∀ y ∈ u ×ˢ Icc a b, ContDiffAt ℝ n f.uncurry y := by
  exact tube (s := {y | ContDiffAt ℝ n f.uncurry y})
    (isOpen_iff_mem_nhds.mpr fun _ hy => ContDiffAt.eventually hy hn) h

theorem smooth_integral (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ f.uncurry (x,t)) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in a..b, f y t) x := by
  refine contDiffAt_infty.mpr fun n => ?_
  obtain ⟨u,hu,hx,hf⟩ := smooth_tube (n := n) (by simp)
    (fun t ht => contDiffAt_infty.mp (h t ht) n)
  have h' : ContDiffOn ℝ (n:ℕ∞ω) f.uncurry (u ×ˢ Icc a b) :=
    fun y hy => (hf y hy).contDiffWithinAt
  simp_rw [integral_of_le hab]
  exact (h'.parametric_integral (n := (n:ℕ∞)) hu isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne).contDiffAt (hu.mem_nhds hx)

private lemma smooth_d {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Y → ℝ → ℝ} {p : Y → ℝ} {y : Y} (hp : ContDiffAt ℝ ∞ p y)
    (h : ContDiffAt ℝ ∞ g.uncurry (y,p y)) :
    ContDiffAt ℝ ∞ (fun w => deriv (g w) (p w)) y :=
  (h.fderiv hp (by simp)).clm_apply contDiffAt_const

/-- The parameter-dependent divided difference is smooth also when the endpoints coincide. -/
lemma smooth_dslope (hz : ContDiffAt ℝ ∞ f.uncurry (x,z))
    (h₀ : ContDiffAt ℝ ∞ f.uncurry (x,0)) :
    ContDiffAt ℝ ∞ (fun y : X × ℝ => dslope (f y.1) 0 y.2) (x,z) := by
  by_cases hn : z = 0
  · subst z
    let g (y : X × ℝ) (t : ℝ) := deriv (f y.1) (y.2*t)
    have hg (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ g.uncurry ((x,0),t) := by
      apply smooth_d (g := fun w : (X × ℝ) × ℝ => f w.1.1)
        (p := fun w => w.1.2*w.2) (by fun_prop)
      exact ContDiffAt.fun_comp (f := fun w : ((X × ℝ) × ℝ) × ℝ => (w.1.1.1,w.2))
        (g := f.uncurry) _ (by simpa using hz) (by fun_prop)
    apply (smooth_integral zero_le_one hg).congr_of_eventuallyEq
    let s := {y : (X × ℝ) × ℝ | ContDiffAt ℝ 1 f.uncurry (y.1.1,y.1.2*y.2)}
    have ho : IsOpen s := IsOpen.preimage (f := fun y : (X × ℝ) × ℝ => (y.1.1,y.1.2*y.2))
      (by fun_prop) (isOpen_iff_mem_nhds.mpr fun _ hy =>
        ContDiffAt.eventually (n := 1) hy (by simp))
    obtain ⟨u,hu,hx,hs⟩ := tube ho (x := (x,0)) (a := 0) (b := 1)
      (fun _ _ => by simpa [s] using hz.of_le (show (1:ℕ∞ω) ≤ ∞ by simp))
    filter_upwards [hu.mem_nhds hx] with y hy
    by_cases h : y.2 = 0
    · simp [g, h, intervalIntegral.integral_const]
    have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : ContDiffAt ℝ 1 (f y.1) (y.2*t) := by
      rw [uIcc_of_le zero_le_one] at ht
      have h' : ContDiffAt ℝ 1 f.uncurry (y.1,y.2*t) := hs (show (y,t) ∈ _ from ⟨hy,ht⟩)
      exact h'.fun_comp (f := fun w => (y.1,w)) _ (by fun_prop)
    have hi : IntervalIntegrable (g y) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      exact (((hd t ht).derivWithin (m := 0) (by simp)).continuousAt.comp
        (f := fun w => y.2*w) (by fun_prop)).continuousWithinAt
    have hder (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun w => f y.1 (y.2*w)) (y.2 * g y t) t := by
      refine ((hd t ht).differentiableAt one_ne_zero).hasDerivAt.comp t
        ((hasDerivAt_id' t).const_mul y.2) |>.congr_deriv ?_
      unfold g; ring
    have he := integral_eq_sub_of_hasDerivAt hder (hi.const_mul y.2)
    rw [intervalIntegral.integral_const_mul, mul_one, mul_zero] at he
    rw [dslope_of_ne _ h, slope_def_field, sub_zero, ← he, mul_div_cancel_left₀ _ h]
  · have hc : ContDiffAt ℝ ∞ (fun y : X × ℝ => f y.1 0) (x,z) :=
      h₀.fun_comp (f := fun y : X × ℝ => (y.1,0)) (x,z) (by fun_prop)
    apply ((hz.sub hc).div contDiffAt_snd hn).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually_ne (x := (x,z)) hn] with y hy
    rw [dslope_of_ne _ hy, slope_def_field, sub_zero]; rfl

def remove (f : ℝ → ℝ) := dslope (dslope f 0) 0

theorem smooth_remove (hz : ContDiffAt ℝ ∞ f.uncurry (x,z))
    (h₀ : ContDiffAt ℝ ∞ f.uncurry (x,0)) :
    ContDiffAt ℝ ∞ (fun y : X × ℝ => remove (f y.1) y.2) (x,z) :=
  smooth_dslope (f := fun y => dslope (f y) 0) (smooth_dslope hz h₀) (smooth_dslope h₀ h₀)

theorem remove_eq {g : ℝ → ℝ} (h : Function.Even g) (hn : z ≠ 0) :
    remove g z = (g z-g 0)/z^2 := by
  have he := deriv_comp_neg g 0
  rw [show (fun x => g (-x)) = g from funext h, neg_zero] at he
  have hd : deriv g 0 = 0 := by linarith
  rw [remove, dslope_of_ne _ hn, slope_def_field, dslope_same, hd, dslope_of_ne _ hn,
    slope_def_field]; ring

variable {F : ℝ → ℝ → ℝ} {e : ℝ}

private lemma deriv_integral (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F.uncurry (e,t)) :
    deriv (fun y => ∫ t in a..b, F y t) e = ∫ t in a..b, deriv (fun y => F y t) e := by
  obtain ⟨u,hu,he,hf⟩ := smooth_tube (by simp) h
  have h' : ContDiffOn ℝ 1 F.uncurry (u ×ˢ Icc a b) := fun y hy => (hf y hy).contDiffWithinAt
  have hi : IntegrableOn (fun t => fderiv ℝ (fun y => F y t) e) (Ioc a b) volume := by
    have hc := (h'.fderiv_left hu (n := 0)).continuousOn
    have hc' : ContinuousOn (fun t => fderiv ℝ (fun y => F y t) e) (Icc a b) :=
      hc.comp (f := fun t => (e,t)) (by fun_prop) (fun _ ht => ⟨he,ht⟩)
    exact hc'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (hu.mem_nhds he)
    isCompact_Icc measure_Ioc_lt_top.ne Ioc_subset_Icc_self h'
  simp_rw [integral_of_le hab]
  rw [hd.hasDerivAt.deriv, ContinuousLinearMap.integral_apply hi]; rfl

/-- Exchange the first two derivatives with a compact integral, locally at ε = 0. -/
theorem derivatives (hab : a ≤ b) (h : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ F.uncurry (0,t)) :
    deriv (fun e => ∫ t in a..b, F e t) 0 = (∫ t in a..b, deriv (fun e => F e t) 0) ∧
    deriv (deriv (fun e => ∫ t in a..b, F e t)) 0 =
      ∫ t in a..b, deriv (deriv (fun e => F e t)) 0 := by
  let D (y t : ℝ) := deriv (fun e => F e t) y
  have hd (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ ∞ D.uncurry (0,t) := by
    apply smooth_d (g := fun w : ℝ × ℝ => fun e => F e w.2) (p := Prod.fst) (by fun_prop)
    exact (h t ht).fun_comp (f := fun w : (ℝ × ℝ) × ℝ => (w.2,w.1.2)) ((0,t),0) (by fun_prop)
  obtain ⟨u,hu,hx,hf⟩ := smooth_tube (n := 1) (by simp) (fun t ht => (h t ht).of_le (by simp))
  have he : deriv (fun e => ∫ t in a..b, F e t) =ᶠ[𝓝 0] fun e => ∫ t in a..b, D e t := by
    filter_upwards [hu.mem_nhds hx] with e he
    exact deriv_integral hab (fun t ht => hf (e,t) ⟨he,ht⟩)
  exact ⟨he.eq_of_nhds,he.deriv_eq.trans (deriv_integral hab (fun t ht => (hd t ht).of_le (by simp)))⟩

end KimKusner
