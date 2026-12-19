module

public import KimKusner.Arc
public import KimKusner.Geometry
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Prod

/-! For every smooth knot, identify the original ordered-pair energy with the
circle-subtracted midpoint formula. No principal values are used. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

def speed (γ : ℝ → Space) (x : ℝ) := ‖deriv γ x‖

/-- Length of the shorter of the arcs from x to x + θ, for -π ≤ θ ≤ π. -/
def intrinsic (γ : ℝ → Space) (x θ : ℝ) := Arc.shorter (fun u => speed γ (x+u)) θ

/-- Kim and Kusner's definition, using y = x + θ as the second point on the circle. -/
def energy (γ : ℝ → Space) := ∫ x in -π..π, ∫ θ in -π..π,
  (1/‖γ (x+θ)-γ x‖^2 - 1/(intrinsic γ x θ)^2)*speed γ x*speed γ (x+θ)

theorem partial_smooth {F : ℝ → ℝ → Space} (h : ContDiff ℝ ∞ F.uncurry) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => deriv (F z.1) z.2) := by
  have hd : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.2) :=
    h.comp (f := fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2)) (by fun_prop)
  exact (ContDiff.fderiv (f := fun z : ℝ × ℝ => F z.1) hd contDiff_snd (by simp)).clm_apply
    contDiff_const

namespace Regularization

variable {γ : ℝ → Space} {x t θ : ℝ} {F : ℝ → ℝ → Space}

private lemma speed_smooth (h : Knot γ) : ContDiff ℝ ∞ (speed γ) :=
  (contDiff_infty_iff_deriv.mp h.1).2.norm ℝ (fun t => (h.2.2.1 t).2)

private lemma speed_periodic (h : Knot γ) : Function.Periodic (speed γ) (2*π) := by
  intro t
  rw [speed, ← deriv_comp_add_const, show (fun x => γ (x+2*π)) = γ from funext h.2.1]; rfl

private lemma integral_translate {f : ℝ → ℝ} (h : Function.Periodic f (2*π)) (x : ℝ) :
    (∫ y in -π..π, f (y+x)) = ∫ y in -π..π, f y := by
  rw [integral_comp_add_right]
  simpa only [show -π+x+2*π = π+x by ring, show -π+2*π = π by ring] using
    h.intervalIntegral_add_eq (-π+x) (-π)

def diff (γ : ℝ → Space) (t θ : ℝ) := γ (t+θ/2)-γ (t-θ/2)
def sec (γ : ℝ → Space) (t : ℝ) := dslope (diff γ t) 0

private lemma sec_zero (h : ContDiff ℝ ∞ γ) (t : ℝ) : sec γ t 0 = deriv γ t := by
  have hd (u : ℝ) := ((contDiff_infty_iff_deriv.mp h).1 u).hasDerivAt
  have hy := (hasDerivAt_id' (0:ℝ)).div_const 2
  have he := ((hd _).scomp (0:ℝ) (hy.const_add t)).fun_sub ((hd _).scomp (0:ℝ) (hy.const_sub t))
  rw [sec,dslope_same]
  refine he.deriv.trans ?_
  simp only [zero_div,add_zero,sub_zero,← sub_smul,show (1:ℝ)/2- -(1/2) = 1 by ring, one_smul]

private lemma sec_sq (γ : ℝ → Space) (t θ : ℝ) : θ^2*‖sec γ t θ‖^2 = ‖diff γ t θ‖^2 := by
  have he := sub_smul_dslope_of_zero (f := diff γ t) (a := 0) (by simp [diff]) θ
  rw [sub_zero] at he
  rw [← he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; rfl

private lemma family_sec (h : ContDiff ℝ ∞ F.uncurry) :
    ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => sec (F y.1.1) y.1.2 y.2) := by
  have hf : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => diff (F y.1.1) y.1.2 y.2) :=
    (h.comp (f := fun y : (ℝ × ℝ) × ℝ => (y.1.1,y.1.2+y.2/2)) (by fun_prop)).sub
    (h.comp (f := fun y : (ℝ × ℝ) × ℝ => (y.1.1,y.1.2-y.2/2)) (by fun_prop))
  apply contDiff_euclidean.mpr
  intro i
  let f : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i
  let g (u : ℝ × ℝ) (v : ℝ) := f (diff (F u.1) u.2 v)
  have hg : ContDiff ℝ ∞ g.uncurry := f.contDiff.comp hf
  have he (z : (ℝ × ℝ) × ℝ) : (sec (F z.1.1) z.1.2 z.2).ofLp i = dslope (g z.1) 0 z.2 := by
    apply (f.dslope_comp (diff (F z.1.1) z.1.2) 0 z.2 ?_).symm
    intro _
    exact (hf.comp (f := fun y => (z.1,y)) (by fun_prop)).differentiable (by simp) 0
  simp_rw [he]
  exact contDiff_iff_contDiffAt.mpr fun _ => smooth_dslope hg.contDiffAt hg.contDiffAt

private lemma const_family (h : Knot γ) : ContDiff ℝ ∞ (Function.uncurry (fun _ : ℝ => γ)) :=
  h.1.comp contDiff_snd

def num (γ : ℝ → Space) (t θ : ℝ) :=
  speed γ (t+θ/2)*speed γ (t-θ/2)/‖sec γ t θ‖^2 - 1/sinc (θ/2)^2

private lemma scaled_sinc (θ : ℝ) : θ^2*sinc (θ/2)^2 = 2*chord θ := by
  by_cases hn : θ = 0
  · simp [hn,chord]
  rw [chord_half,sinc_of_ne_zero (by positivity : θ/2 ≠ 0)]; field_simp

private lemma sec_ne (h : Knot γ) (ht : |θ| ≤ π) (t : ℝ) : ‖sec γ t θ‖^2 ≠ 0 := by
  by_cases hn : θ = 0
  · rw [hn,sec_zero h.1]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr (h.2.2.1 t).2)
  apply right_ne_zero_of_mul (a := θ^2)
  rw [sec_sq]
  refine pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun he => ?_))
  have hx := h.2.2.2 _ _ he
  rw [show t+θ/2-(t-θ/2) = θ by ring] at hx
  exact (chord_pos ht hn).ne' (sub_eq_zero.mpr ((cos_eq_one_iff θ).mpr hx).symm)

/-- The extended divided difference stays nonzero on a compact fundamental domain. -/
theorem near_knots (hs : ContDiff ℝ ∞ F.uncurry) (h₀ : Knot (F 0))
    (hp : ∀ e, Function.Periodic (F e) (2*π)) (hu : ∀ e t, ‖F e t‖ = 1) :
    ∀ᶠ e in 𝓝 0, Knot (F e) := by
  let S := {y : ℝ × ℝ × ℝ | ‖sec (F y.1) y.2.1 y.2.2‖^2 ≠ 0}
  have ho : IsOpen S := isOpen_ne_fun (((family_sec hs).continuous.comp
    (f := fun y : ℝ × ℝ × ℝ => ((y.1,y.2.1),y.2.2)) (by fun_prop)).norm.pow 2) continuous_const
  obtain ⟨u,v,hou,_,hu₀,hv,hsub⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    ((isCompact_Icc (a := -π) (b := π)).prod (isCompact_Icc (a := -π) (b := π))) ho (by
      rintro ⟨e,t,θ⟩ ⟨he,_,ht⟩; change e = 0 at he; subst e; exact sec_ne h₀ (abs_le.mpr ht) t)
  filter_upwards [hou.mem_nhds (hu₀ rfl)] with e he
  have hn (t θ : ℝ) (hθ : θ ∈ Icc (-π) π) : ‖sec (F e) t θ‖^2 ≠ 0 := by
    have hper : Function.Periodic (sec (F e)) (2*π) := by
      intro t
      have heq : diff (F e) (t+2*π) = diff (F e) t := by
        funext z; rw [diff,diff,show t+2*π+z/2 = t+z/2+2*π by ring,
          show t+2*π-z/2 = t-z/2+2*π by ring,hp e _,hp e _]
      rw [sec,sec,heq]
    obtain ⟨x,hx,hx'⟩ := hper.exists_mem_Ioc two_pi_pos t (-π)
    rw [show -π+2*π = π by ring] at hx
    rw [hx']; exact @hsub (e,x,θ) ⟨he,hv ⟨Ioc_subset_Icc_self hx,hθ⟩⟩
  have hf : ContDiff ℝ ∞ (F e) := hs.comp (f := fun t => (e,t)) (by fun_prop)
  refine ⟨hf,hp e,?_,?_⟩
  · intro t; refine ⟨hu e t,fun h => ?_⟩
    exact hn t 0 (abs_le.mp (by simp [pi_pos.le])) (by rw [sec_zero hf,h]; simp)
  · intro x y hxy
    obtain ⟨n,hθ,_⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos (x-y) (-π)
    rw [show -π+2*π = π by ring,zsmul_eq_mul] at hθ
    let θ := x-y-n*(2*π)
    have hz : diff (F e) (y+θ/2) θ = 0 := by
      rw [diff,add_sub_cancel_right,show y+θ/2+θ/2 = x-n*(2*π) by unfold θ; ring,
        (hp e).int_mul n |>.sub_eq x, hxy,sub_self]
    have h := sec_sq (F e) (y+θ/2) θ
    rw [hz,norm_zero,zero_pow (by decide)] at h
    have hz' : θ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_right
      (hn _ _ (Ioc_subset_Icc_self hθ)))
    exact ⟨n,(sub_eq_zero.mp hz').symm⟩

theorem chord_floor (h : Knot γ) : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Icc (-π) π, ∀ θ ∈ Icc (-π) π,
    m*|θ| ≤ dist (γ (x+θ)) (γ x) := by
  let f (y : ℝ × ℝ) := ‖sec γ (y.1+y.2/2) y.2‖
  have hf : Continuous f := ((family_sec (const_family h)).continuous.comp
    (f := fun y : ℝ × ℝ => (((0:ℝ),y.1+y.2/2),y.2)) (by fun_prop)).norm
  have hπ : (0:ℝ) ∈ Icc (-π) π := ⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩
  obtain ⟨y,hy,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(0,0),hπ,hπ⟩ hf.continuousOn
  have hn : 0 < f y := lt_of_le_of_ne (norm_nonneg _) (fun he =>
    sec_ne h (abs_le.mpr hy.2) (y.1+y.2/2) (by change f y ^ 2 = 0; rw [← he,sq,zero_mul]))
  refine ⟨f y,hn,fun x hx θ ht => ?_⟩
  apply (mul_le_mul_of_nonneg_right (hm (show (x,θ) ∈ _ from ⟨hx,ht⟩)) (abs_nonneg θ)).trans
  apply le_of_eq
  rw [← sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) dist_nonneg,
    mul_comm,mul_pow,sq_abs,dist_eq_norm]
  simpa only [diff,show x+θ/2+θ/2 = x+θ by ring,add_sub_cancel_right] using sec_sq γ (x+θ/2) θ

private lemma smooth_num (hs : ContDiff ℝ ∞ F.uncurry) (h : Knot (F 0)) (ht : |θ| ≤ π) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => num (F y.1.1) y.1.2 y.2) ((0,t),θ) := by
  have hu := sec_ne h ht t
  have hv : sinc (θ/2)^2 ≠ 0 := by
    by_cases hn : θ = 0
    · simp [hn]
    exact right_ne_zero_of_mul ((scaled_sinc θ).trans_ne (mul_ne_zero two_ne_zero (chord_pos ht hn).ne'))
  have hd (x : ℝ) : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => speed (F z.1) z.2) (0,x) :=
    (partial_smooth hs).contDiffAt.norm ℝ (h.2.2.1 x).2
  apply ContDiffAt.sub
  · refine ContDiffAt.fun_div ?_ ((family_sec hs).contDiffAt.norm_sq ℝ) hu
    exact ((hd (t+θ/2)).fun_comp (f := fun y : (ℝ × ℝ) × ℝ => (y.1.1,y.1.2+y.2/2))
      ((0,t),θ) (by fun_prop)).mul ((hd (t-θ/2)).fun_comp
      (f := fun y : (ℝ × ℝ) × ℝ => (y.1.1,y.1.2-y.2/2)) ((0,t),θ) (by fun_prop))
  · exact ContDiffAt.fun_div contDiffAt_const (by fun_prop) hv

private def raw (γ : ℝ → Space) (θ t : ℝ) :=
  speed γ (t+θ/2)*speed γ (t-θ/2)/‖diff γ t θ‖^2 - 1/(2*chord θ)

private def regular (γ : ℝ → Space) (x θ : ℝ) := remove (num γ (x+θ/2)) θ

private lemma regular_eq (h : Knot γ) (hn : θ ≠ 0) (x : ℝ) :
    regular γ x θ = raw γ θ (x+θ/2) := by
  have he (t : ℝ) : Function.Even (num γ t) := by
    intro z
    by_cases hz : z = 0
    · rw [hz,neg_zero]
    have h₁ : ‖sec γ t (-z)‖^2 = ‖sec γ t z‖^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hz)
      rw [sec_sq, ← neg_sq, sec_sq]
      simp only [diff,neg_div,sub_neg_eq_add,← sub_eq_add_neg,norm_sub_rev (γ (t-z/2))]
    rw [num, num, h₁, neg_div, sinc_neg,sub_neg_eq_add, ← sub_eq_add_neg,mul_comm]
  have h₀ (t : ℝ) : num γ t 0 = 0 := by
    rw [num,sec_zero h.1]
    simp [speed,← sq, norm_ne_zero_iff.mpr (h.2.2.1 t).2]
  rw [regular,remove_eq (he _) hn,h₀,sub_zero,num,raw, ← sec_sq,← scaled_sinc]; ring

private lemma smooth_core (hs : ContDiff ℝ ∞ F.uncurry) (h : Knot (F 0)) (ht : θ ∈ Icc (-π) π) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => remove (num (F y.1.1) y.1.2) y.2) ((0,t),θ) :=
  smooth_remove (f := fun y : ℝ × ℝ => num (F y.1) y.2) (smooth_num hs h (abs_le.mpr ht))
    (smooth_num hs h (by simp [pi_pos.le]))

/-- A jointly smooth representative at the diagonal, for any smooth knot variation. -/
def extended (γ : ℝ → Space) (θ t : ℝ) := 2*remove (num γ t) θ

theorem smooth_extended (hs : ContDiff ℝ ∞ F.uncurry) (h : Knot (F 0)) (ht : θ ∈ Icc (-π) π) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => extended (F y.1.1) y.1.2 y.2) ((0,θ),t) :=
  contDiffAt_const.mul ((smooth_core hs h ht).fun_comp
    (f := fun y : (ℝ × ℝ) × ℝ => ((y.1.1,y.2),y.1.2)) ((0,θ),t) (by fun_prop))

theorem extended_eq (h : Knot γ) (hn : θ ≠ 0) (t : ℝ) : extended γ θ t = density γ θ t := by
  have he := regular_eq h hn (t-θ/2)
  rw [regular,sub_add_cancel] at he
  rw [extended, he, density, raw, speed, speed, diff]; ring

private lemma smooth_regular (h : Knot γ) (ht : θ ∈ Icc (-π) π) :
    ContDiffAt ℝ ∞ (regular γ).uncurry (x,θ) :=
  (smooth_core (const_family h) h ht).fun_comp
    (f := fun y : ℝ × ℝ => (((0:ℝ),y.1+y.2/2),y.2)) (x,θ) (by fun_prop)

private lemma midpoint (h : Knot γ) :
    4 + (∫ x in -π..π, ∫ θ in -π..π, regular γ x θ) = mobius γ := by
  have hπ := neg_le_self pi_pos.le
  have hi : IntegrableOn (regular γ).uncurry (uIoc (-π) π ×ˢ uIoc (-π) π) := by
    rw [uIoc_of_le hπ]
    apply IntegrableOn.mono_set _ (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact fun y hy => (smooth_regular h hy.2).continuousAt.continuousWithinAt
  rw [intervalIntegral_intervalIntegral_swap hi, mobius, ← intervalIntegral.integral_div]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [show ∀ᵐ θ : ℝ, θ ≠ 0 by simp [ae_iff]] with θ hn
  intro _
  have hp : Function.Periodic (raw γ θ) (2*π) := by
    intro t
    simp only [raw,diff,show t+2*π+θ/2 = t+θ/2+2*π by ring,
      show t+2*π-θ/2 = t-θ/2+2*π by ring, speed_periodic h _,h.2.1 _]
  simp_rw [regular_eq h hn]
  rw [integral_translate hp, ← intervalIntegral.integral_div]
  apply integral_congr
  intro t _; unfold raw speed diff density; ring

end Regularization

open Regularization

theorem energy_eq_mobius {γ : ℝ → Space} (h : Knot γ) : energy γ = mobius γ := by
  have hπ := neg_le_self pi_pos.le
  have hs := speed_smooth h
  have hp (x : ℝ) : 0 < speed γ x := norm_pos_iff.mpr (h.2.2.1 x).2
  have ht : 0 < Arc.total (speed γ) := intervalIntegral.integral_pos (neg_lt_self pi_pos)
    hs.continuous.continuousOn (fun y _ => (hp y).le) ⟨π,right_mem_Icc.mpr hπ,hp π⟩
  have he (x : ℝ) : (∫ θ in -π..π, (1/‖γ (x+θ)-γ x‖^2 - 1/(intrinsic γ x θ)^2)*speed γ x*speed γ (x+θ))
      = 4*speed γ x/Arc.total (speed γ)+(∫ θ in -π..π, regular γ x θ) := by
    let s (t : ℝ) := speed γ (x+t)
    have h₀ : s 0 = speed γ x := by simp [s]
    have hl : Arc.total s = Arc.total (speed γ) := by
      unfold Arc.total s; simp_rw [add_comm x]; exact integral_translate (speed_periodic h) x
    obtain ⟨hi,hc⟩ := Arc.integral_correction (show ContDiff ℝ ∞ s from hs.comp (by fun_prop))
      (fun _ => hp _)
    have hi' : IntervalIntegrable (regular γ x) volume (-π) π := by
      apply ContinuousOn.intervalIntegrable_of_Icc hπ
      exact fun θ ht => ((smooth_regular (x := x) h ht).continuousAt.comp
        (f := fun v => (x,v)) (by fun_prop)).continuousWithinAt
    rw [hl,h₀] at hc
    rw [← hc,← intervalIntegral.integral_add hi hi']
    apply intervalIntegral.integral_congr_ae
    filter_upwards [show ∀ᵐ θ : ℝ, θ ≠ 0 by simp [ae_iff]] with θ hn
    intro _
    rw [regular_eq h hn, raw,diff,show x+θ/2+θ/2 = x+θ by ring,add_sub_cancel_right,Arc.correction,h₀]
    unfold intrinsic s; ring
  have hi : IntervalIntegrable (fun x => ∫ θ in -π..π, regular γ x θ) volume (-π) π := by
    apply ContinuousOn.intervalIntegrable_of_Icc hπ
    intro x _
    exact (smooth_integral (f := regular γ) hπ (fun θ ht => smooth_regular h ht)).continuousAt.continuousWithinAt
  unfold energy
  simp_rw [he]
  rw [intervalIntegral.integral_add (((hs.continuous.intervalIntegrable _ _).const_mul _).div_const _) hi,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul, ← midpoint h,
    show (∫ x in -π..π, speed γ x) = Arc.total (speed γ) from rfl, mul_div_cancel_right₀ _ ht.ne']

end KimKusner
