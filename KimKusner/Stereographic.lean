module

public import KimKusner.Regularization

/-! Stereographic projection in an arbitrary orthonormal frame. Both energies
use their own speeds and intrinsic distances. Only the chord densities agree
pointwise; the equality of energies also uses the integrated arc correction. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set Filter Topology
open scoped ContDiff

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev Frame := Space ≃ₗᵢ[ℝ] Space

def Knot3 (c : ℝ → Space3) : Prop :=
  ContDiff ℝ ∞ c ∧ Function.Periodic c (2*π) ∧ (∀ t, deriv c t ≠ 0) ∧
    ∀ t s, c t = c s → ∃ n : ℤ, (n:ℝ)*(2*π) = t-s

namespace Stereo

def north : Space := !₂[0,0,0,1]
def pole (U : Frame) := U.symm north
def gap (U : Frame) (x : Space) := 1 - U x 3
def proj (U : Frame) (x : Space) : Space3 :=
  !₂[U x 0 / gap U x, U x 1 / gap U x, U x 2 / gap U x]

def lift (U : Frame) (y : Space3) : Space :=
  let d := 1 + ‖y‖^2
  U.symm !₂[2*y 0/d, 2*y 1/d, 2*y 2/d, (‖y‖^2-1)/d]

variable {U : Frame} {x y : Space} {γ : ℝ → Space}

private lemma coords (x : Space) : x 0^2+(x 1^2+(x 2^2+x 3^2)) = ‖x‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

theorem gap_pos (hx : ‖x‖ = 1) (hne : x ≠ pole U) : 0 < gap U x := by
  have h : U x ≠ north := fun he => hne (U.eq_symm_apply.mpr he)
  have hd := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2
  have hc := coords (U x)
  rw [U.norm_map,hx] at hc
  rw [← coords] at hd
  simp [north] at hd
  unfold gap; linarith

theorem chord (hx : ‖x‖ = 1) (hn : x ≠ pole U) (hy : ‖y‖ = 1) (hm : y ≠ pole U) :
    ‖proj U x-proj U y‖^2 * (gap U x*gap U y) = ‖x-y‖^2 := by
  have h := (gap_pos hx hn).ne'
  have g := (gap_pos hy hm).ne'
  have a := coords (U x)
  have b := coords (U y)
  rw [U.norm_map,hx] at a
  rw [U.norm_map,hy] at b
  rw [← U.norm_map (x-y),map_sub,← coords]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, proj]
  simp
  field_simp
  unfold gap
  linear_combination (U x 3-U y 3)*(1-U y 3)*a + (U y 3-U x 3)*(1-U x 3)*b

theorem lift_unit (U : Frame) (y : Space3) : ‖lift U y‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, lift, U.symm.norm_map, ← coords]
  have h : y 0^2+(y 1^2+y 2^2) = ‖y‖^2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp; field_simp; linear_combination 4*h

lemma gap_lift (U : Frame) (y : Space3) : gap U (lift U y) = 2/(1+‖y‖^2) := by
  simp [gap,lift]; field_simp; ring

theorem lift_ne (U : Frame) (y : Space3) : lift U y ≠ pole U := by
  intro h
  have hp : 0 < gap U (lift U y) := by rw [gap_lift]; positivity
  simp [h,gap,pole,north] at hp

theorem proj_lift (U : Frame) (y : Space3) : proj U (lift U y) = y := by
  rw [proj,gap_lift]
  ext i; fin_cases i <;> simp [lift] <;> field_simp

theorem lift_proj (hx : ‖x‖ = 1) (hn : x ≠ pole U) : lift U (proj U x) = x := by
  have h := chord (lift_unit U (proj U x)) (lift_ne _ _) hx hn
  rw [proj_lift,sub_self,norm_zero,zero_pow (by decide),zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm))

theorem smooth_lift (U : Frame) : ContDiff ℝ ∞ (lift U) := by
  apply U.symm.toContinuousLinearEquiv.contDiff.comp
    (f := fun y : Space3 => !₂[2*y 0/(1+‖y‖^2),2*y 1/(1+‖y‖^2),2*y 2/(1+‖y‖^2),
      (‖y‖^2-1)/(1+‖y‖^2)])
  have hn : ContDiff ℝ ∞ (fun y : Space3 => ‖y‖^2) := contDiff_id.norm_sq ℝ
  have hd : ContDiff ℝ ∞ (fun y : Space3 => 1+‖y‖^2) := contDiff_const.add hn
  have h (y : Space3) : 1+‖y‖^2 ≠ 0 := by positivity
  have hv (i : Fin 3) : ContDiff ℝ ∞ (fun y : Space3 => 2*y i/(1+‖y‖^2)) :=
    (contDiff_const.mul (contDiff_euclidean.mp contDiff_id i)).div hd h
  apply contDiff_euclidean.mpr
  intro i; fin_cases i
  · exact hv 0
  · exact hv 1
  · exact hv 2
  · exact (hn.sub contDiff_const).div hd h

private lemma smooth_gap (U : Frame) : ContDiff ℝ ∞ (gap U) :=
  contDiff_const.sub (contDiff_euclidean.mp U.toContinuousLinearEquiv.contDiff 3)

theorem smooth_proj (hx : ‖x‖ = 1) (hn : x ≠ pole U) : ContDiffAt ℝ ∞ (proj U) x := by
  have h := (gap_pos hx hn).ne'
  have hu : ContDiff ℝ ∞ U := U.toContinuousLinearEquiv.contDiff
  have hf (i : Fin 4) := ((contDiff_euclidean.mp hu i).contDiffAt (x := x)).div
    (smooth_gap U).contDiffAt h
  apply contDiffAt_euclidean.mpr
  intro i; fin_cases i
  · exact hf 0
  · exact hf 1
  · exact hf 2

private lemma smooth_curve (h : Knot γ) (hn : ∀ t, γ t ≠ pole U) :
    ContDiff ℝ ∞ (proj U ∘ γ) := contDiff_iff_contDiffAt.mpr fun t =>
  (smooth_proj (h.2.2.1 t).1 (hn t)).comp t h.1.contDiffAt

/-- The speed factor follows by taking the diagonal limit of the chord identity. -/
theorem speed_factor (h : Knot γ) (hn : ∀ t, γ t ≠ pole U) (t : ℝ) :
    speed (proj U ∘ γ) t * gap U (γ t) = speed γ t := by
  let c := proj U ∘ γ
  have hd := ((contDiff_infty_iff_deriv.mp h.1).1 t).hasDerivAt.tendsto_slope
  have hc := ((contDiff_infty_iff_deriv.mp (smooth_curve h hn)).1 t).hasDerivAt.tendsto_slope
  have ht : Tendsto (gap U ∘ γ) (𝓝[≠] t) (𝓝 (gap U (γ t))) :=
    ((smooth_gap U).continuous.comp h.1.continuous).continuousAt.continuousWithinAt
  have hs : 0 ≤ speed c t * gap U (γ t) := mul_nonneg (norm_nonneg _) (gap_pos (h.2.2.1 t).1 (hn t)).le
  apply (sq_eq_sq₀ hs (norm_nonneg _)).mp
  rw [mul_pow, sq (gap U (γ t))]
  apply tendsto_nhds_unique ((hc.norm.pow 2).mul (ht.mul tendsto_const_nhds))
  apply (hd.norm.pow 2).congr'
  filter_upwards with s
  simp only [slope_def_module,norm_smul,mul_pow,Function.comp_apply,mul_assoc,
    chord (h.2.2.1 s).1 (hn s) (h.2.2.1 t).1 (hn t)]

theorem knot (h : Knot γ) (hn : ∀ t, γ t ≠ pole U) : Knot3 (proj U ∘ γ) := by
  refine ⟨smooth_curve h hn,h.2.1.comp _,?_,?_⟩
  · intro t he
    have ht := speed_factor h hn t
    simp [speed,he] at ht
    exact (h.2.2.1 t).2 (norm_eq_zero.mp ht.symm)
  · intro t s he
    have hd := congrArg (lift U) he
    rw [Function.comp_apply,Function.comp_apply,lift_proj (h.2.2.1 t).1 (hn t),
      lift_proj (h.2.2.1 s).1 (hn s)] at hd
    exact h.2.2.2 _ _ hd

theorem energy_proj (h : Knot γ) (hn : ∀ t, γ t ≠ pole U) : energy (proj U ∘ γ) = energy γ := by
  obtain ⟨hs,hp,hv,_⟩ := knot h hn
  rw [energy_eq_mobius h]
  apply energy_of_chords h hp ((contDiff_infty_iff_deriv.mp hs).2.norm ℝ hv)
    (fun x => norm_pos_iff.mpr (hv x))
  intro x y
  rw [Function.comp_apply,Function.comp_apply,← chord (h.2.2.1 y).1 (hn y) (h.2.2.1 x).1 (hn x),
    ← speed_factor h hn y,← speed_factor h hn x,mul_mul_mul_comm,
    mul_div_mul_right _ _ (mul_ne_zero (gap_pos (h.2.2.1 y).1 (hn y)).ne'
      (gap_pos (h.2.2.1 x).1 (hn x)).ne')]

end Stereo
end KimKusner
