module

public import KimKusner.Knots

/-! The mixed variation is the radial projection of γ + εV. Cancel both
normalizing factors in the speed-product / half-squared-chord quotient. -/

@[expose] public noncomputable section
namespace KimKusner.Projection
open Real Filter Topology KimKusner.Path
open scoped ContDiff RealInnerProductSpace

def lift (γ V : ℝ → Space) (e t : ℝ) := γ t + e • V t
def curve (γ V : ℝ → Space) (e t : ℝ) := ‖lift γ V e t‖⁻¹ • lift γ V e t

structure Field (γ V : ℝ → Space) (L : ℝ) : Prop where
  knot : Knot γ
  smooth : ContDiff ℝ ∞ V
  periodic : Function.Periodic V (2*π)
  tangent : ∀ t, ⟪γ t,V t⟫ = 0
  speed : ∀ t, ‖deriv γ t‖^2 = L
  orth : ∀ t, ⟪deriv γ t,deriv V t⟫ = 0

variable {γ V : ℝ → Space} {e t L : ℝ}

namespace Field

theorem norm_lift (h : Field γ V L) (e t : ℝ) : ‖lift γ V e t‖^2 = 1+e^2*‖V t‖^2 := by
  rw [lift,norm_add_sq_real,real_inner_smul_right,h.tangent,(h.knot.2.2.1 t).1,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]; ring

theorem ne (h : Field γ V L) (e t : ℝ) : ‖lift γ V e t‖ ≠ 0 := by
  intro he
  have hp : 0 < ‖lift γ V e t‖^2 := by rw [h.norm_lift]; positivity
  simp [he] at hp

theorem smooth_curve (h : Field γ V L) : ContDiff ℝ ∞ (curve γ V).uncurry := by
  have hs : ContDiff ℝ ∞ (lift γ V).uncurry :=
    (h.knot.1.comp contDiff_snd).add (contDiff_fst.smul (h.smooth.comp contDiff_snd))
  exact ((hs.norm ℝ (fun _ => norm_ne_zero_iff.mp (h.ne _ _))).inv (fun _ => h.ne _ _)).smul hs

theorem start (h : Field γ V L) : curve γ V 0 = γ := by
  funext t; simp [curve,lift,(h.knot.2.2.1 t).1]

theorem unit (h : Field γ V L) (e t : ℝ) : ‖curve γ V e t‖ = 1 := by
  rw [curve,norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ (h.ne e t)]

theorem curve_periodic (h : Field γ V L) (e : ℝ) : Function.Periodic (curve γ V e) (2*π) := by
  intro t; simp only [curve, lift, h.periodic t, h.knot.2.1 t]

theorem knots (h : Field γ V L) : ∀ᶠ e in 𝓝 0, Knot (curve γ V e) :=
  Regularization.near_knots h.smooth_curve (h.start.symm ▸ h.knot) h.curve_periodic h.unit

private lemma velocity (h : Field γ V L) (e t : ℝ) :
    HasDerivAt (lift γ V e) (deriv γ t+e • deriv V t) t :=
  ((contDiff_infty_iff_deriv.mp h.knot.1).1 t).hasDerivAt.fun_add
    (((contDiff_infty_iff_deriv.mp h.smooth).1 t).hasDerivAt.const_smul e)

private lemma speed_projected (h : Field γ V L) (e t : ℝ) :
    (‖lift γ V e t‖ * ‖deriv (curve γ V e) t‖)^2 =
      L+e^2*‖deriv V t‖^2-(e^2*⟪V t,deriv V t⟫)^2/‖lift γ V e t‖^2 := by
  let X := lift γ V e t
  let Y := deriv γ t + e • deriv V t
  have hn : ‖X‖ ≠ 0 := h.ne _ _
  have hd : HasDerivAt (lift γ V e) Y t := h.velocity _ _
  have hd' : HasDerivAt (fun s => ‖lift γ V e s‖) (⟪X,Y⟫ / ‖X‖) t := by
    simpa [sqrt_sq (norm_nonneg _), X, mul_div_mul_left _ _ (two_ne_zero (α := ℝ))] using
      hd.norm_sq.sqrt (pow_ne_zero _ hn)
  have he : deriv (curve γ V e) t = ‖X‖⁻¹ • Y + (- (⟪X,Y⟫/‖X‖)/‖X‖^2) • X :=
    ((hd'.inv hn).smul hd).deriv
  have hy : ‖Y‖^2 = L+e^2*‖deriv V t‖^2 := by
    rw [show Y = _ from rfl,norm_add_sq_real,h.speed,real_inner_smul_right,h.orth,norm_smul,
      mul_pow,Real.norm_eq_abs,sq_abs]; ring
  have hx : ⟪X,Y⟫ = e^2*⟪V t,deriv V t⟫ := by
    have hv := ((contDiff_infty_iff_deriv.mp h.smooth).1 t).hasDerivAt
    have hu := (hv.norm_sq.const_mul (e^2)).const_add 1
    simp_rw [← h.norm_lift] at hu
    exact mul_left_cancel₀ two_ne_zero (hd.norm_sq.unique hu |>.trans (by ring))
  rw [he,← hx,← hy]
  change (‖X‖*_)^2 = ‖Y‖^2-⟪X,Y⟫^2/‖X‖^2
  rw [mul_pow,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm X Y,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  field_simp; ring

private lemma norm_taylor (h : Field γ V L) (t : ℝ) :
    Taylor (fun e => ‖lift γ V e t‖^2) 1 0 (‖V t‖^2) := by
  simp_rw [h.norm_lift]
  have he : Taylor (fun e => e^2) 0 0 1 := by simpa using (Taylor.line 1).sq
  exact ((Taylor.const 1).add (he.mul (Taylor.const _))).coeff (by ring) (by ring) (by ring)

private lemma rescaled_speed (h : Field γ V L) (hl : 0 < L) (t : ℝ) :
    Taylor (fun e => ‖lift γ V e t‖ * ‖deriv (curve γ V e) t‖) (√L) 0 (‖deriv V t‖^2/(2*√L)) := by
  have he : Taylor (fun e => e^2) 0 0 1 := by simpa using (Taylor.line 1).sq
  have h₁ := (Taylor.const L).add (he.mul (Taylor.const (‖deriv V t‖^2)))
  have h₂ := (he.mul (Taylor.const ⟪V t,deriv V t⟫)).sq.div (h.norm_taylor t) zero_lt_one
  have h₃ : Taylor (fun e => (‖lift γ V e t‖ * ‖deriv (curve γ V e) t‖)^2) L 0 (‖deriv V t‖^2) := by
    simp_rw [h.speed_projected,show ∀ a b : ℝ, a-b = a+(-1)*b by intros; ring]
    exact (h₁.add ((Taylor.const (-1)).mul h₂)).coeff (by ring) (by ring) (by ring)
  simpa [sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using h₃.root hl

private lemma rescaled_chord (h : Field γ V L) (x y : ℝ) :
    Taylor (fun e => ‖lift γ V e x‖ * ‖lift γ V e y‖ * (‖curve γ V e x-curve γ V e y‖^2/2))
      (1-⟪γ x,γ y⟫) (-⟪V x,γ y⟫-⟪γ x,V y⟫) ((‖V x‖^2+‖V y‖^2)/2-⟪V x,V y⟫) := by
  have he (e : ℝ) : ‖lift γ V e x‖ * ‖lift γ V e y‖ * (‖curve γ V e x-curve γ V e y‖^2/2) =
      ‖lift γ V e x‖ * ‖lift γ V e y‖ + -⟪γ x,γ y⟫ + e*(-⟪V x,γ y⟫-⟪γ x,V y⟫) + e^2*(-⟪V x,V y⟫) := by
    rw [norm_sub_sq_real,h.unit,h.unit,curve,curve,real_inner_smul_left,real_inner_smul_right]
    have hx := h.ne e x
    have hy := h.ne e y
    field_simp
    simp only [lift,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  have hn (t : ℝ) : Taylor (fun e => ‖lift γ V e t‖) 1 0 (‖V t‖^2/2) := by
    simpa [sqrt_sq (norm_nonneg _)] using (h.norm_taylor t).root zero_lt_one
  have ht : Taylor (fun e => e^2) 0 0 1 := by simpa using (Taylor.line 1).sq
  simp_rw [he]
  exact (((((hn x).mul (hn y)).add (Taylor.const _)).add (Taylor.line _)).add
    (ht.mul (Taylor.const _))).coeff (by ring) (by ring) (by ring)

theorem point (h : Field γ V L) (hl : 0 < L) {x y D A B C : ℝ} (hd : 0 < D)
    (hD : 1-⟪γ x,γ y⟫ = D) (hA : -⟪V x,γ y⟫-⟪γ x,V y⟫ = A)
    (hB : (‖V x‖^2+‖V y‖^2)/2-⟪V x,V y⟫ = B) (hC : (‖deriv V x‖^2+‖deriv V y‖^2)/2 = C)
    (c : ℝ) :
    Taylor (fun e => ‖deriv (curve γ V e) x‖*‖deriv (curve γ V e) y‖ / (‖curve γ V e x-curve γ V e y‖^2/2) - c)
      (L/D-c) (-L*A/D^2) (C/D-L*B/D^2+L*A^2/D^3) := by
  have hn := ((h.rescaled_speed hl x).mul (h.rescaled_speed hl y)).coeff
    (mul_self_sqrt hl.le) (show _ = 0 by ring) (show _ = C by rw [← hC]; field_simp; ring)
  have ht := (hn.div ((h.rescaled_chord x y).coeff hD hA hB) hd).add (Taylor.const (-c))
  have he (e : ℝ) : (‖lift γ V e x‖ * ‖deriv (curve γ V e) x‖) *
      (‖lift γ V e y‖ * ‖deriv (curve γ V e) y‖) = (‖lift γ V e x‖*‖lift γ V e y‖) *
      (‖deriv (curve γ V e) x‖*‖deriv (curve γ V e) y‖) := by ring
  simp_rw [he, fun e a b => mul_div_mul_left a b (mul_ne_zero (h.ne e x) (h.ne e y))] at ht
  exact ht.coeff rfl (by field_simp; ring) (by field_simp; ring)

end Field
end KimKusner.Projection
