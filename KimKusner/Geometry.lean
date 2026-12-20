module

public import KimKusner.Variation
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FinCases

/-! Relate the scalar kernels to the Euclidean speeds and chords of curves in S³. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff

abbrev Space := EuclideanSpace ℝ (Fin 4)

def density (γ : ℝ → Space) (θ t : ℝ) : ℝ :=
  ‖deriv γ (t+θ/2)‖ * ‖deriv γ (t-θ/2)‖ / (‖γ (t+θ/2)-γ (t-θ/2)‖^2/2) - 1/chord θ

/-- The circle-subtracted form of the Möbius energy, equation (2). -/
def mobius (γ : ℝ → Space) : ℝ :=
  4 + (∫ θ in -π..π, ∫ t in -π..π, density γ θ t)/2

def Knot (γ : ℝ → Space) : Prop :=
  ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2*π) ∧ (∀ t, ‖γ t‖ = 1 ∧ deriv γ t ≠ 0) ∧
    ∀ t s, γ t = γ s → ∃ n : ℤ, (n:ℝ)*(2*π) = t-s

def C2Close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ) (γ η : ℝ → E) : Prop :=
  ∀ t ∈ Icc (-π) π, dist (γ t) (η t) < δ ∧ dist (deriv γ t) (deriv η t) < δ ∧
    dist (deriv (deriv γ) t) (deriv (deriv η) t) < δ

def torus (a b x y : ℝ) : Space := !₂[a*cos x, a*sin x, b*cos y, b*sin y]

def gamma (p q : ℕ) (r t : ℝ) : Space :=
  torus (r/√(1+r^2)) (1/√(1+r^2)) (p*t) (q*t)

namespace Path

def curve (α p q k e t : ℝ) : Space :=
  torus (cos (angle α k e t)) (sin (angle α k e t)) (p*t) (q*t)

private lemma norm_sq (a b c d : ℝ) : ‖(!₂[a,b,c,d] : Space)‖^2 = a^2+b^2+(c^2+d^2) := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, add_assoc]

private lemma circle_dist (a b x y : ℝ) :
    (a*cos x-b*cos y)^2+(a*sin x-b*sin y)^2 = (a-b)^2 + 2*a*b*chord (x-y) := by
  rw [chord,cos_sub]; linear_combination a^2 * sin_sq_add_cos_sq x + b^2 * sin_sq_add_cos_sq y

theorem on_sphere (α p q k e t : ℝ) : ‖curve α p q k e t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, curve, torus, norm_sq]
  linear_combination cos (angle α k e t)^2 * sin_sq_add_cos_sq (p*t) +
    sin (angle α k e t)^2 * sin_sq_add_cos_sq (q*t) + sin_sq_add_cos_sq (angle α k e t)

theorem distance (α p q k e t s : ℝ) :
    ‖curve α p q k e t - curve α p q k e s‖^2/2 =
      let u := angle α k e t
      let v := angle α k e s
      chord (u-v)+cos u*cos v*chord (p*(t-s))+sin u*sin v*chord (q*(t-s)) := by
  let u := angle α k e t
  let v := angle α k e s
  have he : (cos u-cos v)^2+(sin u-sin v)^2 = 2*chord (u-v) := by
    rw [chord, cos_sub]; linear_combination sin_sq_add_cos_sq u + sin_sq_add_cos_sq v
  have h : ‖curve α p q k e t - curve α p q k e s‖^2 =
      (cos u*cos (p*t)-cos v*cos (p*s))^2 + (cos u*sin (p*t)-cos v*sin (p*s))^2 +
      ((sin u*cos (q*t)-sin v*cos (q*s))^2 + (sin u*sin (q*t)-sin v*sin (q*s))^2) := by
    simp [curve, torus, u, v, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, add_assoc]
  rw [h,circle_dist,circle_dist,← mul_sub,← mul_sub]
  dsimp only; unfold u v at *; linarith only [he]

private def toSpace := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap

theorem smooth_curve (α p q k : ℝ) : ContDiff ℝ ∞ (curve α p q k).uncurry := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (curve α p q k z.1 z.2).ofLp) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [curve, torus, angle, wave] <;> fun_prop
  exact toSpace.contDiff.comp h

lemma four_deriv {a b c d : ℝ → ℝ} {u v w z t : ℝ} (ha : HasDerivAt a u t)
    (hb : HasDerivAt b v t) (hc : HasDerivAt c w t) (hd : HasDerivAt d z t) :
    HasDerivAt (fun x => !₂[a x,b x,c x,d x]) !₂[u,v,w,z] t := by
  have h : HasDerivAt (fun x => ![a x,b x,c x,d x]) ![u,v,w,z] t := by
    apply hasDerivAt_pi.mpr
    intro i; fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  exact toSpace.hasFDerivAt.comp_hasDerivAt t h

private lemma polar_speed (a b x p : ℝ) :
    (b*cos x+a*(-sin x*p))^2+(b*sin x+a*(cos x*p))^2 = b^2+(a*p)^2 := by
  linear_combination (b^2+(a*p)^2) * sin_sq_add_cos_sq x

theorem speed (α p q k e t : ℝ) : ‖deriv (curve α p q k e) t‖^2 = speedSq α p q k e t := by
  have h (c : ℝ) : HasDerivAt (fun s => c*s) c t := by simpa using (hasDerivAt_id' t).const_mul c
  have hw : HasDerivAt (wave k) (velocity k t) t := by
    apply ((h k).cos.const_mul (√2)).congr_deriv; unfold velocity; ring
  have ha : HasDerivAt (angle α k e) (e*velocity k t) t := (hw.const_mul e).const_add α
  have hd := four_deriv (ha.cos.fun_mul (h p).cos) (ha.cos.fun_mul (h p).sin)
    (ha.sin.fun_mul (h q).cos) (ha.sin.fun_mul (h q).sin)
  unfold curve torus
  rw [hd.deriv,norm_sq,polar_speed,polar_speed,speedSq]
  linear_combination (e*velocity k t)^2 * sin_sq_add_cos_sq (angle α k e t)

theorem density_curve (α p q k e θ t : ℝ) : density (curve α p q k e) θ t = raw α p q k e θ t := by
  have hs (s : ℝ) : ‖deriv (curve α p q k e) s‖ = √(speedSq α p q k e s) := by
    rw [← speed, sqrt_sq (norm_nonneg _)]
  have hd (θ t : ℝ) : ‖curve α p q k e (t+θ/2)-curve α p q k e (t-θ/2)‖^2/2 =
      gap α p q k e θ t := by
    rw [distance, show t+θ/2-(t-θ/2) = θ by ring]; rfl
  unfold density raw speeds; rw [hs,hs,hd]

theorem mobius_curve (α p q k e : ℝ) : mobius (curve α p q k e) = energy α p q k e := by
  unfold mobius energy; simp_rw [density_curve]

variable {α : ℝ} {p q : ℕ} {k : ℤ}

theorem periodic (α : ℝ) (p q : ℕ) (k : ℤ) (e : ℝ) : Function.Periodic (curve α p q k e) (2*π) := by
  intro t
  unfold curve angle wave
  simp only [mul_add, cos_add_int_mul_two_pi, torus, sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi]

theorem knot (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) {e : ℝ}
    (ha : ∀ t, 0 < cos (angle α k e t) ∧ 0 < sin (angle α k e t)) : Knot (curve α p q k e) := by
  refine ⟨(smooth_curve α p q k).comp (f := fun t => (e,t)) (by fun_prop),periodic _ _ _ _ _,?_,?_⟩
  · intro t
    refine ⟨on_sphere _ _ _ _ _ _, fun he => ?_⟩
    have h : 0 < speedSq α p q k e t := speed_pos (by positivity) (by positivity)
    simp [← speed, he] at h
  · intro t s he
    have h := distance α p q k e t s
    rw [he,sub_self,norm_zero] at h
    dsimp only at h
    have hx := mul_pos (ha t).1 (ha s).1
    have hy := mul_pos (ha t).2 (ha s).2
    have h₀ := chord_nonneg (angle α k e t-angle α k e s)
    have h₁ := chord_nonneg ((p:ℝ)*(t-s))
    have h₂ := chord_nonneg ((q:ℝ)*(t-s))
    exact common_turn hc (by nlinarith [mul_nonneg hy.le h₂]) (by nlinarith [mul_nonneg hx.le h₁])

end Path
end KimKusner
