module

public import KimKusner.Expansion
public import KimKusner.Latitude

/-! Average the pointwise Taylor coefficients in the midpoint variable. -/

@[expose] public noncomputable section
namespace KimKusner.Path
open Real Set MeasureTheory intervalIntegral

variable {α p q θ : ℝ} {k : ℤ}

lemma harmonic (hk : k ≠ 0) (a b : ℝ) :
    (∫ t in -π..π, a+b*cos (k*t)) = 2*π*a := by
  let F (t : ℝ) := a*t+b*sin (k*t)/k
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hd (t : ℝ) (_ : t ∈ uIcc (-π) π) : HasDerivAt F (a+b*cos (k*t)) t := by
    have h := (hasDerivAt_id' t).const_mul (k:ℝ)
    refine (((hasDerivAt_id' t).const_mul a).fun_add
      ((h.sin.const_mul b).div_const (k:ℝ))).congr_deriv ?_
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F, sin_int_mul_pi]; ring

private lemma first_mean (hk : k ≠ 0) (θ : ℝ) : (∫ t in -π..π, firstWave k θ t) = 0 := by
  have he (t : ℝ) : firstWave k θ t = 0 + (√2*2*cos (k*θ/2))*cos (k*t) := by
    unfold firstWave wave
    rw [← mul_add, cos_add_cos, show (k*(t+θ/2)+k*(t-θ/2))/2 = k*t by ring,
      show (k*(t+θ/2)-k*(t-θ/2))/2 = k*θ/2 by ring]
    ring
  simp_rw [he]; rw [harmonic hk, mul_zero]

private lemma harmonics (k θ t : ℝ) :
    squares (wave k) θ t = 2+2*cos (k*θ)*cos (2*k*t) ∧
    squares (velocity k) θ t = 2*k^2-2*k^2*cos (k*θ)*cos (2*k*t) ∧
    cross k θ t = cos (k*θ)+cos (2*k*t) := by
  let u := k*(t+θ/2)
  let v := k*(t-θ/2)
  have h : cos (2*u)+cos (2*v) = 2*cos (2*k*t)*cos (k*θ) := by
    rw [cos_add_cos, show (2*u+2*v)/2 = 2*k*t by unfold u v; ring,
      show (2*u-2*v)/2 = k*θ by unfold u v; ring]
  rw [cos_two_mul,cos_two_mul] at h
  have he : cos (k*θ)+cos (2*k*t) = 2*cos u*cos v := by
    rw [show k*θ = u-v by unfold u v; ring, show 2*k*t = u+v by unfold u v; ring,
      cos_sub, cos_add]; ring
  have hr := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold u v at h he
  constructor
  · unfold squares wave; rw [mul_pow, mul_pow (√2) (cos _), hr]; linarith only [h]
  constructor
  · unfold squares velocity; simp only [mul_pow, hr, sin_sq, neg_sq]
    linarith only [congrArg ((k^2) * ·) h]
  · unfold cross wave; rw [he, mul_mul_mul_comm, mul_self_sqrt (by norm_num)]; ring

private lemma second_mean (hk : k ≠ 0) (θ A B C : ℝ) :
    (∫ t in -π..π, A*squares (wave k) θ t + B*squares (velocity k) θ t + C*cross k θ t) =
      2*π*(2*A+2*(k:ℝ)^2*B+C*cos (k*θ)) := by
  rw [← harmonic (show 2*k ≠ 0 by omega) _ (2*A*cos (k*θ)-2*k^2*B*cos (k*θ)+C)]
  apply integral_congr
  intro t _
  obtain ⟨h₁,h₂,h₃⟩ := harmonics k θ t
  dsimp only
  rw [h₁,h₂,h₃]; push_cast; ring

private lemma average_identity (P L D E c R k w : ℝ) (hl : 0 < L) (hd : 0 < D) :
    2*X P L D c R + 2*k^2*(1/(2*L)) + Z D E c R*(1-w) =
    (P+k^2)/L-c^2*w-(E-D+(1-E)*w)/D+(4-2*w)*R*(R-c) := by
  unfold X Z; field_simp; ring

theorem midpoint (hk : k ≠ 0) (ha : 0 ≤ cos α) (hb : 0 ≤ sin α)
    (hl : 0 < cos α^2*p^2+sin α^2*q^2)
    (hd : 0 < cos α^2*chord (p*θ)+sin α^2*chord (q*θ)) :
    (∫ t in -π..π, deriv (fun e => raw α p q k e θ t) 0) = 0 ∧
    (∫ t in -π..π, deriv (deriv (fun e => raw α p q k e θ t)) 0) =
      4*π*quadratic (cos α^2) (sin α^2) p q k (chord (p*θ)) (chord (q*θ)) (chord (k*θ)) := by
  have h (t : ℝ) := raw_taylor (k := k) (t := t) hl hd
  constructor
  · simp_rw [fun t => (h t).first.deriv]
    rw [intervalIntegral.integral_const_mul, first_mean hk, mul_zero]
  · simp_rw [fun t => (h t).second.deriv]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, second_mean hk,
      show cos (k*θ) = 1-chord (k*θ) by unfold chord; ring,
      average_identity _ _ _ _ _ _ _ _ hl hd, quadratic]
    dsimp only
    rw [← mul_pow (cos α) (sin α), sqrt_sq (mul_nonneg ha hb)]
    exact (show ∀ a b : ℝ, 2*(a*(2*π*b)) = 4*π*(a*b) by intros; ring) _ _

end KimKusner.Path
