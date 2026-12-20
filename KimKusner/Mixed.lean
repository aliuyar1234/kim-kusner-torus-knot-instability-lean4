module

public import KimKusner.Comparison
public import KimKusner.Small

/-! The normalized mixed field, all the way from the original knot energy to the
one-dimensional integral of the scalar panel used in `mixed` in check.cpp. -/

@[expose] public noncomputable section
namespace KimKusner.Mixed
open Real Filter Topology Set MeasureTheory intervalIntegral

variable {x y θ r : ℝ}

private lemma average (l d x y j p q u v : ℝ) :
    (∫ t in -π..π, -l*(2*√2*x*y*j*cos (2*t))/d^2) = 0 ∧
    (∫ t in -π..π, 2*((v+q*cos (4*t))/d - l*(u+p*cos (4*t))/d^2 +
      l*(2*√2*x*y*j*cos (2*t))^2/d^3)) = 4*π*(v/d-l*u/d^2+4*l*x^2*y^2*j^2/d^3) := by
  have h₂ (a b : ℝ) : (∫ t in -π..π, a+b*cos (2*t)) = 2*π*a := by
    simpa using Path.harmonic (show (2:ℤ) ≠ 0 by decide) a b
  have h₄ (a b : ℝ) : (∫ t in -π..π, a+b*cos (4*t)) = 2*π*a := by
    simpa using Path.harmonic (show (4:ℤ) ≠ 0 by decide) a b
  constructor
  · rw [← mul_zero (2*π), ← h₂ _ (-l*(2*√2*x*y*j)/d^2)]
    apply integral_congr; intro t _; ring
  · let a := v/d-l*u/d^2+4*l*x^2*y^2*j^2/d^3
    let b := q/d-l*p/d^2+4*l*x^2*y^2*j^2/d^3
    rw [show 4*π*a = 2*π*(2*a) by ring, ← h₄ _ (2*b)]
    apply integral_congr; intro t _
    unfold a b
    simp only [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),cos_sq,show 2*(2*t) = 4*t by ring]; ring

theorem expansion (h : Knot (base x y)) :
    Path.Taylor (energy ∘ path x y) (energy (path x y 0)) 0
      (π*(∫ θ in -π..π, panel (x^2) (y^2) (chord θ))) := by
  have hf := admissible h
  apply energy_taylor hf.smooth_curve hf.knots
  intro θ ht hn
  have hl : 0 < L (x^2) (y^2) := by
    rw [← hf.speed 0]; exact pow_pos (norm_pos_iff.mpr (h.2.2.1 _).2) _
  have hd := gap_pos h (abs_le.mpr ht) hn
  obtain ⟨p,hp⟩ := width_fourier x y θ
  obtain ⟨q,hq⟩ := kinetic_fourier x y θ
  have he (t : ℝ) := hf.point hl hd (gap h t θ) (linear x y t θ) (hp t) (hq t) (1/chord θ)
  rw [← response_eq hd]
  unfold density
  simp_rw [fun t => (he t).first.deriv,fun t => (he t).second.deriv]
  exact average _ _ _ _ _ _ _ _ _

theorem variation_of_share (hr : 0 < r) (ht : share 3 4 r ∈ Icc (44/100) (45/100)) :
    NegativeVariation (gamma 3 4 r) := by
  let x := r/√(1+r^2)
  let y := 1/√(1+r^2)
  have he : base x y = gamma 3 4 r := by funext t; simp [base,tone,x,y,gamma]
  have h : Knot (base x y) := he.symm ▸ gamma_knot (by decide) (by decide) (by decide) hr
  have hB : B (share 3 4 r) = y^2 := by
    unfold y B share; rw [div_pow 1,sq_sqrt (by positivity)]; push_cast
    have : 0 < 16-7*(1/(1+((3:ℝ)/4)^2*r^2)) := by field_simp; nlinarith
    rw [div_eq_div_iff this.ne' (by positivity)]; field_simp; ring
  have hA : 1-y^2 = x^2 := by
    unfold x y; rw [div_pow,div_pow,sq_sqrt (by positivity)]; field_simp; ring
  have hn := negative ht
  rw [hB,hA] at hn
  have hf := admissible h
  exact ⟨path x y,hf.start.trans he,hf.smooth_curve,hf.curve_periodic,hf.unit,hf.knots,
    _,hn,expansion h⟩

end KimKusner.Mixed
