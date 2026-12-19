module

public import KimKusner.Panel
public import KimKusner.Small

/-! The normalized mixed field, all the way from the original knot energy to the
one-dimensional integral of the scalar panel used in `mixed` in check.cpp. -/

@[expose] public noncomputable section
namespace KimKusner.Mixed
open Real Filter Topology Set MeasureTheory intervalIntegral

variable {x y θ r δ : ℝ}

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

def B (b : ℝ) := 9*b/(16-7*b)
def Test (b : ℝ) := Grid.Upper 1 π 0 (fun _ θ => panel (1-B b) (B b) (chord θ))

private lemma negative {A B : ℝ} (ht : Grid.Upper 1 π 0 (fun _ θ => panel A B (chord θ))) :
    π*(∫ θ in -π..π, panel A B (chord θ)) < 0 := by
  let f (θ : ℝ) := panel A B (chord θ)
  have hm : Measurable f := by
    unfold f panel L F Fhat R
    simp only [hat,P,chord]; fun_prop
  obtain ⟨hi,hn⟩ := Grid.integrate pi_pos ht (fun _ => hm)
  have hi' : IntervalIntegrable f volume 0 π := hi 0 (by simp)
  have he : (fun θ => f (-θ)) = f := by simp [f,chord]
  have hi'' : IntervalIntegrable f volume (-π) 0 := by
    rw [IntervalIntegrable.iff_comp_neg,neg_neg,neg_zero,he]; exact hi'.symm
  have hn' : (∫ θ in 0..π, f θ) < 0 := by simpa using hn
  have hr : (∫ θ in -π..0, f θ) = ∫ θ in 0..π, f θ := by
    simpa only [he,neg_zero] using (integral_comp_neg (a := 0) (b := π) f).symm
  apply mul_neg_of_pos_of_neg pi_pos
  rw [← integral_add_adjacent_intervals hi'' hi',hr]
  exact add_neg hn' hn'

theorem knots_of_test (hr : 0 < r) (hδ : 0 < δ) (ht : Test (share 3 4 r)) :
    ∃ η : ℝ → Space, Knot η ∧ Isotopic (gamma 3 4 r) η ∧ AmbientIsotopic (gamma 3 4 r) η ∧
      C2Close δ η (gamma 3 4 r) ∧ energy η < energy (gamma 3 4 r) := by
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
  rw [Test,hB,hA] at ht
  have hf := admissible h
  apply descent hf.smooth_curve (hf.start.trans he) hf.knots hδ
  rw [← hf.start.trans he]
  exact (expansion h).drop (negative ht)

end KimKusner.Mixed
