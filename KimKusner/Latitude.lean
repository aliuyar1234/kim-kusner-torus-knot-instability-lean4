module

public import KimKusner.Minimizer

/-! From the midpoint averages in the latitude variation to the dimensionless kernel. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set MeasureTheory intervalIntegral

/-- Coefficient before using stationarity. `u` here is the unscaled chord `1 - cos (p θ)`. -/
def quadratic (A B p q k u v w : ℝ) :=
  let L := A*p^2+B*q^2
  let D := A*u+B*v
  let E := B*u+A*v
  let c := √(A*B)*(q^2-p^2)/L
  let R := √(A*B)*(v-u)/D
  L/D*(((A-B)*(q^2-p^2)+k^2)/L-c^2*w-(E-D+(1-E)*w)/D+(4-2*w)*R*(R-c))

private lemma complete {D E F c R w t u v : ℝ} (hd : 0 < D)
    (h₁ : E-D = F*R*D) (h₂ : D*E-(R*D)^2 = u*v) :
    F*c+t-c^2*w - (E-D+(1-E)*w)/D + (4-2*w)*R*(R-c) =
    (4*c-F)*(R-c)+(4-w)*(R-c)^2+t-w*(D-u*v)/D^2 := by
  field_simp
  linear_combination -D*h₁ + w*h₂

private lemma rescale {a b m l u v w μ x F Z : ℝ} (hm : 0 < μ) (hd : 0 < a*u+b*v)
    (h₁ : μ*(a*u+b*v)*Z = -x*m*(u-v)) (h₂ : m*x^2 = a*b*μ) :
    μ/(μ*(a*u+b*v))*(F*Z+(4-w)*Z^2+l^2/μ-w*(μ*(a*u+b*v)-m*μ*u*v)/(μ*(a*u+b*v))^2) =
      (H a b m l u v w - x*m*F*S a b u v)/μ := by
  have h₃ : μ*(a*u+b*v)^2*Z^2 = m*a*b*(u-v)^2 := by
    apply mul_left_cancel₀ hm.ne'
    linear_combination (μ*(a*u+b*v)*Z - x*m*(u-v))*h₁ + m*(u-v)^2*h₂
  unfold H S
  field_simp
  linear_combination F*(a*u+b*v)*h₁ + (4-w)*h₃

def correction (A B m p q : ℝ) :=
  let x := √(A*B)
  let c := x*(q^2-p^2)/(A*p^2+B*q^2)
  x*m*(4*c-(A-B)/x)

theorem latitude_formula {a b h p q k u v w : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a+b = 1)
    (hh : 0 < h) (hq : 0 < q) (hp : p = h*q) (hd : 0 < a*u+b*v) :
    let m := a+b*h^2
    let μ := h^2/m
    let A := a/m
    let B := b*μ
    quadratic A B p q k (h^2*u) v w =
      q^2*((H a b m (k/q) u v w - correction A B m p q*S a b u v)/μ) := by
  intro m μ A B
  let L := A*p^2+B*q^2
  let D := A*(h^2*u)+B*v
  let E := B*(h^2*u)+A*v
  let x := √(A*B)
  let R := x*(v-h^2*u)/D
  let c := x*(q^2-p^2)/L
  let F := (A-B)/x
  have hm : 0 < m := by unfold m; positivity
  have hμ : 0 < μ := by unfold μ; positivity
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hsum : A+B = 1 := by unfold A B μ; field_simp; unfold m; ring
  have hx : 0 < x := by unfold x; positivity
  have hx' : x^2 = A*B := sq_sqrt (by positivity)
  have hL : L = q^2*μ := by
    unfold L A B μ; rw [hp]; field_simp; linear_combination hs
  have hL' : 0 < L := by rw [hL]; positivity
  have hD : D = μ*(a*u+b*v) := by unfold D A B μ; ring
  have hD' : 0 < D := by rw [hD]; positivity
  have hR : R*D = x*(v-h^2*u) := div_mul_cancel₀ _ hD'.ne'
  have he : E-D = F*R*D := by
    rw [mul_assoc, hR, show F = (A-B)/x from rfl, ← mul_assoc, div_mul_cancel₀ _ hx.ne']
    unfold E D; ring
  have hdet : D*E-(R*D)^2 = h^2*u*v := by
    rw [hR, mul_pow, hx']; unfold D E
    linear_combination h^2*u*v*(A+B+1)*hsum
  have hc : c = x*(1-h^2)/μ := by unfold c; rw [hL, hp]; field_simp
  have hz : μ*(a*u+b*v)*(R-c) = -x*m*(u-v) := by
    rw [mul_sub, ← hD, mul_comm D R, hR, hD, hc]
    field_simp; unfold m
    linear_combination (h^2*u-v)*hs
  have hmx : m*x^2 = a*b*μ := by rw [hx']; unfold A B; field_simp
  have hf : ((A-B)*(q^2-p^2)+k^2)/L = F*c+k^2/L := by unfold F c; field_simp
  change L/D*(((A-B)*(q^2-p^2)+k^2)/L-c^2*w-(E-D+(1-E)*w)/D+(4-2*w)*R*(R-c)) = _
  rw [hf, complete hD' he hdet, hL, hD, show k^2/(q^2*μ) = (k/q)^2/μ by ring,
    show h^2*u*v = m*μ*u*v by unfold μ; field_simp, mul_div_assoc, mul_assoc]
  exact congrArg (q^2 * ·) (rescale hμ hd hz hmx)

def meanQuad (p q : ℕ) (k : ℤ) (b θ : ℝ) :=
  let h := (p:ℝ)/q
  let m := 1-b+b*h^2
  quadratic ((1-b)/m) (b*(h^2/m)) p q k (chord (p*θ)) (V q θ) (W k θ)

variable {p q : ℕ} {k : ℤ} {b : ℝ}

theorem mean_integral (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) (hb : b ∈ Ioo 0 1)
    (hmin : IsMinOn (orbit p q) (Ioo 0 1) b)
    (hi : IntervalIntegrable (latitude p q k b) volume (-π) π) :
    IntervalIntegrable (meanQuad p q k b) volume (-π) π ∧
    (∫ θ in -π..π, meanQuad p q k b θ) =
      (q:ℝ)^2*((∫ θ in -π..π, latitude p q k b θ)/(((p:ℝ)/q)^2/(1-b+b*((p:ℝ)/q)^2))) := by
  let h := (p:ℝ)/q
  let m := 1-b+b*h^2
  let μ := h^2/m
  let c := correction ((1-b)/m) (b*μ) m p q
  let F (θ : ℝ) := (q:ℝ)^2*((latitude p q k b θ - c*slope p q b θ)/μ)
  have hq := hp.trans hpq
  have hh : 0 < h := by unfold h; positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have he : EqOn F (meanQuad p q k b) (uIcc (-π) π) := by
    intro θ hθ
    by_cases hn : θ = 0
    · simp [F, meanQuad, quadratic, hn, latitude, slope, H, S, U, V, W, chord]
    rw [uIcc_of_le (neg_le_self pi_pos.le)] at hθ
    have hd := den_pos hp hq hc hb.1 hb.2 (abs_le.mpr hθ) hn
    have hu : h^2*U p q θ = chord (p*θ) := mul_div_cancel₀ _ (pow_ne_zero 2 hh.ne')
    unfold meanQuad
    dsimp only
    rw [← hu]
    exact (latitude_formula (k := k) (w := W k θ) (sub_pos.mpr hb.2) hb.1 (by ring)
      hh hq' (div_mul_cancel₀ _ hq'.ne').symm hd).symm
  have hs := (orbit_int hp hpq hc hb.1 hb.2).2.const_mul c
  constructor
  · exact IntervalIntegrable.congr (he.mono uIoc_subset_uIcc) (((hi.sub hs).div_const μ).const_mul _)
  · rw [← integral_congr he]
    unfold F
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_sub hi hs, intervalIntegral.integral_const_mul,
      stationary hp hpq hc hb.1 hb.2 hmin, mul_zero, sub_zero]

/-- For every orbit minimizer, a nonzero aligned mode has negative averaged coefficient. -/
theorem negative_mode (hp : 10 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hb : b ∈ Ioo 0 1)
    (hmin : IsMinOn (orbit p q) (Ioo 0 1) b) :
    ∃ k : ℤ, k ≠ 0 ∧ 2*|k| ≤ (p:ℤ) ∧ Aligned p q k ∧
      IntervalIntegrable (meanQuad p q k b) volume (-π) π ∧
      π*(∫ θ in -π..π, meanQuad p q k b θ) < 0 := by
  obtain ⟨k,hk,hbound,hal⟩ := pick_mode (by omega) hc
  obtain ⟨_,hi,hneg⟩ := circle_sign hp hpq hc hb.1 hb.2 hal hbound
  have hp₀ : 0 < p := by omega
  obtain ⟨hi',he⟩ := mean_integral hp₀ hpq hc hb hmin hi
  refine ⟨k,hk,hbound,hal,hi',?_⟩
  have ha := sub_pos.mpr hb.2
  have hb' := hb.1
  have hq := hp₀.trans hpq
  rw [he]
  exact mul_neg_of_pos_of_neg pi_pos (mul_neg_of_pos_of_neg (by positivity)
    (div_neg_of_neg_of_pos (hneg (stationary hp₀ hpq hc hb.1 hb.2 hmin)) (by positivity)))

end KimKusner
