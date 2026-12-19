module

public import KimKusner.Grid
public import KimKusner.Knots

/-! The small-winding latitude proof, conditional only on compact cell enclosures.
The mixed field for (3,4) has a different quadratic coefficient. -/

@[expose] public noncomputable section
namespace KimKusner.Grid
open Real Set Filter Topology intervalIntegral

def tail (a b m l : ℝ) := m*(4*b+2/(a*64))/a^2 + l^2/a

variable {a b m l u v w : ℝ}

theorem tailS (ha : 0 < a) (hb : 0 < b) (hu : 128 ≤ u) (hv : 0 ≤ v) (hv' : v ≤ 2) :
    0 ≤ S a b u v ∧ S a b u v ≤ 1/a^2*(1/u) := by
  have hu' : 0 < u := by linarith
  have huv : 0 ≤ u-v := by linarith
  have hd : a*u ≤ a*u+b*v := le_add_of_nonneg_right (by positivity)
  unfold S
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ u/(a*u)^2 := by gcongr; linarith
    _ = _ := by field_simp

theorem tailH (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hu : 128 ≤ u) (hv : 0 ≤ v)
    (hv' : v ≤ 2) (hw : 0 ≤ w) (hw' : w ≤ 2) : H a b m l u v w ≤ tail a b m l*(1/u) := by
  have hu' : 0 < u := by linarith
  have huv : 0 ≤ u-v := by linarith
  have hd : a*u ≤ a*u+b*v := le_add_of_nonneg_right (by positivity)
  have h₁ : m*(4-w)*a*b*(u-v)^2/(a*u+b*v)^3 ≤ m*4*a*b*u^2/(a*u)^3 := by
    have : 0 ≤ 4-w := by linarith
    gcongr <;> linarith
  have h₂ : l^2/(a*u+b*v) ≤ l^2/(a*u) := by gcongr
  have h₃ : m*w*u*v/(a*u+b*v)^3 ≤ m*2*u*2/(a*u)^3 := by gcongr
  unfold H tail
  apply (add_le_add ((sub_le_self _ (by positivity)).trans (add_le_add h₁ h₂)) h₃).trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hu hm.le]

def Left (p : ℕ) (h l b : ℝ) := Test p h l (1/(1-b)^2) (fun u v _ => S (1-b) b u v)
def Right (p : ℕ) (h l b : ℝ) := Test p h l 0 (fun u v _ => -S (1-b) b u v)
def Quad (p : ℕ) (h l b : ℝ) :=
  let a := 1-b
  let m := a+b*h^2
  Test p h l (tail a b m l) (H a b m l)

variable {p q : ℕ} {k : ℤ} {lo hi r δ : ℝ}

private lemma pos {h z : ℝ} (hh : 0 < h) (hb : b ∈ Ioo 0 1) (hz : 0 < z) (hz' : z ≤ π/h)
    (x : ℝ) : (1-b)*scaled h z + b*chord x ≠ 0 := by
  have hu := scaled_pos hh (by rwa [abs_of_pos hz]) hz.ne'
  exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hb.2) hu)
    (mul_nonneg hb.1.le (chord_nonneg _))).ne'

/-- Only the two compact S bounds are needed to localize the minimizing share. -/
theorem bracket (hp : 2 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hal : Aligned p q k)
    (hb : b ∈ Ioo 0 1) (hm : IsMinOn (orbit p q) (Ioo 0 1) b)
    (hl : lo ∈ Ioo 0 1) (hr : hi ∈ Ioo 0 1) (hL : Left p (p/q) (k/q) lo)
    (hR : Right p (p/q) (k/q) hi) : b ∈ Ioo lo hi := by
  have hp₀ : 0 < p := by omega
  have hq := hp₀.trans hpq
  have hh : 0 < (p:ℝ)/q := by positivity
  have h₁ : (∫ θ in -π..π, slope p q lo θ) < 0 := by
    refine (negative hp₀ hq hc hal (F := fun u v _ => S (1-lo) lo u v) (C := 1/(1-lo)^2)
      (by positivity) hL ?_ ?_ ?_).2
    · intro j; unfold sector S scaled chord; fun_prop
    · intro j z hz hz'
      apply ContinuousAt.div (by unfold scaled chord; fun_prop) (by unfold scaled chord; fun_prop)
      exact pow_ne_zero _ (pos hh hl hz hz' _)
    · exact fun _ _ _ hu hv hv' _ _ => (tailS (sub_pos.mpr hl.2) hl.1 hu hv hv').2
  have h₂ : (∫ θ in -π..π, -slope p q hi θ) < 0 := by
    refine (negative hp₀ hq hc hal (F := fun u v _ => -S (1-hi) hi u v) (C := 0)
      le_rfl hR ?_ ?_ ?_).2
    · intro j; unfold sector S scaled chord; fun_prop
    · intro j z hz hz'
      apply ContinuousAt.neg
      apply ContinuousAt.div (by unfold scaled chord; fun_prop) (by unfold scaled chord; fun_prop)
      exact pow_ne_zero _ (pos hh hr hz hz' _)
    · intro u v w hu hv hv' _ _
      rw [zero_mul,neg_nonpos]
      exact (tailS (sub_pos.mpr hr.2) hr.1 hu hv hv').1
  rw [intervalIntegral.integral_neg,neg_lt_zero] at h₂
  have he := stationary hp₀ hpq hc hb.1 hb.2 hm
  have hs := strict_slope hp hpq hc
  exact ⟨(hs.lt_iff_lt hl hb).mp (h₁.trans_eq he.symm),(hs.lt_iff_lt hb hr).mp (he.trans_lt h₂)⟩

theorem coefficient (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) (hal : Aligned p q k)
    (hb : b ∈ Ioo 0 1) (hm : IsMinOn (orbit p q) (Ioo 0 1) b) (ht : Quad p (p/q) (k/q) b) :
    π*(∫ θ in -π..π, meanQuad p q k b θ) < 0 := by
  have hq := hp.trans hpq
  have hh : 0 < (p:ℝ)/q := by positivity
  have ha := sub_pos.mpr hb.2
  have hb' := hb.1
  have hm' : 0 < 1-b+b*((p:ℝ)/q)^2 := by positivity
  unfold Quad at ht
  dsimp only at ht
  obtain ⟨hi,hs⟩ := negative hp hq hc hal (by unfold tail; positivity) ht
    (by intro j; unfold sector H scaled chord; fun_prop) (by
      intro j z hz hz'
      have hn := pos hh hb hz hz' (z+phase p j)
      unfold sector H scaled chord
      fun_prop (disch := first | exact hn | exact pow_ne_zero _ hn | exact pow_ne_zero _ hh.ne'))
    (fun _ _ _ => tailH ha hb' hm')
  rw [(mean_integral hp hpq hc hb hm (k := k) hi).2]
  exact mul_neg_of_pos_of_neg pi_pos (mul_neg_of_pos_of_neg (by positivity)
    (div_neg_of_neg_of_pos hs (by positivity)))

/-- Reduction to the three tests on the compact grid. The bounds from `check.cpp`
are explicit hypotheses; Lean does not execute that program. -/
theorem knots_of_tests (hp : 2 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hk : k ≠ 0)
    (hal : Aligned p q k) (hl : lo ∈ Ioo 0 1) (hu : hi ∈ Ioo 0 1)
    (hL : Left p (p/q) (k/q) lo) (hR : Right p (p/q) (k/q) hi)
    (hQ : ∀ b ∈ Icc lo hi, Quad p (p/q) (k/q) b) (hr : 0 < r)
    (hm : IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r) (hδ : 0 < δ) :
    ∃ η : ℝ → Space, Knot η ∧ Isotopic (gamma p q r) η ∧ AmbientIsotopic (gamma p q r) η ∧
      C2Close δ η (gamma p q r) ∧ energy η < energy (gamma p q r) := by
  have hp₀ : 0 < p := by omega
  have hq := hp₀.trans hpq
  have hb := (share_bij hp₀ hq).mapsTo hr
  have hm' := (min_iff hp₀ hq hc hr).mp hm
  have hi := bracket hp hpq hc hal hb hm' hl hu hL hR
  have hn := coefficient hp₀ hpq hc hal hb hm' (hQ _ (Ioo_subset_Icc_self hi))
  apply descent (Path.smooth_curve _ _ _ _) (starts_at hp₀ hq hr k) (Path.knots hp₀ hq hc hb k) hδ
  rw [← starts_at hp₀ hq hr k]
  exact (Path.expansion hp₀ hpq hc hb hk).drop hn

end KimKusner.Grid
