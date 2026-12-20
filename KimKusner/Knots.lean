module

public import KimKusner.Transport

/-! Transfer the minimizing orbit and the negative variation to the radius variable. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set

def share (p q : ℕ) (r : ℝ) := 1/(1+((p:ℝ)/q)^2*r^2)

variable {p q : ℕ} {r : ℝ}

theorem share_bij (hp : 0 < p) (hq : 0 < q) : BijOn (share p q) (Ioi 0) (Ioo 0 1) := by
  let h := (p:ℝ)/q
  have hh : 0 < h := by unfold h; positivity
  refine ⟨?_,?_,?_⟩
  · intro r hr
    change 0 < r at hr
    change 1/(1+h^2*r^2) ∈ Ioo 0 1
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))⟩
  · intro r hr s hs he
    change 0 < r at hr
    change 0 < s at hs
    change 1/(1+h^2*r^2) = 1/(1+h^2*s^2) at he
    rw [one_div,one_div,inv_inj,add_right_inj] at he
    exact (sq_eq_sq₀ hr.le hs.le).mp (mul_left_cancel₀ (pow_ne_zero 2 hh.ne') he)
  · rintro b ⟨hb,hb'⟩
    have ha := sub_pos.mpr hb'
    refine ⟨√((1-b)/b)/h,show 0 < √((1-b)/b)/h by positivity,?_⟩
    change 1/(1+h^2*(√((1-b)/b)/h)^2) = b
    rw [div_pow (√((1-b)/b)) h, sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
    field_simp; ring

theorem starts_at (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (k : ℤ) :
    Path.curve (Path.base p q (share p q r)) p q k 0 = gamma p q r := by
  let b := share p q r
  let h := (p:ℝ)/q
  let α := Path.base p q b
  have hh : 0 < h := by unfold h; positivity
  have hb : b ∈ Ioo 0 1 := (share_bij hp hq).mapsTo hr
  obtain ⟨hc,hs,hA,_⟩ := Path.base_coords hp hq hb
  have heA : cos α = r/√(1+r^2) := by
    rw [← sq_eq_sq₀ hc.le (by positivity), hA, div_pow r, sq_sqrt (by positivity)]
    change (1-b)/(1-b+b*h^2) = _
    have hm : 0 < 1-b+b*h^2 := add_pos (sub_pos.mpr hb.2) (mul_pos hb.1 (by positivity))
    rw [div_eq_div_iff hm.ne' (by positivity), show b = 1/(1+h^2*r^2) from rfl]
    field_simp; ring
  have heB : sin α = 1/√(1+r^2) := by
    rw [← sq_eq_sq₀ hs.le (by positivity), sin_sq, heA, div_pow, div_pow, sq_sqrt (by positivity)]
    field_simp; ring
  funext t
  change Path.curve α p q k 0 t = _
  simp [Path.curve, Path.angle, gamma, heA, heB]

theorem gamma_knot (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (hr : 0 < r) :
    Knot (gamma p q r) := by
  obtain ⟨ha,hb,_⟩ := Path.base_coords hp hq ((share_bij hp hq).mapsTo hr)
  rw [← starts_at hp hq hr 1]
  apply Path.knot hp hq hc; simpa [Path.angle] using And.intro ha hb

theorem gamma_energy (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (hr : 0 < r) :
    energy (gamma p q r) = orbit p q (share p q r) := by
  rw [energy_eq_mobius (gamma_knot hp hq hc hr), ← starts_at hp hq hr 1, Path.mobius_curve,
    Path.at_zero hp hq ((share_bij hp hq).mapsTo hr)]

theorem min_iff (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (hr : 0 < r) :
    IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r ↔
    IsMinOn (orbit p q) (Ioo 0 1) (share p q r) := by
  rw [isMinOn_iff,isMinOn_iff]
  have h := share_bij hp hq
  constructor
  · intro hm b hb
    obtain ⟨s,hs,rfl⟩ := h.surjOn hb
    rw [← gamma_energy hp hq hc hr, ← gamma_energy hp hq hc hs]; exact hm s hs
  · intro hm s hs
    rw [gamma_energy hp hq hc hr, gamma_energy hp hq hc hs]; exact hm _ (h.mapsTo hs)

theorem unique_radius (hp : 2 ≤ p) (hpq : p < q) (hc : p.Coprime q) :
    ∃! r : ℝ, 0 < r ∧ IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r := by
  have hp₀ : 0 < p := by omega
  have hq := hp₀.trans hpq
  have h := share_bij hp₀ hq
  obtain ⟨b,⟨hb,hm⟩,hu⟩ := unique_minimizer hp hpq hc
  obtain ⟨r,hr,rfl⟩ := h.surjOn hb
  refine ⟨r,⟨hr,(min_iff hp₀ hq hc hr).mpr hm⟩,?_⟩
  rintro s ⟨hs,hm'⟩
  exact h.injOn hs hr (hu _ ⟨h.mapsTo hs,(min_iff hp₀ hq hc hs).mp hm'⟩)

theorem gamma_avoids_north (p q : ℕ) (hr : 0 < r) (t : ℝ) :
    gamma p q r t ≠ Stereo.pole (LinearIsometryEquiv.refl ℝ Space) := by
  intro he
  have hn : r/√(1+r^2) ≠ 0 := by positivity
  have hx := congrArg (fun x : Space => x 0) he
  have hy := congrArg (fun x : Space => x 1) he
  change r/√(1+r^2) * cos (p*t) = 0 at hx
  change r/√(1+r^2) * sin (p*t) = 0 at hy
  have hu := sin_sq_add_cos_sq ((p:ℝ)*t)
  rw [(mul_eq_zero.mp hx).resolve_left hn,(mul_eq_zero.mp hy).resolve_left hn] at hu
  norm_num at hu

theorem negative_latitude (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) (hr : 0 < r)
    {k : ℤ} (hk : k ≠ 0) (hn : π*(∫ θ in -π..π, meanQuad p q k (share p q r) θ) < 0) :
    NegativeVariation (gamma p q r) := by
  have hq := hp.trans hpq
  have hb := (share_bij hp hq).mapsTo hr
  exact ⟨_,starts_at hp hq hr k,Path.smooth_curve _ _ _ _,Path.periodic _ _ _ _,
    Path.on_sphere _ _ _ _,Path.knots hp hq hc hb k,_,hn,Path.expansion hp hpq hc hb hk⟩

theorem negative_variation_large (hp : 10 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hr : 0 < r)
    (hm : IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r) : NegativeVariation (gamma p q r) := by
  have hp₀ : 0 < p := by omega
  have hq := hp₀.trans hpq
  have hb := (share_bij hp₀ hq).mapsTo hr
  obtain ⟨k,hk,_,_,_,hn⟩ := negative_mode hp hpq hc hb ((min_iff hp₀ hq hc hr).mp hm)
  exact negative_latitude hp₀ hpq hc hr hk hn

/-- No numerical certificate is needed in this range. -/
theorem knots_large (hp : 10 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hr : 0 < r)
    (hm : IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r) : Unstable (gamma p q r) :=
  (negative_variation_large hp hpq hc hr hm).unstable

end KimKusner
