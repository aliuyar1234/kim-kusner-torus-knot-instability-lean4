module

public import KimKusner.Ambient
public import KimKusner.Descent

/-! Transfer to the radius variable and construct a smooth isotopy in the C² neighborhood. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set Filter Topology
open scoped ContDiff

def share (p q : ℕ) (r : ℝ) := 1/(1+((p:ℝ)/q)^2*r^2)

variable {p q : ℕ} {r b δ : ℝ}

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

theorem c2_limit {F : ℝ → ℝ → Space} (h : ContDiff ℝ ∞ F.uncurry) (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝 (0:ℝ), C2Close δ (F e) (F 0) := by
  have near (G : ℝ → ℝ → Space) (hg : ContDiff ℝ ∞ G.uncurry) :
      ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π, dist (G e t) (G 0 t) < δ := by
    have ho : IsOpen {z : ℝ × ℝ | dist (G z.1 z.2) (G 0 z.2) < δ} :=
      isOpen_lt (hg.continuous.dist (hg.continuous.comp (f := fun z : ℝ × ℝ => (0,z.2))
        (by fun_prop))) continuous_const
    obtain ⟨u,v,hu,_,hu',hv,hsub⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
      (isCompact_Icc (a := -π) (b := π)) ho (by
        rintro ⟨e,t⟩ ⟨he,_⟩; change e = 0 at he; subst e; exact (dist_self (G 0 t)).trans_lt hδ)
    filter_upwards [hu.mem_nhds (hu' rfl)] with e he
    intro t ht
    exact @hsub (e,t) ⟨he,hv ht⟩
  have h₁ := partial_smooth h
  have h₂ := partial_smooth (F := fun e => deriv (F e)) h₁
  filter_upwards [near F h,near (fun e => deriv (F e)) h₁,near (fun e => deriv (deriv (F e))) h₂]
    with e he he' he'' using fun t ht => ⟨he t ht,he' t ht,he'' t ht⟩

def Isotopic (γ η : ℝ → Space) : Prop :=
  ∃ F : ℝ → ℝ → Space, ContDiff ℝ ∞ F.uncurry ∧ F 0 = γ ∧ F 1 = η ∧ ∀ s ∈ Icc (0:ℝ) 1, Knot (F s)

theorem descent {γ : ℝ → Space} {F : ℝ → ℝ → Space} (hs : ContDiff ℝ ∞ F.uncurry)
    (h₀ : F 0 = γ) (hk : ∀ᶠ e in 𝓝 0, Knot (F e)) (hδ : 0 < δ)
    (hdrop : ∀ᶠ e in 𝓝[≠] (0:ℝ), energy (F e) < energy γ) :
    ∃ η : ℝ → Space, Knot η ∧ Isotopic γ η ∧ AmbientIsotopic γ η ∧
      C2Close δ η γ ∧ energy η < energy γ := by
  subst γ
  obtain ⟨d,hd,ha⟩ := Ambient.nearby hk.self_of_nhds
  obtain ⟨u,hu,hsub⟩ := Metric.eventually_nhds_iff.mp hk
  have hu' : ∀ᶠ e : ℝ in 𝓝 0, dist e 0 < u := Metric.ball_mem_nhds _ hu
  have hnear := hu'.and ((c2_limit hs hδ).and (c2_limit hs hd))
  obtain ⟨e,he,he₀,he',he''⟩ := (hdrop.and (nhdsWithin_le_nhds hnear)).exists
  have hF := hsub he₀
  refine ⟨F e,hF,?_,ha _ hF he'',he',he⟩
  refine ⟨fun s => F (s*e),?_,by simp,by simp,?_⟩
  · exact hs.comp (f := fun z : ℝ × ℝ => (z.1*e,z.2)) (by fun_prop)
  · intro s hs
    apply hsub
    rw [Real.dist_eq,sub_zero] at he₀
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt he₀

theorem negative_variation_large (hp : 10 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hr : 0 < r)
    (hm : IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r) :
    ∃ k : ℤ, k ≠ 0 ∧ 2*|k| ≤ (p:ℤ) ∧ Aligned p q k ∧
      let F := Path.curve (Path.base p q (share p q r)) p q k
      F 0 = gamma p q r ∧ HasDerivAt (energy ∘ F) 0 0 ∧ deriv (deriv (energy ∘ F)) 0 < 0 ∧
      ∀ᶠ e in 𝓝[≠] (0:ℝ), energy (F e) < energy (gamma p q r) := by
  have hp₀ : 0 < p := by omega
  have hq := hp₀.trans hpq
  have hb := (share_bij hp₀ hq).mapsTo hr
  obtain ⟨k,hk,hk',hal,_,hn⟩ := negative_mode hp hpq hc hb ((min_iff hp₀ hq hc hr).mp hm)
  have ht := Path.expansion hp₀ hpq hc hb hk
  refine ⟨k,hk,hk',hal,starts_at hp₀ hq hr k,ht.first,ht.second.deriv.trans_lt (by linarith),?_⟩
  rw [← starts_at hp₀ hq hr k]; exact ht.drop hn

/-- Local instability for the original shorter-arc energy. We give both a smooth path
of embeddings and a level-preserving homeomorphism of the ambient cylinder. -/
theorem knots_large (hp : 10 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hr : 0 < r)
    (hm : IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r) (hδ : 0 < δ) :
    ∃ η : ℝ → Space, Knot η ∧ Isotopic (gamma p q r) η ∧ AmbientIsotopic (gamma p q r) η ∧
      C2Close δ η (gamma p q r) ∧ energy η < energy (gamma p q r) := by
  obtain ⟨k,_,_,_,h₀,_,_,hd⟩ := negative_variation_large hp hpq hc hr hm
  have hp₀ : 0 < p := by omega
  have hq := hp₀.trans hpq
  exact descent (Path.smooth_curve _ _ _ _) h₀
    (Path.knots hp₀ hq hc ((share_bij hp₀ hq).mapsTo hr) k) hδ hd

end KimKusner
