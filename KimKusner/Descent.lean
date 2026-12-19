module

public import KimKusner.Average
public import KimKusner.Regularization

/-! Integrate the variation of the midpoint kernel, including the diagonal. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Filter Topology Set MeasureTheory intervalIntegral
open scoped ContDiff

namespace Path

theorem Taylor.drop {f : ℝ → ℝ} {a c : ℝ} (h : Taylor f a 0 c) (hc : c < 0) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), f e < a := by
  have hs := h.second.tendsto_slope.eventually_lt_const (show 2*c < 0 by linarith)
  simp only [eventually_nhdsWithin_iff, mem_compl_singleton_iff, slope_def_field, h.first.deriv,
    sub_zero, div_neg_iff] at hs
  have he : ∀ᶠ e in 𝓝 0, ContinuousAt f e :=
    (h.smooth.eventually (by simp)).mono fun _ hx => hx.continuousAt
  obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (he.and hs)
  rw [← h.value, eventually_nhdsWithin_iff]
  filter_upwards [Ioo_mem_nhds hl hu] with e h₁ hn
  rcases (mem_compl_singleton_iff.mp hn).lt_or_gt with h₂|h₂
  · have hi : Icc e 0 ⊆ Ioo l u := Icc_subset_Ioo h₁.1 hu
    have hm : StrictMonoOn f (Icc e 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun _ hx => (hsub (hi hx)).1.continuousWithinAt)
      rw [interior_Icc]
      intro x hx
      exact ((hsub (hi (Ioo_subset_Icc_self hx))).2 hx.2.ne).resolve_right
        (fun h => hx.2.not_ge h.2.le) |>.1
    exact hm (left_mem_Icc.mpr h₂.le) (right_mem_Icc.mpr h₂.le) h₂
  · have hi : Icc 0 e ⊆ Ioo l u := Icc_subset_Ioo hl h₁.2
    have hm : StrictAntiOn f (Icc 0 e) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun _ hx => (hsub (hi hx)).1.continuousWithinAt)
      rw [interior_Icc]
      intro x hx
      exact ((hsub (hi (Ioo_subset_Icc_self hx))).2 hx.1.ne').resolve_left
        (fun h => hx.1.not_ge h.2.le) |>.1
    exact hm (left_mem_Icc.mpr h₂.le) (right_mem_Icc.mpr h₂.le) h₂

variable {p q : ℕ} {b : ℝ} {k : ℤ}

def base (p q : ℕ) (b : ℝ) := arccos √((1-b)/(1-b+b*((p:ℝ)/q)^2))

theorem base_coords (hp : 0 < p) (hq : 0 < q) (hb : b ∈ Ioo 0 1) :
    let h := (p:ℝ)/q
    let m := 1-b+b*h^2
    let α := base p q b
    0 < cos α ∧ 0 < sin α ∧ cos α^2 = (1-b)/m ∧ sin α^2 = b*(h^2/m) := by
  intro h m α
  have hh : 0 < h := by unfold h; positivity
  have ha := sub_pos.mpr hb.2
  have hb' := hb.1
  have hm : 0 < m := by unfold m; positivity
  have h₁ : 0 < (1-b)/m := by positivity
  have h₂ : (1-b)/m ≤ 1 := (div_le_one hm).mpr (le_add_of_nonneg_right (by positivity))
  have h₃ : 1-(1-b)/m = b*(h^2/m) := by field_simp; unfold m; ring
  have he : cos α = √((1-b)/m) := cos_arccos (by linarith [sqrt_nonneg ((1-b)/m)]) (sqrt_le_one.mpr h₂)
  have he' : sin α = √(b*(h^2/m)) := by
    rw [show α = arccos √((1-b)/m) from rfl, sin_arccos, sq_sqrt h₁.le, h₃]
  rw [he,he',sq_sqrt h₁.le,sq_sqrt (by positivity)]
  exact ⟨by positivity,by positivity,rfl,rfl⟩

private lemma base_data (hp : 0 < p) (hq : 0 < q) (hb : b ∈ Ioo 0 1) :
    let h := (p:ℝ)/q
    let μ := h^2/(1-b+b*h^2)
    let α := base p q b
    0 < μ ∧ cos α^2*(p:ℝ)^2+sin α^2*(q:ℝ)^2 = μ*q^2 ∧
    ∀ θ : ℝ, cos α^2*chord (p*θ)+sin α^2*chord (q*θ) = μ*den p q b θ := by
  intro h μ α
  obtain ⟨_,_,h₁,h₂⟩ := base_coords hp hq hb
  have hh : 0 < h := by unfold h; positivity
  have ha := sub_pos.mpr hb.2
  have hb' := hb.1
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hm : 0 < 1-b+b*h^2 := by positivity
  refine ⟨by unfold μ; positivity,?_,?_⟩
  · rw [h₁,h₂]
    change (1-b)/(1-b+b*h^2)*(p:ℝ)^2+b*μ*(q:ℝ)^2 = _
    rw [show (p:ℝ) = h*q by unfold h; field_simp]; unfold μ; ring
  · intro θ
    rw [h₁,h₂,den,U,V]; unfold μ h; field_simp

theorem at_zero (hp : 0 < p) (hq : 0 < q) (hb : b ∈ Ioo 0 1) (k : ℤ) :
    energy (base p q b) p q k 0 = orbit p q b := by
  let α := base p q b
  obtain ⟨hμ,hL,hD⟩ := base_data hp hq hb
  have he (θ t : ℝ) : raw α p q k 0 θ t = kernel p q b θ := by
    have hs : speedSq α p q k 0 t = cos α^2*p^2+sin α^2*q^2 := by
      simp [speedSq, angle]; ring
    have ht (s : ℝ) : speedSq α p q k 0 s = speedSq α p q k 0 t := by simp [speedSq, angle]
    have hd : gap α p q k 0 θ t = cos α^2*chord (p*θ)+sin α^2*chord (q*θ) := by
      simp [gap, angle, chord, sq]
    rw [raw, speeds, ht, ht (t-θ/2), mul_self_sqrt (speed_pos (by positivity) (by positivity)).le,
      hs, hd, hL, hD, mul_div_mul_left _ _ hμ.ne']; rfl
  change 4+(∫ θ in -π..π, ∫ t in -π..π, raw α p q k 0 θ t)/2 = _
  simp_rw [he, intervalIntegral.integral_const, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, orbit]; ring

end Path

open Regularization

/-- The same argument applies to latitude modes and the normalized mixed variation.
We only require the midpoint calculations at distinct points. -/
theorem energy_taylor {C : ℝ → ℝ → Space} {Q : ℝ → ℝ} (hc : ContDiff ℝ ∞ C.uncurry)
    (hk : ∀ᶠ e in 𝓝 0, Knot (C e))
    (hQ : ∀ θ ∈ Icc (-π) π, θ ≠ 0 →
      (∫ t in -π..π, deriv (fun e => density (C e) θ t) 0) = 0 ∧
      (∫ t in -π..π, deriv (deriv (fun e => density (C e) θ t)) 0) = 4*π*Q θ) :
    Path.Taylor (energy ∘ C) (energy (C 0)) 0 (π*(∫ θ in -π..π, Q θ)) := by
  let G (e θ : ℝ) := ∫ t in -π..π, extended (C e) θ t
  let F (e : ℝ) := ∫ θ in -π..π, G e θ
  have h₀ := hk.self_of_nhds
  have hπ := neg_le_self pi_pos.le
  have hg (θ : ℝ) (ht : θ ∈ Icc (-π) π) : ContDiffAt ℝ ∞ G.uncurry (0,θ) :=
    smooth_integral (f := fun y : ℝ × ℝ => extended (C y.1) y.2) hπ (fun _ _ => smooth_extended hc h₀ ht)
  have hf : ContDiffAt ℝ ∞ F 0 := smooth_integral hπ hg
  have hm (θ : ℝ) (ht : θ ∈ Icc (-π) π) (hn : θ ≠ 0) :
      deriv (fun e => G e θ) 0 = 0 ∧
      deriv (deriv (fun e => G e θ)) 0 = 4*π*Q θ := by
    have hs' (t : ℝ) (_ : t ∈ Icc (-π) π) :
        ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => extended (C y.1) θ y.2) (0,t) :=
      (smooth_extended hc h₀ ht).fun_comp (f := fun y : ℝ × ℝ => ((y.1,θ),y.2)) (0,t) (by fun_prop)
    obtain ⟨he,he'⟩ := derivatives (F := fun e => extended (C e) θ) hπ hs'
    have hj (t : ℝ) : (fun e => extended (C e) θ t) =ᶠ[𝓝 0] fun e => density (C e) θ t :=
      hk.mono fun _ h => extended_eq h hn t
    unfold G
    rw [he,he']
    simp_rw [fun t => (hj t).deriv_eq,fun t => (hj t).deriv.deriv_eq]
    exact hQ θ ht hn
  have hn : ∀ᵐ θ : ℝ, θ ≠ 0 := by simp [ae_iff]
  have ht {θ : ℝ} (h : θ ∈ uIoc (-π) π) : θ ∈ Icc (-π) π := by
    rw [uIoc_of_le hπ] at h; exact Ioc_subset_Icc_self h
  obtain ⟨hd₁,hd₂⟩ := derivatives hπ hg
  have hf₁ : deriv F 0 = 0 := by
    apply hd₁.trans
    convert intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) ?_ using 1
    · simp
    · filter_upwards [hn] with θ hn' using fun hθ => (hm θ (ht hθ) hn').1
  have hf₂ : deriv (deriv F) 0 = 4*π*(∫ θ in -π..π, Q θ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply hd₂.trans; apply intervalIntegral.integral_congr_ae
    filter_upwards [hn] with θ hn' using fun hθ => (hm θ (ht hθ) hn').2
  have he : energy ∘ C =ᶠ[𝓝 0] fun e => 4+F e/2 := by
    filter_upwards [hk] with e h
    rw [Function.comp_apply,energy_eq_mobius h,mobius]
    congr 2
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hn] with θ hn'
    intro _; unfold G; simp_rw [extended_eq h hn']
  have hd' : deriv (energy ∘ C) =ᶠ[𝓝 0] fun e => deriv F e/2 := by
    filter_upwards [he.deriv] with e he'
    rw [he', deriv_const_add, deriv_div_const]
  have hsm : ContDiffAt ℝ 2 (energy ∘ C) 0 :=
    (contDiffAt_const.add ((hf.of_le (by simp)).div_const _)).congr_of_eventuallyEq he
  refine ⟨hsm,rfl,?_,?_⟩
  · refine (hsm.differentiableAt (by norm_num)).hasDerivAt.congr_deriv ?_
    rw [hd'.eq_of_nhds]; simp [hf₁]
  · refine ((hsm.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt.congr_deriv ?_
    rw [hd'.deriv_eq, deriv_div_const, hf₂]; ring

namespace Path
variable {p q : ℕ} {b : ℝ} {k : ℤ}

theorem knots (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (hb : b ∈ Ioo 0 1) (k : ℤ) :
    ∀ᶠ e in 𝓝 0, Knot (curve (base p q b) p q k e) := by
  refine near_knots (smooth_curve _ _ _ _) ?_ (periodic _ _ _ _) (on_sphere _ _ _ _)
  obtain ⟨ha,hb',_⟩ := base_coords hp hq hb
  apply knot hp hq hc; simpa [angle] using And.intro ha hb'

theorem expansion (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) (hb : b ∈ Ioo 0 1) (hk : k ≠ 0) :
    let C := curve (base p q b) p q k
    Taylor (KimKusner.energy ∘ C) (KimKusner.energy (C 0)) 0 (π*(∫ θ in -π..π, meanQuad p q k b θ)) := by
  let α := base p q b
  have hq := hp.trans hpq
  apply energy_taylor (smooth_curve _ _ _ _) (knots hp hq hc hb k)
  intro θ ht hn
  obtain ⟨hμ,hL,hD⟩ := base_data hp hq hb
  obtain ⟨ha,hb',h₁,h₂⟩ := base_coords hp hq hb
  have hl : 0 < cos α^2*(p:ℝ)^2+sin α^2*(q:ℝ)^2 := by rw [hL]; positivity
  have hd : 0 < cos α^2*chord (p*θ)+sin α^2*chord (q*θ) := by
    rw [hD]; exact mul_pos hμ (den_pos hp hq hc hb.1 hb.2 (abs_le.mpr ht) hn)
  simp_rw [density_curve]
  have h := midpoint hk ha.le hb'.le hl hd
  rw [h₁,h₂] at h
  exact h

end Path
end KimKusner
