module

public import KimKusner.Regularization
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A sufficiently small C¹ displacement on a smooth knot has a small Lipschitz
extension to four-space that vanishes at the origin. -/

@[expose] public noncomputable section
namespace KimKusner.Ambient
open Real Set Function
open scoped NNReal

variable {γ η : ℝ → Space} {δ : ℝ}

private lemma reduce {f : ℝ → Space} (hf : Periodic f (2*π)) (x : ℝ) :
    ∃ y ∈ Icc (-π) π, f x = f y := by
  obtain ⟨y,hy,he⟩ := hf.exists_mem_Ioc two_pi_pos x (-π)
  rw [show -π+2*π = π by ring] at hy
  exact ⟨y,Ioc_subset_Icc_self hy,he⟩

private lemma increment (h : Knot γ) (h' : Knot η) (hc : C2Close δ η γ) (t θ : ℝ) :
    dist ((η-γ) (t+θ)) ((η-γ) t) ≤ δ*|θ| := by
  have hg := (contDiff_infty_iff_deriv.mp h.1).1
  have hf := (contDiff_infty_iff_deriv.mp h'.1).1
  have hp : Periodic (deriv (η-γ)) (2*π) := by
    intro x; rw [← deriv_comp_add_const, show (fun y => (η-γ) (y+2*π)) = η-γ from
      funext (h'.2.1.sub h.2.1)]
  have hb (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : ‖deriv (η-γ) x‖ ≤ δ := by
    obtain ⟨y,hy,he⟩ := reduce hp x
    rw [he,deriv_sub (hf y) (hg y),← dist_eq_norm]
    exact (hc y hy).2.1.le
  have he := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hf.sub hg) x) hb (mem_univ t) (mem_univ (t+θ))
  rwa [← dist_eq_norm,add_sub_cancel_left,Real.norm_eq_abs] at he

private lemma extension_on_range (h : Knot γ) (h' : Knot η) (hc : C2Close δ η γ)
    (K : ℝ≥0) (hδ : δ ≤ K) {m : ℝ} (hm : δ ≤ K*m)
    (hch : ∀ x ∈ Icc (-π) π, ∀ θ ∈ Icc (-π) π, m*|θ| ≤ dist (γ (x+θ)) (γ x)) :
    ∃ f : Space → Space, LipschitzOnWith K f (insert 0 (range γ)) ∧ f 0 = 0 ∧
      ∀ x, f (γ x) = η x-γ x := by
  classical
  let f (v : Space) := if v = 0 then 0 else η (invFun γ v)-v
  have h₀ : f 0 = 0 := by simp [f]
  have he (x : ℝ) : f (γ x) = η x-γ x := by
    have hn : γ x ≠ 0 := norm_ne_zero_iff.mp (by rw [(h.2.2.1 x).1]; norm_num)
    obtain ⟨n,hn'⟩ := h.2.2.2 _ x (invFun_eq ⟨x,rfl⟩ : γ (invFun γ (γ x)) = γ x)
    have hx := (h'.2.1.int_mul n) x
    rw [hn',add_sub_cancel] at hx
    rw [show f (γ x) = _ from ite_eq_right hn,hx]
  have hb (x : ℝ) : dist (f (γ x)) (f 0) ≤ K*dist (γ x) 0 := by
    obtain ⟨t,ht,he'⟩ := reduce h.2.1 x
    rw [he',he,h₀,dist_zero_right,← dist_eq_norm,dist_zero_right,(h.2.2.1 t).1,mul_one]
    exact (hc t ht).1.le.trans hδ
  refine ⟨f,LipschitzOnWith.of_dist_le_mul ?_,h₀,he⟩
  rintro u (rfl|⟨x,rfl⟩) v (rfl|⟨y,rfl⟩)
  · simp
  · rw [dist_comm,dist_comm (0:Space)]; exact hb y
  · exact hb x
  obtain ⟨t,ht,hy⟩ := reduce h.2.1 y
  obtain ⟨θ,hθ,hx⟩ := reduce (h.2.1.const_add t) (x-t)
  rw [add_sub_cancel] at hx
  rw [hy,hx,he,he]
  apply (increment h h' hc t θ).trans
  apply (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hch t ht θ hθ) K.coe_nonneg

theorem extension (h : Knot γ) : ∃ δ : ℝ, 0 < δ ∧ ∀ η, Knot η → C2Close δ η γ →
    ∃ g : Space → Space, LipschitzWith (1/4) g ∧ g 0 = 0 ∧ ∀ x, g (γ x) = η x-γ x := by
  obtain ⟨m,hm,hch⟩ := Regularization.chord_floor h
  let C := lipschitzExtensionConstant Space
  have hC : 0 < C := lipschitzExtensionConstant_pos _
  let K : ℝ≥0 := (1/4)/C
  have hK : (0:ℝ) < K := NNReal.coe_pos.mpr (by unfold K; positivity)
  refine ⟨min (K:ℝ) (K*m),lt_min hK (mul_pos hK hm),?_⟩
  intro η h' hc
  obtain ⟨f,hf,h₀,he⟩ := extension_on_range h h' hc K (min_le_left _ _) (min_le_right _ _) hch
  obtain ⟨g,hg,he'⟩ := hf.extend_finite_dimension
  rw [show lipschitzExtensionConstant Space * K = 1/4 from mul_div_cancel₀ _ hC.ne'] at hg
  exact ⟨g,hg,(he' (mem_insert _ _)).symm.trans h₀,fun x =>
    (he' (mem_insert_of_mem 0 (mem_range_self x))).symm.trans (he x)⟩

end KimKusner.Ambient
