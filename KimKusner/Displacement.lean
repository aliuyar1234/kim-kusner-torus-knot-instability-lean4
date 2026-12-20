module

public import KimKusner.Regularization
import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Extend a periodic deformation smoothly off the initial knot. Invert a scalar
coordinate locally. Compactness rules out a second branch in the same chart.
A smooth partition of unity glues the local extensions, also in the parameter. -/

public noncomputable section
namespace KimKusner.Ambient
open Real Set Filter Topology Function
open scoped ContDiff Manifold

variable {γ : ℝ → Space} {F : ℝ → ℝ → Space}

private lemma chart (h : Knot γ) (t : ℝ) : ∃ τ : Space → ℝ,
    ∀ᶠ x in 𝓝 (γ t), ContDiffAt ℝ ∞ τ x ∧ (x ∈ range γ → γ (τ x) = x) := by
  let p : Space →L[ℝ] ℝ := innerSL ℝ (deriv γ t)
  let f := p ∘ γ
  have hs : ContDiff ℝ ∞ f := p.contDiff.comp h.1
  have hd : deriv f t ≠ 0 := by
    have he := p.hasFDerivAt.comp_hasDerivAt t ((contDiff_infty_iff_deriv.mp h.1).1 t).hasDerivAt
    rw [show deriv f t = _ from he.deriv]
    exact inner_self_ne_zero.mpr (h.2.2.1 t).2
  have hf := (contDiff_infty_iff_deriv.mp hs).1
  have he := (hf t).hasDerivAt.hasFDerivAt_equiv hd
  let u := hs.contDiffAt.toOpenPartialHomeomorph f he (by simp)
  have hu : t ∈ u.source := hs.contDiffAt.mem_toOpenPartialHomeomorph_source he (by simp)
  let J := Icc (t-π) (t-π+2*π)
  have hfar : γ t ∉ γ '' (J \ u.source) := by
    rintro ⟨s,⟨hs',hn⟩,he'⟩
    have ht : |s-t| ≤ π := abs_le.mpr ⟨by linarith [hs'.1],by linarith [hs'.2]⟩
    have hc : cos (s-t) = 1 := (cos_eq_one_iff _).mpr (h.2.2.2 _ _ he')
    have hz : s-t = 0 := by
      by_contra hn'; exact (chord_pos ht hn').ne' (sub_eq_zero.mpr hc.symm)
    exact hn (sub_eq_zero.mp hz ▸ hu)
  have hclosed : IsClosed (γ '' (J \ u.source)) :=
    ((isCompact_Icc.diff u.open_source).image h.1.continuous).isClosed
  have h₁ : p (γ t) ∈ u.target := u.map_source hu
  have h₂ : ContinuousAt (u.symm ∘ p) (γ t) := (u.continuousAt_symm h₁).comp p.continuous.continuousAt
  have h₃ : deriv f (u.symm (p (γ t))) ≠ 0 := by
    change deriv f (u.symm (u t)) ≠ 0
    rwa [u.left_inv hu]
  refine ⟨u.symm ∘ p,?_⟩
  filter_upwards [hclosed.compl_mem_nhds hfar,
    p.continuous.continuousAt.preimage_mem_nhds (u.open_target.mem_nhds h₁),
    (((contDiff_infty_iff_deriv.mp hs).2.continuous.continuousAt).comp h₂).eventually_ne h₃]
    with x hx hy hv
  constructor
  · exact (u.contDiffAt_symm hy ((hf _).hasDerivAt.hasFDerivAt_equiv hv)
      hs.contDiffAt).comp x p.contDiff.contDiffAt
  · intro hm
    rw [← h.2.1.image_Icc two_pi_pos (t-π)] at hm
    obtain ⟨s,hs',rfl⟩ := hm
    have hsrc : s ∈ u.source := by by_contra hn; exact hx ⟨s,⟨hs',hn⟩,rfl⟩
    exact congrArg γ (u.left_inv hsrc)

@[expose] def region (N : Space) := {x : Space | 1/2 < ‖x‖ ∧ ‖x‖ < 2 ∧ x ≠ N}

/-- Keep the pole fixed and the extension supported away from zero and infinity. -/
theorem extension (h : Knot γ) (hs : ContDiff ℝ ∞ F.uncurry)
    (hp : ∀ e, Periodic (F e) (2*π)) {N : Space} (hn : ∀ t, γ t ≠ N) :
    ∃ G : ℝ → Space → Space, ContDiff ℝ ∞ G.uncurry ∧
      (∀ e x, x ∉ region N → G e x = 0) ∧ ∀ e t, G e (γ t) = F e t := by
  let A (z : ℝ × Space) := {v : Space | (z.2 ∉ region N → v = 0) ∧ ∀ t, γ t = z.2 → v = F z.1 t}
  have hc (z) : Convex ℝ (A z) := by
    rintro u ⟨hu,hu'⟩ v ⟨hv,hv'⟩ a b _ _ hab
    constructor
    · intro hx; simp [hu hx,hv hx]
    · intro t he; rw [hu' t he,hv' t he,← add_smul,hab,one_smul]
  have hclosed : IsClosed (range γ) := by
    rw [← h.2.1.image_Icc two_pi_pos 0]
    exact (isCompact_Icc.image h.1.continuous).isClosed
  have ho : IsOpen (region N) := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_ne_fun continuous_id continuous_const))
  suffices ∃ G : ℝ × Space → Space, ContDiff ℝ ∞ G ∧ ∀ z, G z ∈ A z by
    obtain ⟨G,hG,he⟩ := this
    exact ⟨curry G,hG,fun e x => (he (e,x)).1,fun e t => (he (e,γ t)).2 t rfl⟩
  have hloc (z : ℝ × Space) : ∃ W ∈ 𝓝 z, ∃ g : ℝ × Space → Space,
      ContDiffOn ℝ ∞ g W ∧ ∀ w ∈ W, g w ∈ A w := by
    rcases z with ⟨e,x⟩
    by_cases hx : x ∈ range γ
    · obtain ⟨t,rfl⟩ := hx
      obtain ⟨τ,hτ⟩ := chart h t
      have hr : γ t ∈ region N := ⟨by rw [(h.2.2.1 t).1]; norm_num,
        by rw [(h.2.2.1 t).1]; norm_num,hn t⟩
      have hw : ∀ᶠ z : ℝ × Space in 𝓝 (e,γ t), z.2 ∈ region N ∧ ContDiffAt ℝ ∞ τ z.2 ∧
          (z.2 ∈ range γ → γ (τ z.2) = z.2) :=
        (continuousAt_snd (p := (e,γ t))).eventually ((ho.eventually_mem hr).and hτ)
      refine ⟨_,hw,fun z => F z.1 (τ z.2),?_,?_⟩
      · intro w hw'
        exact (hs.contDiffAt.comp w (contDiffAt_fst.prodMk
          (hw'.2.1.comp w contDiffAt_snd))).contDiffWithinAt
      · intro w hw'
        refine ⟨fun hn' => (hn' hw'.1).elim,?_⟩
        intro s he
        obtain ⟨n,hn'⟩ := h.2.2.2 _ s ((hw'.2.2 ⟨s,he⟩).trans he.symm)
        have hd := ((hp w.1).int_mul n) s
        rwa [hn',add_sub_cancel] at hd
    · refine ⟨Prod.snd ⁻¹' (range γ)ᶜ, continuousAt_snd.preimage_mem_nhds
        (hclosed.compl_mem_nhds hx),fun _ => 0,contDiffOn_const,?_⟩
      exact fun w hw => ⟨fun _ => rfl,fun t ht => (hw ⟨t,ht⟩).elim⟩
  obtain ⟨G,hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,ℝ × Space)
    (n := ⊤) hc (fun z => by simpa only [contMDiffOn_iff_contDiffOn] using hloc z)
  exact ⟨G,contMDiff_iff_contDiff.mp G.contMDiff,hG⟩

end KimKusner.Ambient
