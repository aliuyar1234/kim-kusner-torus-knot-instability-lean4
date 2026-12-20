module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A smooth deformation of the identity, fixed outside one compact set,
consists of diffeomorphisms for all sufficiently small parameters. We apply
this on the full product with time, so the inverse is jointly smooth too. -/

public noncomputable section
namespace KimKusner.Ambient
open Set Filter Topology
open scoped ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

private def Good (f : E → E) (x : E) : Prop :=
  ContDiffAt ℝ ∞ f x ∧ (fderiv ℝ f x).IsInvertible ∧
    ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ 1/2

private theorem diffeo {f : E → E} (h : ∀ x, Good f x) :
    ∃ H : E ≃ E, (⇑H) = f ∧ ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm := by
  let I := ContinuousLinearEquiv.refl ℝ E
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun x => (h x).1
  have ha : ApproximatesLinearOn f (I : E →L[ℝ] E) univ (1/2) := by
    intro x _ y _
    exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hf.differentiable (by simp) z) (fun z _ => by simpa [I] using (h z).2.2)
      (mem_univ y) (mem_univ x)
  let H := ha.toHomeomorph f (Or.inr (by simp [I]; norm_num))
  refine ⟨H.toEquiv,rfl,hf,contDiff_iff_contDiffAt.mpr fun y => ?_⟩
  obtain ⟨A,hA⟩ := (h (H.symm y)).2.1
  have hd : HasFDerivAt f (A : E →L[ℝ] E) (H.symm y) :=
    hA.symm ▸ (hf.differentiable (by simp) (H.symm y)).hasFDerivAt
  exact H.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ y) hd hf.contDiffAt

theorem near_id {f : ℝ → E → E} (h : f 0 = id) {K : Set E} (hk : IsCompact K)
    (hfix : ∀ e x, x ∉ K → f e x = x)
    (hs : ∀ x, ∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ f.uncurry z) :
    ∀ᶠ e in 𝓝 0, ∃ H : E ≃ E, (⇑H) = f e ∧ ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm := by
  let I := ContinuousLinearMap.id ℝ E
  have hu : I.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  have hev (x : E) : ∀ᶠ z : ℝ × E in 𝓝 (0,x), Good (f z.1) z.2 := by
    have hd : Tendsto (fun z : ℝ × E => fderiv ℝ (f z.1) z.2) (𝓝 (0,x)) (𝓝 I) := by
      have hc₀ : ContDiffAt ℝ ∞ f.uncurry (0,x) := (hs x).self_of_nhds
      have hg : ContDiffAt ℝ ∞ (fun w : (ℝ × E) × E => f w.1.1 w.2) ((0,x),x) :=
        hc₀.fun_comp (f := fun w : (ℝ × E) × E => (w.1.1,w.2)) ((0,x),x) (by fun_prop)
      have hc := (hg.fderiv (f := fun z : ℝ × E => f z.1) (g := Prod.snd) (m := 0)
        contDiffAt_snd (by simp)).continuousAt
      unfold ContinuousAt at hc
      simpa only [h,fderiv_id] using hc
    filter_upwards [hs x,hd.eventually hu.eventually_nhds,
      (hd.sub (tendsto_const_nhds (x := I))).norm.eventually (gt_mem_nhds
        (show ‖I-I‖ < (1:ℝ)/2 by simp))] with z hz hi hn
    exact ⟨hz.fun_comp (f := fun x => (z.1,x)) _ (by fun_prop),hi,le_of_lt hn⟩
  filter_upwards [hk.eventually_forall_of_forall_eventually (P := fun e x => Good (f e) x)
    (fun x _ => hev x)] with e he
  apply diffeo
  intro x
  by_cases hx : x ∈ K
  · exact he x hx
  have heq : f e =ᶠ[𝓝 x] id := by
    filter_upwards [hk.isClosed.compl_mem_nhds hx] with y hy using hfix _ _ hy
  refine ⟨contDiffAt_id.congr_of_eventuallyEq heq,?_⟩
  rw [heq.fderiv_eq,fderiv_id,sub_self,norm_zero]
  exact ⟨hu,by norm_num⟩

end KimKusner.Ambient
