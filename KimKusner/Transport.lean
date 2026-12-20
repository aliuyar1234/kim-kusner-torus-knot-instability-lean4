module

public import KimKusner.Conjugation
public import KimKusner.Descent

/-! The same variation and the same parameter give descent in S³ and in any
stereographic chart containing the initial knot. Only the size of the
neighborhood of the parameter origin can depend on the chart. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set Filter Topology Stereo
open scoped ContDiff

def NegativeVariation (γ : ℝ → Space) : Prop :=
  ∃ F : ℝ → ℝ → Space, F 0 = γ ∧ ContDiff ℝ ∞ F.uncurry ∧
    (∀ e, Function.Periodic (F e) (2*π)) ∧ (∀ e t, ‖F e t‖ = 1) ∧
    (∀ᶠ e in 𝓝 0, Knot (F e)) ∧ ∃ c < 0, Path.Taylor (energy ∘ F) (energy (F 0)) 0 c

def Unstable (γ : ℝ → Space) : Prop :=
  Knot γ ∧ ∃ (F : ℝ → ℝ → Space) (a : ℝ), a < 0 ∧ F 0 = γ ∧ ContDiff ℝ ∞ F.uncurry ∧
    HasDerivAt (energy ∘ F) 0 0 ∧ HasDerivAt (deriv (energy ∘ F)) a 0 ∧
    ∀ U : Frame, (∀ t, γ t ≠ pole U) →
      let G := fun e => proj U ∘ F e
      Knot3 (proj U ∘ γ) ∧ energy (proj U ∘ γ) = energy γ ∧
      HasDerivAt (energy ∘ G) 0 0 ∧ HasDerivAt (deriv (energy ∘ G)) a 0 ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ),
        energy (F e) < energy γ ∧ energy (G e) < energy (proj U ∘ γ) ∧
        (∃ H, Motion H (fun s => F (s*e)) ∧ Preserves H (pole U)) ∧
        (∃ J, Motion J (fun s => G (s*e))) ∧
        ∀ s ∈ Icc (0:ℝ) 1, Knot (F (s*e)) ∧ C2Close δ (F (s*e)) γ ∧
          (∀ t, F (s*e) t ≠ pole U) ∧ Knot3 (G (s*e)) ∧
          C2Close δ (G (s*e)) (proj U ∘ γ) ∧ energy (G (s*e)) = energy (F (s*e))

theorem c2_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} (h : ∀ t, ContDiffAt ℝ ∞ F.uncurry (0,t)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝 (0:ℝ), C2Close δ (F e) (F 0) := by
  have step (G : ℝ → ℝ → E) (hg : ∀ t, ContDiffAt ℝ ∞ G.uncurry (0,t)) (t : ℝ) :
      ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => deriv (G z.1) z.2) (0,t) := by
    have hd : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => G z.1.1 z.2) ((0,t),t) :=
      (hg t).fun_comp (f := fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2)) ((0,t),t) (by fun_prop)
    exact (hd.fderiv (f := fun z : ℝ × ℝ => G z.1) (g := Prod.snd) contDiffAt_snd
      (by simp)).clm_apply contDiffAt_const
  have near (G : ℝ → ℝ → E) (hg : ∀ t, ContDiffAt ℝ ∞ G.uncurry (0,t)) :
      ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π, dist (G e t) (G 0 t) < δ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hu : Tendsto (fun z : ℝ × ℝ => (0,z.2)) (𝓝 (0,t)) (𝓝 ((0:ℝ),t)) :=
      (show Continuous (fun z : ℝ × ℝ => ((0:ℝ),z.2)) by fun_prop).continuousAt
    have hc := (hg t).continuousAt.tendsto
    exact (hc.dist (hc.comp hu)).eventually_lt_const ((dist_self _).trans_lt hδ)
  have h₁ := step F h
  have h₂ := step (fun e => deriv (F e)) h₁
  filter_upwards [near F h,near (fun e => deriv (F e)) h₁,near (fun e => deriv (deriv (F e))) h₂]
    with e he he' he'' using fun t ht => ⟨he t ht,he' t ht,he'' t ht⟩

theorem NegativeVariation.unstable {γ : ℝ → Space} (h : NegativeVariation γ) : Unstable γ := by
  obtain ⟨F,rfl,hs,hp,hu,hk,c,hc,ht⟩ := h
  have h₀ := hk.self_of_nhds
  refine ⟨h₀,F,2*c,by linarith,rfl,hs,ht.first,ht.second,?_⟩
  intro U hn G
  have ha := Ambient.extend hs h₀ hp hu hn
  have hav : ∀ᶠ e in 𝓝 0, ∀ t, F e t ≠ pole U := by
    filter_upwards [ha] with e he t
    obtain ⟨H,hm,hf⟩ := he
    have hu := Stereo.avoids hf (z := (1,F 0 t)) (hn t)
    have hi := hm.2.2.2.2 1 (right_mem_Icc.mpr zero_le_one) t
    simp only [zero_mul,one_mul] at hi
    rwa [hi] at hu
  have heq : energy ∘ G =ᶠ[𝓝 0] energy ∘ F := by
    filter_upwards [hk,hav] with e he he' using energy_proj he he'
  refine ⟨Stereo.knot h₀ hn,energy_proj h₀ hn,ht.first.congr_of_eventuallyEq heq,
    ht.second.congr_of_eventuallyEq heq.deriv,?_⟩
  intro δ hδ
  have hg (t : ℝ) : ContDiffAt ℝ ∞ G.uncurry (0,t) :=
    (smooth_proj (hu 0 t) (hn t)).comp (f := F.uncurry) (0,t) hs.contDiffAt
  have hnear := hk.and ((c2_limit (F := F) (fun _ => hs.contDiffAt) hδ).and
    (hav.and (c2_limit hg hδ)))
  have hseg : ∀ᶠ e in 𝓝 0, ∀ s ∈ Icc (0:ℝ) 1, Knot (F (s*e)) ∧ C2Close δ (F (s*e)) (F 0) ∧
      (∀ t, F (s*e) t ≠ pole U) ∧ C2Close δ (G (s*e)) (G 0) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s _
    have hlim : Tendsto (fun z : ℝ × ℝ => z.2*z.1) (𝓝 (0,s)) (𝓝 0) := by
      simpa using (show Continuous (fun z : ℝ × ℝ => z.2*z.1) by fun_prop).continuousAt.tendsto
        (x := ((0:ℝ),s))
    exact hlim.eventually hnear
  filter_upwards [ht.drop hc,nhdsWithin_le_nhds ha,nhdsWithin_le_nhds hseg,
    nhdsWithin_le_nhds heq] with e hd he hz he'
  obtain ⟨H,hm,hf⟩ := he
  refine ⟨hd,?_,⟨H,hm,hf⟩,Stereo.motion hm hf (by simpa using h₀) (by simpa using hn),?_⟩
  · rw [energy_proj h₀ hn]; exact he'.trans_lt hd
  intro s hs'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hz s hs'
  exact ⟨h₁,h₂,h₃,Stereo.knot h₁ h₃,h₄,energy_proj h₁ h₃⟩

end KimKusner
