module

public import KimKusner.Stereographic
public import KimKusner.Ambient

/-! Project the space-time diffeomorphism and its inverse in the same chart.
Fixing the pole for every time ensures both maps are defined on all of ℝ³. -/

@[expose] public noncomputable section
namespace KimKusner.Stereo
open Real Set Function
open scoped ContDiff

abbrev Cylinder (E : Type) := ℝ × E

variable {U : Frame} {H : Cylinder Space ≃ Cylinder Space}

private theorem back (h : Preserves H (pole U)) : Preserves H.symm (pole U) := by
  constructor
  · intro z
    simpa using (h.1 (H.symm z)).symm
  · intro s
    exact H.symm_apply_eq.mpr (h.2 s).symm

theorem avoids (h : Preserves H (pole U)) {z : Cylinder Space} (hn : z.2 ≠ pole U) :
    (H z).2 ≠ pole U := by
  intro he
  have hz : z = ((H z).1,pole U) := H.injective (by rw [h.2]; exact Prod.ext rfl he)
  exact hn (congrArg Prod.snd hz)

private def through (U : Frame) (H : Cylinder Space ≃ Cylinder Space) (z : Cylinder Space3) :=
  let w := H (z.1,lift U z.2)
  (w.1,proj U w.2)

private theorem inverse (h : Preserves H (pole U)) (z : Cylinder Space3) :
    through U H.symm (through U H z) = z := by
  let w := (z.1,lift U z.2)
  have hw : ‖(H w).2‖ = 1 := (h.1 w).trans (lift_unit U _)
  have hn := avoids h (z := w) (lift_ne U z.2)
  change ((H.symm ((H w).1,lift U (proj U (H w).2))).1,
    proj U (H.symm ((H w).1,lift U (proj U (H w).2))).2) = z
  rw [lift_proj hw hn, Prod.mk.eta,H.symm_apply_apply]
  simp [w,proj_lift]

private theorem smooth (h : Preserves H (pole U)) (hs : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (through U H) := by
  let f (z : Cylinder Space3) := H (z.1,lift U z.2)
  have hf : ContDiff ℝ ∞ f := hs.comp (contDiff_fst.prodMk ((smooth_lift U).comp contDiff_snd))
  refine hf.fst.prodMk (contDiff_iff_contDiffAt.mpr fun z => ?_)
  have hw : ‖(f z).2‖ = 1 := (h.1 _).trans (lift_unit _ _)
  have hn : (f z).2 ≠ pole U := avoids h (z := (z.1,lift U z.2)) (lift_ne U _)
  exact (smooth_proj hw hn).fun_comp (f := fun x => (f x).2) z hf.snd.contDiffAt

theorem motion {F : ℝ → ℝ → Space} (hm : Motion H F) (h : Preserves H (pole U))
    (hk : Knot (F 0)) (hn : ∀ t, F 0 t ≠ pole U) :
    ∃ J, Motion J (fun s => proj U ∘ F s) := by
  let J : Cylinder Space3 ≃ Cylinder Space3 :=
    ⟨through U H,through U H.symm,inverse h,inverse (back h)⟩
  refine ⟨J,smooth h hm.1,smooth (back h) hm.2.1,fun z => hm.2.2.1 _,?_,?_⟩
  · intro x
    change through U H (0,x) = _
    simp [through,hm.2.2.2.1,proj_lift]
  · intro s hs t
    change through U H (s,proj U (F 0 t)) = _
    simp [through,lift_proj (hk.2.2.1 t).1 (hn t),hm.2.2.2.2 s hs t]

end KimKusner.Stereo
