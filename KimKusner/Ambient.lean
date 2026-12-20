module

public import KimKusner.Displacement
public import KimKusner.Perturbation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth ambient isotopy extending the actual short segment of the variation.
It preserves time and radius and fixes a prescribed pole. The forward map and
its inverse are smooth on all of ℝ × ℝ⁴, hence restrict smoothly to ℝ × S³. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set Filter Topology Function Metric
open scoped ContDiff

def Motion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℝ × E ≃ ℝ × E) (F : ℝ → ℝ → E) : Prop :=
  ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm ∧ (∀ z, (H z).1 = z.1) ∧
  (∀ x, H (0,x) = (0,x)) ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t, H (s,F 0 t) = (s,F s t)

def Preserves (H : ℝ × Space ≃ ℝ × Space) (N : Space) : Prop :=
  (∀ z, ‖(H z).2‖ = ‖z.2‖) ∧ ∀ s, H (s,N) = (s,N)

namespace Ambient

private def clock (s : ℝ) := s * smoothTransition (1+s) * smoothTransition (2-s)

private lemma clock_on {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : clock s = s := by
  rw [clock,smoothTransition.one_of_one_le (by linarith [hs.1] : 1 ≤ 1+s),
    smoothTransition.one_of_one_le (by linarith [hs.2] : 1 ≤ 2-s),mul_one,mul_one]

private def move (G : ℝ → Space → Space) (e : ℝ) (z : ℝ × Space) :=
  z.2 + (G (clock z.1*e) z.2 - G 0 z.2)

private def push (G : ℝ → Space → Space) (e : ℝ) (z : ℝ × Space) : ℝ × Space :=
  (z.1,(‖z.2‖ / ‖move G e z‖) • move G e z)

variable {G : ℝ → Space → Space} {N : Space} {e : ℝ} {z : ℝ × Space}

private lemma fixed (h : move G e z = z.2) : push G e z = z := by
  rw [push,h]
  by_cases hz : z.2 = 0
  · exact Prod.ext rfl ((smul_eq_zero_of_right _ hz).trans hz.symm)
  rw [div_self (norm_ne_zero_iff.mpr hz),one_smul]

private lemma fixed_out (hg : ∀ e x, x ∉ region N → G e x = 0) (h : z.2 ∉ region N) :
    push G e z = z := fixed (by simp [move,hg _ _ h])

private lemma smooth (hs : ContDiff ℝ ∞ G.uncurry) (hg : ∀ e x, x ∉ region N → G e x = 0)
    (z : ℝ × Space) : ∀ᶠ w in 𝓝 ((0:ℝ),z), ContDiffAt ℝ ∞ (push G).uncurry w := by
  have hh : ContDiff ℝ ∞ clock :=
    (contDiff_id.mul (smoothTransition.contDiff.comp (f := fun t : ℝ => 1+t) (by fun_prop))).mul
      (smoothTransition.contDiff.comp (f := fun t : ℝ => 2-t) (by fun_prop))
  have hm : ContDiff ℝ ∞ (move G).uncurry := contDiff_snd.snd.add
    ((hs.comp (f := fun w : ℝ × ℝ × Space => (clock w.2.1*w.1,w.2.2)) (by fun_prop)).sub
      (hs.comp (f := fun w : ℝ × ℝ × Space => (0,w.2.2)) (by fun_prop)))
  by_cases hz : z.2 = 0
  · have hb (w : ℝ × ℝ × Space) (h : ‖w.2.2‖ < 1/2) :
        ∀ᶠ u in 𝓝 w, ‖u.2.2‖ < 1/2 :=
      continuousAt_snd.snd.norm.eventually (gt_mem_nhds h)
    filter_upwards [hb (0,z) (by simp [hz])] with w hw
    apply (contDiffAt_snd (𝕜 := ℝ)).congr_of_eventuallyEq
    filter_upwards [hb w hw] with v hv using fixed_out hg (fun hr => hv.not_ge hr.1.le)
  have hn : move G 0 z ≠ 0 := by simpa [move] using hz
  filter_upwards [hm.continuous.continuousAt.eventually_ne (x := (0,z)) hn,
    continuousAt_snd.snd.eventually_ne hz] with w hw hw'
  exact contDiffAt_snd.fst.prodMk (((contDiffAt_snd.snd.norm ℝ hw').div
    (hm.contDiffAt.norm ℝ hw) (norm_ne_zero_iff.mpr hw)).smul hm.contDiffAt)

private lemma compact (hg : ∀ e x, x ∉ region N → G e x = 0) (e : ℝ) (z : ℝ × Space)
    (hz : z ∉ Icc (-1:ℝ) 2 ×ˢ closedBall (0:Space) 2) : push G e z = z := by
  by_cases h : z.2 ∈ region N
  · have ht : z.1 ∉ Icc (-1:ℝ) 2 := fun ht => hz ⟨ht,by simpa using h.2.1.le⟩
    have hc : clock z.1 = 0 := by
      rcases lt_or_ge z.1 (-1) with h|h
      · rw [clock,smoothTransition.zero_of_nonpos (by linarith : 1+z.1 ≤ 0),mul_zero,zero_mul]
      · have h' : 2 < z.1 := lt_of_not_ge (fun h' => ht ⟨h,h'⟩)
        rw [clock,smoothTransition.zero_of_nonpos (by linarith : 2-z.1 ≤ 0),mul_zero]
    exact fixed (by simp [move,hc])
  exact fixed_out hg h

theorem extend {F : ℝ → ℝ → Space} (hs : ContDiff ℝ ∞ F.uncurry)
    (hk : Knot (F 0)) (hp : ∀ e, Periodic (F e) (2*π)) (hu : ∀ e t, ‖F e t‖ = 1)
    (hn : ∀ t, F 0 t ≠ N) : ∀ᶠ e in 𝓝 0, ∃ H, Motion H (fun s => F (s*e)) ∧ Preserves H N := by
  obtain ⟨G,hG,hg,he⟩ := extension hk hs hp hn
  have h₀ : push G 0 = id := funext fun _ => fixed (by simp [move])
  filter_upwards [near_id h₀ (isCompact_Icc.prod (isCompact_closedBall _ _)) (compact hg)
    (smooth hG hg)] with e h
  obtain ⟨H,hh,hd,hd'⟩ := h
  refine ⟨H,⟨hd,hd',fun z => by rw [hh]; rfl,?_,?_⟩,?_,?_⟩
  · intro x; rw [hh]; exact fixed (by simp [move,clock])
  · intro s hs t
    have hm : move G e (s,F 0 t) = F (s*e) t := by simp [move,clock_on hs,he]
    simp only [zero_mul,hh,push,hm,hu,div_one,one_smul]
  · intro z
    rw [hh]
    by_cases hz : z.2 = 0
    · rw [fixed_out hg (by simp [region,hz] : z.2 ∉ region N)]
    have hne : move G e z ≠ 0 := by
      intro h
      apply hz
      apply congrArg Prod.snd (H.injective _ : z = (z.1,0))
      rw [hh,fixed_out hg (by simp [region] : (z.1,(0:Space)).2 ∉ region N),push,h,smul_zero]
    rw [push,norm_smul_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
  · intro s; rw [hh]; exact fixed_out hg (by simp [region])

end Ambient
end KimKusner
