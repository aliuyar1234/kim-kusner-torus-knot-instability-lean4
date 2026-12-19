module

public import KimKusner.Displacement
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Homeomorph.Lemmas

/-! Ambient isotopy for nearby knots. Extend their displacement homogeneously,
invert id + s • displacement by contraction, and pass to positive rays. -/

@[expose] public noncomputable section
namespace KimKusner
open Set Function Metric
open scoped NNReal

abbrev S3 := ↥(sphere (0 : Space) 1)
abbrev Time := ↥(Icc (0 : ℝ) 1)

/-- A level-preserving homeomorphism of [0,1] × S³, starting at the identity. -/
def AmbientIsotopic (γ η : ℝ → Space) : Prop :=
  ∃ H : Time × S3 ≃ₜ Time × S3, (∀ z, (H z).1 = z.1) ∧ (∀ x, H (0,x) = (0,x)) ∧
    ∀ t, ∃ x : S3, x.val = γ t ∧ (H (1,x)).2.val = η t

namespace Ambient

private def dir (x : Space) := ‖x‖⁻¹ • x
private def cone (g : Space → Space) (x : Space) := ‖x‖ • g (dir x)
private def push (g : Space → Space) (s : Time) (x : Space) := x + s.val • cone g x

variable {x : Space} {g : Space → Space}

private lemma unit (x : S3) : ‖x.val‖ = 1 := by simp

private lemma dir_unit (h : ‖x‖ = 1) : dir x = x := by simp [dir,h]

private lemma dir_norm (h : x ≠ 0) : ‖dir x‖ = 1 := by
  rw [dir,norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private lemma dir_smul {a : ℝ} (ha : 0 < a) (x : Space) : dir (a • x) = dir x := by
  rw [dir,norm_smul_of_nonneg ha.le, smul_smul, mul_inv_rev, mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]
  rfl

private lemma recover (x : Space) : ‖x‖ • dir x = x := by
  by_cases h : x = 0
  · simp [h]
  rw [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

private lemma change_scale (x y z : Space) (h : ‖z‖ ≤ 1) :
    dist (‖x‖ • z) (‖y‖ • z) ≤ dist x y := by
  rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,dist_eq_norm]
  exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (abs_norm_sub_norm_le _ _)

private lemma cone_lip (hg : LipschitzWith (1/4) g) (h₀ : g 0 = 0) :
    LipschitzWith (3/4) (cone g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hy : ‖dir y‖ ≤ 1 := by
    by_cases hn : y = 0
    · simp [dir,hn]
    exact (dir_norm hn).le
  have hy' : ‖g (dir y)‖ ≤ 1/4 := by
    have h := hg.dist_le_mul (dir y) 0
    rw [h₀,dist_zero_right,dist_zero_right] at h
    norm_num at h; linarith
  have h₁ : ‖x‖ * dist (dir x) (dir y) ≤ 2*dist x y := by
    have h := dist_triangle (‖x‖ • dir x) (‖y‖ • dir y) (‖x‖ • dir y)
    rw [dist_smul₀,Real.norm_of_nonneg (norm_nonneg _),recover,recover] at h
    have h' := change_scale y x (dir y) hy
    rw [recover,dist_comm y x] at h'; linarith
  unfold cone
  apply (dist_triangle _ (‖x‖ • g (dir y)) _).trans
  rw [dist_smul₀,Real.norm_of_nonneg (norm_nonneg _),dist_eq_norm (‖x‖ • g (dir y)) (‖y‖ • g (dir y)),
    ← sub_smul,norm_smul,Real.norm_eq_abs]
  have h₂ := mul_le_mul_of_nonneg_left (hg.dist_le_mul (dir x) (dir y)) (norm_nonneg x)
  have h₃ := mul_le_mul (abs_norm_sub_norm_le x y) hy' (norm_nonneg _) (norm_nonneg _)
  norm_num at h₂ ⊢
  rw [← dist_eq_norm] at h₃; linarith

private lemma push_smul (g : Space → Space) (s : Time) {a : ℝ} (ha : 0 < a) (x : Space) :
    push g s (a • x) = a • push g s x := by
  simp only [push,cone,norm_smul_of_nonneg ha.le,dir_smul ha,smul_add,← smul_smul]
  rw [smul_comm a s.val]

private lemma push_bij (hg : LipschitzWith (3/4) (cone g)) (s : Time) : Bijective (push g s) := by
  let F (y u : Space) := y - s.val • cone g u
  have hc (y : Space) : ContractingWith (3/4) (F y) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    unfold F
    rw [dist_sub_left,dist_smul₀,Real.norm_of_nonneg s.property.1]
    exact (mul_le_of_le_one_left dist_nonneg s.property.2).trans (hg.dist_le_mul _ _)
  have he (x y : Space) : IsFixedPt (F y) x ↔ push g s x = y := by
    unfold IsFixedPt F
    rw [sub_eq_iff_eq_add,push,eq_comm]
  exact ⟨fun x y h => (hc _).fixedPoint_unique' ((he _ _).mpr h) ((he _ _).mpr rfl),
    fun y => ⟨_,(he _ _).mp (hc y).fixedPoint_isFixedPt⟩⟩

private lemma push_ne (hg : LipschitzWith (3/4) (cone g)) (s : Time) (x : S3) :
    push g s x.val ≠ 0 := by
  have h₀ : push g s 0 = 0 := by simp [push,cone]
  intro he
  have h := (push_bij hg s).1 (he.trans h₀.symm)
  simpa [h] using unit x

private def sphereMap (hg : LipschitzWith (3/4) (cone g)) (s : Time) (x : S3) : S3 :=
  ⟨dir (push g s x.val),by rw [mem_sphere,dist_zero_right,dir_norm (push_ne hg s x)]⟩

private lemma sphere_bij (hg : LipschitzWith (3/4) (cone g)) (s : Time) :
    Bijective (sphereMap hg s) := by
  have hb := push_bij hg s
  have he (x : S3) : (sphereMap hg s x).val = push g s (‖push g s x.val‖⁻¹ • x.val) :=
    (push_smul _ _ (inv_pos.mpr (norm_pos_iff.mpr (push_ne hg s x))) _).symm
  constructor
  · intro x y h
    have hn := hb.1 ((he x).symm.trans ((congrArg Subtype.val h).trans (he y)))
    have hd := congrArg dir hn
    rw [dir_smul (inv_pos.mpr (norm_pos_iff.mpr (push_ne hg s x))),
      dir_smul (inv_pos.mpr (norm_pos_iff.mpr (push_ne hg s y))),dir_unit (unit x),dir_unit (unit y)] at hd
    exact Subtype.ext hd
  · intro y
    obtain ⟨x,hx⟩ := hb.2 y.val
    have hn : x ≠ 0 := by
      intro h; have h' := unit y; rw [← hx] at h'; simp [push,cone,h] at h'
    refine ⟨⟨dir x,by rw [mem_sphere,dist_zero_right,dir_norm hn]⟩,Subtype.ext ?_⟩
    change dir (push g s (‖x‖⁻¹ • x)) = y.val
    have hp := inv_pos.mpr (norm_pos_iff.mpr hn)
    rw [push_smul _ _ hp,hx,dir_smul hp,dir_unit (unit y)]

private lemma cylinder (hg : LipschitzWith (3/4) (cone g)) :
    IsHomeomorph (fun z : Time × S3 => (z.1,sphereMap hg z.1 z.2)) := by
  rw [isHomeomorph_iff_continuous_bijective]
  refine ⟨continuous_fst.prodMk ?_,?_,?_⟩
  · let f (z : Time × S3) := push g z.1 z.2.val
    have h : Continuous f := by have := hg.continuous; unfold f push; fun_prop
    exact ((h.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (push_ne hg z.1 z.2))).smul h).subtype_mk _
  · rintro ⟨s,x⟩ ⟨t,y⟩ he
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    exact Prod.ext rfl ((sphere_bij hg s).1 h)
  · rintro ⟨s,y⟩
    obtain ⟨x,rfl⟩ := (sphere_bij hg s).2 y
    exact ⟨(s,x),rfl⟩

theorem nearby {γ : ℝ → Space} (h : Knot γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η, Knot η → C2Close δ η γ → AmbientIsotopic γ η := by
  obtain ⟨δ,hδ,he⟩ := extension h
  refine ⟨δ,hδ,fun η h' hc => ?_⟩
  obtain ⟨g,hg,h₀,he'⟩ := he η h' hc
  have hk := cone_lip hg h₀
  refine ⟨(cylinder hk).homeomorph _,fun _ => rfl,?_,?_⟩
  · intro x
    refine Prod.ext rfl (Subtype.ext ?_)
    change dir (x.val+(0:ℝ) • cone g x.val) = x.val
    rw [zero_smul,add_zero,dir_unit (unit x)]
  · intro t
    have hx := (h.2.2.1 t).1
    refine ⟨⟨γ t,by rwa [mem_sphere,dist_zero_right]⟩,rfl,?_⟩
    change dir (γ t+(1:ℝ) • cone g (γ t)) = η t
    rw [one_smul,cone,dir_unit hx,hx,one_smul,he',add_sub_cancel,dir_unit (h'.2.2.1 t).1]

end Ambient
end KimKusner
