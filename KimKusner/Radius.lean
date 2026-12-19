module

public import KimKusner.Circle
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate the regularized orbit energy in the squared speed share b. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set MeasureTheory intervalIntegral
open scoped Topology

def den (p q : ℕ) (b θ : ℝ) := (1-b)*U p q θ+b*V q θ
def kernel (p q : ℕ) (b θ : ℝ) := (q:ℝ)^2/den p q b θ - 1/chord θ
def orbit (p q : ℕ) (b : ℝ) := 4 + π*(∫ θ in -π..π, kernel p q b θ)

variable {p q : ℕ} {b θ : ℝ}

lemma U_nonneg (p q : ℕ) (θ : ℝ) : 0 ≤ U p q θ := div_nonneg (chord_nonneg _) (sq_nonneg _)
lemma V_nonneg (q : ℕ) (θ : ℝ) : 0 ≤ V q θ := chord_nonneg _

lemma chord_pos (ht : |θ| ≤ π) (hn : θ ≠ 0) : 0 < chord θ := by
  have h := cos_le_one_sub_mul_cos_sq ht
  have hp : 0 < 2/π^2*θ^2 := by positivity
  unfold chord; linarith

theorem common_turn (hc : p.Coprime q) (hu : chord (p*θ) = 0) (hv : chord (q*θ) = 0) :
    ∃ i : ℤ, (i:ℝ)*(2*π) = θ := by
  obtain ⟨m,hm⟩ := (cos_eq_one_iff _).mp (sub_eq_zero.mp hu).symm
  obtain ⟨n,hn⟩ := (cos_eq_one_iff _).mp (sub_eq_zero.mp hv).symm
  have hg := Nat.gcd_eq_gcd_ab p q
  rw [hc.gcd_eq_one] at hg
  have hg' : (1:ℝ) = p*(p.gcdA q : ℝ)+q*(p.gcdB q : ℝ) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_one, Int.cast_one] using
      congrArg (Int.cast (R := ℝ)) hg
  refine ⟨p.gcdA q*m+p.gcdB q*n, ?_⟩
  push_cast
  linear_combination (p.gcdA q : ℝ)*hm+(p.gcdB q : ℝ)*hn-θ*hg'

theorem den_pos (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hb : 0 < b) (hb' : b < 1) (ht : |θ| ≤ π) (hn : θ ≠ 0) : 0 < den p q b θ := by
  have ha := sub_pos.mpr hb'
  have hu := U_nonneg p q θ
  have hv := V_nonneg q θ
  by_contra! h
  unfold den at h
  have he : U p q θ = 0 := by nlinarith [mul_nonneg hb.le hv]
  have he' : V q θ = 0 := by nlinarith [mul_nonneg ha.le hu]
  rw [U, div_eq_zero_iff] at he
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hu' := he.resolve_right (by positivity)
  have hcos := (cos_eq_one_iff _).mpr (common_turn hc hu' he')
  exact (chord_pos ht hn).ne (sub_eq_zero.mpr hcos.symm).symm

private lemma near_diagonal (hp : 0 < p) (hpq : p < q) (hb : 0 < b) (hb' : b < 1)
    (ht : |θ| ≤ π/q) :
    |kernel p q b θ| ≤ (q:ℝ)^2*(π^4/96) ∧ |slope p q b θ| ≤ π^4/96 := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (hp.trans hpq)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hr : (p:ℝ)/q ≤ 1 := (div_le_one hq').mpr (Nat.cast_le.mpr hpq.le)
  let z := (q:ℝ)*θ
  have hz : |z| ≤ π := by
    rw [show z = (q:ℝ)*θ from rfl, abs_mul, abs_of_pos hq', mul_comm]
    exact (le_div_iff₀ hq').mp ht
  have hu : U p q θ = scaled (p/q) z := by
    rw [U, scaled, show (p:ℝ)/q*z = p*θ by unfold z; field_simp]
  have hC : (q:ℝ)^2*chord θ = scaled (1/q) z := by
    rw [scaled, show (1:ℝ)/q*z = θ by unfold z; field_simp]; field_simp
  have hvu : V q θ ≤ U p q θ := by
    rw [hu]; exact scaled_ge (by positivity) hr (hz.trans ((le_div_iff₀ (by positivity)).mpr
      (mul_le_of_le_one_right pi_pos.le hr)))
  have hvc : V q θ ≤ (q:ℝ)^2*chord θ := by
    have h₁ := (div_le_one hq').mpr hq₁
    rw [hC]; exact scaled_ge (by positivity) h₁ (hz.trans ((le_div_iff₀ (by positivity)).mpr
      (mul_le_of_le_one_right pi_pos.le h₁)))
  have hu' : U p q θ ≤ z^2/2 := by rw [hu]; exact scaled_sq (by positivity) z
  have hc' : (q:ℝ)^2*chord θ ≤ z^2/2 := by rw [hC]; exact scaled_sq (by positivity) z
  have hvd : V q θ ≤ den p q b θ := by unfold den; nlinarith
  have hd' : den p q b θ ≤ z^2/2 := by unfold den; nlinarith
  by_cases hn : θ = 0
  · simp [hn, kernel, den, slope, S, U, V, chord]; constructor <;> positivity
  have hnz : z ≠ 0 := mul_ne_zero hq'.ne' hn
  have hvl : 2/π^2*z^2 ≤ V q θ := by
    change _ ≤ chord z
    unfold chord; linarith [cos_le_one_sub_mul_cos_sq hz]
  have hvp := lt_of_lt_of_le (by positivity) hvl
  have hd := hvp.trans_le hvd
  have hc := hvp.trans_le hvc
  have hv' : z^2/2-z^4/24 ≤ V q θ := chord_quartic z
  have hbound (x y d e : ℝ) (hx : V q θ ≤ x) (hy : V q θ ≤ y) (hd₁ : V q θ ≤ d)
      (he : V q θ ≤ e) (hx' : x ≤ z^2/2) (hy' : y ≤ z^2/2) :
      |(x-y)/(d*e)| ≤ π^4/96 := by
    have hp₁ := hvp.trans_le hd₁
    have hp₂ := hvp.trans_le he
    have h₁ := mul_le_mul (hvl.trans hd₁) (hvl.trans he) (by positivity) hp₁.le
    field_simp at h₁
    rw [abs_div, abs_of_pos (mul_pos hp₁ hp₂), div_le_iff₀ (mul_pos hp₁ hp₂), abs_le]
    constructor <;> linarith
  constructor
  · have hy : 0 < chord θ := pos_of_mul_pos_right hc (sq_nonneg _)
    have he : kernel p q b θ = (q:ℝ)^2*((q^2*chord θ-den p q b θ)/
        (den p q b θ*(q^2*chord θ))) := by unfold kernel; field_simp
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hbound _ _ _ _ hvc hvd hvd hvc hc' hd') (sq_nonneg _)
  · change |(U p q θ-V q θ)/(den p q b θ)^2| ≤ _
    rw [sq]
    exact hbound _ _ _ _ hvu le_rfl hvd hvd hu' (hvu.trans hu')

private lemma glue {f : ℝ → ℝ} {δ C : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π)
    (hfm : Measurable f) (hin : ∀ θ : ℝ, |θ| ≤ δ → |f θ| ≤ C)
    (hout : ∀ θ : ℝ, |θ| ≤ π → θ ≠ 0 → ContinuousAt f θ) :
    IntervalIntegrable f volume (-π) π := by
  have hi : IntervalIntegrable f volume (-δ) δ := by
    apply (intervalIntegrable_const (c := C)).mono_fun' hfm.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_uIoc
    intro θ ht
    have hm := uIoc_subset_uIcc ht
    rw [uIcc_of_le (neg_le_self hδ.le)] at hm
    simpa only [Real.norm_eq_abs] using hin θ (abs_le.mpr hm)
  refine IntervalIntegrable.trans (b := -δ) ?_ (hi.trans ?_)
  · apply ContinuousOn.intervalIntegrable_of_Icc (neg_le_neg hδ')
    intro θ ht
    exact (hout θ (abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩) (by linarith [ht.2])).continuousWithinAt
  · apply ContinuousOn.intervalIntegrable_of_Icc hδ'
    intro θ ht
    exact (hout θ (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩) (by linarith [ht.1])).continuousWithinAt

theorem orbit_int (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) (hb : 0 < b) (hb' : b < 1) :
    IntervalIntegrable (kernel p q b) volume (-π) π ∧
    IntervalIntegrable (slope p q b) volume (-π) π := by
  have hq := hp.trans hpq
  have hδ : 0 < π/(q:ℝ) := by positivity
  have hδ' : π/(q:ℝ) ≤ π := div_le_self pi_pos.le (by exact_mod_cast (show 1 ≤ q by omega))
  have hn (θ : ℝ) (ht : |θ| ≤ π) (hne : θ ≠ 0) := (den_pos hp hq hc hb hb' ht hne).ne'
  constructor
  · refine glue hδ hδ' (by unfold kernel den U V chord; fun_prop)
      (fun _ ht => (near_diagonal hp hpq hb hb' ht).1) ?_
    intro θ ht hne
    unfold kernel
    exact (continuousAt_const.div (by unfold den U V chord; fun_prop) (hn θ ht hne)).sub
      (continuousAt_const.div (by unfold chord; fun_prop) (chord_pos ht hne).ne')
  · refine glue hδ hδ' (by unfold slope S U V chord; fun_prop)
      (fun _ ht => (near_diagonal hp hpq hb hb' ht).2) ?_
    intro θ ht hne
    unfold slope S
    exact ContinuousAt.div (by unfold U V chord; fun_prop) (by unfold U V chord; fun_prop)
      (pow_ne_zero _ (hn θ ht hne))

private theorem deriv_kernel (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hb : 0 < b) (hb' : b < 1) (ht : |θ| ≤ π) :
    HasDerivAt (fun x => kernel p q x θ) ((q:ℝ)^2*slope p q b θ) b := by
  by_cases hn : θ = 0
  · simp only [hn, kernel, den, slope, S, U, V, chord, mul_zero, cos_zero, sub_self, zero_div,
      add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
    exact hasDerivAt_const _ _
  have hd := den_pos hp hq hc hb hb' ht hn
  have h₁ := hasDerivAt_id' b
  have h₂ := ((h₁.const_sub 1).mul_const (U p q θ)).fun_add (h₁.mul_const (V q θ))
  refine (((hasDerivAt_const b ((q:ℝ)^2)).fun_div h₂ hd.ne').sub_const (1/chord θ)).congr_deriv ?_
  unfold slope S; ring

private theorem slope_control {x : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hb : 0 < b) (hb' : b < 1) (ht : |θ| ≤ π) (hx : x ∈ Ioo (b/2) ((1+b)/2)) :
    ‖slope p q x θ‖ ≤ 4*‖slope p q b θ‖ := by
  by_cases hn : θ = 0
  · simp [hn, slope, S, U, V, chord]
  obtain ⟨hx,hx'⟩ := hx
  have hd := den_pos hp hq hc hb hb' ht hn
  have he : den p q b θ/2 ≤ den p q x θ := by
    unfold den; nlinarith [U_nonneg p q θ, V_nonneg q θ]
  change ‖(U p q θ-V q θ)/(den p q x θ)^2‖ ≤ 4*‖(U p q θ-V q θ)/(den p q b θ)^2‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
    abs_of_nonneg (sq_nonneg (den p q x θ)), abs_of_nonneg (sq_nonneg (den p q b θ))]
  apply (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (half_pos hd) 2)
    (pow_le_pow_left₀ (half_pos hd).le he 2)).trans
  exact le_of_eq (by ring)

/-- The derivative is taken *after* subtracting the circle singularity. -/
theorem orbit_deriv (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) (hb : 0 < b) (hb' : b < 1) :
    HasDerivAt (orbit p q) (π*((q:ℝ)^2*(∫ θ in -π..π, slope p q b θ))) b := by
  let μ := volume.restrict (Ioc (-π) π)
  let s := Ioo (b/2) ((1+b)/2)
  have hq := hp.trans hpq
  have hs : s ∈ 𝓝 b := Ioo_mem_nhds (by linarith) (by linarith)
  have hi := orbit_int hp hpq hc hb hb'
  have hp₀ := neg_le_self pi_pos.le
  have hk : Integrable (kernel p q b) μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hp₀).mp hi.1
  have hd : Integrable (slope p q b) μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hp₀).mp hi.2
  have hm (x : ℝ) : AEStronglyMeasurable (kernel p q x) μ :=
    (show Measurable (kernel p q x) by unfold kernel den U V chord; fun_prop).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kernel p q) hs
    (Filter.Eventually.of_forall hm) hk (F' := fun x θ => (q:ℝ)^2*slope p q x θ)
    (hd.const_mul ((q:ℝ)^2)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun θ ht x hx => by
      rw [norm_mul, Real.norm_eq_abs ((q:ℝ)^2), abs_of_nonneg (sq_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (slope_control hp hq hc hb hb'
        (abs_le.mpr (Ioc_subset_Icc_self ht)) hx) (sq_nonneg _)))
    (hd.norm.const_mul ((q:ℝ)^2*4))
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun θ ht x hx => by
      obtain ⟨hx,hx'⟩ := hx
      exact deriv_kernel hp hq hc (by linarith) (by linarith) (abs_le.mpr (Ioc_subset_Icc_self ht))))
  have h' := h.2
  rw [MeasureTheory.integral_const_mul] at h'
  unfold orbit; simp_rw [integral_of_le hp₀]
  exact (h'.const_mul π).const_add 4

theorem stationary (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) (hb : 0 < b) (hb' : b < 1)
    (hmin : IsMinOn (orbit p q) (Ioo 0 1) b) : (∫ θ in -π..π, slope p q b θ) = 0 := by
  have h := (hmin.isLocalMin (Ioo_mem_nhds hb hb')).hasDerivAt_eq_zero (orbit_deriv hp hpq hc hb hb')
  have hq := hp.trans hpq
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left pi_pos.ne')).resolve_left (by positivity)

end KimKusner
