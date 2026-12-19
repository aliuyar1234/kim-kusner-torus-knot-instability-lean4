module

public import KimKusner.Central
public import KimKusner.Window

/-! Sum the sector integrals. The main result `Weights.large` is Proposition 3 of the paper. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Finset

def phase (p j : ℕ) : ℝ := 2*π*j/p
def mode (p j : ℕ) : ℝ := ((p/2 : ℕ) : ℝ)*phase p j

variable {p j : ℕ}

theorem phase_range (hj : j ∈ Ico 1 p) : 0 < phase p j ∧ phase p j < 2*π := by
  obtain ⟨hj,hjp⟩ := mem_Ico.mp hj
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hjp' : (j : ℝ) < p := Nat.cast_lt.mpr hjp
  have hp := hj'.trans hjp'
  unfold phase
  exact ⟨by positivity, (div_lt_iff₀ hp).mpr (by gcongr)⟩

private lemma sin_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) : x*(π-x)/π ≤ sin x := by
  have hsmall (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ π/2) : y*(π-y)/π ≤ sin y := by
    apply le_trans _ (sin_ge_sub_cube hy)
    have ht : π*y ≤ 6 := by nlinarith [pi_pos, pi_lt_d2]
    rw [div_le_iff₀ pi_pos]
    linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg y)]
  rcases le_total x (π/2) with h|h
  · exact hsmall _ hx h
  · have he := hsmall (π-x) (by linarith) (by linarith)
    rwa [sub_sub_cancel, mul_comm, sin_pi_sub] at he

private lemma sine_price (hj : j ∈ Ico 1 p) :
    π/(4*sin (phase p j/2)) ≤ (p:ℝ)/4*(1/j+1/((p-j : ℕ) : ℝ)) := by
  obtain ⟨h₁,h₂⟩ := phase_range hj
  have hx := half_pos h₁
  have hx' : phase p j/2 < π := by linarith
  apply (div_le_div_of_nonneg_left pi_pos.le
    (mul_pos (by norm_num : (0:ℝ) < 4) (div_pos (mul_pos hx (sub_pos.mpr hx')) pi_pos))
    (mul_le_mul_of_nonneg_left (sin_lower hx.le hx'.le) (by norm_num))).trans
  obtain ⟨hj,hjp⟩ := mem_Ico.mp hj
  have hj' : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hjp' : (j : ℝ) < p := Nat.cast_lt.mpr hjp
  have hp := hj'.trans hjp'
  refine le_of_eq ?_
  rw [Nat.cast_sub hjp.le, phase, show π - 2*π*j/p/2 = π*(p-j : ℝ)/p by field_simp]
  have hd := sub_pos.mpr hjp'
  field_simp; ring

theorem harmonic_bound (hp : 10 ≤ p) :
    ∑ j ∈ Ico 1 p, (1:ℝ)/j ≤ 29*(p:ℝ)/100 := by
  induction p, hp using Nat.le_induction with
  | base => rw [sum_Ico_eq_sub _ (by decide)]; norm_num [sum_range_succ]
  | succ p hp ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ p), Nat.cast_add_one]
    have hp' : (10:ℝ) ≤ p := by exact_mod_cast hp
    have h : (1:ℝ)/p ≤ 29/100 := by rw [div_le_iff₀ (by linarith : (0:ℝ) < p)]; linarith
    linarith

private def price (p j : ℕ) : ℝ := 17/4*(π/(4*sin (phase p j/2)) + 4/9)

private theorem positive_part (hp : 10 ≤ p) :
    7 + ∑ j ∈ Ico 1 p, price p j < 88/100*(p:ℝ)^2 := by
  have h₁ := sum_le_sum (s := Ico 1 p) (fun j hj => sine_price hj)
  have hr := sum_Ico_reflect (fun j : ℕ => (1:ℝ)/j) 1 (Nat.le_succ p)
  rw [show p+1-p = 1 by omega, Nat.add_sub_cancel] at hr
  rw [← mul_sum, sum_add_distrib, hr] at h₁
  unfold price
  rw [← mul_sum, sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hp' : (10:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [h₁, mul_le_mul_of_nonneg_left (harmonic_bound hp) (Nat.cast_nonneg (α := ℝ) p),
    sq_nonneg ((p:ℝ)-10), hp']

namespace Weights
variable (r : Weights)

private def retained (p j : ℕ) :=
  r.s^3*(∫ z in -r.T..r.T, r.penalty (phase p j) (mode p j) z)

private lemma reflection (hp : 10 ≤ p) : r.retained p (p-1) = r.retained p 1 := by
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hχ : phase p (p-1) = 2*π-phase p 1 := by
    unfold phase; rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; field_simp
  have hψ : mode p (p-1) = ((p/2:ℕ):ℝ)*(2*π)-mode p 1 := by unfold mode; rw [hχ]; ring
  have he (z : ℝ) : r.penalty (phase p (p-1)) (mode p (p-1)) z =
      r.penalty (phase p 1) (mode p 1) (-z) := by
    have hv : chord (z+phase p (p-1)) = chord (-z+phase p 1) := by
      rw [hχ, show z+(2*π-phase p 1) = -(-z+phase p 1)+2*π by ring]
      rw [chord, cos_add_two_pi, cos_neg]; rfl
    have hw : chord (r.l*z+mode p (p-1)) = chord (r.l*(-z)+mode p 1) := by
      rw [hψ, show r.l*z+(((p/2:ℕ):ℝ)*(2*π)-mode p 1) =
        -(r.l*(-z)+mode p 1)+((p/2:ℕ):ℝ)*(2*π) by ring]
      rw [chord, cos_add_nat_mul_two_pi, cos_neg]; rfl
    rw [penalty, penalty, d, d, hv, hw]
    simp [scaled, chord]
  unfold retained
  simp_rw [he]
  rw [intervalIntegral.integral_comp_neg (r.penalty (phase p 1) (mode p 1)), neg_neg]

private lemma two_strands (hp : 10 ≤ p) :
    88/1000*(p:ℝ)^3 < 2*r.retained p 1 := by
  have hp' : (10:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  have hχ : 0 < phase p 1 := (phase_range (mem_Ico.mpr ⟨le_rfl, by omega⟩)).1
  have hχ' : phase p 1 ≤ π/5 := by
    rw [phase, Nat.cast_one, div_le_iff₀ hpos]; nlinarith [pi_pos]
  have hψ : |π-mode p 1| ≤ phase p 1/2 := by
    have h₁ : (2:ℝ)*((p/2:ℕ):ℝ) ≤ p := by exact_mod_cast (show 2*(p/2) ≤ p by omega)
    have h₂ : (p:ℝ) ≤ 2*((p/2:ℕ):ℝ)+1 := by exact_mod_cast (show p ≤ 2*(p/2)+1 by omega)
    unfold mode phase; rw [Nat.cast_one, abs_le]
    constructor <;> field_simp <;> linarith
  have hw := r.window hχ hχ' hψ
  have hleft : (π/(p:ℝ))^3 * (88/1000*(p:ℝ)^3) = 88/1000*π^3 := by field_simp
  have hright : (π/(p:ℝ))^3 * (2*r.retained p 1) =
      (r.s*phase p 1)^3/4*(∫ z in -r.T..r.T, r.penalty (phase p 1) (mode p 1) z) := by
    unfold retained; rw [show phase p 1 = 2*π/p by simp [phase]]; ring
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (π/(p:ℝ))^3 by positivity)
  rwa [hleft, hright]

private lemma negative_part (hp : 10 ≤ p) :
    88/100*(p:ℝ)^2 < ∑ j ∈ Ico 1 p, r.retained p j := by
  have hsub : ({1, p-1} : Finset ℕ) ⊆ Ico 1 p := by
    intro j hj; simp only [mem_insert, mem_singleton] at hj; rw [mem_Ico]; omega
  have hm := sum_le_sum_of_subset_of_nonneg (f := r.retained p) hsub (fun j _ _ =>
    mul_nonneg (pow_pos r.s_pos 3).le (intervalIntegral.integral_nonneg r.T_ord
      (fun z _ => r.penalty_nonneg _ _ z)))
  rw [sum_pair (by omega : 1 ≠ p-1), r.reflection hp, ← two_mul] at hm
  have hp' : (10:ℝ) ≤ p := by exact_mod_cast hp
  exact (lt_of_le_of_lt (by linarith [mul_le_mul_of_nonneg_right hp' (sq_nonneg (p:ℝ))])
    (r.two_strands hp)).trans_le hm

theorem sum_shifted_neg (hp : 10 ≤ p) :
    (∑ j ∈ range p, ∫ z in -r.T..r.T, r.shifted (phase p j) (mode p j) z) < 0 := by
  have h := sum_le_sum (s := Ico 1 p) (fun j hj =>
    r.off (phase_range hj).1 (phase_range hj).2 (mode p j))
  rw [sum_sub_distrib] at h
  have he : (∑ j ∈ Ico 1 p, r.s^3*(∫ z in -r.T..r.T, r.shifted (phase p j) (mode p j) z)) ≤
      (∑ j ∈ Ico 1 p, price p j) - ∑ j ∈ Ico 1 p, r.retained p j := h
  apply neg_of_mul_neg_right _ (pow_pos r.s_pos 3).le
  rw [mul_sum, ← sum_range_add_sum_Ico _ (by omega : 1 ≤ p), sum_range_one,
    show phase p 0 = 0 by simp [phase], show mode p 0 = 0 by simp [mode, phase]]
  linarith only [r.central, he, positive_part hp, r.negative_part hp]

theorem sector_int (hj : j ∈ range p) :
    IntervalIntegrable (r.station (phase p j)) MeasureTheory.volume (-r.T) r.T ∧
    IntervalIntegrable (r.quad (phase p j) (mode p j)) MeasureTheory.volume (-r.T) r.T := by
  by_cases hj' : j = 0
  · rw [hj', show phase p 0 = 0 by simp [phase], show mode p 0 = 0 by simp [mode, phase]]
    exact r.central_int
  · have hφ := phase_range (mem_Ico.mpr ⟨by omega, mem_range.mp hj⟩)
    have h := r.off_int hφ.1 hφ.2 (mode p j)
    exact ⟨h.1, h.2.1⟩

/-- In the exact sector variables of Section 3, the unshifted latitude coefficient
is strictly negative whenever the radius equation holds. No integrability hypotheses. -/
theorem large (hp : 10 ≤ p)
    (hstat : (∑ j ∈ range p, ∫ z in -r.T..r.T, r.station (phase p j) z) = 0) :
    (∑ j ∈ range p, ∫ z in -r.T..r.T, r.quad (phase p j) (mode p j) z) < 0 := by
  have he (j : ℕ) (hj : j ∈ range p) :
      (∫ z in -r.T..r.T, r.shifted (phase p j) (mode p j) z) =
      (∫ z in -r.T..r.T, r.quad (phase p j) (mode p j) z) +
      4*r.m*(r.a-r.b)*(∫ z in -r.T..r.T, r.station (phase p j) z) := by
    unfold shifted
    rw [intervalIntegral.integral_add (r.sector_int hj).2 ((r.sector_int hj).1.const_mul _),
      intervalIntegral.integral_const_mul]
  have hg := r.sum_shifted_neg hp
  rwa [sum_congr rfl he, sum_add_distrib, ← mul_sum, hstat, mul_zero, add_zero] at hg

end Weights
end KimKusner
