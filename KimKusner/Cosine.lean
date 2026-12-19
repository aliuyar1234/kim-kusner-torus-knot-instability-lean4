module

public import KimKusner.Interval

/-! Two consecutive Taylor polynomials bracket the cosine on all of ℝ.
Represent the uncertainty in the last term by a parameter in [0,1]. -/

@[expose] public noncomputable section
namespace KimKusner.Compute
open Real Set

private def horner (y t : ℝ) : ℝ :=
  1-y/30*(1-y/56*(1-y/90*(1-y/132*(1-y/182*(1-y/240*(1-y/306*t))))))

private theorem coeff (x : ℝ) : ∃ t ∈ Icc (0:ℝ) 1,
    x^2/2*(1-x^2/2*horner (x^2) t/6) = chord x := by
  by_cases hx : x = 0
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,by simp [hx,chord]⟩
  let f (t : ℝ) := x^2/2*(1-x^2/2*horner (x^2) t/6)
  apply intermediate_value_Icc zero_le_one (f := f) (by unfold f horner; fun_prop)
  constructor
  · have h := cos_le_sum x (n := 9) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    unfold f horner chord; linarith only [h]
  · have h := sum_lt_cos hx (n := 10) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    unfold f horner chord; linarith only [h]

namespace Holds
variable {X Y : I} {x y : ℝ}

private theorem horner_step (h : Holds X x) (n : ℕ) {Y : I} {y : ℝ} (g : Holds Y y) :
    Holds (step X n Y) (1-x/n*y) := one.sub ((h.div (nat n)).mul g)

theorem series (h : Holds X x) : ∃ t, Holds (Compute.series X) t ∧
    chord x = x^2/2*(1-x^2/2*t/6) := by
  obtain ⟨u,hu,he⟩ := coeff x
  refine ⟨horner (x^2) u,?_,he.symm⟩
  have h₀ : Holds ⟨0,Q,true⟩ u := by
    intro _
    exact ⟨by simpa using mul_nonneg hu.1 Q_pos.le, mul_le_of_le_one_left Q_pos.le hu.2⟩
  have h' := horner_step h.sq
  have hp := h' 30 (h' 56 (h' 90 (h' 132 (h' 182 (h' 240 (h' 306 h₀))))))
  simpa only [Nat.cast_ofNat] using! hp

theorem half (h : Holds X x) : Holds (Compute.half X) (x^2/2) := h.sq.div (lit 2)

theorem small (h : Holds X x) : Holds (Compute.small X) (chord x) := by
  obtain ⟨t,ht,he⟩ := h.series
  rw [he]
  exact h.half.mul (one.sub ((h.half.mul ht).div (lit 6)))

theorem C (h : Holds X x) : Holds (Compute.C X) (chord (π*x)) := by
  let j := (X.lo+Q/2)/Q
  let u := Compute.small (Compute.pi*(X-I.point j))
  let v := if j % 2 = 0 then u else 2-u
  have he : Holds v (chord (π*x)) := by
    have hu : Holds u (chord (π*(x-j))) := (pi.mul (h.sub (point j))).small
    rw [chord, mul_sub, mul_comm π (j:ℝ),cos_sub_int_mul_pi,neg_one_zpow_eq_ite] at hu
    simp only [Int.even_iff] at hu
    unfold v chord
    split_ifs at hu ⊢ with hn
    · simpa using hu
    · have h' := (lit 2).sub hu
      rwa [show 2-(1- -1*cos (π*x)) = 1-cos (π*x) by ring] at h'
  intro ok
  change ((max 0 v.lo : ℤ):ℝ) ≤ _ ∧ _ ≤ ((min (2*Q) v.hi : ℤ):ℝ)
  rw [Int.cast_max,Int.cast_zero,Int.cast_min,Int.cast_mul,Int.cast_ofNat]
  exact ⟨max_le (mul_nonneg (chord_nonneg _) Q_pos.le) (he ok).1,
    le_min (mul_le_mul_of_nonneg_right (chord_two _) Q_pos.le) (he ok).2⟩

/-- The representation used on the diagonal, without division by h or z. -/
theorem E (h : Holds X x) (g : Holds Y y) : ∃ e, Holds (Compute.E X Y) e ∧
    chord (x*y) = x^2*(y^2/2)*(1-y^2/2*e) := by
  obtain ⟨t,ht,he⟩ := (h.mul g).series
  exact ⟨_,(h.sq.mul ht).div (lit 6),he.trans (by ring)⟩

end Holds
end KimKusner.Compute
