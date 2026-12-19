module

public import KimKusner.Circle

/-! The mathematical interface to the integer certificate. A grid must enclose
each integrand throughout every cell; values at isolated endpoints do not matter. -/

@[expose] public noncomputable section
namespace KimKusner.Grid
open Real Finset MeasureTheory intervalIntegral

def Upper (p : ℕ) (R extra : ℝ) (g : ℕ → ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (B : ℝ) (M : ℕ → ℕ → ℝ), 0 < N ∧
    (∀ j ∈ range p, ∀ i ∈ range N, ∀ z ∈ Set.Ioc (i*(R/N)) ((i+1:ℕ)*(R/N)),
      -B ≤ g j z ∧ g j z ≤ M j i) ∧
    (∑ j ∈ range p, ∑ i ∈ range N, M j i)*(R/N) + extra < 0

variable {p q : ℕ} {k : ℤ} {R T E h l : ℝ} {g : ℕ → ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}

theorem integrate (hR : 0 < R) (hc : Upper p R E g) (hg : ∀ j, Measurable (g j)) :
    (∀ j ∈ range p, IntervalIntegrable (g j) volume 0 R) ∧
      (∑ j ∈ range p, ∫ z in 0..R, g j z) + E < 0 := by
  obtain ⟨N,B,M,hN,hb,hs⟩ := hc
  let a (i : ℕ) := i*(R/N)
  have ha (i : ℕ) : a (i+1)-a i = R/N := by simp [a,add_mul]
  have ha' (i : ℕ) : a i ≤ a (i+1) := sub_nonneg.mp (by rw [ha]; positivity)
  have h₀ : a 0 = 0 := by simp [a]
  have he : a N = R := mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)
  have hi (j : ℕ) (hj : j ∈ range p) (i : ℕ) (hi : i < N) :
      IntervalIntegrable (g j) volume (a i) (a (i+1)) := by
    apply (intervalIntegrable_const (c := max B (M j i))).mono_fun' (hg j).aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_uIoc
    intro z hz
    rw [Set.uIoc_of_le (ha' i)] at hz
    obtain ⟨hl,hu⟩ := hb j hj i (mem_range.mpr hi) z hz
    change ‖g j z‖ ≤ max B (M j i)
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans hl,hu.trans (le_max_right _ _)⟩
  constructor
  · intro j hj
    simpa only [h₀,he] using IntervalIntegrable.trans_iterate (hi j hj)
  · apply lt_of_le_of_lt _ hs
    apply add_le_add_left
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have hi' := sum_integral_adjacent_intervals (hi j hj)
    rw [h₀,he] at hi'
    rw [← hi',sum_mul]
    refine sum_le_sum fun i hii => ?_
    have ht := integral_mono_on_of_le_Ioo (ha' i) (hi j hj i (mem_range.mp hii))
      (intervalIntegrable_const (c := M j i)) (fun z hz => (hb j hj i hii z (Set.Ioo_subset_Ioc_self hz)).2)
    rwa [intervalIntegral.integral_const,ha,smul_eq_mul,mul_comm] at ht

private def mirror (p j : ℕ) := if j = 0 then 0 else p-j

private lemma reflect (hp : 0 < p) (hj : j ∈ range p) (z : ℝ) :
    sector h l p F j (-z) = sector h l p F (mirror p j) z := by
  by_cases hn : j = 0
  · simp [sector, scaled, chord, hn, phase, mode, mirror]
  have hp' := Nat.cast_pos (α := ℝ) |>.mpr hp
  have hφ : phase p (mirror p j) = 2*π-phase p j := by
    rw [mirror,ite_eq_right hn,phase,phase,Nat.cast_sub (mem_range.mp hj).le]; field_simp
  have hψ : mode p (mirror p j) = ((p/2:ℕ):ℝ)*(2*π)-mode p j := by unfold mode; rw [hφ]; ring
  have hv : chord (z+phase p (mirror p j)) = chord (-z+phase p j) := by
    rw [hφ, show z+(2*π-phase p j) = -(-z+phase p j)+2*π by ring]
    rw [chord, cos_add_two_pi, cos_neg]; rfl
  have hw : chord (l*z+mode p (mirror p j)) = chord (l*(-z)+mode p j) := by
    rw [hψ, show l*z+(((p/2:ℕ):ℝ)*(2*π)-mode p j) =
      -(l*(-z)+mode p j)+((p/2:ℕ):ℝ)*(2*π) by ring]
    rw [chord, cos_add_nat_mul_two_pi, cos_neg]; rfl
  rw [sector,sector,hv,hw]; simp [scaled,chord]

private lemma double_sum (hp : 0 < p) (he : g = sector h l p F)
    (hi : ∀ j ∈ range p, IntervalIntegrable (g j) volume 0 T) :
    (∀ j ∈ range p, IntervalIntegrable (g j) volume (-T) T) ∧
    (∑ j ∈ range p, ∫ z in -T..T, g j z) = 2 * ∑ j ∈ range p, ∫ z in 0..T, g j z := by
  have hm (j : ℕ) (hj : j ∈ range p) : mirror p j ∈ range p := by
    rw [mem_range] at hj ⊢; unfold mirror; split <;> omega
  have hs (j : ℕ) (hj : j ∈ range p) : mirror p (mirror p j) = j := by
    rw [mem_range] at hj; unfold mirror; split_ifs <;> omega
  have hr (j : ℕ) (hj : j ∈ range p) : (fun z => g j (-z)) = g (mirror p j) := by
    rw [he]; exact funext (reflect hp hj)
  have hi' (j : ℕ) (hj : j ∈ range p) : IntervalIntegrable (g j) volume (-T) 0 := by
    rw [IntervalIntegrable.iff_comp_neg, neg_neg,neg_zero,hr j hj]
    exact (hi _ (hm j hj)).symm
  refine ⟨fun j hj => (hi' j hj).trans (hi j hj),?_⟩
  have hsum : (∑ j ∈ range p, ∫ z in -T..0, g j z) = ∑ j ∈ range p, ∫ z in 0..T, g j z := by
    apply sum_nbij' (mirror p) (mirror p) hm hm hs hs
    intro j hj
    rw [← hr j hj,integral_comp_neg,neg_zero]
  rw [two_mul]
  calc
    _ = ∑ j ∈ range p, ((∫ z in -T..0, g j z) + ∫ z in 0..T, g j z) :=
      sum_congr rfl fun j hj => (integral_add_adjacent_intervals (hi' j hj) (hi j hj)).symm
    _ = _ := by rw [sum_add_distrib,hsum]

def cut (h : ℝ) := min (π/h) (8*π)
def rest (h : ℝ) := if π/h ≤ 8*π then 0 else 2/(8*π)*(1-(h*(8*π))^2/12)

def Test (p : ℕ) (h l C : ℝ) (F : ℝ → ℝ → ℝ → ℝ) :=
  Upper p (cut h) (p*rest h*C) (sector h l p F)

/-- Pass from compact cell bounds to a sign on the full circle, with a uniform
tail estimate. No restriction on the magnitude of k is needed here. -/
theorem negative (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (hk : Aligned p q k)
    {C : ℝ} (hC : 0 ≤ C) (htest : Test p (p/q) (k/q) C F)
    (hm : ∀ j, Measurable (sector (p/q) (k/q) p F j))
    (hd : ∀ j z, 0 < z → z ≤ π/((p:ℝ)/q) → ContinuousAt (sector (p/q) (k/q) p F j) z)
    (hb : ∀ u v w : ℝ, 128 ≤ u → 0 ≤ v → v ≤ 2 → 0 ≤ w → w ≤ 2 → F u v w ≤ C*(1/u)) :
    IntervalIntegrable (circle p q k F) volume (-π) π ∧ (∫ θ in -π..π, circle p q k F θ) < 0 := by
  let h := (p:ℝ)/q
  let T := π/h
  let f := sector h (k/q) p F
  have hh : 0 < h := by unfold h; positivity
  have hr : 0 < cut h := lt_min (by positivity) (by positivity)
  have hT : cut h ≤ T := min_le_left _ _
  obtain ⟨hi,hs⟩ := integrate hr htest hm
  have hi' (j : ℕ) : IntervalIntegrable (f j) volume (cut h) T :=
    ContinuousOn.intervalIntegrable_of_Icc hT fun z hz =>
      (hd j z (hr.trans_le hz.1) hz.2).continuousWithinAt
  have he (j : ℕ) : (∫ z in cut h..T, f j z) ≤ rest h*C := by
    rcases le_or_gt T (8*π) with h₁|hlt
    · simp [cut,rest,show π/h ≤ 8*π from h₁,T]
    · have h₂ : cut h = 8*π := min_eq_right hlt.le
      have hx := outer_int hh hr hT
      apply (integral_mono_on hT (hi' j) (hx.const_mul C) ?_).trans
      · rw [intervalIntegral.integral_const_mul,rest,ite_eq_right hlt.not_ge,mul_comm]
        apply mul_le_mul_of_nonneg_right _ hC
        simpa only [h₂] using outer_integral hh hr hT
      · intro z hz
        have hz' : 8*π ≤ z := h₂ ▸ hz.1
        have hz'' : |z| ≤ π/h := by rw [abs_of_nonneg (hr.le.trans hz.1)]; exact hz.2
        have hu : 128 ≤ scaled h z := by
          apply le_trans _ (scaled_lower hh hz'')
          field_simp; nlinarith [sq_nonneg (z-8*π),pi_pos]
        exact hb _ _ _ hu (chord_nonneg _) (chord_two _) (chord_nonneg _) (chord_two _)
  have hint (j : ℕ) (hj : j ∈ range p) : IntervalIntegrable (f j) volume 0 T := (hi j hj).trans (hi' j)
  obtain ⟨hi₂,hs₂⟩ := double_sum hp rfl hint
  obtain ⟨hc₁,hc₂⟩ := sector_formula hp hq hc hk F rfl hi₂
  refine ⟨hc₁,neg_of_mul_neg_right ?_ (Nat.cast_nonneg q)⟩
  rw [hc₂,hs₂]
  apply mul_neg_of_pos_of_neg zero_lt_two
  apply lt_of_le_of_lt _ hs
  have hsum : (p:ℝ)*rest h*C = ∑ _j ∈ range p, rest h*C := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_assoc]
  rw [hsum,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [← integral_add_adjacent_intervals (hi j hj) (hi' j)]
  exact add_le_add le_rfl (he j)

end KimKusner.Grid
