module

public import KimKusner.Tests

/-! The analytic proof and interval verification reduce the full conjecture to
one closed Boolean computation. `knots_large` does not need that computation. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set

namespace Compute
open I

variable {p i q n j : ℕ} {X : I} {h : ℝ}

private lemma with_zero {x : ℝ} (hx : Holds X x) (c : Prop) [Decidable c] :
    Holds ⟨min 0 X.lo,max 0 X.hi,X.ok⟩ (if c then 0 else x) := by
  intro ok
  change ((min 0 X.lo:ℤ):ℝ) ≤ _ ∧ _ ≤ ((max 0 X.hi:ℤ):ℝ)
  rw [Int.cast_min,Int.cast_max,Int.cast_zero]
  split
  · simp
  · exact ⟨min_le_of_right_le (hx ok).1,le_max_of_le_right (hx ok).2⟩

private theorem rest_bound (p : ℕ) (hh : Holds X h) : Holds (rest p X) (p*Grid.rest h) := by
  have hR := (Holds.lit 8).mul Holds.pi
  have hr := (((Holds.lit 2).mul (Holds.nat p)).div hR).mul
    (Holds.one.sub ((hh.mul hR).sq.div (Holds.lit 12)))
  rw [Grid.rest,mul_ite,mul_zero]
  exact with_zero (hr.congr (by ring)) _

private theorem individual (hp : 0 < p) (hq : 0 < q) (he : q ≤ 8*p)
    (h : standard p i (frac p q) (frac q p) 0) : Certificate.Standard p i ((p:ℝ)/q) := by
  have he' : (q:ℝ) ≤ 8*p := by exact_mod_cast he
  have ht : π/((p:ℝ)/q) ≤ 8*π := by field_simp; linarith
  refine standard_sound (by positivity) (Holds.frac _ _) ?_ ?_ h
  · rw [Grid.cut,min_eq_left ht,show π/((p:ℝ)/q)/π = q/p by field_simp]
    exact Holds.frac _ _
  · rw [Grid.rest,ite_eq_left ht,mul_zero]; exact Holds.zero

private theorem unbounded (hn : 0 < n) (hj : j < n)
    (hi : h ∈ Icc (0+j*(1/(8*(n:ℝ)))) (0+(j+1:ℕ)*(1/(8*(n:ℝ))))) (hp : 0 < h)
    (hc : standard p i (span j (j+1) (8*n)) 8 (rest p (span j (j+1) (8*n)))) :
    Certificate.Standard p i h := by
  have hh : Holds (span j (j+1) (8*n)) h := by
    apply Holds.span
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    simpa only [mem_Icc,zero_add,← mul_div_assoc,mul_one] using hi
  have he : ((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast hj
  have hu : h ≤ 1/8 := by
    apply hi.2.trans
    rw [zero_add]; field_simp; linarith
  have ht : 8*π ≤ π/h := by field_simp; linarith
  refine standard_sound hp hh ?_ (rest_bound p hh) hc
  rw [Grid.cut,min_eq_right ht,mul_div_cancel_right₀ _ pi_pos.ne']
  exact Holds.lit 8

/-- The finite program proves the signed upper sums uniformly over every box. -/
theorem sound (hv : verify = true) : Certificate.Checks := by
  unfold verify at hv
  obtain ⟨hs,ha⟩ := Bool.and_eq_true _ _ |>.mp hv
  refine ⟨exceptional_sound hs,?_⟩
  rintro p ⟨hp,hp'⟩ i ⟨hi,hi'⟩ hpi
  have h₁ := List.all_eq_true.mp ha p (List.mem_range.mpr (by omega))
  rw [ite_eq_left hp] at h₁
  have h₂ := List.all_eq_true.mp h₁ i (List.mem_range.mpr hi')
  rw [ite_eq_left (show 0 < i ∧ p.gcd i = 1 from ⟨hi,hpi⟩)] at h₂
  unfold residue at h₂; dsimp only at h₂
  obtain ⟨hr,ht⟩ := Bool.and_eq_true _ _ |>.mp h₂
  constructor
  · rintro j ⟨hj,hj'⟩ hne
    have h₃ := List.all_eq_true.mp hr j (List.mem_range.mpr (by omega))
    rw [ite_eq_right (show ¬(j = 0 ∨ (p = 3 ∧ i+p*j = 4)) by omega)] at h₃
    apply individual (by omega) (by omega) _ h₃
    have := Nat.mul_le_mul_left p hj'; omega
  · intro n j hj h hh hh'
    have hn : 0 < n := by unfold n; split <;> decide
    exact unbounded hn hj hh hh' (List.all_eq_true.mp ht j (List.mem_range.mpr hj))

end Compute

theorem knots_of_verify (hv : Compute.verify = true) {p q : ℕ} {r δ : ℝ}
    (hp : 3 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hr : 0 < r)
    (hm : IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r) (hδ : 0 < δ) :
    ∃ η : ℝ → Space, Knot η ∧ Isotopic (gamma p q r) η ∧ AmbientIsotopic (gamma p q r) η ∧
      C2Close δ η (gamma p q r) ∧ energy η < energy (gamma p q r) :=
  knots_of_certificate (Compute.sound hv) hp hpq hc hr hm hδ

end KimKusner
