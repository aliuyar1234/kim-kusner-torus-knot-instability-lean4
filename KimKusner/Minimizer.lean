module

public import KimKusner.Radius

/-! Existence and uniqueness for the regularized orbit integral, including control at b=0,1. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Set MeasureTheory intervalIntegral

variable {p q : ℕ} {b c θ η : ℝ}

private lemma chord_multiple (n : ℕ) (x : ℝ) : chord (n*x) ≤ (n:ℝ)^2*chord x := by
  have h (y : ℝ) : |sin (n*y)| ≤ n*|sin y| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add_one, add_mul, one_mul, sin_add, add_mul, one_mul]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih)
        (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
  have h' := pow_le_pow_left₀ (abs_nonneg _) (h (x/2)) 2
  rw [mul_pow, sq_abs, sq_abs, ← mul_div_assoc] at h'
  rw [chord_half, chord_half]; linarith

theorem kernel_nonneg (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (hb : b ∈ Ioo 0 1)
    (ht : |θ| ≤ π) : 0 ≤ kernel p q b θ := by
  by_cases hn : θ = 0
  · simp [hn, kernel, den, U, V, chord]
  have hu : U p q θ ≤ (q:ℝ)^2*chord θ := by
    rw [U, div_le_iff₀ (by positivity)]
    apply (chord_multiple p θ).trans
    exact le_of_eq (by field_simp)
  have hv : V q θ ≤ (q:ℝ)^2*chord θ := chord_multiple q θ
  rw [kernel, sub_nonneg, div_le_div_iff₀ (chord_pos ht hn) (den_pos hp hq hc hb.1 hb.2 ht hn),
    one_mul, den]
  linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hb.2.le), mul_le_mul_of_nonneg_left hv hb.1.le]

private lemma slope_diff (hd : 0 < den p q b θ) (he : 0 < den p q c θ) :
    slope p q c θ - slope p q b θ = (c-b)*(U p q θ-V q θ)^2*(den p q c θ+den p q b θ)/
      ((den p q c θ)^2*(den p q b θ)^2) := by
  change (U p q θ-V q θ)/(den p q c θ)^2 - (U p q θ-V q θ)/(den p q b θ)^2 = _
  field_simp; unfold den; ring

theorem strict_slope (hp : 2 ≤ p) (hpq : p < q) (hc : p.Coprime q) :
    StrictMonoOn (fun b => ∫ θ in -π..π, slope p q b θ) (Ioo 0 1) := by
  intro b hb c hc' hbc
  have hp₀ : 0 < p := by omega
  have hq := hp₀.trans hpq
  have hq' : (2:ℝ) < q := by exact_mod_cast (show 2 < q by omega)
  let t := 2*π/q
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < π := by
    rw [show t = 2*π/q from rfl, div_lt_iff₀ (by positivity : (0:ℝ) < q)]
    nlinarith [pi_pos]
  have h₀ := neg_le_self pi_pos.le
  have h₁ : -π ≤ t := by linarith [pi_pos]
  have hd {x z : ℝ} (hx : x ∈ Ioo 0 1) (hz : |z| ≤ π) (hne : z ≠ 0) :=
    den_pos hp₀ hq hc hx.1 hx.2 hz hne
  have hle (z : ℝ) (hz : |z| ≤ π) : slope p q b z ≤ slope p q c z := by
    by_cases hn : z = 0
    · simp [hn, slope, S, U, V, chord]
    have hbz := hd hb hz hn
    have hcz := hd hc' hz hn
    rw [← sub_nonneg, slope_diff hbz hcz]
    have := sub_pos.mpr hbc; positivity
  have hlt : slope p q b t < slope p q c t := by
    have h := abs_le.mpr ⟨h₁,ht'.le⟩
    have hbz := hd hb h ht.ne'
    have hcz := hd hc' h ht.ne'
    have hv : V q t = 0 := by
      rw [V, chord, show (q:ℝ)*t = 2*π by unfold t; field_simp, cos_two_pi, sub_self]
    have hu : U p q t ≠ 0 := by
      intro he; simp [den, he, hv] at hbz
    have := sub_pos.mpr hbc
    rw [← sub_pos, slope_diff hbz hcz, hv, sub_zero]; positivity
  have hcont {x : ℝ} (hx : x ∈ Ioo 0 1) : ContinuousOn (slope p q x) (Icc t π) := by
    intro z hz
    have hn := hd hx (abs_le.mpr ⟨h₁.trans hz.1,hz.2⟩) (ht.trans_le hz.1).ne'
    apply ContinuousAt.continuousWithinAt
    unfold slope S
    exact ContinuousAt.div (by unfold U V chord; fun_prop) (by unfold U V chord; fun_prop)
      (pow_ne_zero _ hn.ne')
  have hright := integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht' (hcont hb) (hcont hc')
    (fun z hz => hle z (abs_le.mpr ⟨h₁.trans hz.1.le,hz.2⟩)) ⟨t,left_mem_Icc.mpr ht'.le,hlt⟩
  have hi {x : ℝ} (hx : x ∈ Ioo 0 1) : IntervalIntegrable (slope p q x) volume (-π) t := by
    apply (orbit_int hp₀ hpq hc hx.1 hx.2).2.mono_set
    rw [uIcc_of_le h₁, uIcc_of_le h₀]; exact Icc_subset_Icc le_rfl ht'.le
  have hleft := integral_mono_on h₁ (hi hb) (hi hc')
    (fun z hz => hle z (abs_le.mpr ⟨hz.1,hz.2.trans ht'.le⟩))
  dsimp only
  rw [← integral_add_adjacent_intervals (hi hb) ((hcont hb).intervalIntegrable_of_Icc ht'.le),
    ← integral_add_adjacent_intervals (hi hc') ((hcont hc').intervalIntegrable_of_Icc ht'.le)]
  exact add_lt_add_of_le_of_lt hleft hright

private lemma near_turn {n : ℕ} (hn : 0 < n) (ht : θ ∈ Icc (2*π/n-η) (2*π/n)) :
    chord (n*θ) ≤ (n:ℝ)^2*η^2/2 := by
  have he : chord (n*θ) = chord (n*(θ-2*π/n)) := by
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0), chord, chord, cos_sub_two_pi]
  rw [he]
  apply (chord_sq _).trans
  rw [mul_pow]
  have h : |θ-2*π/n| ≤ η := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2])
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h.trans (le_abs_self _))) (sq_nonneg _)) (by norm_num)

/-- The short arc ending at the first p- or q-turn gives a uniform barrier. -/
theorem barrier (hp : 2 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hb : b ∈ Ioo 0 1)
    (hη : 0 < η) (hη' : η ≤ 1/q) (hend : b ≤ η^2 ∨ 1-b ≤ η^2) :
    4+π*(1/(2*η)) ≤ orbit p q b := by
  have hp₀ : 0 < p := by omega
  have hq := hp₀.trans hpq
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hq₁ : (0:ℝ) < q := by positivity
  have hq₂ : (q:ℝ)^2*η^2 ≤ 1 := by
    have h := (le_div_iff₀ hq₁).mp hη'
    nlinarith [mul_pos hη hq₁]
  have hw : ∃ t : ℝ, 2*π/q ≤ t ∧ t ≤ π ∧ ∀ z ∈ Icc (t-η) t,
      den p q b z ≤ (q:ℝ)^2*η^2 := by
    rcases hend with h|h
    · refine ⟨2*π/p, div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr hpq.le),
        (div_le_iff₀ (by positivity : (0:ℝ) < p)).mpr (by nlinarith [pi_pos]), ?_⟩
      intro z hz
      have hu : U p q z ≤ (q:ℝ)^2*η^2/2 := by
        rw [U, div_le_iff₀ (by positivity)]
        apply (near_turn hp₀ hz).trans; exact le_of_eq (by field_simp)
      have hv : b*V q z ≤ η^2*((q:ℝ)^2/2) := mul_le_mul h
        ((chord_two _).trans (by nlinarith)) (V_nonneg q z) (sq_nonneg η)
      rw [den]; linarith [mul_nonneg hb.1.le (U_nonneg p q z)]
    · refine ⟨2*π/q, le_rfl, (div_le_iff₀ hq₁).mpr (by nlinarith [pi_pos]), ?_⟩
      intro z hz
      have hu : U p q z ≤ (q:ℝ)^2/2 := by
        rw [U, div_le_iff₀ (by positivity)]
        apply (chord_two _).trans; field_simp; nlinarith
      have hv : V q z ≤ (q:ℝ)^2*η^2/2 := near_turn hq hz
      rw [den]; linarith [mul_le_mul h hu (U_nonneg p q z) (sq_nonneg η),
        mul_le_of_le_one_left (V_nonneg q z) hb.2.le]
  obtain ⟨t,ht,ht',hd⟩ := hw
  have hl : π/q ≤ t-η := by
    have : (1:ℝ)/q ≤ π/q := by gcongr; linarith [pi_gt_three]
    rw [show 2*π/q = 2*(π/q) by ring] at ht; linarith
  have hl' : 0 < t-η := lt_of_lt_of_le (by positivity) hl
  have ha : -π ≤ t-η := by linarith [pi_pos]
  have hz (z : ℝ) (hz : z ∈ Icc (t-η) t) : 1/(2*η^2) ≤ kernel p q b z := by
    have hpz := hl'.trans_le hz.1
    have hzp : |z| ≤ π := abs_le.mpr ⟨ha.trans hz.1,hz.2.trans ht'⟩
    have hc' : 2/(q:ℝ)^2 ≤ chord z := by
      have h₁ : 2/π^2*z^2 ≤ chord z := by unfold chord; linarith [cos_le_one_sub_mul_cos_sq hzp]
      apply le_trans _ h₁
      have h₂ := pow_le_pow_left₀ (by positivity) (hl.trans hz.1) 2
      field_simp at h₂ ⊢; linarith
    have h₁ : 1/η^2 ≤ (q:ℝ)^2/den p q b z := by
      rw [div_le_div_iff₀ (by positivity) (den_pos hp₀ hq hc hb.1 hb.2 hzp hpz.ne')]
      simpa only [one_mul] using hd z hz
    have h₂ : 1/chord z ≤ 1/(2*η^2) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      apply le_trans _ hc'; field_simp; linarith
    unfold kernel; linarith [show 1/η^2 = 2*(1/(2*η^2)) by ring]
  have hle := sub_le_self t hη.le
  have hi := (orbit_int hp₀ hpq hc hb.1 hb.2).1
  have hi' : IntervalIntegrable (kernel p q b) volume (t-η) t := by
    apply hi.mono_set
    rw [uIcc_of_le hle, uIcc_of_le (neg_le_self pi_pos.le)]; exact Icc_subset_Icc ha ht'
  have h := (integral_mono_on hle (intervalIntegrable_const (c := 1/(2*η^2))) hi' hz).trans
    (integral_mono_interval ha hle ht' (ae_restrict_of_forall_mem measurableSet_Ioc
      (fun _ hg => kernel_nonneg hp₀ hq hc hb (abs_le.mpr (Ioc_subset_Icc_self hg)))) hi)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel,
    show η*(1/(2*η^2)) = 1/(2*η) by field_simp] at h
  unfold orbit; gcongr

theorem unique_minimizer (hp : 2 ≤ p) (hpq : p < q) (hc : p.Coprime q) :
    ∃! b : ℝ, b ∈ Ioo 0 1 ∧ IsMinOn (orbit p q) (Ioo 0 1) b := by
  have hp₀ : 0 < p := by omega
  have hq : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  let E := orbit p q (1/2)
  let η := 1/(2*((q:ℝ)+|E|))
  have hq' : 0 < (q:ℝ) := by linarith
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/q := by unfold η; gcongr; linarith [abs_nonneg E]
  have hη₂ : η ≤ 1/2 := hη'.trans (by gcongr)
  have hE : E ≤ 4+π*(1/(2*η)) := by
    rw [show 1/(2*η) = q+|E| by unfold η; field_simp]
    nlinarith [le_abs_self E, pi_gt_three, abs_nonneg E]
  let I := Icc (η^2) (1-η^2)
  have hI : (1:ℝ)/2 ∈ I := by constructor <;> nlinarith
  have hsub : I ⊆ Ioo 0 1 := Icc_subset_Ioo (by positivity) (by nlinarith)
  have hcont : ContinuousOn (orbit p q) I := fun b hb =>
    (orbit_deriv hp₀ hpq hc (hsub hb).1 (hsub hb).2).continuousAt.continuousWithinAt
  obtain ⟨b,hb,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_,hI⟩ hcont
  have hb' := hsub hb
  have hm : IsMinOn (orbit p q) (Ioo 0 1) b := by
    rw [isMinOn_iff] at hmin ⊢
    intro c hc'
    by_cases hi : c ∈ I
    · exact hmin c hi
    · have hend : c ≤ η^2 ∨ 1-c ≤ η^2 := by simp only [I, mem_Icc] at hi; grind
      exact (hmin _ hI).trans (hE.trans (barrier hp hpq hc hc' hη hη' hend))
  refine ⟨b,⟨hb',hm⟩,?_⟩
  rintro c ⟨hc',hm'⟩
  exact (strict_slope hp hpq hc).injOn hc' hb'
    ((stationary hp₀ hpq hc hc'.1 hc'.2 hm').trans (stationary hp₀ hpq hc hb'.1 hb'.2 hm).symm)

end KimKusner
