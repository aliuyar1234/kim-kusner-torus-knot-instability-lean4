module

public import KimKusner.Large
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Data.Nat.ModEq

/-! Match the integer mode on the original circle to the close-strand phase. -/

@[expose] public noncomputable section
namespace KimKusner
open Real Finset MeasureTheory intervalIntegral

variable {p q : ℕ} {k : ℤ}

def Aligned (p q : ℕ) (k : ℤ) : Prop :=
  ∃ t : ℤ, k = ((p/2 : ℕ) : ℤ)*q + (p:ℤ)*t

theorem residue_pos (hp : 3 ≤ p) (hc : p.Coprime q) : 0 < p/2*q%p := by
  by_contra! h
  have he : p/2*q%p = 0 := by omega
  have hd : p ∣ p/2 := hc.dvd_of_dvd_mul_right (Nat.dvd_iff_mod_eq_zero.mpr he)
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem pick_mode (hp : 3 ≤ p) (hc : p.Coprime q) :
    ∃ k : ℤ, k ≠ 0 ∧ 2*|k| ≤ (p:ℤ) ∧ Aligned p q k := by
  let a := p/2*q
  have ha : 0 < a%p := residue_pos hp hc
  have hal := Nat.mod_lt a (show 0 < p by omega)
  have he : ((a%p : ℕ) : ℤ)+(p:ℤ)*(↑(a/p : ℕ)) = ((p/2:ℕ):ℤ)*q := by
    exact_mod_cast Nat.mod_add_div a p
  by_cases h : 2*(a%p) ≤ p
  · refine ⟨(a%p : ℕ), by omega, ?_, -↑(a/p : ℕ), ?_⟩
    · rw [abs_of_pos (by omega : (0:ℤ) < (a%p : ℕ))]; omega
    · rw [mul_neg]; omega
  · refine ⟨↑(a%p : ℕ)-(p:ℤ), by omega, ?_, -↑(a/p : ℕ)-1, ?_⟩
    · rw [abs_of_neg (by omega : ↑(a%p : ℕ)-(p:ℤ) < 0)]; omega
    · rw [mul_sub, mul_neg, mul_one]; omega

private theorem reindex (hp : 0 < p) (hc : p.Coprime q) (f : ℕ → ℝ) :
    ∑ i ∈ range p, f (q*i%p) = ∑ j ∈ range p, f j := by
  let g (i : ℕ) := q*i%p
  have hg : Set.InjOn g ↑(range p) := by
    intro i hi j hj hij
    exact (Nat.ModEq.cancel_left_of_coprime hc (show q*i ≡ q*j [MOD p] from hij)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have him : (range p).image g = range p := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ hp)
    · exact (card_image_iff.mpr hg).symm.le
  rw [← sum_image (f := f) hg, him]

def U (p q : ℕ) (θ : ℝ) := chord (p*θ) / ((p:ℝ)/q)^2
def V (q : ℕ) (θ : ℝ) := chord (q*θ)
def W (k : ℤ) (θ : ℝ) := chord (k*θ)

def circle (p q : ℕ) (k : ℤ) (F : ℝ → ℝ → ℝ → ℝ) (θ : ℝ) :=
  F (U p q θ) (V q θ) (W k θ)

private lemma periodic (p q : ℕ) (k : ℤ) (F : ℝ → ℝ → ℝ → ℝ) :
    Function.Periodic (circle p q k F) (2*π) := by
  intro θ
  unfold circle U V W chord
  simp only [mul_add, cos_add_nat_mul_two_pi, cos_add_int_mul_two_pi]

def sector (h l : ℝ) (p : ℕ) (F : ℝ → ℝ → ℝ → ℝ) (j : ℕ) (z : ℝ) :=
  F (scaled h z) (chord (z+phase p j)) (chord (l*z+mode p j))

private theorem alignment (hp : 0 < p) (hq : 0 < q) (hk : Aligned p q k)
    (F : ℝ → ℝ → ℝ → ℝ) (i : ℕ) (z : ℝ) :
    circle p q k F ((q:ℝ)⁻¹*z + phase p i) = sector (p/q) (k/q) p F (q*i%p) z := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨t,ht⟩ := hk
  have he : (k:ℝ) = ((p/2:ℕ):ℝ)*q + p*(t:ℝ) := by
    rw [ht]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  let j := q*i%p
  let a := q*i/p
  have ha : (j:ℝ)+p*(a:ℝ) = q*(i:ℝ) := by exact_mod_cast Nat.mod_add_div (q*i) p
  have h₁ : p*((q:ℝ)⁻¹*z + phase p i) = (p:ℝ)/q*z + i*(2*π) := by
    unfold phase; field_simp
  have h₂ : q*((q:ℝ)⁻¹*z + phase p i) = z+phase p j+a*(2*π) := by
    unfold phase; field_simp; linear_combination -2*π*ha
  have h₃ : k*((q:ℝ)⁻¹*z + phase p i) =
      (k:ℝ)/q*z+mode p j+(((p/2:ℕ)*a+t*i:ℤ):ℝ)*(2*π) := by
    unfold mode phase
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, he]
    field_simp
    linear_combination -2*π*((p/2:ℕ):ℝ)*q*ha
  unfold circle U V W sector scaled chord
  rw [h₁, h₂, h₃, cos_add_nat_mul_two_pi, cos_add_nat_mul_two_pi, cos_add_int_mul_two_pi]

/-- Cut at the midpoints between successive p-strands, change variables and permute. -/
theorem sector_formula (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (hk : Aligned p q k)
    (F : ℝ → ℝ → ℝ → ℝ) {T : ℝ} (ht : T = π/((p:ℝ)/q))
    (hi : ∀ j ∈ range p, IntervalIntegrable (sector (p/q) (k/q) p F j) volume (-T) T) :
    IntervalIntegrable (circle p q k F) volume (-π) π ∧
    (q:ℝ)*(∫ θ in -π..π, circle p q k F θ) =
      ∑ j ∈ range p, ∫ z in -T..T, sector (p/q) (k/q) p F j z := by
  let f := circle p q k F
  let b (i : ℕ) := (q:ℝ)⁻¹*(-T)+phase p i
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hper : Function.Periodic f (2*π) := periodic _ _ _ _
  have hb (i : ℕ) : b (i+1) = (q:ℝ)⁻¹*T+phase p i := by
    unfold b phase; rw [ht, Nat.cast_add_one]; field_simp; ring
  have hbp : b p = b 0 + 2*π := by unfold b phase; rw [Nat.cast_zero]; field_simp; ring
  have hint (i : ℕ) (_ : i < p) : IntervalIntegrable f volume (b i) (b (i+1)) := by
    rw [hb, show b i = (q:ℝ)⁻¹*(-T)+phase p i from rfl]
    apply (IntervalIntegrable.comp_add_right_iff (by finiteness)).mp
    rw [← IntervalIntegrable.comp_mul_left_iff (inv_ne_zero hq'.ne'),
      mul_div_cancel_left₀ _ (inv_ne_zero hq'.ne'), mul_div_cancel_left₀ _ (inv_ne_zero hq'.ne')]
    unfold f
    simp_rw [alignment hp hq hk F i]
    exact hi _ (mem_range.mpr (Nat.mod_lt _ hp))
  constructor
  · have hi' := IntervalIntegrable.trans_iterate hint
    rw [hbp] at hi'
    exact hper.intervalIntegrable (by positivity) hi' _ _
  · have hI := hper.intervalIntegral_add_eq (-π) (b 0)
    rw [show -π+2*π = π by ring, ← hbp, ← sum_integral_adjacent_intervals hint] at hI
    change (q:ℝ)*(∫ θ in -π..π, f θ) = _
    rw [hI, mul_sum, ← reindex hp hc (fun j => ∫ z in -T..T, sector (p/q) (k/q) p F j z)]
    apply sum_congr rfl
    intro i _
    rw [hb, show b i = (q:ℝ)⁻¹*(-T)+phase p i from rfl,
      ← smul_integral_comp_mul_add f (q:ℝ)⁻¹ (phase p i), smul_eq_mul, mul_inv_cancel_left₀ hq'.ne']
    exact integral_congr (fun z _ => alignment hp hq hk F i z)

def slope (p q : ℕ) (b θ : ℝ) := S (1-b) b (U p q θ) (V q θ)
def latitude (p q : ℕ) (k : ℤ) (b θ : ℝ) :=
  H (1-b) b (1-b+b*((p:ℝ)/q)^2) (k/q) (U p q θ) (V q θ) (W k θ)

theorem circle_sign (hp : 10 ≤ p) (hpq : p < q) (hc : p.Coprime q) {b : ℝ}
    (hb : 0 < b) (hb' : b < 1) (hk : Aligned p q k) (hk' : 2*|k| ≤ (p:ℤ)) :
    IntervalIntegrable (slope p q b) volume (-π) π ∧
    IntervalIntegrable (latitude p q k b) volume (-π) π ∧
    ((∫ θ in -π..π, slope p q b θ) = 0 → (∫ θ in -π..π, latitude p q k b θ) < 0) := by
  have hp₀ : 0 < p := by omega
  have hq := hp₀.trans hpq
  have hp' : (0:ℝ) < p := by exact_mod_cast hp₀
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hh : (p:ℝ)/q ≤ 1 := (div_le_one hq').mpr (Nat.cast_le.mpr hpq.le)
  have hl : |(k:ℝ)/q| ≤ (p:ℝ)/q/2 := by
    rw [abs_div, abs_of_pos hq']; field_simp
    have h : 2*|(k:ℝ)| ≤ (p:ℝ) := by exact_mod_cast hk'
    linarith
  let r : Weights := ⟨1-b, b, p/q, k/q, by linarith, hb, by ring, by positivity, hh, hl⟩
  have h₁ := sector_formula hp₀ hq hc hk (fun u v _ => S r.a r.b u v) (T := r.T) rfl
    (fun j hj => (r.sector_int hj).1)
  have h₂ := sector_formula hp₀ hq hc hk (H r.a r.b r.m r.l) (T := r.T) rfl
    (fun j hj => (r.sector_int hj).2)
  refine ⟨h₁.1,h₂.1,fun hstat => ?_⟩
  apply neg_of_mul_neg_right _ hq'.le
  apply lt_of_eq_of_lt h₂.2
  apply r.large hp
  exact h₁.2.symm.trans (by rw [show (∫ θ in -π..π, circle p q k (fun u v _ => S r.a r.b u v) θ) = 0
                                  from hstat, mul_zero])

end KimKusner
