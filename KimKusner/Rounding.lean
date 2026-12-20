module

public import KimKusner.Exact
public import KimKusner.Kernel

/-! Directed rounding. The two Taylor polynomials have degrees 20 and 18;
their positive and negative terms are evaluated at opposite endpoints. -/

@[expose] public noncomputable section
namespace KimKusner.Exact
open Real

lemma Qpos : 0 < (Q:ℝ) := by exact_mod_cast (by decide : 0 < Q)

lemma roundUp (x : ℕ) {d : ℕ} (hd : 0 < d) : (x:ℝ)/d ≤ (↑(x/d+1:ℕ):ℝ) := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < d),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ x hd).le

lemma sub_le_cast (x y : ℕ) : (x:ℝ)-y ≤ ↑(x-y:ℕ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : x ≤ x-y+y)

lemma piSq : (pi2:ℝ) ≤ π^2*Q ∧ π^2*Q ≤ (pi2:ℝ)+1 := by
  norm_num [pi2,Q]
  constructor <;> nlinarith [pi_gt_d20,pi_lt_d20,pi_pos]

private def positive (q a : ℝ) :=
  1216451004088320000*q^9*a + 3379030566912000*q^7*a^3 +
  670442572800*q^5*a^5 + 27907200*q^3*a^7 + 380*q*a^9

private def negative (q a : ℝ) :=
  101370917007360000*q^8*a^2 + 60339831552000*q^6*a^4 +
  5079110400*q^4*a^6 + 116280*q^2*a^8

private lemma series (z q : ℝ) (hq : 0 < q) :
    let a := q*z^2
    positive q a - (negative q a + a^10) ≤ 2432902008176640000*q^10*chord z ∧
    2432902008176640000*q^10*chord z ≤ positive q a - negative q a := by
  dsimp only
  unfold positive negative chord
  constructor
  · have h := cos_le_sum z (n := 11) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linear_combination 2432902008176640000*q^10*h
  · by_cases hz : z = 0
    · simp [hz]
    have h := sum_lt_cos hz (n := 10) (by decide) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linear_combination 2432902008176640000*q^10*h.le

lemma trig {x d : ℕ} (hd : 0 < d) (hx : x ≤ d) :
    (down x d:ℝ) ≤ Q*chord (π*(x/d)) ∧ Q*chord (π*(x/d)) ≤ (up x d:ℝ) := by
  have hQ := Qpos
  let y := pi2*x*x/(d*d)
  let z := π*((x:ℝ)/d)
  have hy : (y:ℝ) ≤ Q*z^2 := by
    apply (Nat.cast_div_le (m := pi2*x*x) (n := d*d)).trans
    push_cast
    rw [show (Q:ℝ)*z^2 = π^2*Q*x*x/(d*d) by unfold z; ring]
    gcongr; exact piSq.1
  have hy' : Q*z^2 ≤ (↑(y+2:ℕ):ℝ) := by
    have h := roundUp (pi2*x*x) (Nat.mul_pos hd hd)
    change ((pi2*x*x:ℕ):ℝ)/↑(d*d:ℕ) ≤ (↑(y+1:ℕ):ℝ) at h
    push_cast at h ⊢
    calc
      _ = π^2*Q*x*x/(d*d) := by unfold z; ring
      _ ≤ ((pi2:ℝ)+1)*x*x/(d*d) := by gcongr; exact piSq.2
      _ = (pi2:ℝ)*x*x/(d*d)+x*x/(d*d) := by ring
      _ ≤ (y+1:ℝ)+1 := add_le_add h (div_le_one_of_le₀ (by gcongr) (by positivity))
      _ = _ := by ring
  have hp (n : ℕ) : (oddTerms n:ℝ) = positive Q n := by simp [oddTerms,positive]
  have hn (n : ℕ) : (evenTerms n:ℝ) = negative Q n := by simp [evenTerms,negative]
  have h₁ := series z Q hQ
  have he : (↑(2432902008176640000 * Q^9:ℕ):ℝ) * (Q*chord z) =
      2432902008176640000*(Q:ℝ)^10*chord z := by push_cast; ring
  have hd' : 0 < 2432902008176640000 * Q^9 := by decide
  constructor
  · apply (Nat.cast_div_le (m := oddTerms y - (evenTerms (y+2)+(y+2)^10))
      (n := 2432902008176640000 * Q^9)).trans
    rw [div_le_iff₀ (by positivity : (0:ℝ) < ↑(2432902008176640000 * Q^9:ℕ)),mul_comm _ (↑(_ : ℕ):ℝ),he]
    rcases le_total (evenTerms (y+2)+(y+2)^10) (oddTerms y) with h|h
    · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_pow,hp,hn]
      apply le_trans _ h₁.1
      unfold positive negative; gcongr
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
      have := chord_nonneg z; positivity
  · apply le_trans _ (roundUp (oddTerms (y+2)-evenTerms y) hd')
    rw [le_div_iff₀ (by positivity : (0:ℝ) < ↑(2432902008176640000 * Q^9:ℕ)),mul_comm _ (↑(_ : ℕ):ℝ),he]
    apply h₁.2.trans
    apply le_trans _ (sub_le_cast _ _)
    rw [hp,hn]
    unfold positive negative; gcongr

end KimKusner.Exact
