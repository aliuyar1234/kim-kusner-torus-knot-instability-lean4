module

public import KimKusner.Angles

/-! Unpack a cell contribution. The bias makes it possible to sum signed
upper bounds in ℕ. Truncating a negative result to zero can only raise it. -/

@[expose] public noncomputable section
namespace KimKusner.Exact

def Span.width (t : Span) : ℝ := (↑(t.hi-t.lo:ℕ):ℝ)/t.den
def Paid (t : Span) (z : ℝ) (n : ℕ) := Q*t.width*z ≤ (n:ℝ)-bias

variable {t : Span} {x y d e a c u v U V : ℕ} {b z : ℝ}

lemma valid_pay (hv : pay t x d y e < bad) : 0 < d ∧ 0 < e := by
  unfold pay at hv; dsimp only at hv
  split at hv
  · exact False.elim ((lt_irrefl _) hv)
  · next h => simpa [Nat.pos_iff_ne_zero] using h

lemma paid (ht : 0 < t.den) (hv : pay t x d y e < bad)
    (hz : z ≤ (x:ℝ)/d - (y:ℝ)/e) : Paid t z (pay t x d y e) := by
  obtain ⟨hd,he⟩ := valid_pay hv
  let u := Q*(t.hi-t.lo)
  let m := u*x/(t.den*d)
  let n := u*y/(t.den*e)
  have hx : (u:ℝ)*x/(t.den*d) ≤ (m:ℝ)+1 := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using roundUp (u*x) (Nat.mul_pos ht hd)
  have hy : (n:ℝ) ≤ (u:ℝ)*y/(t.den*e) := by
    simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := u*y) (n := t.den*e))
  have hu : Q*t.width = (u:ℝ)/t.den := by unfold Span.width u; rw [Nat.cast_mul,mul_div_assoc]
  have h := sub_le_cast (bias+1+m) n
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at h
  rw [Paid,hu,pay]; dsimp only
  rw [ite_eq_right (by simpa using (Nat.mul_pos hd he).ne' : ¬ (d*e == 0) = true)]
  apply (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (u:ℝ)/t.den)).trans
  rw [show (u:ℝ)/t.den*(x/(d:ℝ)-y/e) = (u:ℝ)*x/(t.den*d) - (u:ℝ)*y/(t.den*e) by ring]
  exact (sub_le_sub hx hy).trans (by linarith only [h])

-- The nonnegative factor is rounded upwards on the positive part and downwards
-- on the negative part. This also works when x−y changes sign in a cell.
lemma signed_product {r L R m : ℝ} (x y : ℕ) (hm : 0 < m) (hz : z ≤ ((x:ℝ)-y)/m)
    (hl : 0 ≤ L) (hr : L ≤ r) (hR : r ≤ R) :
    r*z ≤ R*↑(x-y:ℕ)/m - L*↑(y-x:ℕ)/m := by
  have he : (x:ℝ)-y = (↑(x-y:ℕ):ℝ)-↑(y-x:ℕ) := by
    rcases le_total x y with h|h
    · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero]; ring
    · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero]; ring
  apply (mul_le_mul_of_nonneg_left hz (hl.trans hr)).trans
  rw [he,← mul_div_assoc,mul_sub,sub_div]
  gcongr

def mix (b u v : ℝ) := (1-b)*u+b*v
def denValue (n : ℕ) : ℝ := n/(1000*Q)

lemma den_pos {n : ℕ} (h : 0 < n) : 0 < denValue n := by
  have := Qpos; unfold denValue; positivity

structure Band (a c : ℕ) (b : ℝ) : Prop where
  lo : 0 < a
  hi : c < 1000
  left : (a:ℝ)/1000 ≤ b
  right : b ≤ (c:ℝ)/1000

lemma Band.order (h : Band a c b) : a ≤ c := by
  have h' := h.left.trans h.right
  exact Nat.cast_le.mp (show (a:ℝ) ≤ c by linarith)

lemma Band.pos (h : Band a c b) : 0 < b := by have := h.lo; exact lt_of_lt_of_le (by positivity) h.left
lemma Band.sub (h : Band a c b) : 0 < 1-b := by
  have : (c:ℝ) < 1000 := by exact_mod_cast h.hi
  linarith [h.right]

lemma Band.factor_le (h : Band a c b) : (1-b)*b ≤ (factor c:ℝ)/1000000 := by
  rw [factor]; split
  · next h₁ =>
    have h₂ : (c:ℝ) ≤ 500 := by exact_mod_cast h₁
    rw [Nat.cast_mul,Nat.cast_sub h.hi.le,Nat.cast_ofNat]
    nlinarith [h.right]
  · rw [Nat.cast_ofNat]; nlinarith [sq_nonneg (b-1/2)]

lemma low_mono (hu : u ≤ U) (hv : v ≤ V) : low a c u v ≤ low a c U V := by
  unfold low weight; gcongr

lemma encl.order {u U : ℕ} {z : ℝ} (h : encl u U z) : u ≤ U := by
  have ht := encl_iff.mp h
  exact Nat.cast_le.mp (ht.1.trans ht.2)

lemma Band.ends (h : Band a c b) (u v : ℕ) :
    denValue (low a c u v) ≤ mix b (u/Q) (v/Q) ∧
    mix b (u/Q) (v/Q) ≤ denValue (high a c u v) := by
  have hQ := Qpos
  have e (i : ℕ) (hi : i ≤ 1000) : denValue (weight i u v) = mix (i/1000) (u/Q) (v/Q) := by
    rw [denValue,weight,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hi,mix]; push_cast; ring
  rw [low,high,denValue,denValue,Nat.cast_min,Nat.cast_max,
    ← min_div_div_right (by positivity : (0:ℝ) ≤ 1000*Q),← max_div_div_right (by positivity : (0:ℝ) ≤ 1000*Q)]
  change min (denValue _) (denValue _) ≤ _ ∧ _ ≤ max (denValue _) (denValue _)
  rw [e a (h.order.trans h.hi.le),e c h.hi.le]
  unfold mix
  rcases le_total ((u:ℝ)/Q) (v/Q) with hv|hv
  · refine ⟨min_le_of_left_le ?_,le_max_of_le_right ?_⟩ <;> nlinarith [h.left,h.right]
  · refine ⟨min_le_of_right_le ?_,le_max_of_le_left ?_⟩ <;> nlinarith [h.left,h.right]

lemma Band.bounds {r s : ℝ} (h : Band a c b) (hr : encl u U r) (hs : encl v V s) :
    denValue (low a c u v) ≤ mix b r s ∧ mix b r s ≤ denValue (high a c U V) := by
  have hp := h.pos
  have ha := h.sub
  constructor
  · apply (h.ends u v).1.trans; unfold mix; gcongr
    · exact hr.1
    · exact hs.1
  · apply le_trans _ (h.ends U V).2; unfold mix; gcongr
    · exact hr.2
    · exact hs.2

lemma slope_bound {r s : ℝ} (ht : 0 < t.den) (hb : Band a a b) (hr : encl u U r) (hs : encl v V s)
    (hz : z ≤ ((x:ℝ)-y)/Q) (hv : slope t a x y u v U V < bad) :
    denValue 1 ≤ mix b r s ∧ Paid t (z/(mix b r s)^2) (slope t a x y u v U V) := by
  obtain ⟨h₁,h₂⟩ := hb.bounds hr hs
  simp only [low,high,min_self,max_self] at h₁ h₂
  have hp : 0 < weight a u v := Nat.pos_of_ne_zero (by
    have := (valid_pay hv).1; rintro hn; simp [hn] at this)
  have hQ := Qpos
  have hd := den_pos hp
  have hd' := hd.trans_le h₁
  have hD := hd'.trans_le h₂
  constructor
  · apply le_trans _ h₁; unfold denValue; gcongr; exact hp
  apply paid ht hv
  have h := signed_product x y Qpos hz
    (by positivity : 0 ≤ 1/denValue (weight a U V)^2)
    (by gcongr : 1/denValue (weight a U V)^2 ≤ 1/(mix b r s)^2)
    (by gcongr : 1/(mix b r s)^2 ≤ 1/denValue (weight a u v)^2)
  rw [one_div,inv_mul_eq_div] at h
  apply h.trans
  apply le_of_eq
  unfold denValue
  push_cast
  simp only [div_pow,div_div_eq_mul_div]
  field_simp; ring

end KimKusner.Exact
