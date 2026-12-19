module

public import KimKusner.Compute
public import KimKusner.Kernel

/-! Soundness of the fixed-point arithmetic. Only intervals whose `ok` flag is
true can certify a sign. In particular division requires a positive lower end. -/

@[expose] public noncomputable section
namespace KimKusner.Compute
open Real I

def Holds (X : I) (x : ℝ) : Prop := X.ok → X.lo ≤ x*Q ∧ x*Q ≤ X.hi

lemma Q_pos : (0:ℝ) < Q := by norm_num [Q]

private lemma floor_bound (a : ℤ) {b : ℤ} (h : 0 < b) : ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ (Int.cast_pos.mpr h)]
  exact_mod_cast Int.ediv_mul_le a h.ne'

private lemma ceil_bound (a : ℤ) {b : ℤ} (h : 0 < b) : (a:ℝ)/b ≤ ((-(-a/b:ℤ):ℤ):ℝ) := by
  simpa only [Int.cast_neg,neg_div,neg_neg] using neg_le_neg (floor_bound (-a) h)

namespace Holds
variable {X Y : I} {x y : ℝ}

theorem point (n : ℤ) : Holds (I.point n) n := by simp [Holds,I.point]

theorem nat (n : ℕ) : Holds (I.point n) n := by simpa only [Int.cast_natCast] using point n

theorem lit (n : ℕ) [n.AtLeastTwo] : Holds (OfNat.ofNat n) (OfNat.ofNat n) := by
  simpa only [Nat.cast_ofNat] using! nat (OfNat.ofNat n)

theorem zero : Holds 0 0 := by simpa using! nat 0
theorem one : Holds 1 1 := by simpa using! nat 1

theorem pi : Holds Compute.pi π := by
  unfold Holds Compute.pi Q; norm_num; constructor <;> linarith [pi_gt_d20,pi_lt_d20]

theorem span {i j n : ℕ} (h : (i:ℝ)/n ≤ x ∧ x ≤ (j:ℝ)/n) : Holds (I.span i j n) x := by
  intro ok
  have hn : (0:ℤ) < n := by exact_mod_cast of_decide_eq_true (show decide (0 < n) = true from ok)
  constructor
  · apply (floor_bound _ hn).trans
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h.1 Q_pos.le
  · apply le_trans _ (ceil_bound _ hn)
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h.2 Q_pos.le

theorem frac (i n : ℕ) : Holds (I.frac i n) ((i:ℝ)/n) := span ⟨le_rfl,le_rfl⟩

theorem add (h : Holds X x) (g : Holds Y y) : Holds (X+Y) (x+y) := by
  intro ok
  obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp (show X.ok && Y.ok from ok)
  change ((X.lo + Y.lo:ℤ):ℝ) ≤ _ ∧ _ ≤ ((X.hi+Y.hi:ℤ):ℝ)
  rw [Int.cast_add,Int.cast_add,add_mul]
  exact ⟨add_le_add (h hx).1 (g hy).1,add_le_add (h hx).2 (g hy).2⟩

theorem sub (h : Holds X x) (g : Holds Y y) : Holds (X-Y) (x-y) := by
  intro ok
  obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp (show X.ok && Y.ok from ok)
  change ((X.lo - Y.hi:ℤ):ℝ) ≤ _ ∧ _ ≤ ((X.hi-Y.lo:ℤ):ℝ)
  rw [Int.cast_sub,Int.cast_sub,sub_mul]
  exact ⟨sub_le_sub (h hx).1 (g hy).2,sub_le_sub (h hx).2 (g hy).1⟩

private lemma sides {a b t : ℝ} (h : a ≤ t ∧ t ≤ b) (u : ℝ) :
    min (a*u) (b*u) ≤ t*u ∧ t*u ≤ max (a*u) (b*u) := by
  rcases le_total 0 u with hu|hu
  · exact ⟨min_le_of_left_le (by gcongr; exact h.1),le_max_of_le_right (by gcongr; exact h.2)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h.2 hu),
      le_max_of_le_left (mul_le_mul_of_nonpos_right h.1 hu)⟩

private lemma corners {a b c d : ℝ} (h : a ≤ x ∧ x ≤ b) (g : c ≤ y ∧ y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
    x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have ha := sides g a
  have hb := sides g b
  rw [mul_comm _ a,mul_comm _ a,mul_comm _ a] at ha
  rw [mul_comm _ b,mul_comm _ b,mul_comm _ b] at hb
  exact ⟨(min_le_min ha.1 hb.1).trans (sides h y).1,(sides h y).2.trans (max_le_max ha.2 hb.2)⟩

theorem mul (h : Holds X x) (g : Holds Y y) : Holds (X*Y) (x*y) := by
  intro ok
  obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp (show X.ok && Y.ok from ok)
  have hm := corners (h hx) (g hy)
  change (((I.mul X Y).lo):ℝ) ≤ _ ∧ _ ≤ (((I.mul X Y).hi):ℝ)
  unfold I.mul; dsimp only
  have hq : 0 < Q := by decide
  constructor
  · apply (floor_bound _ hq).trans
    rw [div_le_iff₀ Q_pos]
    simp only [Int.cast_min, Int.cast_mul]
    exact hm.1.trans_eq (by ring)
  · apply le_trans _ (ceil_bound _ hq)
    rw [le_div_iff₀ Q_pos]
    simp only [Int.cast_max,Int.cast_mul]
    exact le_trans (le_of_eq (by ring)) hm.2

theorem sq (h : Holds X x) : Holds X.sq (x^2) := by
  intro ok
  have hm := h.mul h ok
  change ((max 0 (X*X).lo:ℤ):ℝ) ≤ _ ∧ _ ≤ ((X*X).hi:ℝ)
  rw [Int.cast_max,Int.cast_zero, max_le_iff, _root_.sq]
  exact ⟨⟨mul_nonneg (mul_self_nonneg _) Q_pos.le,hm.1⟩,hm.2⟩

theorem inv (h : Holds X x) : Holds X.inv x⁻¹ := by
  intro ok
  obtain ⟨hv,hp⟩ := Bool.and_eq_true _ _ |>.mp (show X.ok && decide (0 < X.lo) from ok)
  have hl := of_decide_eq_true hp
  have hx := h hv
  have hu := (Int.cast_pos (R := ℝ)).mpr hl |>.trans_le hx.1
  have hr := Int.cast_pos.mp (hu.trans_le hx.2)
  have hq := Q_pos
  have he : x⁻¹*(Q:ℝ) = ((Q*Q:ℤ):ℝ)/(x*Q) := by rw [Int.cast_mul]; field_simp
  rw [he]
  have hh : (0:ℝ) ≤ ((Q*Q:ℤ):ℝ) := by rw [Int.cast_mul]; positivity
  exact ⟨(floor_bound _ hr).trans (div_le_div_of_nonneg_left hh hu hx.2),
    (div_le_div_of_nonneg_left hh (Int.cast_pos.mpr hl) hx.1).trans (ceil_bound _ hl)⟩

theorem div (h : Holds X x) (g : Holds Y y) : Holds (X/Y) (x/y) := by
  rw [div_eq_mul_inv]; exact h.mul g.inv

theorem neg (h : Holds X x) (hn : X.neg) : x < 0 := by
  obtain ⟨ho,hv⟩ := Bool.and_eq_true _ _ |>.mp hn
  have he : (X.hi:ℝ) < 0 := by exact_mod_cast of_decide_eq_true hv
  exact neg_of_mul_neg_left ((h ho).2.trans_lt he) Q_pos.le

end Holds
end KimKusner.Compute
