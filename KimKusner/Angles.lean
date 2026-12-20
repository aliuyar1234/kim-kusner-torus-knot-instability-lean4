module

public import KimKusner.Rounding

/-! Range reduction for an entire interval, even when it crosses a multiple
of π. The lower bound becomes zero if the interval reaches a full turn. -/

@[expose] public noncomputable section
namespace KimKusner.Exact
open Real

def encl (a b : ℕ) (v : ℝ) := (a:ℝ)/Q ≤ v ∧ v ≤ (b:ℝ)/Q

lemma encl_iff {a b : ℕ} {v : ℝ} : encl a b v ↔ (a:ℝ) ≤ Q*v ∧ Q*v ≤ (b:ℝ) := by
  rw [encl,div_le_iff₀ Qpos,le_div_iff₀ Qpos,mul_comm v]

lemma chord_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) : chord x ≤ chord y :=
  sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi hx hy hxy) _

namespace Span

structure Covers (t : Span) (x : ℝ) : Prop where
  pos : 0 < t.den
  left : (t.lo:ℝ) ≤ x*t.den
  right : x*t.den ≤ t.hi

variable {t : Span} {z : ℝ}

lemma Covers.order (h : t.Covers z) : t.lo ≤ t.hi := Nat.cast_le.mp (h.left.trans h.right)
lemma Covers.lo (h : t.Covers z) : (t.lo:ℝ)/t.den ≤ z :=
  (div_le_iff₀ (Nat.cast_pos.mpr h.pos)).mpr h.left
lemma Covers.hi (h : t.Covers z) : z ≤ (t.hi:ℝ)/t.den :=
  (le_div_iff₀ (Nat.cast_pos.mpr h.pos)).mpr h.right
lemma Covers.nonneg (h : t.Covers z) : 0 ≤ z := le_trans (by positivity) h.lo

private theorem center_bounds (h : t.Covers z) :
    t.center ≤ t.lo+t.den ∧ t.lo ≤ t.center+t.den := by
  have h₁ := Nat.div_mul_le_self (t.lo+t.den) (2*t.den)
  have h₂ := Nat.lt_mul_div_succ (t.lo+t.den) (show 0 < 2*t.den by have := h.pos; omega)
  rw [show (t.lo+t.den)/(2*t.den)*(2*t.den) = t.center by unfold center; ring] at h₁
  rw [show 2*t.den*((t.lo+t.den)/(2*t.den)+1) = t.center+2*t.den by unfold center; ring] at h₂
  omega

private lemma cast_sub (x y : ℕ) : ((x-y:ℕ):ℝ) = max ((x:ℝ)-y) 0 := by
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem Covers.trig (h : t.Covers z) : encl t.lower t.upper (chord (π*z)) := by
  let c := t.center
  let d := t.den
  let x := z*d-c
  let f (y : ℝ) := chord (π*(y/d))
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr h.pos
  have e : chord (π*z) = f x := by
    let n := (t.lo+d)/(2*d)
    have hx : x = z*d-2*(n:ℝ)*d := by
      change z*d-↑(2*n*d:ℕ) = _; push_cast; rfl
    unfold f chord
    rw [hx,show π*((z*d-2*(n:ℝ)*d)/d) = π*z-n*(2*π) by field_simp,cos_sub_nat_mul_two_pi]
  have he : 0 ≤ f x := chord_nonneg _
  have hm {y v : ℝ} (hy : 0 ≤ y) (hyv : y ≤ v) (hv : v ≤ d) : f y ≤ f v := by
    apply chord_mono (by positivity) (by gcongr)
    exact mul_le_of_le_one_right pi_pos.le ((div_le_one hd).mpr hv)
  have habs : f |x| = f x := by
    unfold f; rw [← chord_abs (π*(x/d)),abs_mul,abs_of_pos pi_pos,abs_div,abs_of_pos hd]
  have hL : (t.lo:ℝ)-c ≤ x := sub_le_sub h.left le_rfl
  have hU : x ≤ (t.hi:ℝ)-c := sub_le_sub h.right le_rfl
  obtain ⟨hc₁,hc₂⟩ := center_bounds h
  have hc : (c:ℝ) ≤ t.lo+d := by exact_mod_cast hc₁
  have hx : -(d:ℝ) ≤ x := by linarith
  rw [encl_iff,e]
  have hQ := Qpos
  constructor
  · let u := min (max (t.lo-c) (c-t.hi)) (c+2*d-t.hi)
    have ho := h.order
    have hu : u ≤ d := by unfold u c d; omega
    apply (Exact.trig h.pos hu).1.trans
    apply mul_le_mul_of_nonneg_left _ hQ.le
    change f u ≤ f x
    by_cases hz : u = 0
    · simpa [hz,f,chord] using he
    have hu₁ : (u:ℝ) ≤ |x| := by
      apply (Nat.cast_le.mpr (min_le_left _ _)).trans
      rw [Nat.cast_max,cast_sub,cast_sub]
      exact max_le (max_le (hL.trans (le_abs_self _)) (abs_nonneg _))
        (max_le (by linarith [neg_le_abs x]) (abs_nonneg _))
    rcases le_or_gt x d with ht|ht
    · rw [← habs]; exact hm (by positivity) hu₁ (abs_le.mpr ⟨hx,ht⟩)
    have hU' : (u:ℝ) ≤ (c:ℝ)+2*d-t.hi := by
      have h₁ : u ≤ c+2*d-t.hi := min_le_right _ _
      have h₂ : t.hi ≤ c+2*d := by omega
      simpa only [Nat.cast_sub h₂,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr h₁
    have hr : f x = f (2*d-x) := by
      unfold f chord
      rw [show π*((2*d-x)/d) = -(π*(x/d))+2*π by field_simp; ring,cos_add_two_pi,cos_neg]
    rw [hr]
    exact hm (by positivity) (by linarith) (by linarith)
  · let v := min d (max (c-t.lo) (t.hi-c))
    have hv : v ≤ d := min_le_left _ _
    apply le_trans _ (Exact.trig h.pos hv).2
    apply mul_le_mul_of_nonneg_left _ hQ.le
    change f x ≤ f v
    rcases le_total d (max (c-t.lo) (t.hi-c)) with ht|ht
    · rw [show v = d from min_eq_left ht]
      have hd' : f d = 2 := by simp [f,hd.ne',chord]; norm_num
      rw [hd']; exact chord_two _
    · have hxv : |x| ≤ (v:ℝ) := by
        rw [show v = _ from min_eq_right ht,Nat.cast_max,cast_sub,cast_sub,abs_le]
        constructor
        · have hi : (c:ℝ)-t.lo ≤ max (max ((c:ℝ)-t.lo) 0) (max ((t.hi:ℝ)-c) 0) :=
            (le_max_left _ _).trans (le_max_left _ _)
          linarith
        · exact hU.trans ((le_max_left _ _).trans (le_max_right _ _))
      rw [← habs]; exact hm (abs_nonneg _) hxv (Nat.cast_le.mpr hv)

end Span
end KimKusner.Exact
