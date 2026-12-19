module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

/-! The dimensionless kernels of Sections 2–4. `l` denotes λ. -/

@[expose] public noncomputable section
namespace KimKusner
open Real

def S (a b u v : ℝ) := (u - v) / (a*u + b*v)^2

def H (a b m l u v w : ℝ) : ℝ :=
  m*(4-w)*a*b*(u-v)^2/(a*u+b*v)^3 + l^2/(a*u+b*v) - w/(a*u+b*v)^2 +
    m*w*u*v/(a*u+b*v)^3

def G (a b m l u v w : ℝ) := H a b m l u v w + 4*m*(a-b)*S a b u v

variable {a b m l u v w : ℝ}

theorem shift (hs : a+b = 1) (hd : 0 < a*u+b*v) :
    G a b m l u v w = (4*m+l^2)/(a*u+b*v) - w/(a*u+b*v)^2 -
      m*((4-w)*u*v + w*a*b*(u-v)^2)/(a*u+b*v)^3 := by
  unfold G H S
  have hm : a*b*(u-v)^2 + (a-b)*(a*u+b*v)*(u-v) = (a*u+b*v)^2-u*v := by
    linear_combination -u*v*(a+b+1)*hs
  field_simp
  linear_combination 4*m*hm

theorem off_bound (ha : 0 < a) (hb : 0 < b) (hs : a+b = 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hl : |l| ≤ 1/2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hw' : w ≤ 2) (hd : 0 < a*u+b*v) :
    G a b m l u v w ≤ 17/4 * (1/(a*u+b*v)) - w/(a*u+b*v)^2 := by
  rw [shift hs hd, ← mul_div_assoc, mul_one]
  have : 0 ≤ 4-w := by linarith
  refine (sub_le_self _ (by positivity)).trans (sub_le_sub ?_ le_rfl)
  exact div_le_div_of_nonneg_right (by nlinarith [sq_le_sq.mpr (hl.trans (le_abs_self _))]) hd.le

private lemma central_num (ha : 0 < a) (hb : 0 < b) (hs : a+b = 1)
    (hv : 0 ≤ v) (huv : v ≤ u) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    4*((a*u+b*v)^2-u*v) + w*u*v ≤
      4*a*(a*u+b*v)*(u-v) + 4*w*(a*u+b*v)^2/3 := by
  have hvd : v ≤ a*u+b*v := by nlinarith [congrArg (· * v) hs]
  have hu := hv.trans huv
  have he : 4*((a*u+b*v)^2-u*v) = 4*a*(a*u+b*v)*(u-v) - 4*b*v*(u-v) := by
    linear_combination 4*v*(a*u+b*v+u)*hs
  rw [he]
  rcases le_total w (4*b) with h|h
  · have h₁ : w*v*(u-v) ≤ 4*b*v*(u-v) := by gcongr
    have h₂ : w*v^2 ≤ w*(a*u+b*v)^2 := by gcongr
    linarith [show 0 ≤ w*(a*u+b*v)^2 by positivity]
  · have hau : 3*u ≤ 4*(a*u+b*v) := by
      nlinarith [show 3 ≤ 4*a by linarith, mul_nonneg hb.le hv]
    have h₁ : w*(3*u)*v ≤ w*(4*(a*u+b*v))*(a*u+b*v) := by gcongr
    linarith [show 0 ≤ 4*b*v*(u-v) by have := sub_nonneg.mpr huv; positivity]

theorem central_bound (ha : 0 < a) (hb : 0 < b) (hs : a+b = 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hv : 0 ≤ v) (huv : v ≤ u)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hl : l^2*(a*u+b*v) ≤ w) (hd : 0 < a*u+b*v) :
    G a b m l u v w ≤ 4*a*(u-v)/(a*u+b*v)^2 + 4*w/(3*(a*u+b*v)) := by
  rw [shift hs hd]
  have hvu : 0 ≤ u-v := sub_nonneg.mpr huv
  have hn := mul_le_mul_of_nonneg_left (central_num ha hb hs hv huv hw hw') hm
  have hi := mul_le_mul_of_nonneg_right hm' (show 0 ≤
    4*a*(a*u+b*v)*(u-v) + 4*w*(a*u+b*v)^2/3 by positivity)
  have hn' := hn.trans hi
  have hj := mul_le_mul_of_nonneg_right hl hd.le
  have hk : 0 ≤ m*w*a*b*(u-v)^2 := by positivity
  field_simp
  linarith only [hn', hj, hk]

def chord (x : ℝ) := 1 - cos x
def scaled (h z : ℝ) := chord (h*z) / h^2

lemma chord_nonneg (x : ℝ) : 0 ≤ chord x := sub_nonneg.mpr (cos_le_one _)
lemma chord_two (x : ℝ) : chord x ≤ 2 := by unfold chord; linarith [neg_one_le_cos x]
lemma chord_abs (x : ℝ) : chord |x| = chord x := by simp [chord]
lemma chord_half (x : ℝ) : chord x = 2 * sin (x/2)^2 := by
  rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]; unfold chord; ring
lemma chord_sq (x : ℝ) : chord x ≤ x^2/2 := by
  unfold chord; linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
lemma scaled_nonneg (h z : ℝ) : 0 ≤ scaled h z := div_nonneg (chord_nonneg _) (sq_nonneg _)

variable {h z : ℝ}

lemma scaled_sq (hh : 0 < h) (z : ℝ) : scaled h z ≤ z^2/2 := by
  unfold scaled
  rw [div_le_iff₀ (by positivity : 0 < h^2)]
  linarith [chord_sq (h*z)]

lemma scaled_lower (hh : 0 < h) (hz : |z| ≤ π/h) : 2/π^2*z^2 ≤ scaled h z := by
  have ht : |h*z| ≤ π := by
    rw [abs_mul, abs_of_pos hh, mul_comm]; exact (le_div_iff₀ hh).mp hz
  unfold scaled chord
  rw [le_div_iff₀ (by positivity : 0 < h^2)]
  linarith [cos_le_one_sub_mul_cos_sq ht]

lemma chord_scale (hh : 0 ≤ h) (hh' : h ≤ 1) (hz : |z| ≤ π) :
    h^2*chord z ≤ chord (h*z) := by
  rw [← chord_abs z, ← chord_abs (h*z), abs_mul, abs_of_nonneg hh, chord_half, chord_half]
  have hy : |z|/2 ∈ Set.Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have hi := strictConcaveOn_sin_Icc.concaveOn.2 hy (show 0 ∈ Set.Icc 0 π from
    ⟨le_rfl, pi_pos.le⟩) hh (sub_nonneg.mpr hh') (by ring : h + (1-h) = 1)
  simp only [smul_eq_mul, mul_zero, sin_zero, add_zero] at hi
  have hp := sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2
  have hq := pow_le_pow_left₀ (by positivity) hi 2
  rw [← mul_div_assoc] at hq
  linarith

lemma scaled_ge (hh : 0 < h) (hh' : h ≤ 1) (hz : |z| ≤ π/h) :
    chord z ≤ scaled h z := by
  rcases le_total |z| π with h₁|h₁
  · rw [scaled, le_div_iff₀ (by positivity : 0 < h^2), mul_comm]
    exact chord_scale hh.le hh' h₁
  · apply (chord_two z).trans
    refine le_trans ?_ (scaled_lower hh hz)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < π^2)]
    nlinarith [sq_le_sq.mpr (show |π| ≤ |z| by rwa [abs_of_pos pi_pos])]

lemma inner_gap (hh : 0 < h) (hh' : h ≤ 1) (hz : |z| ≤ π) :
    scaled h z - chord z ≤ 3/8 * (scaled h z)^2 := by
  rcases le_total |z| 2 with h₂|h₂
  · have ht := cos_le_one_sub_sq_div_two_add_pow_four z
    have h₁ : chord z ≤ scaled h z := by
      rw [scaled, le_div_iff₀ (by positivity : 0 < h^2), mul_comm]
      exact chord_scale hh.le hh' hz
    have h₃ : z^2 ≤ 4 := by nlinarith [sq_le_sq.mpr (h₂.trans (le_abs_self _))]
    have h₄ : z^2/3 ≤ chord z := by
      unfold chord; nlinarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg z)]
    have h₅ := pow_le_pow_left₀ (by positivity) (h₄.trans h₁) 2
    unfold chord at *; linarith [scaled_sq hh z]
  · have hv : 1 ≤ chord z := by
      rw [← chord_abs, chord]; linarith [cos_pi_div_two, cos_le_cos_of_nonneg_of_le_pi
        pi_div_two_pos.le hz (by linarith [pi_lt_four] : π/2 ≤ |z|)]
    nlinarith [sq_nonneg (scaled h z - 2)]

lemma mode_bounds (hh : 0 < h) (hl : |l| ≤ h/2) (hz : |z| ≤ π/h) :
    l^2 * scaled h z ≤ chord (l*z) ∧ chord (l*z) ≤ h^2 * scaled h z / 2 := by
  have he : |h*z| ≤ π := by
    rw [abs_mul, abs_of_pos hh, mul_comm]; exact (le_div_iff₀ hh).mp hz
  constructor
  · have hi := chord_scale (div_nonneg (abs_nonneg l) hh.le)
      (by rw [div_le_iff₀ hh]; linarith : |l|/h ≤ 1) he
    rw [show |l|/h*(h*z) = |l| * z by field_simp, div_pow, sq_abs] at hi
    rw [← chord_abs (|l| * z), abs_mul, abs_abs, ← abs_mul, chord_abs] at hi
    unfold scaled; simpa only [div_mul_eq_mul_div, mul_div_assoc] using hi
  · have h₁ : |l*z| ≤ |h*z| / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hh]
      linarith [mul_le_mul_of_nonneg_right hl (abs_nonneg z)]
    have h₂ := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) h₁
    have h₃ := cos_nonneg_of_mem_Icc (show |h*z|/2 ∈ Set.Icc (-(π/2)) (π/2) by
      constructor <;> linarith [pi_pos, abs_nonneg (h*z)])
    rw [scaled, mul_div_cancel₀ _ (by positivity : h^2 ≠ 0), ← chord_abs (h*z),
      ← chord_abs (l*z)]
    have hc : cos |h*z| = 2*cos (|h*z|/2)^2 - 1 := by
      simpa only [show 2*(|h*z|/2) = |h*z| by ring] using Real.cos_two_mul (|h*z|/2)
    unfold chord; nlinarith [mul_le_mul_of_nonneg_left (cos_le_one (|h*z|/2)) h₃]

end KimKusner
