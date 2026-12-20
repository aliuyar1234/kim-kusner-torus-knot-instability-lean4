module

public import KimKusner.Box
public import KimKusner.Payment

/-! On the first quarter turn in the zero sector use cancellation rather
than interval division. No denominator bound away from zero is required. -/

@[expose] public noncomputable section
namespace KimKusner.Exact
open Real

private lemma diagonal_aux {s b u v w l m : ℝ} (hs : 0 < s) (hs' : s ≤ 5/16)
    (hb : 0 < b) (ha : 0 < 1-b) (hm : 0 ≤ m) (hm' : m ≤ 1) (hl : l^2 ≤ 1)
    (hv : s-s^2/6 ≤ v) (hu : u ≤ s) (hvu : v ≤ u) (hw : l^2*u ≤ w) (hw' : w ≤ l^2*s) :
    0 ≤ S (1-b) b u v ∧ S (1-b) b u v ≤ 3/16 ∧
    -1 ≤ H (1-b) b m l u v w ∧ H (1-b) b m l u v w ≤ 1/90+9*l^2/8 := by
  let d := (1-b)*u+b*v
  have hvd : v ≤ d := by unfold d; nlinarith
  have hdu : d ≤ u := by unfold d; nlinarith
  have hv' : 91/96*s ≤ v := by nlinarith
  have hd := hv'.trans hvd
  have h₀ : 0 < 91/96*s := by positivity
  have hp := h₀.trans_le hd
  have hu₀ := hp.trans_le hdu
  have hv₀ := h₀.trans_le hv'
  have hw₀ := le_trans (by positivity) hw
  have hw₁ : w ≤ 4 := hw'.trans (by nlinarith)
  have hw₂ := sub_nonneg.mpr hw₁
  have hd₁ : u-v ≤ s^2/6 := by linarith
  have hd₂ : s^2/6/d^2 ≤ 3/16 := by
    calc
      _ ≤ s^2/6/(91/96*s)^2 := by gcongr
      _ ≤ _ := by field_simp; norm_num
  have hd₃ : 0 ≤ u-v := sub_nonneg.mpr hvu
  refine ⟨div_nonneg hd₃ (sq_nonneg _),
    (div_le_div_of_nonneg_right hd₁ (sq_nonneg d)).trans hd₂,?_⟩
  have h₁ : m*(4-w)*(1-b)*b*(u-v)^2/d^3 ≤ 1/90 := by
    have h : (1-b)*b ≤ 1/4 := by nlinarith [sq_nonneg (b-1/2)]
    have h' : m*(4-w)*((1-b)*b) ≤ 1*4*(1/4) := by gcongr; linarith
    rw [mul_assoc (m*(4-w))]
    calc
      _ ≤ 1*4*(1/4)*(s^2/6)^2/(91/96*s)^3 := by gcongr
      _ ≤ _ := by field_simp; linarith
  have h₂ : l^2/d-w/d^2 ≤ 0 := by
    rw [sub_nonpos,div_le_div_iff₀ hp (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hdu (sq_nonneg l)).trans hw) hp.le]
  have h₃ : -1 ≤ l^2/d-w/d^2 := by
    have he : w-l^2*d ≤ s^2/6 := by
      calc
        _ ≤ l^2*(s-d) := by linarith
        _ ≤ 1*(s^2/6) := by gcongr <;> linarith
        _ = _ := one_mul _
    have hn := (div_le_div_of_nonneg_right he (sq_nonneg d)).trans hd₂
    rw [sub_div,show l^2*d/d^2 = l^2/d by field_simp] at hn
    linarith
  have h₄ : m*w*u*v/d^3 ≤ 9*l^2/8 := by
    calc
      _ ≤ 1*(l^2*s)*s*d/d^3 := by gcongr
      _ = l^2*s^2/d^2 := by field_simp
      _ ≤ l^2*s^2/(91/96*s)^2 := by gcongr
      _ ≤ _ := by field_simp; nlinarith [sq_nonneg l]
  rw [H,add_sub_assoc]
  exact ⟨h₃.trans ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))),
    add_le_add ((add_le_of_nonpos_right h₂).trans h₁) h₄⟩

theorem Box.Domain.diagonal {h l b z : ℝ} {g : Box} (h₀ : g.Domain h l) (hb : 0 < b)
    (ha : 0 < 1-b) (hz : 0 < z) (hz' : z ≤ π/4) :
    let u := scaled h z
    let v := chord z
    let w := chord (l*z)
    let m := 1-b+b*h^2
    0 ≤ S (1-b) b u v ∧ S (1-b) b u v ≤ 3/16 ∧
    -1 ≤ H (1-b) b m l u v w ∧ H (1-b) b m l u v w ≤ 1/90+9*l^2/8 := by
  have hh := h₀.pos
  have hh₁ := h₀.hle
  have hl := h₀.lle
  have hl' : l^2 ≤ h^2 := sq_le_sq.mpr (hl.trans (le_abs_self _))
  have hh' : h^2 ≤ 1 := by nlinarith
  have hπ : h*z ≤ π := by nlinarith [pi_pos]
  have hv := scaled_ge hh hh₁ (by rw [abs_of_pos hz,le_div_iff₀ hh,mul_comm]; exact hπ)
  have hs : z^2/2 ≤ 5/16 := by nlinarith [pi_lt_d2,pi_pos]
  have hw : l^2*scaled h z ≤ chord (l*z) := by
    have H := chord_scale (div_nonneg (abs_nonneg _) hh.le) ((div_le_one hh).mpr hl)
      (by rwa [abs_of_pos (mul_pos hh hz)] : |h*z| ≤ π)
    rw [show |l|/h*(h*z) = |l| * z by field_simp,div_pow,sq_abs] at H
    rw [← chord_abs (|l| * z),abs_mul,abs_abs,← abs_mul,chord_abs] at H
    unfold scaled; simpa only [div_mul_eq_mul_div,mul_div_assoc] using H
  refine diagonal_aux (by positivity) hs hb ha (by positivity) (by nlinarith) (hl'.trans hh') ?_
    (scaled_sq hh z) hv hw ?_
  · linarith [chord_quartic z]
  · linarith [chord_sq (l*z)]

end KimKusner.Exact
