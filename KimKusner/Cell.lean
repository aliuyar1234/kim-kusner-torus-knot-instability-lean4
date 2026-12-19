module

public import KimKusner.Cosine
public import KimKusner.Circle

/-! Interpret the two cell charts in the real sector variables. The central
chart divides out z²/2 before interval evaluation, even on the first cell. -/

@[expose] public noncomputable section
namespace KimKusner.Compute
open Real

def Encloses (c : Cell) (u v w l : ℝ) : Prop :=
  ∀ ⦃B : I⦄ ⦃b : ℝ⦄, Holds B b → Holds (slope B c) (S (1-b) b u v) ∧
    ∀ {M L : I} {m : ℝ}, Holds M m → Holds L (l^2) → Holds (quad B M L c) (H (1-b) b m l u v w)

variable {U V W X Y Z : I} {u v w l s e f g : ℝ}

lemma Holds.congr (h : Holds U u) (he : u = v) : Holds U v := he ▸ h

private lemma ordinary (hu : Holds U u) (hv : Holds V v) (hw : Holds W w) :
    Encloses ⟨U,V,W,U-V,0,0,false⟩ u v w l := by
  intro B b hb
  have ha := Holds.one.sub hb
  have hr := ((ha.mul hu).add (hb.mul hv)).inv
  have hd := hu.sub hv
  constructor
  · unfold S; rw [div_eq_mul_inv,← inv_pow]; exact hd.mul hr.sq
  intro M L m hm hl
  have h₁ := ((((Holds.lit 4).sub hw).mul ((hm.mul ha).mul hb)).mul (hd.mul hr).sq).add hl
  have h₂ := (hw.mul ((((hm.mul hu).mul hv).mul hr).sub Holds.one)).mul hr.sq
  refine ((h₁.mul hr).add h₂).congr ?_
  simp only [H,div_eq_mul_inv,← inv_pow]; ring

private lemma diagonal_formula (b m l s u v w e f g : ℝ) (hs : 0 < s)
    (hu : u = 1-s*e) (hv : v = 1-s*f) (hw : w = 1-s*g) :
    let d := (1-b)*u+b*v
    S (1-b) b (s*u) (s*v) = (f-e)*(d⁻¹)^2 ∧
    H (1-b) b m l (s*u) (s*v) (l^2*s*w) =
      (4-l^2*s*w)*(m*(1-b)*b)*s*((f-e)*d⁻¹)^2*d⁻¹ +
      l^2*(g-e-b*(f-e)+m*w*u*v*d⁻¹)*(d⁻¹)^2 := by
  intro d
  have hd : (1-b)*(s*u)+b*(s*v) = s*d := by unfold d; ring
  have he : s*u-s*v = s^2*(f-e) := by rw [hu,hv]; ring
  have hw' : d-w = s*(g-e-b*(f-e)) := by unfold d; rw [hu,hv,hw]; ring
  unfold S H; rw [hd,he]
  by_cases hn : d = 0
  · simp [hn]
  have h : l^2/(s*d)-l^2*s*w/(s*d)^2 = l^2*(g-e-b*(f-e))*(d⁻¹)^2 := by
    field_simp; linear_combination l^2*hw'
  rw [add_sub_assoc,h]
  constructor
  · field_simp
  · field_simp; ring

private lemma diagonal (hs : Holds Z s) (hp : 0 < s) (he : Holds X e) (hf : Holds Y f)
    (hg : Holds W g) :
    Encloses ⟨1-Z*X,1-Z*Y,1-Z*W,Y-X,W-X,Z,true⟩
      (s*(1-s*e)) (s*(1-s*f)) (l^2*s*(1-s*g)) l := by
  intro B b hb
  have hu := Holds.one.sub (hs.mul he)
  have hv := Holds.one.sub (hs.mul hf)
  have hw := Holds.one.sub (hs.mul hg)
  have ha := Holds.one.sub hb
  have hd := hf.sub he
  have hr := ((ha.mul hu).add (hb.mul hv)).inv
  constructor
  · rw [(diagonal_formula b 0 l s _ _ _ e f g hp rfl rfl rfl).1]
    exact hd.mul hr.sq
  intro M L m hm hl
  rw [(diagonal_formula b m l s _ _ _ e f g hp rfl rfl rfl).2]
  have h₁ := ((Holds.lit 4).sub ((hl.mul hs).mul hw)).mul ((hm.mul ha).mul hb)
  have h₂ := ((hg.sub he).sub (hb.mul hd)).add ((((hm.mul hw).mul hu).mul hv).mul hr)
  exact (((h₁.mul hs).mul (hd.mul hr).sq).mul hr).add ((hl.mul h₂).mul hr.sq)

theorem encloses {p j : ℕ} {h z : ℝ} (hp : 0 < h) (hz : 0 < z)
    (hh : Holds X h) (hl : Holds Y l) (ht : Holds Z (z/π)) :
    Encloses (cell p X Y Z j) (scaled h z) (chord (z+phase p j))
      (chord (l*z+KimKusner.mode p j)) l := by
  have hz' : Holds (pi*Z) z := by simpa only [mul_div_cancel₀ _ pi_pos.ne'] using Holds.pi.mul ht
  obtain ⟨e,he,he'⟩ := hh.E hz'
  have hu : scaled h z = z^2/2*(1-z^2/2*e) := by rw [scaled,he']; field_simp
  rw [cell,hu]
  dsimp only
  split
  · next hj =>
      obtain ⟨f,hf,hf'⟩ := Holds.one.E hz'
      obtain ⟨g,hg,hg'⟩ := hl.E hz'
      simp only [one_mul,one_pow] at hf'
      rw [hj.1, show phase p 0 = 0 by simp [phase], show KimKusner.mode p 0 = 0 by
        simp [KimKusner.mode,phase], add_zero,add_zero,hf',hg']
      exact diagonal hz'.half (by positivity) he hf hg
  · have hv := (ht.add (Holds.frac (2*j) p)).C
    have hw := ((hl.mul ht).add (Holds.frac (2*(p/2)*j) p)).C
    have h₁ : π*(z/π+((2*j:ℕ):ℝ)/p) = z+phase p j := by
      unfold phase; push_cast; rw [mul_add,mul_div_cancel₀ _ pi_pos.ne']; ring
    have h₂ : π*(l*(z/π)+((2*(p/2)*j:ℕ):ℝ)/p) = l*z+KimKusner.mode p j := by
      unfold KimKusner.mode phase; push_cast
      rw [mul_add,mul_left_comm π l,mul_div_cancel₀ _ pi_pos.ne']; ring
    rw [h₁] at hv
    rw [h₂] at hw
    exact ordinary (hz'.half.mul (Holds.one.sub (hz'.half.mul he))) hv hw

end KimKusner.Compute
