module

public import KimKusner.Payment

/-! Use opposite corners of the (u,v) rectangle for (u−v)/d, but the
upper right corner for uv/d. These monotonicity bounds keep the grid small. -/

@[expose] public noncomputable section
namespace KimKusner.Exact

variable {a c u v U V : ℕ} {b r s : ℝ}

private lemma ratio_mono {x y : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) (hx : r ≤ x) (hs : y ≤ s)
    (hd : 0 < mix b r s) (he : 0 < mix b x y) :
    (r-s)/mix b r s ≤ (x-y)/mix b x y := by
  rw [div_le_div_iff₀ hd he,mix,mix]
  linarith only [mul_le_mul hx hs hy (hr.trans hx)]

private def edge (x y d : ℕ) := (x-y)*1000*Q/d

private lemma ratio_round {x y d : ℕ} (hd : 0 < d) (he : denValue d ≤ r) :
    ((x:ℝ)/Q-y/Q)/r ≤ (↑(edge x y d+1:ℕ):ℝ)/Q := by
  have hQ := Qpos
  have hd' := den_pos hd
  rw [← sub_div]
  apply le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (sub_le_cast _ _) hQ.le)
    (hd'.le.trans he))
  refine le_trans (div_le_div_of_nonneg_left (by positivity) hd' he) ?_
  rw [le_div_iff₀ hQ]
  apply le_trans _ (roundUp ((x-y)*1000*Q) hd)
  rw [denValue]; push_cast; exact le_of_eq (by field_simp)

private def ratio (a c u v U V : ℕ) :=
  max (edge U v (low a c U v)) (edge V u (low a c u V)) + 1

private theorem ratio_bound (hb : Band a c b) (hr : encl u U r) (hs : encl v V s)
    (hd : 0 < low a c u v) :
    |(r-s)/mix b r s| ≤ (ratio a c u v U V:ℝ)/Q := by
  have hQ := Qpos
  have h₀ := (den_pos hd).trans_le (hb.bounds hr hs).1
  have hx := hd.trans_le (low_mono hr.order le_rfl)
  have hy := hd.trans_le (low_mono le_rfl hs.order)
  have he := (hb.ends U v).1
  have hf := (hb.ends u V).1
  apply abs_le'.mpr
  constructor
  · apply (ratio_mono (le_trans (by positivity) hr.1) (by positivity) hr.2 hs.1 h₀
      ((den_pos hx).trans_le he)).trans
    apply (ratio_round hx he).trans
    unfold ratio; gcongr; exact le_max_left _ _
  · rw [← neg_div,neg_sub]
    have h := ratio_mono (by positivity) (le_trans (by positivity) hs.1) hr.1 hs.2
      ((den_pos hy).trans_le hf) h₀
    have hn := neg_le_neg h
    rw [← neg_div,neg_sub,← neg_div,neg_sub] at hn
    apply hn.trans
    apply (ratio_round hy hf).trans
    unfold ratio; gcongr; exact le_max_right _ _

private lemma product_mono {x y : ℝ} (hb : Band a c b) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : r ≤ x) (hy : s ≤ y) (hd : 0 < mix b r s) (he : 0 < mix b x y) :
    r*s/mix b r s ≤ x*y/mix b x y := by
  have ha := hb.sub
  have hp := hb.pos
  have hx' := hr.trans hx
  have hy' := hs.trans hy
  rw [div_le_div_iff₀ hd he,mix,mix]
  linear_combination (1-b)*x*r*hy+b*y*s*hx

private lemma product_bound {m : ℝ} {M : ℕ} (hb : Band a c b) (hr : encl u U r) (hs : encl v V s)
    (hm : 0 ≤ m) (hm' : m ≤ (M:ℝ)/Q) (hd : 0 < mix b r s) (he : 0 < low a c U V) :
    let x := M*U*V*1000
    let y := low a c U V*Q^2
    m*r*s/mix b r s-1 ≤ ((x:ℝ)-y)/y := by
  intro x y
  have hQ := Qpos
  have h₀ := den_pos he
  have h₁ := (hb.ends U V).1
  have hpos := h₀.trans_le h₁
  have h₂ : 0 < (y:ℝ) := by unfold y; push_cast; positivity
  have hp := product_mono hb (le_trans (by positivity) hr.1) (le_trans (by positivity) hs.1)
    hr.2 hs.2 hd hpos
  rw [sub_div,div_self h₂.ne',mul_assoc m, mul_div_assoc m]
  refine sub_le_sub ?_ le_rfl
  calc
    _ ≤ m*(U/Q*(V/(Q:ℝ))/mix b (U/Q) (V/Q)) := mul_le_mul_of_nonneg_left hp hm
    _ ≤ (M:ℝ)/Q*(U/Q*(V/(Q:ℝ))/denValue (low a c U V)) := by gcongr
    _ = _ := by unfold denValue x y; push_cast; field_simp

private theorem positive_part {m l z : ℝ} {M L w d R : ℕ} (hb : Band a c b)
    (hm : 0 ≤ m) (hm' : m ≤ (M:ℝ)/Q) (hl : l^2 ≤ (L:ℝ)/Q)
    (hw : (w:ℝ)/Q ≤ z) (hz : z ≤ 2)
    (hd : 0 < d) (hd' : denValue d ≤ mix b r s) (hR : |(r-s)/mix b r s| ≤ (R:ℝ)/Q) :
    ((4-z)*m*((1-b)*b)*((r-s)/mix b r s)^2+l^2)/mix b r s ≤
      (↑((4*Q-w)*M*factor c*R^2+L*Q^3*1000000:ℕ):ℝ)/↑(Q^3*1000*d:ℕ) := by
  have hQ := Qpos
  have ha := hb.sub
  have hp := hb.pos
  have h₀ := den_pos hd
  have hw₁ : w ≤ 4*Q := by
    have := (div_le_iff₀ hQ).mp (hw.trans hz)
    exact_mod_cast (show (w:ℝ) ≤ 4*Q by linarith)
  have hw₂ : 0 ≤ 4-z := by linarith
  have hw₃ : 0 ≤ 4-(w:ℝ)/Q := by linarith
  have hf := hb.factor_le
  rw [← sq_abs ((r-s)/mix b r s)]
  calc
    _ ≤ ((4-(w:ℝ)/Q)*(M/Q)*(factor c/1000000)*(R/Q)^2+L/Q)/denValue d := by gcongr
    _ = _ := by
      unfold denValue; rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hw₁]
      push_cast; field_simp; ring

theorem quad_bound {m l z : ℝ} {M L w W : ℕ} {t : Span} (ht : 0 < t.den) (hb : Band a c b)
    (hr : encl u U r) (hs : encl v V s) (hz : encl w W z) (hz' : z ≤ 2)
    (hm : 0 ≤ m) (hm' : m ≤ (M:ℝ)/Q) (hl : l^2 ≤ (L:ℝ)/Q)
    (hv : quad t a c M L u v w U V W < bad) :
    denValue 1 ≤ mix b r s ∧ Paid t (H (1-b) b m l r s z) (quad t a c M L u v w U V W) := by
  let d := low a c u v
  let D := high a c U V
  let R := ratio a c u v U V
  let f := (4*Q-w)*M*factor c*R^2+L*Q^3*1000000
  let g := Q^3*1000*d
  let x := M*U*V*1000
  let y := low a c U V*Q^2
  let k := Q*low a c U V*d^2
  change pay t (f*k+W*(x-y)*1000000*g) (g*k) (w*(y-x)*1000000) (Q*low a c U V*D^2) < bad at hv
  have hg : 0 < g := Nat.pos_of_ne_zero (fun h => by simpa [h] using (valid_pay hv).1)
  have hk := (Nat.mul_pos_iff_of_pos_left hg).mp (valid_pay hv).1
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro hn; simp [g,hn] at hg)
  have he : 0 < low a c U V := hd.trans_le (low_mono hr.order hs.order)
  have hD : 0 < D := by
    have := (valid_pay hv).2; by_contra! h; simp [show D = 0 by omega] at this
  have hQ := Qpos
  obtain ⟨h₀,h₁⟩ := hb.bounds hr hs
  have hd₀ := den_pos hd
  have hd₁ := hd₀.trans_le h₀
  have hd₂ := hd₁.trans_le h₁
  have hy : (0:ℝ) < y := by unfold y; push_cast; positivity
  have hmz : 0 ≤ z := le_trans (by positivity) hz.1
  constructor
  · apply le_trans _ h₀; unfold denValue; gcongr; exact hd
  apply paid ht hv
  rw [show H (1-b) b m l r s z =
      ((4-z)*m*((1-b)*b)*((r-s)/mix b r s)^2+l^2)/mix b r s +
      z/(mix b r s)^2*(m*r*s/mix b r s-1) by
        unfold H; change m*(4-z)*(1-b)*b*(r-s)^2/(mix b r s)^3 + l^2/mix b r s -
          z/(mix b r s)^2+m*z*r*s/(mix b r s)^3 = _; field_simp; ring]
  have hpos : ((4-z)*m*((1-b)*b)*((r-s)/mix b r s)^2+l^2)/mix b r s ≤ (f:ℝ)/g :=
    positive_part hb hm hm' hl hz.1 hz' hd h₀ (ratio_bound hb hr hs hd)
  have hneg := signed_product x y hy (product_bound hb hr hs hm hm' hd₁ he)
    (by positivity : 0 ≤ (w:ℝ)/Q/(denValue D)^2)
    (by gcongr; exact hz.1 : (w:ℝ)/Q/(denValue D)^2 ≤ z/(mix b r s)^2)
    (by gcongr; exact hz.2 : z/(mix b r s)^2 ≤ (W:ℝ)/Q/(denValue d)^2)
  apply (add_le_add hpos hneg).trans
  apply le_of_eq
  unfold denValue
  unfold y k
  push_cast; field_simp; ring

end KimKusner.Exact
