module

public import KimKusner.Panel

/-! A zero-mean majorant for the mixed response. After clearing the positive
denominator, certify a gap of at least one in the tensor Bernstein basis. -/

@[expose] public noncomputable section
namespace KimKusner.Mixed
open Real Set

def B (b : ℝ) := 9*b/(16-7*b)

private def den (b y : ℝ) := F (16*(1-b)) (9*b) y
private def den' (b y : ℝ) := -216*b*y^2+448*b*y-168*b+128*y-192

private def num (a c y : ℝ) :=
  let f := Fhat a c y
  let l := L a c
  (9*c/32*(f-l*hat 1 y)+729*a/512*(4*f-l*hat 2 y)+
    25*c/32*(25*f-l*hat 5 y)+25*a/512*(36*f-l*hat 6 y))*F a c y + 4*l*a*c*y*R y^2

private lemma normalize {a c d y : ℝ} (hd : d ≠ 0) (hf : F a c y ≠ 0) :
    panel (a/d) (c/d) y = num a c y/(F a c y)^3 := by
  have e : F (a/d) (c/d) y = F a c y/d := by unfold F; ring
  have e' : Fhat (a/d) (c/d) y = Fhat a c y/d := by unfold Fhat; ring
  have e'' : L (a/d) (c/d) = L a c/d := by unfold L; ring
  simp only [panel,num,e,e',e'']
  field_simp

private def A (y : ℝ) :=
  -2656*y^6+7392*y^5+29128*y^4-163096*y^3+292888*y^2-237651*y+74112
private def A' (y : ℝ) :=
  -15936*y^5+36960*y^4+116512*y^3-489288*y^2+585776*y-237651

private def op (b y : ℝ) := (1-y)*A y*den b y +
  (2*y-y^2)*(A' y*den b y-2*A y*den' b y)

private def gapPoly (b y : ℝ) := op b y - num (16*(1-b)) (9*b) y - 1

-- Binomial factors have already been absorbed into the coefficients.
private def ten (x y c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) :=
  c₀*y^10+c₁*x*y^9+c₂*x^2*y^8+c₃*x^3*y^7+c₄*x^4*y^6+c₅*x^5*y^5+
  c₆*x^6*y^4+c₇*x^7*y^3+c₈*x^8*y^2+c₉*x^9*y+c₁₀*x^10

private def three (x y c₀ c₁ c₂ c₃ : ℝ) := c₀*y^3+c₁*x*y^2+c₂*x^2*y+c₃*x^3

variable {b y : ℝ}

set_option maxHeartbeats 3000000 in
private lemma first_patch (hb : b ∈ Icc (44/100) (45/100)) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ gapPoly b y := by
  have hx : 0 ≤ 100*b-44 := by linarith [hb.1]
  have hv : 0 ≤ 45-100*b := by linarith [hb.2]
  have hu := hy.1
  have hw := sub_nonneg.mpr hy.2
  let t := ten y (1-y)
  have he : 50000*gapPoly b y = three (100*b-44) (45-100*b)
      (t 369211601200 1767295953184 3399766395312 3662240774400 2595922292064 1331354838656
         508218085664 139024203392 25102660080 2633794784 121426096)
      (t 1105405813200 5307851843760 10250298629760 11095118558880 7899745554720 4055292145040
         1539483223760 415919048960 73772946480 7585964320 344465040)
      (t 1103183967000 5313890556300 10301601842700 11204188609800 8012649533400 4117348788700
         1554803368300 414955013200 72283381800 7276678400 325009200)
      (t 366989755000 1773334582375 3451069080375 3771309383250 2708824050750 1393409371375
         523536952375 138059678500 23612982000 2324494500 101969500) := by
    simp only [gapPoly,op,num,den,den',A,A',F,Fhat,hat,P,L,R,three,t,ten]; ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 50000)
  rw [he]; unfold three t ten; positivity

set_option maxHeartbeats 3000000 in
private lemma second_patch (hb : b ∈ Icc (44/100) (45/100)) (hy : y ∈ Icc (1:ℝ) (3/2)) :
    0 ≤ gapPoly b y := by
  have hx : 0 ≤ 100*b-44 := by linarith [hb.1]
  have hv : 0 ≤ 45-100*b := by linarith [hb.2]
  have hu : 0 ≤ 2*y-2 := by linarith [hy.1]
  have hw : 0 ≤ 3-2*y := by linarith [hy.2]
  let t := ten (2*y-2) (3-2*y)
  have he : 1600000*gapPoly b y = three (100*b-44) (45-100*b)
      (t 3885635072 16143809536 25342158336 14042718208 13182954880 51357152320
         68422032576 38011625856 10009408128 1665588800 247233728)
      (t 11022881280 43967790080 67682008320 51383825920 100697922400 262710046480
         308400642480 171380442720 48205482720 7843232400 878996400)
      (t 10400294400 39577561600 59534328000 60928625600 162120371000 371571248300
         411739466100 228891687000 66469137600 10713925500 1019058900)
      (t 3263024000 11753448000 17194224000 23587406000 74605673750 160218753875
         171760981125 95522742750 28272936000 4536239375 387291125) := by
    simp only [gapPoly,op,num,den,den',A,A',F,Fhat,hat,P,L,R,three,t,ten]; ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 1600000)
  rw [he]; unfold three t ten; positivity

set_option maxHeartbeats 3000000 in
private lemma third_patch (hb : b ∈ Icc (44/100) (45/100)) (hy : y ∈ Icc (3/2:ℝ) 2) :
    0 ≤ gapPoly b y := by
  have hx : 0 ≤ 100*b-44 := by linarith [hb.1]
  have hv : 0 ≤ 45-100*b := by linarith [hb.2]
  have hu : 0 ≤ 2*y-3 := by linarith [hy.1]
  have hw : 0 ≤ 4-2*y := by linarith [hy.2]
  let t := ten (2*y-3) (4-2*y)
  have he : 1600000*gapPoly b y = three (100*b-44) (45-100*b)
      (t 247233728 3279085760 24530880768 119638495872 368742633408 696811269824
         779382512640 478313599488 136338545152 15770462208 4439635456)
      (t 878996400 9736695600 65246651520 314318359200 990864240240 1914467184560
         2171051270400 1337244923520 376470822400 42237571840 13095349760)
      (t 1019058900 9667252500 57049080600 270105786600 876079227300 1738991443300
         2004141606000 1239530061600 343894217600 37164084800 12875046400)
      (t 387291125 3209583125 16333029750 75425243250 253956734625 521335008625
         612472912500 380598981000 103762022000 10696954000 4219320000) := by
    simp only [gapPoly,op,num,den,den',A,A',F,Fhat,hat,P,L,R,three,t,ten]; ring
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 1600000)
  rw [he]; unfold three t ten; positivity

private lemma den_pos (hb : b ∈ Icc (44/100) (45/100)) (θ : ℝ) : 0 < den b (chord θ) := by
  have hp : 0 < b := by linarith [hb.1]
  have ha : 0 < 1-b := by linarith [hb.2]
  obtain ⟨h₂,h₃,h₄,_⟩ := factored (chord θ)
  rw [den,F,h₃,h₄,h₂]
  have hv := sub_nonneg.mpr (chord_two θ)
  by_cases h : 1+2*(1-chord θ) = 0
  · rw [show chord θ = 3/2 by linarith]; norm_num; linarith
  · positivity

private lemma diff_A (y : ℝ) : HasDerivAt A (A' y) y := by
  have h := ((hasDerivAt_pow 6 y).const_mul (-2656)).fun_add ((hasDerivAt_pow 5 y).const_mul 7392)
  have h' := (h.fun_add ((hasDerivAt_pow 4 y).const_mul 29128)).fun_sub
    ((hasDerivAt_pow 3 y).const_mul 163096)
  refine (((h'.fun_add ((hasDerivAt_pow 2 y).const_mul 292888)).fun_sub
    ((hasDerivAt_id' y).const_mul 237651)).add_const 74112).congr_deriv ?_
  unfold A'; norm_num; ring

private lemma diff_den (b y : ℝ) : HasDerivAt (den b) (den' b y) y := by
  have he : den b = fun t => (-72*b)*t^3+(224*b+64)*t^2-(168*b+192)*t+144 := by
    funext t; simp only [den,F,P]; ring
  rw [he]
  have h := ((hasDerivAt_pow 3 y).const_mul (-72*b)).fun_add ((hasDerivAt_pow 2 y).const_mul (224*b+64))
  refine ((h.fun_sub ((hasDerivAt_id' y).const_mul (168*b+192))).add_const 144).congr_deriv ?_
  unfold den'; norm_num; ring

private def primitive (b θ : ℝ) := sin θ*A (chord θ)/den b (chord θ)^2
private def majorant (b θ : ℝ) := op b (chord θ)/den b (chord θ)^3

private lemma diff (hb : b ∈ Icc (44/100) (45/100)) (θ : ℝ) :
    HasDerivAt (primitive b) (majorant b θ) θ := by
  have hc : HasDerivAt chord (sin θ) θ := by
    simpa only [neg_neg] using! (hasDerivAt_cos θ).const_sub 1
  have ha := (diff_A _).comp θ hc
  have hd := (diff_den b _).comp θ hc
  have hp := den_pos hb θ
  refine (((hasDerivAt_sin θ).fun_mul ha).fun_div (hd.pow 2) (pow_ne_zero 2 hp.ne')).congr_deriv ?_
  have he : 2*chord θ-chord θ^2 = sin θ^2 := by rw [sin_sq,chord]; ring
  have he' : 1-chord θ = cos θ := by unfold chord; ring
  simp only [majorant,op,he,he',Function.comp_apply,Pi.pow_apply]
  norm_num; field_simp; ring

open intervalIntegral in
theorem negative (hb : b ∈ Icc (44/100) (45/100)) :
    π*(∫ θ in -π..π, panel (1-B b) (B b) (chord θ)) < 0 := by
  have hd : 0 < 16-7*b := by linarith [hb.2]
  let f (θ : ℝ) := num (16*(1-b)) (9*b) (chord θ)/den b (chord θ)^3
  have hf : (fun θ => panel (1-B b) (B b) (chord θ)) = f := by
    funext θ
    rw [B,show 1-9*b/(16-7*b) = 16*(1-b)/(16-7*b) by
      rw [eq_div_iff hd.ne',sub_mul,div_mul_cancel₀ _ hd.ne']; ring]
    exact normalize hd.ne' (den_pos hb θ).ne'
  have hc : Continuous (fun θ => den b (chord θ)) := by simp only [den,F,P,chord]; fun_prop
  have hn (θ : ℝ) : den b (chord θ)^3 ≠ 0 := pow_ne_zero 3 (den_pos hb θ).ne'
  have hfc : Continuous f := by
    apply Continuous.div _ (hc.pow 3) hn
    simp only [num,L,F,Fhat,hat,P,R,chord]; fun_prop
  have hgc : Continuous (majorant b) := by
    apply Continuous.div _ (hc.pow 3) hn
    simp only [op,A,A',den,den',F,P,chord]; fun_prop
  have hlt (θ : ℝ) : f θ < majorant b θ := by
    have h : 0 ≤ gapPoly b (chord θ) := by
      rcases le_total (chord θ) 1 with H|H
      · exact first_patch hb ⟨chord_nonneg _,H⟩
      rcases le_total (chord θ) (3/2) with h|h
      · exact second_patch hb ⟨H,h⟩
      · exact third_patch hb ⟨h,chord_two _⟩
    exact div_lt_div_of_pos_right (by unfold gapPoly at h; linarith) (pow_pos (den_pos hb θ) _)
  have hp : -π < π := by linarith [pi_pos]
  have h := integral_lt_integral_of_continuousOn_of_le_of_exists_lt hp hfc.continuousOn
    hgc.continuousOn (fun θ _ => (hlt θ).le) ⟨π,right_mem_Icc.mpr hp.le,hlt π⟩
  rw [integral_eq_sub_of_hasDerivAt (fun θ _ => diff hb θ) (hgc.intervalIntegrable _ _)] at h
  rw [hf]; apply mul_neg_of_pos_of_neg pi_pos
  simpa [primitive] using h

end KimKusner.Mixed
