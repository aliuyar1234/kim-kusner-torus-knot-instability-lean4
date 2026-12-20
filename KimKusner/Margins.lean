module

public import KimKusner.Mesh
public import KimKusner.Small

/-! The finite plans either reach the end of a sector or bound its tail.
For a strip it suffices to use the lower endpoint of h in the tail integral. -/

@[expose] public noncomputable section
namespace KimKusner.Exact.Plan
open Real Set

abbrev Tail (w : Plan) :=
  w.box.h.hi*cap w.box.p ≤ w.box.h.den ∧ 320 ≤ w.start ∧ w.start ≤ 360 ∧ w.stop ≤ 540 ∧
  (w.box.p = 3 → 355 ≤ w.start ∧ w.stop ≤ 390)

abbrev Extent (w : Plan) :=
  let g := w.box
  (g.h.lo = g.h.hi ∧ g.top = g.h.den ∧ g.bot = g.h.hi ∧ g.h.den ≤ cap g.p*g.h.hi) ∨
  (g.h.lo ≠ g.h.hi ∧ g.top = cap g.p ∧ g.bot = 1 ∧ w.Tail)

abbrev Settings (w : Plan) :=
  (0 < w.box.p ∧ w.box.k ≤ w.box.p ∧ w.box.h.hi ≤ w.box.h.den) ∧
  (0 < w.start ∧ 0 < w.step ∧ w.stop < 1000) ∧
  (w.count = 0 → w.box.p = 3 ∧ w.box.h.lo = 3 ∧ w.box.h.hi = 3 ∧ w.box.h.den = 4 ∧
    w.start = 440 ∧ w.stop = 450) ∧ w.box.Regular ∧ w.budget ≤ bad ∧ w.Extent

variable {w : Plan} {h l C b : ℝ}

set_option maxRecDepth 10000 in
theorem settings (hw : w ∈ plans) : w.Settings := by
  have hall : (plans.all fun v => decide v.Settings) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall w hw)

private theorem strip_margin {p D i K : ℕ} (hd : 0 < D) (hi : i*cap p ≤ D)
    (hl : (i:ℝ)/D ≤ h) (hC : 0 ≤ C) (hc : 2*C ≤ K) :
    (Q:ℝ)/π*(p*Grid.rest p h*C) ≤ ↑(Q*p*(5*D^2-4*(i*cap p)^2)*K/(49*cap p*D^2)+1:ℕ) := by
  rw [Grid.rest]; split
  · rw [mul_zero,zero_mul,mul_zero]; positivity
  have hp : 0 < cap p := by unfold cap; split <;> decide
  have hd' : 4*(i*cap p)^2 ≤ 5*D^2 := by
    have : (i*cap p)^2 ≤ D^2 := by gcongr
    omega
  apply le_trans _ (roundUp _ (show 0 < 49*cap p*D^2 by positivity))
  push_cast [Nat.cast_sub hd']
  let x := (i:ℝ)*cap p/D
  have hx : x ≤ 1 := (div_le_one (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast hi)
  have hx' : 0 ≤ x := by unfold x; positivity
  have he : 0 ≤ 5/49-4/49*x^2 := by nlinarith
  have hx₂ : x^2 ≤ (h*cap p)^2 := by
    apply pow_le_pow_left₀ hx'
    unfold x; rw [mul_div_right_comm]; gcongr
  have hπ : 1/π^2 ≤ 5/49 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_gt_d4]
  have hy : 1/π^2-(h*cap p)^2/12 ≤ 5/49-4/49*x^2 := by
    linarith only [hπ,hx₂,sq_nonneg x]
  calc
    _ = Q*(p:ℝ)/cap p*((1/π^2-(h*cap p)^2/12)*(2*C)) := by field_simp
    _ ≤ Q*(p:ℝ)/cap p*((5/49-4/49*x^2)*K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hy hc (by positivity) he) (by positivity)
    _ = _ := by unfold x; field_simp

private lemma extent {n : ℕ} (hs : w.Settings) (hg : w.box.Domain h l)
    (hC : 0 ≤ C) (hc : w.Tail → 2*C ≤ w.cost n) :
    Grid.cut w.box.p h = π*((w.box.top:ℝ)/w.box.bot) ∧
    (Q:ℝ)/π*(w.box.p*Grid.rest w.box.p h*C) ≤ w.margin n := by
  have hd := hg.hh.pos
  have hh := hg.pos
  rcases hs.2.2.2.2.2 with ⟨he,ht,hb,hmax⟩|⟨hne,ht,hb,hr⟩
  · have hb' : 0 < w.box.h.hi := hb ▸ hs.2.2.2.1.2.1
    have hv : h = (w.box.h.hi:ℝ)/w.box.h.den := le_antisymm hg.hh.hi (he ▸ hg.hh.lo)
    have h₁ : π/h ≤ cap w.box.p*π := by rw [hv]; field_simp; rw [mul_comm]; exact_mod_cast hmax
    rw [Grid.cut,min_eq_left h₁,Grid.rest,ite_eq_left h₁,ht,hb,hv]
    exact ⟨by field_simp,by simp⟩
  · have h₁ : cap w.box.p*π ≤ π/h := by
      rw [le_div_iff₀ hh]
      calc
        _ ≤ cap w.box.p*π*((w.box.h.hi:ℝ)/w.box.h.den) := by gcongr; exact hg.hh.hi
        _ ≤ π := by field_simp; rw [mul_comm]; exact_mod_cast hr.1
    refine ⟨by rw [Grid.cut,min_eq_right h₁,ht,hb,Nat.cast_one,div_one,mul_comm],?_⟩
    simp only [margin,beq_iff_eq,hne,ite_false]
    exact strip_margin hd ((Nat.mul_le_mul_right _ hg.hh.order).trans hr.1) hg.hh.lo hC (hc hr)

theorem of_test {a c n : ℕ} {right : Bool} (hs : w.Settings) (hg : w.box.Domain h l)
    (hv : w.pass = true) (hn : n < w.count+2) (he : w.cell n = entry w.box a c right)
    (hb : Band a c b) (hC : 0 ≤ C) (hc : w.Tail → 2*C ≤ w.cost n) :
    Grid.Test w.box.p h l C (value a c right h l b) := by
  obtain ⟨ht,hm⟩ := extent hs hg hC hc
  have hv' := of_decide_eq_true (List.all_eq_true.mp hv n (List.mem_range.mpr hn))
  simp only [total,row,he,tally_sum] at hv'
  exact Box.upper_sum hs.2.2.2.1 hg hb ht hm hs.2.2.2.2.1 hv'

theorem left_cost (ht : w.Tail) : 2*(1/(1-(w.start:ℝ)/1000)^2) ≤ w.cost 0 := by
  have he : (w.start:ℝ) ≤ 360 := by exact_mod_cast ht.2.2.1
  rw [cost,Nat.cast_ofNat]
  have : 64/100 ≤ 1-(w.start:ℝ)/1000 := by linarith
  calc
    _ ≤ (2:ℝ)*(1/(64/100)^2) := by gcongr
    _ ≤ _ := by norm_num

theorem quad_cost (hg : w.box.Domain h l) (ht : w.Tail) (i : ℕ)
    (hb : b ∈ Icc ((w.start:ℝ)/1000) ((w.stop:ℝ)/1000)) :
    2*Grid.tail w.box.p (1-b) b (1-b+b*h^2) l ≤ w.cost (i+2) := by
  have hp : 0 < cap w.box.p := by unfold cap; split <;> decide
  have hh := hg.pos
  have hd := hg.hh.pos
  have he : h ≤ 1/(cap w.box.p:ℝ) := by apply hg.hh.hi.trans; field_simp; exact_mod_cast ht.1
  have hl : l^2 ≤ (1/(cap w.box.p:ℝ))^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg.lle.trans he) _
  have h₁ : (320:ℝ) ≤ w.start := by exact_mod_cast ht.2.1
  have h₂ : (w.stop:ℝ) ≤ 540 := by exact_mod_cast ht.2.2.2.1
  have hb' : 0 < b := by linarith [hb.1]
  have ha : 0 < 1-b := by linarith [hb.2]
  rw [cost,Grid.tail]
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le he 2) hb'.le
  by_cases h₃ : w.box.p = 3
  · have h₄ : (355:ℝ) ≤ w.start := by exact_mod_cast (ht.2.2.2.2 h₃).1
    have h₅ : (w.stop:ℝ) ≤ 390 := by exact_mod_cast (ht.2.2.2.2 h₃).2
    norm_num [cap,h₃] at hm hl ⊢
    have hu : b ≤ 39/100 := by linarith [hb.2]
    have ha' : 61/100 ≤ 1-b := by linarith
    have hm' : 1-b+b*h^2 ≤ 65/100 := by linarith only [hm,hb.1,h₄]
    calc
      _ ≤ (2:ℝ)*((65/100)*(4*(39/100)+2/((61/100)*100))/(61/100)^2 + (1/100)/(61/100)) := by gcongr
      _ ≤ _ := by norm_num
  · norm_num [cap,h₃] at hm hl ⊢
    have hu : b ≤ 54/100 := by linarith [hb.2]
    have ha' : 46/100 ≤ 1-b := by linarith
    have hm' : 1-b+b*h^2 ≤ 72/100 := by linarith only [hm,hb.1,h₁]
    calc
      _ ≤ (2:ℝ)*((72/100)*(4*(54/100)+2/((46/100)*9))/(46/100)^2 + (1/9)/(46/100)) := by gcongr
      _ ≤ _ := by norm_num

end KimKusner.Exact.Plan
