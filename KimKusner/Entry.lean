module

public import KimKusner.Diagonal
public import KimKusner.Rectangle

/-! Each kernel check bounds the whole cell, with a common lower bound for
integrability. The slope at the upper end of a bracket has the opposite sign. -/

@[expose] public noncomputable section
namespace KimKusner.Exact
open Real

def value (a c : ℕ) (right : Bool) (h l b : ℝ) : ℝ → ℝ → ℝ → ℝ :=
  if a = c then
    if right then fun u v _ => -S (1-b) b u v
    else fun u v _ => S (1-b) b u v
  else H (1-b) b (1-b+b*h^2) l

def floorCost (h : ℝ) := 1+(2/h^2+2)/(denValue 1)^2

variable {a c : ℕ} {right : Bool} {h l b : ℝ}

private lemma floor_le : -floorCost h ≤ -1 :=
  neg_le_neg (le_add_of_nonneg_right (by positivity))

private lemma off_floor {u v w : ℝ} (hb : Band a c b) (hu : 0 ≤ u) (hu' : u ≤ 2/h^2)
    (hv : 0 ≤ v) (hv' : v ≤ 2) (hw : 0 ≤ w) (hw' : w ≤ 2) (hd : denValue 1 ≤ mix b u v) :
    -floorCost h ≤ value a c right h l b u v w := by
  have hd₀ := den_pos (by decide : 0 < 1)
  have hd' := hd₀.trans_le hd
  have hp := hb.pos
  have ha := hb.sub
  have he {z : ℝ} (hz : z ≤ 2/h^2+2) : z/(mix b u v)^2 ≤ floorCost h := by
    unfold floorCost
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    apply (div_le_div_of_nonneg_right hz (sq_nonneg _)).trans
    gcongr
  rw [value]; split
  · split
    · exact neg_le_neg (he (by linarith))
    · change -floorCost h ≤ S (1-b) b u v
      rw [S,neg_le,← neg_div,neg_sub]; exact he (by linarith)
  · have hx := neg_le_neg (he (show w ≤ 2/h^2+2 by linarith))
    have hw₁ : 0 ≤ 4-w := by linarith
    rw [H]
    apply hx.trans
    unfold mix at hd' ⊢
    rw [sub_eq_add_neg _ (w/_)]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact le_add_of_nonneg_left (by positivity)

theorem entry_bound {g : Box} {s : ℝ} {j i : ℕ} (hg : g.Domain h l) (hb : Band a c b)
    (ht : (g.mesh i).Covers s) (hs : 0 < s) (hT : g.h.hi*(g.mesh i).hi ≤ g.h.den*(g.mesh i).den)
    (hv : entry g a c right j i < bad) :
    let z := sector h l g.p (value a c right h l b) j (π*s);
    -floorCost h ≤ z ∧ Paid (g.mesh i) z (entry g a c right j i) := by
  let t := g.mesh i
  have hQ := Qpos
  have hp := hb.pos
  have ha := hb.sub
  have hd := ht.pos
  simp only [entry,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,sector] at hv ⊢
  by_cases hc : j = 0 ∧ 4*t.hi ≤ t.den
  · rw [ite_eq_left hc] at hv ⊢
    have hs' : π*s ≤ π/4 := by
      have hr : 4*(t.hi:ℝ) ≤ t.den := by exact_mod_cast hc.2
      have h₁ : (t.hi:ℝ)/t.den ≤ 1/4 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]; linarith only [hr]
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (ht.hi.trans h₁) pi_pos.le
    obtain ⟨hl,hu,hl',hu'⟩ := hg.diagonal hp ha (mul_pos pi_pos hs) hs'
    simp only [hc.1,mode,phase,Nat.cast_zero,mul_zero,zero_div,add_zero,value]
    by_cases he : a = c
    · subst c
      cases right <;> simp only [ite_true,Bool.false_eq_true,ite_false] at hv ⊢
      · refine ⟨floor_le.trans (by linarith only [hl]),paid hd hv ?_⟩
        simpa using hu
      · refine ⟨floor_le.trans (by linarith only [hu]),?_⟩
        rw [Paid,sub_self]
        exact mul_nonpos_of_nonneg_of_nonpos (by unfold Span.width; positivity) (neg_nonpos.mpr hl)
    · simp only [he,ite_false] at hv ⊢
      refine ⟨floor_le.trans hl',paid hd hv (hu'.trans ?_)⟩
      push_cast
      have he' := hg.lambda_le
      rw [le_div_iff₀ hQ] at he'
      rw [zero_div,sub_zero,le_div_iff₀ (by positivity : (0:ℝ) < 720*Q)]
      linarith only [he']
  rw [ite_eq_right hc] at hv ⊢
  have hu := hg.scaled_bounds ht hT
  have hw := hg.wave_bounds ht hT j
  have he := hg.phase_bounds ht j
  have hf := off_floor (right := right) (l := l) (h := h) hb (scaled_nonneg h (π*s))
    (div_le_div_of_nonneg_right (chord_two _) (sq_nonneg _))
    (chord_nonneg (π*s+phase g.p j)) (chord_two _) (chord_nonneg (l*(π*s)+mode g.p j)) (chord_two _)
  by_cases h' : a = c
  · subst c
    cases right <;> simp only [ite_true,Bool.false_eq_true,ite_false] at hv ⊢
    · have h := sub_le_sub hu.2 he.1
      rw [← sub_div] at h
      obtain ⟨h₁,h₂⟩ := slope_bound hd hb hu he h hv
      exact ⟨hf h₁,by simpa only [value,ite_true,Bool.false_eq_true,ite_false,S,mix] using h₂⟩
    · have h := sub_le_sub he.2 hu.1
      rw [← sub_div] at h
      obtain ⟨h₁,h₂⟩ := slope_bound hd hb hu he h hv
      exact ⟨hf h₁,by simpa only [value,ite_true,S,mix,← neg_div,neg_sub] using h₂⟩
  · rw [ite_eq_right h'] at hv ⊢
    have hm := hg.mass_le (hb.order.trans hb.hi.le) hb.left
    obtain ⟨h₁,h₂⟩ := quad_bound hd hb hu he hw (chord_two _) (by positivity) hm hg.lambda_le hv
    exact ⟨hf h₁,by simpa only [value,ite_eq_right h'] using h₂⟩

end KimKusner.Exact
