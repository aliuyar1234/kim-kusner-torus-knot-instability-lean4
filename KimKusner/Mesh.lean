module

public import KimKusner.Entry
public import KimKusner.Grid

/-! From integer payments on an adaptive mesh to an upper sum. All weights are
positive and include the full cell width, in units of π. -/

@[expose] public noncomputable section
namespace KimKusner.Exact
open Real Finset

lemma tally_sum (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]

namespace Box

abbrev Regular (g : Box) := 0 < g.top ∧ 0 < g.bot ∧ 0 < g.size ∧ g.h.hi*g.top ≤ g.h.den*g.bot

private def node (g : Box) (i : ℕ) := π * ((g.top:ℝ)*i/g.den i)

variable {g : Box} {i : ℕ}

private lemma den_pos (hr : g.Regular) (i : ℕ) : 0 < g.den i := by
  obtain ⟨ht,hb,hn,_⟩ := hr
  unfold den
  cases i with
  | zero => rw [Nat.sub_zero]; positivity
  | succ i => positivity

private lemma slice (hr : g.Regular) (hi : i < g.size) :
    let t := g.mesh i
    0 < t.width ∧ g.node (i+1)-g.node i = π*t.width ∧ g.h.hi*t.hi ≤ g.h.den*t.den ∧
    ∀ z ∈ Set.Ioc (g.node i) (g.node (i+1)), t.Covers (z/π) ∧ 0 < z/π := by
  intro t
  have ht := hr.1
  have h₀ := den_pos hr i
  have h₁ := den_pos hr (i+1)
  have hd : 0 < t.den := Nat.mul_pos h₀ h₁
  have ho : t.lo < t.hi := by
    have he : t.hi = t.lo + g.top*(2*g.top)*(i+1+(g.size-(i+1))) := by
      simp only [t,mesh,den,show g.size-i = g.size-(i+1)+1 by omega]; ring
    rw [he]; exact Nat.lt_add_of_pos_right (by positivity)
  have hl : g.node i = π*((t.lo:ℝ)/t.den) := by
    simp only [t,mesh,node,Nat.cast_mul]; field_simp
  have hu : g.node (i+1) = π*((t.hi:ℝ)/t.den) := by
    simp only [t,mesh,node,Nat.cast_mul]; field_simp
  rw [hl,hu]
  refine ⟨div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt ho)) (Nat.cast_pos.mpr hd),?_,?_,?_⟩
  · rw [← mul_sub,← sub_div,Span.width,Nat.cast_sub ho.le]
  · calc
      _ = g.h.hi*g.top*(i+1)*g.den i := by unfold t mesh; ring
      _ ≤ g.h.den*g.bot*(i+1)*g.den i := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr.2.2.2)
      _ = g.h.den*(g.den i*(g.bot*(i+1))) := by ring
      _ ≤ g.h.den*(g.den i*g.den (i+1)) := by gcongr; exact Nat.le_add_right _ _
  · intro z hz
    have hl' : (t.lo:ℝ)/t.den < z/π := by rw [lt_div_iff₀ pi_pos,mul_comm]; exact hz.1
    have hu' : z/π ≤ (t.hi:ℝ)/t.den := by rw [div_le_iff₀ pi_pos,mul_comm]; exact hz.2
    exact ⟨⟨hd,(div_le_iff₀ (Nat.cast_pos.mpr hd)).mp hl'.le,
      (le_div_iff₀ (Nat.cast_pos.mpr hd)).mp hu'⟩,lt_of_le_of_lt (by positivity) hl'⟩

theorem upper_sum {a c d : ℕ} {right : Bool} {h l b C : ℝ}
    (hr : g.Regular) (hg : g.Domain h l) (hb : Band a c b)
    (he : Grid.cut g.p h = π*((g.top:ℝ)/g.bot)) (hm : (Q:ℝ)/π*(g.p*Grid.rest g.p h*C) ≤ d)
    (hbad : bias*g.p*g.size ≤ bad)
    (hv : (∑ j ∈ range g.p, ∑ i ∈ range g.size, entry g a c right j i) + d < bias*g.p*g.size) :
    Grid.Test g.p h l C (value a c right h l b) := by
  let f := entry g a c right
  let M (j i : ℕ) := ((f j i:ℝ)-bias)/(Q*(g.mesh i).width)
  have hQ := Qpos
  refine ⟨g.size,g.node,floorCost h,M,by simp [node],?_,?_,?_,?_⟩
  · obtain ⟨_,hb,hn,_⟩ := hr
    rw [he]; simp only [node,den,Nat.sub_self,mul_zero,add_zero,Nat.cast_mul]; field_simp
  · intro i hi
    obtain ⟨hw,he',_⟩ := slice hr hi
    apply sub_nonneg.mp; rw [he']; positivity
  · intro j hj i hi z hz
    have h₁ : f j i ≤ ∑ i ∈ range g.size, f j i := single_le_sum (fun _ _ => Nat.zero_le _) hi
    have h₂ : (∑ i ∈ range g.size, f j i) ≤ ∑ j ∈ range g.p, ∑ i ∈ range g.size, f j i :=
      single_le_sum (f := fun j => ∑ i ∈ range g.size, f j i) (fun _ _ => Nat.zero_le _) hj
    have h₃ : f j i < bad := (h₁.trans (h₂.trans (Nat.le_add_right _ d))).trans_lt (hv.trans_le hbad)
    obtain ⟨hw,_,hT,hz'⟩ := slice hr (mem_range.mp hi)
    obtain ⟨ht,hs⟩ := hz' z hz
    obtain ⟨hlo,hhi⟩ := entry_bound hg hb ht hs hT h₃
    rw [mul_div_cancel₀ _ pi_pos.ne'] at hlo hhi
    refine ⟨hlo,(le_div_iff₀ (mul_pos hQ hw)).mpr ?_⟩
    rw [mul_comm]; exact hhi
  · have hs : (Q:ℝ)/π * (∑ j ∈ range g.p, ∑ i ∈ range g.size, M j i*(g.node (i+1)-g.node i)) =
        (∑ j ∈ range g.p, ∑ i ∈ range g.size, (f j i:ℝ)) - bias*(g.p:ℝ)*g.size := by
      calc
        _ = ∑ j ∈ range g.p, ∑ i ∈ range g.size, ((f j i:ℝ)-bias) := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
          obtain ⟨hw,he',_⟩ := slice hr (mem_range.mp hi)
          rw [he']; unfold M; field_simp
        _ = _ := by simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]; ring
    have ht : (∑ j ∈ range g.p, ∑ i ∈ range g.size, (f j i:ℝ)) + d < bias*(g.p:ℝ)*g.size := by
      exact_mod_cast hv
    apply neg_of_mul_neg_right _ (show 0 ≤ (Q:ℝ)/π by positivity)
    rw [mul_add,hs]; linarith only [hm,ht]

end Box
end KimKusner.Exact
