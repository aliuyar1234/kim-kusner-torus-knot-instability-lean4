module

public import KimKusner.Margins

/-! A passing plan brackets the optimal share. Each nonempty band of tests
certifies the latitude coefficient throughout the bracket, including its ends. -/

@[expose] public noncomputable section
namespace KimKusner.Exact
open Set

lemma cover {a s n : ℕ} {x d : ℝ} (hn : 0 < n)
    (hx : x ∈ Icc ((a:ℝ)/d) (↑(a+n*s:ℕ)/d)) :
    ∃ j < n, x ∈ Icc (↑(a+j*s:ℕ)/d) (↑(a+(j+1)*s:ℕ)/d) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt (↑(a+n*s:ℕ)/d) x with he|he
    · exact ⟨n,by omega,he,hx.2⟩
    · have h : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact he.not_ge hx.1)
      obtain ⟨j,hj,hj'⟩ := ih h ⟨hx.1,he.le⟩
      exact ⟨j,by omega,hj'⟩

namespace Plan

theorem signs {w : Plan} {h l : ℝ} (hv : w.pass = true) (hs : w.Settings)
    (hg : w.box.Domain h l) :
    let lo := (w.start:ℝ)/1000
    let hi := (w.stop:ℝ)/1000
    lo ∈ Ioo (0:ℝ) 1 ∧ hi ∈ Ioo (0:ℝ) 1 ∧ Grid.Left w.box.p h l lo ∧ Grid.Right w.box.p h l hi ∧
    (0 < w.count → ∀ b ∈ Icc lo hi, Grid.Quad w.box.p h l b) := by
  obtain ⟨ha,hd,hc⟩ := hs.2.1
  have hab : w.start ≤ w.stop := Nat.le_add_right _ _
  have h₁ : Band w.start w.start ((w.start:ℝ)/1000) := ⟨ha,hab.trans_lt hc,le_rfl,le_rfl⟩
  have h₂ : Band w.stop w.stop ((w.stop:ℝ)/1000) := ⟨ha.trans_le hab,hc,le_rfl,le_rfl⟩
  refine ⟨⟨h₁.pos,sub_pos.mp h₁.sub⟩,⟨h₂.pos,sub_pos.mp h₂.sub⟩,?_,?_,?_⟩
  · have H := of_test (n := 0) (right := false) (C := 1/(1-(w.start:ℝ)/1000)^2)
      hs hg hv (by omega) rfl h₁ (by positivity) left_cost
    simpa [value,Grid.Left] using H
  · have H := of_test (n := 1) (right := true) (C := 0)
      hs hg hv (by omega) rfl h₂ le_rfl (by simp)
    simpa [value,Grid.Right] using H
  intro hn b hb
  have hn' : 1 ≤ w.count := hn
  obtain ⟨i,hi,hl,hu⟩ := cover (a := w.start) (s := w.step) (d := 1000) (x := b) hn
    (by simpa only [stop,max_eq_left hn'] using hb)
  let a := w.start+i*w.step
  let c := w.start+(i+1)*w.step
  have h₃ : a < c := by unfold a c; rw [add_mul,one_mul]; omega
  have h₄ : c ≤ w.stop := by unfold c stop; rw [max_eq_left hn']; gcongr; exact hi
  have hB : Band a c b := ⟨ha.trans_le (Nat.le_add_right _ _),h₄.trans_lt hc,hl,hu⟩
  have hp := hB.pos
  have hm := hB.sub
  have H := of_test (a := a) (c := c) (n := i+2) (right := false)
    (C := Grid.tail w.box.p (1-b) b (1-b+b*h^2) l)
    hs hg hv (by omega) rfl hB (by unfold Grid.tail; positivity) (fun ht => quad_cost hg ht i hb)
  simpa only [value,ite_eq_right h₃.ne,Grid.Quad] using H

end Plan
end KimKusner.Exact
