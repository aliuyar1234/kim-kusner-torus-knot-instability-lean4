module

public import KimKusner.Cell
public import KimKusner.Mixed

/-! Both forms of the polynomials in the (3,4) test enclose the same panel. -/

@[expose] public noncomputable section
namespace KimKusner.Compute.Holds

variable {X Y : I} {b y : ℝ}

theorem poly (hy : Holds Y y) {i : ℕ} (hi : i ≤ 6) : Holds (Compute.poly Y i) (Mixed.P i y) := by
  have hx := one.sub hy
  have h₂ := (lit 2).mul ((lit 2).sub hy)
  have h₄ := (lit 4).mul hx.sq
  obtain ⟨e₂,e₃,e₄,e₅,e₆⟩ := Mixed.factored y
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6) with h|h|h|h|h|h|h <;> subst i
  · exact zero
  · exact one
  · rw [e₂]; exact h₂
  · rw [e₃]; exact (one.add ((lit 2).mul hx)).sq
  · rw [e₄,e₂]; exact h₄.mul h₂
  · rw [e₅]; exact ((h₄.add ((lit 2).mul hx)).sub one).sq
  · rw [e₆,e₂]; exact h₂.mul (h₄.sub one).sq

theorem hat (hy : Holds Y y) {i : ℕ} (hi : i ≤ 6) : Holds (Compute.hat Y i) (Mixed.hat i y) := by
  induction i using Nat.twoStepInduction with
  | zero => exact zero
  | one => exact zero
  | more n h₀ h₁ =>
    rw [Compute.hat]
    split
    · next h =>
      intro ok
      have hv : Y.ok := by
        have ho : (Compute.poly Y (n+2)-(I.point (n+2:ℕ)).sq).ok &&
            (Y.ok && decide (0 < Y.lo)) := ok
        exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ho).2).1
      have hp : (0:ℝ) < Y.lo := Int.cast_pos.mpr (lt_of_le_of_lt (by decide : 0 ≤ Q/4) h)
      have hn : y ≠ 0 := left_ne_zero_of_mul (hp.trans_le (hy hv).1).ne'
      have hq := ((hy.poly hi).sub (nat (n+2)).sq).div hy
      rw [Mixed.P_hat,add_sub_cancel_left,mul_div_cancel_left₀ _ hn] at hq
      exact hq ok
    · rw [Mixed.hat]
      exact (((lit 2).mul (h₁ (by omega))).sub (h₀ (by omega))).sub
        ((lit 2).mul (hy.poly (by omega)))

theorem mixed (hb : Holds X b) (hy : Holds Y y) :
    Holds (Compute.mixed X Y) (Mixed.panel (1-Mixed.B b) (Mixed.B b) y) := by
  have hB := ((lit 9).mul hb).div ((lit 16).sub ((lit 7).mul hb))
  have hA := one.sub hB
  have hL := (lit 9).add ((lit 7).mul hB)
  have hd := ((hA.mul (hy.poly (i := 3) (by decide))).add (hB.mul (hy.poly (i := 4) (by decide)))).inv
  have he (i : ℕ) (hi : i ≤ 6) := hy.hat hi
  have hf := (hA.mul (he 3 (by decide))).add (hB.mul (he 4 (by decide)))
  have hR := (hy.mul (((((lit 10).mul hy.sq).sub ((lit 30).mul hy))).add (lit 21))).div (lit 4)
  have h₁ := (((lit 9).mul hB).div (lit 32)).mul (hf.sub (hL.mul (he 1 (by decide))))
  have h₂ := (((lit 729).mul hA).div (lit 512)).mul (((lit 4).mul hf).sub (hL.mul (he 2 (by decide))))
  have h₅ := (((lit 25).mul hB).div (lit 32)).mul (((lit 25).mul hf).sub (hL.mul (he 5 (by decide))))
  have h₆ := (((lit 25).mul hA).div (lit 512)).mul (((lit 36).mul hf).sub (hL.mul (he 6 (by decide))))
  have hu := ((h₁.add h₂).add h₅).add h₆
  have hv := ((((((lit 4).mul hL).mul hA).mul hB).mul hy).mul hR.sq).mul hd
  refine ((hu.add hv).mul hd.sq).congr ?_
  unfold Mixed.panel
  dsimp only
  rw [show Mixed.L (1-Mixed.B b) (Mixed.B b) = 9+7*Mixed.B b by unfold Mixed.L; ring,
    div_eq_mul_inv _ ((Mixed.F _ _ _)^2),div_eq_mul_inv _ ((Mixed.F _ _ _)^3),← inv_pow,← inv_pow]
  exact (show ∀ a c r : ℝ, (a+c*r)*r^2 = a*r^2+c*r^3 by intros; ring) _ _ _

end KimKusner.Compute.Holds
