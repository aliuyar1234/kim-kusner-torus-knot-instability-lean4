module

public import KimKusner.Sidebands

/-! Polynomial diagonal cancellation for the mixed panel in the integer certificate. -/

@[expose] public noncomputable section
namespace KimKusner.Mixed
open Real

def P : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | i+2, y => 2+2*(1-y)*P (i+1) y-P i y

def hat : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | i+2, y => 2*hat (i+1) y-hat i y-2*P (i+1) y

theorem factored (y : ℝ) :
    let x := 1-y
    P 2 y = 2*(2-y) ∧ P 3 y = (1+2*x)^2 ∧ P 4 y = 4*x^2*P 2 y ∧
    P 5 y = (4*x^2+2*x-1)^2 ∧ P 6 y = P 2 y*(4*x^2-1)^2 := by
  dsimp only; refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [P] <;> ring

lemma chord_P (i : ℕ) (θ : ℝ) : chord (i*θ) = chord θ*P i (chord θ) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [chord,P]
  | one => simp [P]
  | more n h₀ h₁ =>
    have hc : cos (((n:ℝ)+2)*θ)+cos (n*θ) = 2*cos (((n:ℝ)+1)*θ)*cos θ := by
      rw [cos_add_cos,show (((n:ℝ)+2)*θ+n*θ)/2 = (n+1)*θ by ring,
        show (((n:ℝ)+2)*θ-n*θ)/2 = θ by ring]
    rw [P]
    unfold chord at *; push_cast at *
    linear_combination 2*cos θ*h₁-h₀-hc

lemma P_hat (i : ℕ) (y : ℝ) : P i y = (i:ℝ)^2+y*hat i y := by
  induction i using Nat.twoStepInduction with
  | zero => simp [P,hat]
  | one => simp [P,hat]
  | more n h₀ h₁ =>
    rw [P,hat]; push_cast at *
    linear_combination 2*h₁-h₀

def R (y : ℝ) := y*(10*y^2-30*y+21)/4

theorem J_eq (θ : ℝ) : J θ = (chord θ)^2*R (chord θ) := by
  have hc (i : ℕ) : cos (i*θ) = 1-chord θ*P i (chord θ) := by
    rw [← chord_P,chord]; ring
  have h₂ := hc 2
  have h₃ := hc 3
  have h₄ := hc 4
  have h₅ := hc 5
  push_cast at *
  rw [J,h₂,h₃,h₄,h₅,R]; simp only [P]; ring

def F (A B y : ℝ) := A*P 3 y+B*P 4 y
def Fhat (A B y : ℝ) := A*hat 3 y+B*hat 4 y

def panel (A B y : ℝ) :=
  let f := F A B y
  let c := Fhat A B y
  let l := L A B
  let num := 9*B/32*(c-l*hat 1 y) + 729*A/512*(4*c-l*hat 2 y) +
    25*B/32*(25*c-l*hat 5 y) + 25*A/512*(36*c-l*hat 6 y)
  num/f^2 + 4*l*A*B*y*(R y)^2/f^3

def response (A B θ : ℝ) :=
  kinetic A B / D A B θ - L A B*width A B θ/(D A B θ)^2 + 4*L A B*A*B*(J θ)^2/(D A B θ)^3

lemma D_eq (A B θ : ℝ) : D A B θ = chord θ*F A B (chord θ) := by
  have h₃ := chord_P 3 θ
  have h₄ := chord_P 4 θ
  push_cast at *; rw [D,h₃,h₄,F]; ring

private lemma term (i : ℕ) (A B θ : ℝ) :
    (i:ℝ)^2*D A B θ-L A B*chord (i*θ) =
      (chord θ)^2*((i:ℝ)^2*Fhat A B (chord θ)-L A B*hat i (chord θ)) := by
  rw [D_eq,chord_P,F,P_hat,P_hat,P_hat,Fhat,L]; push_cast; ring

theorem response_eq {A B θ : ℝ} (hd : 0 < D A B θ) :
    response A B θ = panel A B (chord θ) := by
  have ht : chord θ ≠ 0 := left_ne_zero_of_mul ((D_eq A B θ).symm.trans_ne hd.ne')
  have hf : F A B (chord θ) ≠ 0 := right_ne_zero_of_mul ((D_eq A B θ).symm.trans_ne hd.ne')
  have h₁ := term 1 A B θ
  have h₂ := term 2 A B θ
  have h₅ := term 5 A B θ
  have h₆ := term 6 A B θ
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_pow,one_mul] at h₁ h₂ h₅ h₆
  unfold response panel; dsimp only
  apply congrArg₂ (· + ·)
  · rw [show kinetic A B / D A B θ - L A B*width A B θ/(D A B θ)^2 =
        (kinetic A B*D A B θ-L A B*width A B θ)/(D A B θ)^2 by field_simp]
    nth_rw 2 [D_eq]
    rw [mul_pow,div_eq_div_iff (by positivity) (by positivity)]
    unfold kinetic width
    linear_combination (F A B (chord θ))^2*(9*B/32*h₁+729*A/512*h₂+25*B/32*h₅+25*A/512*h₆)
  · rw [D_eq,J_eq]; field_simp

end KimKusner.Mixed
