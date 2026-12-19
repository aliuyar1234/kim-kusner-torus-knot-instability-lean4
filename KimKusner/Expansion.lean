module

public import KimKusner.Taylor

/-! Differentiate the actual chord and the two speeds at noncoincident points. -/

@[expose] public noncomputable section
namespace KimKusner.Path
open Real

variable {α p q k θ t : ℝ}

private theorem speed_sq_taylor :
    Taylor (fun e => speedSq α p q k e t) (cos α^2*p^2+sin α^2*q^2)
      (2*(cos α*sin α)*(q^2-p^2)*wave k t)
      ((cos α^2-sin α^2)*(q^2-p^2)*wave k t^2+velocity k t^2) := by
  have h := (Taylor.line (velocity k t)).sq
  have hj := ((Taylor.const p).mul (Taylor.cosine α (wave k t))).sq
  have hl := ((Taylor.const q).mul (Taylor.sine α (wave k t))).sq
  exact ((h.add hj).add hl).coeff (by ring) (by ring) (by ring)

private theorem product_roots {F G : ℝ → ℝ} {L c P x y u v : ℝ} (hl : 0 < L)
    (hf : Taylor F L (2*L*c*x) (P*x^2+u^2)) (hg : Taylor G L (2*L*c*y) (P*y^2+v^2)) :
    Taylor (fun e => √(F e)*√(G e)) L (L*c*(x+y))
      ((P-L*c^2)*(x^2+y^2)/2 + (u^2+v^2)/2 + L*c^2*x*y) := by
  have h := (hf.root hl).mul (hg.root hl)
  refine h.coeff (mul_self_sqrt hl.le) ?_ ?_
  · field_simp
  · have he (z : ℝ) : (2*L*c*z/(2*√L))^2 = L*c^2*z^2 := by
      rw [div_pow, mul_pow (2:ℝ) (√L), sq_sqrt hl.le]; field_simp
    rw [he, he]
    field_simp; rw [sq_sqrt hl.le]; ring

private theorem gap_taylor :
    let A := cos α^2
    let B := sin α^2
    let U := chord (p*θ)
    let V := chord (q*θ)
    let x := wave k (t+θ/2)
    let y := wave k (t-θ/2)
    let D := A*U+B*V
    Taylor (fun e => gap α p q k e θ t) D (cos α*sin α*(V-U)*(x+y))
      ((1-D)*(x^2+y^2)/2-(1-(B*U+A*V))*x*y) := by
  intro A B U V x y D
  have hcos := ((Taylor.cosine α x).mul (Taylor.cosine α y)).mul (Taylor.const (U-1))
  have hsin := ((Taylor.sine α x).mul (Taylor.sine α y)).mul (Taylor.const (V-1))
  have he : (fun e => gap α p q k e θ t) = fun e =>
      1 + cos (α+e*x)*cos (α+e*y)*(U-1) + sin (α+e*x)*sin (α+e*y)*(V-1) := by
    funext e
    unfold gap chord angle; dsimp only; rw [cos_sub]
    unfold x y U V chord; ring
  rw [he]
  refine (((Taylor.const 1).add hcos).add hsin).coeff ?_ (by ring) ?_
  · unfold D A B; linear_combination -sin_sq_add_cos_sq α
  · unfold D A B; linear_combination (x-y)^2/2 * sin_sq_add_cos_sq α

/-- Multipliers of `f₊²+f₋²` and `f₊ f₋` in the relative coefficient. -/
def X (P L D c R : ℝ) := (P-L*c^2)/(2*L) - (1-D)/(2*D) + R*(R-c)
def Z (D E c R : ℝ) := c^2+(1-E)/D+2*R*(R-c)

private theorem quotient {F G : ℝ → ℝ} {L D E c R P x y u v : ℝ} (hl : 0 < L) (hd : 0 < D)
    (hf : Taylor F L (L*c*(x+y)) ((P-L*c^2)*(x^2+y^2)/2+(u^2+v^2)/2+L*c^2*x*y))
    (hg : Taylor G D (D*R*(x+y)) ((1-D)*(x^2+y^2)/2-(1-E)*x*y)) :
    Taylor (fun e => F e / G e) (L/D) (L/D*(c-R)*(x+y))
      (L/D*(X P L D c R*(x^2+y^2)+1/(2*L)*(u^2+v^2)+Z D E c R*(x*y))) := by
  refine (hf.div hg hd).coeff rfl ?_ ?_
  · field_simp
  · unfold X Z; field_simp; ring

def firstWave (k θ t : ℝ) := wave k (t+θ/2)+wave k (t-θ/2)
def squares (f : ℝ → ℝ) (θ t : ℝ) := f (t+θ/2)^2+f (t-θ/2)^2
def cross (k θ t : ℝ) := wave k (t+θ/2)*wave k (t-θ/2)

theorem raw_taylor (hl : 0 < cos α^2*p^2+sin α^2*q^2)
    (hd : 0 < cos α^2*chord (p*θ)+sin α^2*chord (q*θ)) :
    let A := cos α^2
    let B := sin α^2
    let U := chord (p*θ)
    let V := chord (q*θ)
    let L := A*p^2+B*q^2
    let D := A*U+B*V
    let E := B*U+A*V
    let P := (A-B)*(q^2-p^2)
    let c := cos α*sin α*(q^2-p^2)/L
    let R := cos α*sin α*(V-U)/D
    Taylor (fun e => raw α p q k e θ t) (L/D-1/chord θ) (L/D*(c-R)*firstWave k θ t)
      (L/D*(X P L D c R*squares (wave k) θ t+1/(2*L)*squares (velocity k) θ t+
        Z D E c R*cross k θ t)) := by
  intro A B U V L D E P c R
  change 0 < L at hl
  change 0 < D at hd
  have hs (s : ℝ) : Taylor (fun e => speedSq α p q k e s) L (2*L*c*wave k s)
      (P*wave k s^2+velocity k s^2) := by
    exact speed_sq_taylor.coeff rfl (by unfold c; field_simp) rfl
  have hn := product_roots hl (hs (t+θ/2)) (hs (t-θ/2))
  have hg : Taylor (fun e => gap α p q k e θ t) D (D*R*firstWave k θ t)
      ((1-D)*squares (wave k) θ t/2-(1-E)*wave k (t+θ/2)*wave k (t-θ/2)) := by
    unfold R; rw [mul_div_cancel₀ _ hd.ne']; exact gap_taylor
  have h := quotient hl hd hn hg
  exact (h.add (Taylor.const (-(1/chord θ)))).coeff rfl (add_zero _) (add_zero _)

end KimKusner.Path
