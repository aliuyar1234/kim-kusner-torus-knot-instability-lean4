module

public import KimKusner.Projection

/-! A tangent field with constant speed to first order for (3,4). In ℂ² its
components are pairs of Fourier modes with frequencies (1,5) and (2,6). -/

@[expose] public noncomputable section
namespace KimKusner.Mixed
open Real Filter Topology Set intervalIntegral
open scoped ContDiff RealInnerProductSpace

def tone (a b p q t : ℝ) := torus a b (p*t) (q*t)
def dt (a b p q t : ℝ) := torus (a*p) (b*q) (p*t+π/2) (q*t+π/2)
def bands (u v w z t : ℝ) := tone u v 1 2 t + tone w z 5 6 t

def base (x y : ℝ) := tone x y 3 4
def field (x y : ℝ) := bands (-3*√2*y/8) (27*√2*x/32) (-5*√2*y/8) (5*√2*x/32)
def path (x y : ℝ) := Projection.curve (base x y) (field x y)

private lemma smooth (a b p q : ℝ) : ContDiff ℝ ∞ (tone a b p q) := by
  apply contDiff_euclidean.mpr
  intro i; fin_cases i <;> simp [tone,torus] <;> fun_prop

private lemma periodic (a b : ℝ) (p q : ℕ) : Function.Periodic (tone a b p q) (2*π) := by
  intro t; simp only [tone,torus,mul_add,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]

private lemma velocity (a b p q t : ℝ) : HasDerivAt (tone a b p q) (dt a b p q t) t := by
  have hp := (hasDerivAt_id' t).const_mul p
  have hq := (hasDerivAt_id' t).const_mul q
  refine (Path.four_deriv (hp.cos.const_mul a) (hp.sin.const_mul a) (hq.cos.const_mul b)
    (hq.sin.const_mul b)).congr_deriv ?_
  ext i; fin_cases i <;> simp [dt,torus,cos_add_pi_div_two,sin_add_pi_div_two] <;> ring

private lemma products (a b c d p q r s : ℝ) :
    ⟪torus a b p q,torus c d r s⟫ = a*c*cos (p-r)+b*d*cos (q-s) := by
  simp [torus,PiLp.inner_apply,Fin.sum_univ_succ,cos_sub]; ring

private lemma angleSum (p q t θ : ℝ) :
    cos (p*(t+θ/2)-q*(t-θ/2)) + cos (q*(t+θ/2)-p*(t-θ/2)) =
      2*cos ((p-q)*t)*cos ((p+q)/2*θ) := by
  rw [cos_add_cos,show (p*(t+θ/2)-q*(t-θ/2)+(q*(t+θ/2)-p*(t-θ/2)))/2 = (p+q)/2*θ by ring,
    show (p*(t+θ/2)-q*(t-θ/2)-(q*(t+θ/2)-p*(t-θ/2)))/2 = (p-q)*t by ring]; ring

private lemma pair (a b c d p q r s t θ : ℝ) :
    ⟪tone a b p q (t+θ/2),tone c d r s (t-θ/2)⟫ + ⟪tone c d r s (t+θ/2),tone a b p q (t-θ/2)⟫ =
      2*a*c*cos ((p-r)*t)*cos ((p+r)/2*θ) + 2*b*d*cos ((q-s)*t)*cos ((q+s)/2*θ) := by
  unfold tone; rw [products,products]
  linear_combination a*c*angleSum p r t θ + b*d*angleSum q s t θ

private lemma diag (a b p q t θ : ℝ) :
    ⟪tone a b p q (t+θ/2),tone a b p q (t-θ/2)⟫ = a^2*cos (p*θ)+b^2*cos (q*θ) := by
  rw [tone,tone,products,← mul_sub,← mul_sub,show t+θ/2-(t-θ/2) = θ by ring]; ring

def L (A B : ℝ) := 9*A+16*B
def D (A B θ : ℝ) := A*chord (3*θ)+B*chord (4*θ)
def J (θ : ℝ) := (12*cos (2*θ)-27*cos (3*θ)+20*cos (4*θ)-5*cos (5*θ))/32

variable {x y θ : ℝ}

theorem admissible (h : Knot (base x y)) : Projection.Field (base x y) (field x y) (L (x^2) (y^2)) := by
  refine ⟨h,(smooth _ _ _ _).add (smooth _ _ _ _),?_,?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat,Nat.cast_one] using! (periodic (-3*√2*y/8) (27*√2*x/32) 1 2).add
      (periodic (-5*√2*y/8) (5*√2*x/32) 5 6)
  · intro t
    unfold base field bands tone
    simp only [inner_add_right, products, show 3*t-1*t = 2*t by ring,show 4*t-2*t = 2*t by ring,
      show 3*t-5*t = -(2*t) by ring,show 4*t-6*t = -(2*t) by ring,cos_neg]; ring
  · intro t; rw [base,(velocity _ _ _ _ t).deriv,← real_inner_self_eq_norm_sq,dt,products]
    simp [L]; ring
  · intro t
    have hv (u v w z : ℝ) : deriv (bands u v w z) t = dt u v 1 2 t + dt w z 5 6 t :=
      ((velocity _ _ _ _ _).fun_add (velocity _ _ _ _ _)).deriv
    rw [base,field,hv,(velocity _ _ _ _ t).deriv]
    simp only [dt,inner_add_right,products,add_sub_add_right_eq_sub,
      show 3*t-1*t = 2*t by ring,show 4*t-2*t = 2*t by ring,show 3*t-5*t = -(2*t) by ring,
      show 4*t-6*t = -(2*t) by ring,cos_neg]; ring

lemma gap (h : Knot (base x y)) (t θ : ℝ) :
    1-⟪base x y (t+θ/2), base x y (t-θ/2)⟫ = D (x^2) (y^2) θ := by
  have hu := (h.2.2.1 0).1
  have he : x^2+y^2 = 1 := by
    have h₁ := diag x y 3 4 0 0
    simp only [zero_div,add_zero,sub_zero,real_inner_self_eq_norm_sq,mul_zero,cos_zero,mul_one] at h₁
    rw [← h₁, show ‖tone x y 3 4 0‖ = 1 from hu,one_pow]
  rw [base,diag,D,chord,chord]; linear_combination -he

theorem gap_pos (h : Knot (base x y)) (ht : |θ| ≤ π) (hn : θ ≠ 0) : 0 < D (x^2) (y^2) θ := by
  let a := base x y (0+θ/2)
  let b := base x y (0-θ/2)
  have hab : a ≠ b := by
    intro he
    have h' := h.2.2.2 _ _ he
    rw [show 0+θ/2-(0-θ/2) = θ by ring] at h'
    exact (chord_pos ht hn).ne' (sub_eq_zero.mpr ((cos_eq_one_iff θ).mpr h').symm)
  have hp := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) 2
  rw [norm_sub_sq_real,show ‖a‖ = 1 from (h.2.2.1 _).1,show ‖b‖ = 1 from (h.2.2.1 _).1] at hp
  rw [← gap h 0]; change 0 < 1-⟪a,b⟫; linarith

lemma linear (x y t θ : ℝ) :
    -⟪field x y (t+θ/2),base x y (t-θ/2)⟫-⟪base x y (t+θ/2),field x y (t-θ/2)⟫ =
      2*√2*x*y*J θ*cos (2*t) := by
  have he (u v w z : ℝ) :
      -⟪bands u v w z (t+θ/2),base x y (t-θ/2)⟫-⟪base x y (t+θ/2),bands u v w z (t-θ/2)⟫ =
      -2*(x*u*cos (2*θ)+y*v*cos (3*θ)+x*w*cos (4*θ)+y*z*cos (5*θ))*cos (2*t) := by
    simp only [bands,base,inner_add_left,inner_add_right]
    have h₁ := pair x y u v 3 4 1 2 t θ
    have h₂ := pair x y w z 3 4 5 6 t θ
    norm_num [neg_mul,cos_neg] at h₁ h₂
    linear_combination -h₁-h₂
  rw [field,he,J]; ring

def width (A B θ : ℝ) := 9*B/32*chord θ + 729*A/512*chord (2*θ) +
  25*B/32*chord (5*θ) + 25*A/512*chord (6*θ)
def kinetic (A B : ℝ) := 9*B/32 + 4*(729*A/512) + 25*(25*B/32) + 36*(25*A/512)

private lemma norm_bands (u v w z t : ℝ) :
    ‖bands u v w z t‖^2 = u^2+v^2+w^2+z^2+2*(u*w+v*z)*cos (4*t) := by
  rw [bands,norm_add_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [tone,products,sub_self,cos_zero,show 1*t-5*t = -(4*t) by ring,
    show 2*t-6*t = -(4*t) by ring,cos_neg]; ring

private lemma norm_velocity (u v w z t : ℝ) :
    ‖deriv (bands u v w z) t‖^2 = u^2+4*v^2+25*w^2+36*z^2+2*(5*u*w+12*v*z)*cos (4*t) := by
  have hd : deriv (bands u v w z) t = dt u v 1 2 t + dt w z 5 6 t :=
    ((velocity _ _ _ _ _).fun_add (velocity _ _ _ _ _)).deriv
  rw [hd,norm_add_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [dt,products,add_sub_add_right_eq_sub,sub_self,cos_zero,
    show 1*t-5*t = -(4*t) by ring,show 2*t-6*t = -(4*t) by ring,cos_neg]; ring

private lemma symmetric (t θ : ℝ) : cos (4*(t+θ/2))+cos (4*(t-θ/2)) = 2*cos (4*t)*cos (2*θ) := by
  rw [cos_add_cos,show (4*(t+θ/2)+4*(t-θ/2))/2 = 4*t by ring,show (4*(t+θ/2)-4*(t-θ/2))/2 = 2*θ by ring]

lemma width_fourier (x y θ : ℝ) : ∃ P : ℝ, ∀ t : ℝ,
    (‖field x y (t+θ/2)‖^2+‖field x y (t-θ/2)‖^2)/2-⟪field x y (t+θ/2),field x y (t-θ/2)⟫ =
      width (x^2) (y^2) θ + P*cos (4*t) := by
  have he (u v w z t : ℝ) :
      (‖bands u v w z (t+θ/2)‖^2+‖bands u v w z (t-θ/2)‖^2)/2-⟪bands u v w z (t+θ/2),bands u v w z (t-θ/2)⟫ =
      u^2*chord θ+v^2*chord (2*θ)+w^2*chord (5*θ)+z^2*chord (6*θ)+
      2*(u*w*(cos (2*θ)-cos (3*θ))+v*z*(cos (2*θ)-cos (4*θ)))*cos (4*t) := by
    rw [norm_bands,norm_bands]
    simp only [bands,inner_add_left,inner_add_right,diag,chord,one_mul]
    have h := pair u v w z 1 2 5 6 t θ
    norm_num [neg_mul,cos_neg] at h
    linear_combination (u*w+v*z)*symmetric t θ - h
  unfold field; simp_rw [he]
  refine ⟨_,fun t => congrArg (· + _ * cos (4*t)) ?_⟩
  simp only [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),width]; ring

lemma kinetic_fourier (x y θ : ℝ) : ∃ P : ℝ, ∀ t : ℝ,
    (‖deriv (field x y) (t+θ/2)‖^2 + ‖deriv (field x y) (t-θ/2)‖^2)/2 =
      kinetic (x^2) (y^2) + P*cos (4*t) := by
  have he (u v w z t : ℝ) :
      (‖deriv (bands u v w z) (t+θ/2)‖^2+‖deriv (bands u v w z) (t-θ/2)‖^2)/2 =
      u^2+4*v^2+25*w^2+36*z^2+2*(5*u*w+12*v*z)*cos (2*θ)*cos (4*t) := by
    rw [norm_velocity,norm_velocity]
    linear_combination (5*u*w+12*v*z)*symmetric t θ
  unfold field; simp_rw [he]
  refine ⟨_,fun t => congrArg (· + _ * cos (4*t)) ?_⟩
  simp only [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),kinetic]; ring

end KimKusner.Mixed
