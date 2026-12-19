import KimKusner

/-! Independent statement check. The conclusion uses only Lean and mathlib,
including for the energy, embedding, ambient isotopy and C² neighborhood.
The sole computational premise is the same closed Boolean as in Native.lean. -/

open Set Real
open scoped ContDiff
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "Sphere3" => Subtype (fun x : R4 => x ∈ Metric.sphere 0 1)
local notation "Cylinder" => (Subtype (fun t : ℝ => t ∈ Icc 0 1) × Sphere3)

theorem originalQuestion (verified : KimKusner.Compute.verify = true)
    {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q) (hc : p.Coprime q) :
    let Γ (r t : ℝ) : R4 :=
      let a := r / √(1+r^2)
      let b := 1 / √(1+r^2)
      !₂[a*cos (p*t), a*sin (p*t), b*cos (q*t), b*sin (q*t)]
    let E (γ : ℝ → R4) := ∫ x in -π..π, ∫ θ in -π..π,
      let s (u : ℝ) := ‖deriv γ (x+u)‖
      let L := ∫ u in -π..π, s u
      let l := |∫ u in 0..θ, s u|
      let d := min l (L-l)
      (1/‖γ (x+θ)-γ x‖^2 - 1/d^2)*‖deriv γ x‖*‖deriv γ (x+θ)‖
    let minimizes (r : ℝ) := 0 < r ∧ ∀ u : ℝ, 0 < u → E (Γ r) ≤ E (Γ u)
    (∃! r, minimizes r) ∧
    ∀ r, minimizes r → ∀ δ : ℝ, 0 < δ → ∃ η : ℝ → R4,
      (ContDiff ℝ ∞ η ∧ Function.Periodic η (2*π) ∧ (∀ t, ‖η t‖ = 1 ∧ deriv η t ≠ 0) ∧
        ∀ t s, η t = η s → ∃ n : ℤ, (n:ℝ)*(2*π) = t-s) ∧
      (∃ H : Cylinder ≃ₜ Cylinder, (∀ z, (H z).1 = z.1) ∧ (∀ x, H (0,x) = (0,x)) ∧
        ∀ t, ∃ x : Sphere3, x.val = Γ r t ∧ (H (1,x)).2.val = η t) ∧
      (∀ t ∈ Icc (-π) π, dist (η t) (Γ r t) < δ ∧
        dist (deriv η t) (deriv (Γ r) t) < δ ∧
        dist (deriv (deriv η) t) (deriv (deriv (Γ r)) t) < δ) ∧
      E η < E (Γ r) := by
  intro Γ E minimizes
  have he (r : ℝ) : minimizes r ↔ 0 < r ∧
      IsMinOn (fun u => KimKusner.energy (KimKusner.gamma p q u)) (Ioi 0) r := by
    rw [isMinOn_iff]; rfl
  constructor
  · exact (existsUnique_congr he).mpr (KimKusner.unique_radius (by omega) hpq hc)
  intro r hr δ hδ
  obtain ⟨h₁,h₂⟩ := (he r).mp hr
  obtain ⟨η,hk,_,ha,hc',hd⟩ := KimKusner.knots_of_verify verified hp hpq hc h₁ h₂ hδ
  exact ⟨η,hk,ha,hc',hd⟩

#print axioms KimKusner.energy_eq_mobius
#print axioms KimKusner.unique_radius
#print axioms KimKusner.negative_variation_large
#print axioms KimKusner.knots_large
#print axioms KimKusner.Path.expansion
#print axioms KimKusner.Mixed.expansion
#print axioms KimKusner.Compute.sound
#print axioms KimKusner.knots_of_verify
#print axioms originalQuestion
