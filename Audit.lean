import KimKusner

/-! Statement check without project definitions in the statement. The canonical
chart always works, so no pole-avoidance condition is imposed on the user.
`instability` also gives the same descent in any admissible chart. -/

open Set Real
open scoped ContDiff
local notation "R" n:max => EuclideanSpace ℝ (Fin n)

theorem originalQuestion {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q) (hc : p.Coprime q) :
    let Γ (r t : ℝ) : R 4 :=
      let a := r / √(1+r^2)
      let b := 1 / √(1+r^2)
      !₂[a*cos (p*t), a*sin (p*t), b*cos (q*t), b*sin (q*t)]
    let P (x : R 4) : R 3 := !₂[x 0/(1-x 3), x 1/(1-x 3), x 2/(1-x 3)]
    let E (n : ℕ) (γ : ℝ → R n) := ∫ x in -π..π, ∫ θ in -π..π,
      let s (u : ℝ) := ‖deriv γ (x+u)‖
      let L := ∫ u in -π..π, s u
      let l := |∫ u in 0..θ, s u|
      let d := min l (L-l)
      (1/‖γ (x+θ)-γ x‖^2 - 1/d^2)*‖deriv γ x‖*‖deriv γ (x+θ)‖
    let embedding (n : ℕ) (γ : ℝ → R n) :=
      ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2*π) ∧ (∀ t, deriv γ t ≠ 0) ∧
        ∀ t s, γ t = γ s → ∃ m : ℤ, (m:ℝ)*(2*π) = t-s
    let close (n : ℕ) (δ : ℝ) (η γ : ℝ → R n) := ∀ t ∈ Icc (-π) π,
      dist (η t) (γ t) < δ ∧ dist (deriv η t) (deriv γ t) < δ ∧
        dist (deriv (deriv η) t) (deriv (deriv γ) t) < δ
    let carries (n : ℕ) (γ η : ℝ → R n) (H : ℝ × R n ≃ ℝ × R n) :=
      ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm ∧ (∀ z, (H z).1 = z.1) ∧
        (∀ x, H (0,x) = (0,x)) ∧ ∀ t, H (1,γ t) = (1,η t)
    let minimizes (r : ℝ) := 0 < r ∧ ∀ u : ℝ, 0 < u → E 4 (Γ r) ≤ E 4 (Γ u)
    (∃! r, minimizes r) ∧
    ∀ r, minimizes r → ∀ δ : ℝ, 0 < δ → ∃ η : ℝ → R 4,
      (∀ t, ‖η t‖ = 1 ∧ η t ≠ !₂[0,0,0,1]) ∧ embedding 4 η ∧ close 4 δ η (Γ r) ∧
      (∃ H, carries 4 (Γ r) η H ∧ ∀ z, ‖(H z).2‖ = ‖z.2‖) ∧ E 4 η < E 4 (Γ r) ∧
      embedding 3 (P ∘ Γ r) ∧ embedding 3 (P ∘ η) ∧ close 3 δ (P ∘ η) (P ∘ Γ r) ∧
      (∃ J, carries 3 (P ∘ Γ r) (P ∘ η) J) ∧
      E 3 (P ∘ Γ r) = E 4 (Γ r) ∧ E 3 (P ∘ η) = E 4 η ∧ E 3 (P ∘ η) < E 3 (P ∘ Γ r) := by
  intro Γ P E embedding close carries minimizes
  have he (r : ℝ) : minimizes r ↔ 0 < r ∧
      IsMinOn (fun u => KimKusner.energy (KimKusner.gamma p q u)) (Ioi 0) r := by
    rw [isMinOn_iff]; rfl
  constructor
  · exact (existsUnique_congr he).mpr (KimKusner.unique_radius (by omega) hpq hc)
  intro r hr δ hδ
  obtain ⟨h₁,h₂⟩ := (he r).mp hr
  obtain ⟨_,F,_,_,hf,_,_,_,hu⟩ := KimKusner.instability hp hpq hc h₁ h₂
  obtain ⟨h₀,he₀,_,_,hd⟩ := hu _ (KimKusner.gamma_avoids_north p q h₁)
  obtain ⟨e,he₄,he₃,⟨H,hH,hN⟩,⟨J,hJ⟩,hs⟩ := (hd δ hδ).exists
  have hi : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hk := hs 1 hi
  simp only [one_mul] at hk
  have h₄ := hH.2.2.2.2 1 hi
  have h₃ := hJ.2.2.2.2 1 hi
  simp only [zero_mul,one_mul,hf] at h₄ h₃
  obtain ⟨⟨hsm,hp',hv,hinj⟩,hc₄,hn,hk₃,hc₃,he'⟩ := hk
  exact ⟨F e,fun t => ⟨(hv t).1,hn t⟩,⟨hsm,hp',fun t => (hv t).2,hinj⟩,hc₄,
    ⟨H,⟨hH.1,hH.2.1,hH.2.2.1,hH.2.2.2.1,h₄⟩,hN.1⟩,he₄,h₀,hk₃,hc₃,
    ⟨J,hJ.1,hJ.2.1,hJ.2.2.1,hJ.2.2.2.1,h₃⟩,he₀,he',he₃⟩

#print axioms KimKusner.energy_eq_mobius
#print axioms KimKusner.Stereo.energy_proj
#print axioms KimKusner.Ambient.extend
#print axioms KimKusner.Stereo.motion
#print axioms KimKusner.gamma_avoids_north
#print axioms KimKusner.unique_radius
#print axioms KimKusner.negative_variation_large
#print axioms KimKusner.knots_large
#print axioms KimKusner.Path.expansion
#print axioms KimKusner.Mixed.expansion
#print axioms KimKusner.Mixed.negative
#print axioms KimKusner.Exact.Plan.signs
#print axioms KimKusner.Certificate.coverage
#print axioms KimKusner.knots_of_verify
#print axioms KimKusner.Exact.checked
#check KimKusner.instability
#print axioms KimKusner.instability
#print axioms originalQuestion
