import KimKusner

/-! Optional final step. Isolate the compiler-trusted evaluation from the
standard-axiom proof of `knots_of_verify`. See README.md for the build command. -/

namespace KimKusner
open Set

theorem checked : Compute.verify = true := by native_decide

theorem instability {p q : ℕ} {r δ : ℝ}
    (hp : 3 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hr : 0 < r)
    (hm : IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r) (hδ : 0 < δ) :
    ∃ η : ℝ → Space, Knot η ∧ Isotopic (gamma p q r) η ∧ AmbientIsotopic (gamma p q r) η ∧
      C2Close δ η (gamma p q r) ∧ energy η < energy (gamma p q r) :=
  knots_of_verify checked hp hpq hc hr hm hδ

#print axioms checked
#print axioms instability

end KimKusner
