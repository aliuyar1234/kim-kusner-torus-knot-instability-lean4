module

public import KimKusner.Certificate
public import KimKusner.Checked

@[expose] public noncomputable section
namespace KimKusner
open Set

/-- Strict C² descent by smooth ambient isotopies in S³ and in every
stereographic chart whose pole misses the initial knot. -/
theorem instability {p q : ℕ} {r : ℝ}
    (hp : 3 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hr : 0 < r)
    (hm : IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r) : Unstable (gamma p q r) :=
  knots_of_verify Exact.checked hp hpq hc hr hm

end KimKusner
