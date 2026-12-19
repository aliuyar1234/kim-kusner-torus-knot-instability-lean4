module

public import KimKusner.Radius
public import KimKusner.Smooth
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! The regularized integral on the varying latitude. The definitions in `Path` use
real frequencies; integrality enters in the Fourier averages and at the base knot. -/

@[expose] public noncomputable section
namespace KimKusner.Path
open Real Set MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

def wave (k t : ℝ) := √2*cos (k*t)
def velocity (k t : ℝ) := -k*√2*sin (k*t)
def angle (α k e t : ℝ) := α + e*wave k t

def speedSq (α p q k e t : ℝ) :=
  (e*velocity k t)^2 + (p*cos (angle α k e t))^2 + (q*sin (angle α k e t))^2

def speeds (α p q k e θ t : ℝ) :=
  √(speedSq α p q k e (t+θ/2))*√(speedSq α p q k e (t-θ/2))

/-- Half the squared chord; the first summand accounts for the change of latitude. -/
def gap (α p q k e θ t : ℝ) :=
  let u := angle α k e (t+θ/2)
  let v := angle α k e (t-θ/2)
  chord (u-v) + cos u*cos v*chord (p*θ) + sin u*sin v*chord (q*θ)

def raw (α p q k e θ t : ℝ) := speeds α p q k e θ t / gap α p q k e θ t - 1/chord θ

def energy (α p q k e : ℝ) := 4 + (∫ θ in -π..π, ∫ t in -π..π, raw α p q k e θ t)/2

variable {α p q k e θ t : ℝ}

theorem speed_pos (hp : 0 < p) (hq : 0 < q) : 0 < speedSq α p q k e t := by
  have h : cos (angle α k e t) ≠ 0 ∨ sin (angle α k e t) ≠ 0 := by
    by_contra! he
    simpa [he.1,he.2] using sin_sq_add_cos_sq (angle α k e t)
  unfold speedSq; cases h <;> positivity

@[fun_prop] lemma smooth_sinc {n : ℕ∞ω} : ContDiff ℝ n sinc := by
  rw [sinc_eq_dslope]; exact contDiff_iff_contDiffAt.mpr fun _ => (analyticAt_sin.dslope 0).contDiffAt

end KimKusner.Path
