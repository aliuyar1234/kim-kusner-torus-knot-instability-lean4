> **Preprint DOI:** [10.5281/zenodo.25419116](https://doi.org/10.5281/zenodo.25419116) · **PDF:** [PAPER.pdf](PAPER.pdf) · **Web page:** https://aliuyar.dev/math/kim-kusner-torus-knot-instability/

# Instability of the Kim–Kusner torus knots

**Yes.** For every coprime pair `3 ≤ p < q`, the minimizing radius in the stated family is unique. At that radius an explicit smooth variation has zero first and strictly negative second energy derivative. Every sufficiently small nonzero parameter gives a smooth embedding of the same knot type and lower energy. The stability question for `p = 2` is separate.

This is a computer-assisted proof for independent review. Read the [manuscript (PDF)](PAPER.pdf), its [LaTeX source](PAPER.tex) or the [precise statement in Lean](Audit.lean). The [short C++ certificate](check.cpp) in the paper and the Lean computation are **separate implementations**. Neither uses a numerical solution of the radius equation.

## Which question this answers

- Kim and Kusner, [pp. 2–5](https://www.emis.de/ft/52036), integrate over ordered pairs, using Euclidean chords in ℝ⁴ and the shorter arc **along the curve**. The circle has energy 4. Their (3.2) is the given family, and their proof of Theorem 1 chooses the radius by minimizing within it.
- On p. 2 they say “but is not a minimizer otherwise.” They do not specify a topology there. Strict descent in every C² neighborhood implies both local and global nonminimality. Stereographic projection with pole off the curve preserves the energy by their p. 3 corollary.
- Blatt, Gilsbach, Reiter and von der Mosel use the same normalization in ℝ³ with period one, [(1.5), p. 4](https://arxiv.org/pdf/2512.02998v1#page=4). They explicitly call stability open [after Corollary 1.7, p. 5](https://arxiv.org/pdf/2512.02998v1#page=5). Multiple critical representatives do not settle local minimality. Uniqueness here only concerns positive radii in (3.2).
- [Lipton, §1.2](https://arxiv.org/html/2605.12815#S1.SS2) describes numerical evidence for uniqueness. The argument here uses strict convexity in the fraction of squared speed due to the second coordinate, `b = q²/(p²r² + q²)`. The derivative in `b` integrates to zero at the optimum. This identity cancels terms in the second variation in §§3–4.

## Reproduce the paper and the short certificate

Run from this directory with a 64-bit GCC supporting `__int128_t`, C++20 and pdfLaTeX.

```sh
mkdir -p build
g++ -std=c++20 -O3 check.cpp -o build/check
build/check
pdflatex -halt-on-error -output-directory=build PAPER.tex
pdflatex -halt-on-error -output-directory=build PAPER.tex
```

`check.cpp` exits with failure if a sign, range or denominator check fails. Compare all seven rows with the table in §6. The columns after the box count give lower bounds in thousandths for the two signed radius tests and the negative of the variation integral. The smallest entries are 68, 69 and 98. These are bounds on the normalized integrals, not point samples or bounds on the final energy drop.

For `3 ≤ p ≤ 9`, the 310 boxes consist of 182 individual pairs below `q = 8p` and 128 closed intervals of `h = p/q` grouped by reduced residue. They cover **unbounded q**: §6 bounds the omitted integral starting at `8π`. The test for `(3,4)` uses the mixed field of §5. For `p ≥ 10` the estimate of §4 uses no grid.

## Reproduce the Lean checks

Lean and mathlib are pinned to 4.37.0. With `elan` installed, run:

```sh
lake exe cache get KimKusner
lake build
lake env lean Audit.lean
```

`Audit.lean` expands the question using only Lean and mathlib in the conclusion. It also prints the axiom dependencies. The library uses only `propext`, `Classical.choice` and `Quot.sound` for these results:

| Theorem in `KimKusner` | What it checks |
| --- | --- |
| `energy_eq_mobius` | The original shorter-arc integral equals the circle-subtracted integral. |
| `unique_radius` | Existence and uniqueness for coprime `2 ≤ p < q`. |
| `negative_variation_large`, `knots_large` | A strictly negative second derivative and the requested descent for `p ≥ 10`. |
| `Path.expansion`, `Mixed.expansion` | Taylor coefficients for the two actual families, including the mixed field for `(3,4)`. |
| `Compute.sound` | The Boolean verifier implies all uniform real bounds used for the small windings. |
| `knots_of_verify` | Descent for **all** requested pairs conditional only on `Compute.verify = true`. |

### Reduction: three standard axioms

Both statements take `KimKusner.Compute.verify = true` as their only numerical hypothesis. The last two `#print axioms` results from `Audit.lean` were:

```text
'KimKusner.knots_of_verify' depends on axioms: [propext, Classical.choice, Quot.sound]
'originalQuestion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Final theorem: one additional axiom from `native_decide`

`lake build` does **not** evaluate that last Boolean. To discharge it, use the following additional commands on Linux. The shared library is built from `KimKusner/Compute.lean` by Lake. Evaluating the full grid can take tens of minutes on a CPU; loading this library already initializes the Boolean.

```sh
lake build +KimKusner.Compute:dynlib
lake env lean --load-dynlib=.lake/build/lib/lean/KimKusner_KimKusner_Compute.so Native.lean
```

[Native.lean](Native.lean) applies `native_decide` to that one closed computation, then proves `KimKusner.instability` with no numerical hypothesis. The run took about 21 CPU minutes. Lean 4.37.0 printed:

```text
'KimKusner.checked' depends on axioms: [checked._native.native_decide.ax_1_1]
'KimKusner.instability' depends on axioms: [propext, Classical.choice, Quot.sound, checked._native.native_decide.ax_1_1]
```

**The final theorem trusts Lean's compiler and runtime.** `checked._native.native_decide.ax_1_1` records the result of the computation. The kernel replay using only the three standard axioms covers the reduction and the unconditional result for `p ≥ 10`.

The C++ program is not linked into Lean. It uses scale 2³² and cosine bounds of degrees 20 and 22; Lean uses unbounded integers, scale 2²⁶ and degrees 16 and 18. They need only agree on the signs.

## Review map

- `Geometry`, `Arc`, `Regularization`: coordinates, speed, shorter arcs, the diagonal and regularity. Division at zero in Lean assigns a value on a null set. The proof establishes integrability and uses smooth extensions when differentiating.
- `Radius`, `Minimizer`, `Knots`: the speed share, stationarity and the bijection back to positive radii. `Displacement` and `Ambient` extend a small displacement to a level-preserving homeomorphism of `[0,1] × S³`. The conclusion also gives a smooth path of embeddings. `C2Close` bounds all three orders separately on one closed period, equivalent by compactness to the maximum of the three sup norms.
- `Variation`, `Taylor`, `Expansion`, `Latitude`, `Average`, `Descent`: the latitude variation. `Kernel`, `Sectors`, `Central`, `OffCenter`, `Window`, `Large`, `Circle`: the analytic sign estimate and the change of variables. `Projection`, `Sidebands`, `Panel`, `Mixed`: the exceptional variation.
- `Grid`, `Small`, `Certificate`: integral comparison, the tail and the residue cover. `Compute`, `Interval`, `Cosine`, `Cell`, `PanelBound`, `Sums`, `Tests`, then `KimKusner.lean`: from integer endpoints and verified cosine inequalities to the real grid conditions.

## Independent checks of the reduction

`leanchecker` replays all 37 library modules. The other checks use an export of three theorems and their transitive dependencies. These checks exclude `Native.lean` and cannot establish the Boolean by themselves.

```sh
export LEAN_NUM_THREADS=1
lake env leanchecker --verbose KimKusner
mkdir -p build
lake env leanexport KimKusner -- KimKusner.knots_of_verify KimKusner.unique_radius KimKusner.knots_large > build/KK.export
lake env nanoda_bin nanoda.json
lake env lean4lean --import build/KK.export
lake env leanchecker-paranoid --from-export build/KK.export
```

These optional checks require tools compatible with Lean 4.37's export format. Nanoda 0.4.31 checked 48,333 declarations, allowing only the three standard axioms listed above. Lean4Lean reported 46,370 declarations on the same export. `leanchecker-paranoid` accepted it with the default Lean kernel.

## Scope and provenance

The sources checked through 19 December 2026 yielded no prior solution to this local question. This is not a priority claim. The search did not exhaust GitHub branches and issues, Zenodo, Palomar or concurrent work. AI assistance contributed to the mathematics, code, formalization and text. Independent human review is pending.
