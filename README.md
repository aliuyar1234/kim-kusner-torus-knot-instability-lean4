# Instability of the Kim–Kusner torus knots (`v2.0.0`)

**Preprint:** [PAPER.pdf](PAPER.pdf) ([PAPER.tex](PAPER.tex)) · **DOI (v2.0.0):** [10.5281/zenodo.25438922](https://doi.org/10.5281/zenodo.25438922) ([v1.0.0](https://doi.org/10.5281/zenodo.25419116)) · **Web:** [aliuyar.dev](https://aliuyar.dev/math/kim-kusner-torus-knot-instability/)

**Yes.** For every coprime pair `3 ≤ p < q`, the minimizing radius in the family is unique. At that radius an explicit smooth variation has zero first and strictly negative second energy derivative. Every sufficiently small nonzero parameter gives a smooth embedding of the same knot type and lower energy. This holds in S³ and after stereographic projection from any fixed pole off the initial orbit. The stability question for `p = 2` is separate.

Read the [manuscript](PAPER.pdf), [LaTeX source](PAPER.tex) or [statement with all definitions expanded](Audit.lean). **The Lean kernel checks the full result**, including the finite computation, with just the three standard axioms. The [short C++ certificate](check.cpp) in §6 and the Lean proof in §8 use different meshes. Neither needs a numerical solution of the radius equation.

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

## Reproduce the full Lean proof

Lean and mathlib are pinned to 4.37.0. With `elan` installed, run from this directory:

```sh
export LEAN_NUM_THREADS=1
lake exe cache get KimKusner
lake build
lake env lean -o .lake/build/lib/lean/Audit.olean Audit.lean
```

`lake build` includes the finite proof. Allow time for `KimKusner.Checked` (about 14 minutes on one CPU in the reference run). No custom shared library, C++ output or `native_decide` is required. The last command checks the expanded statement and prints the axiom dependencies. Here is the end of its output:

```text
'KimKusner.Exact.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
KimKusner.instability {p q : ℕ} {r : ℝ} (hp : 3 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hr : 0 < r)
  (hm : IsMinOn (fun x => KimKusner.energy (KimKusner.gamma p q x)) (Ioi 0) r) :
  KimKusner.Unstable (KimKusner.gamma p q r)
'KimKusner.instability' depends on axioms: [propext, Classical.choice, Quot.sound]
'originalQuestion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[The library theorem](KimKusner.lean) takes **any** positive minimizing radius. Its conclusion [Unstable](KimKusner/Transport.lean) gives one smooth family, the energy derivatives, and strict descent for all sufficiently small nonzero parameters. Fix any orthogonal frame whose stereographic pole misses the initial orbit, then any positive C² tolerance. The whole segment to the competitor stays within that tolerance in both spaces. The allowable parameter size can depend on the frame and tolerance.

[The audit theorem](Audit.lean) `originalQuestion` assumes only `3 ≤ p`, `p < q` and `p.Coprime q`. Its statement uses only Lean and mathlib: it writes out the orbit, energy, minimization, embedding and C² conditions, both ambient isotopies, and strict energy inequalities. It includes existence and uniqueness. The standard pole `(0,0,0,1)` always works because the first complex coordinate is nonzero. Bounding orders 0, 1 and 2 pointwise by a strict tolerance on a closed period bounds their maximum sup norm by the same strict tolerance, by compactness.

## Where to review the proof

| Step | Lean entry points in `KimKusner` |
| --- | --- |
| Ordered pairs and shorter arcs (§2) | [Arc.integral_correction](KimKusner/Arc.lean), [energy_eq_mobius](KimKusner/Regularization.lean). The diagonal is a null set. The proof establishes integrability and differentiates a smooth extension. |
| Unique radius (§2) | [orbit_deriv](KimKusner/Radius.lean), [strict_slope and unique_minimizer](KimKusner/Minimizer.lean), [unique_radius](KimKusner/Knots.lean). The speed share maps positive radii bijectively to `(0,1)`. |
| Latitude mode (§§3–4) | [Path.expansion](KimKusner/Descent.lean), [Weights.sum_shifted_neg](KimKusner/Large.lean), [negative_variation_large and knots_large](KimKusner/Knots.lean). For `p ≥ 10`, the two nearest strands suffice. |
| Mixed field (§§5, 8) | [Mixed.expansion](KimKusner/Mixed.lean) and [Mixed.negative](KimKusner/Comparison.lean). For `(3,4)` the response lies strictly below a function of mean zero throughout `0.44 ≤ b ≤ 0.45`. Three polynomial identities prove the comparison. |
| Smooth ambient isotopy (§7) | [Displacement](KimKusner/Displacement.lean), [Ambient.near_id](KimKusner/Perturbation.lean), [Ambient.extend](KimKusner/Ambient.lean). A diffeomorphism of ℝ × ℝ⁴ preserves time and radius, fixes the chosen pole and transports the whole segment. It restricts to ℝ × S³. |
| Stereography (§§2, 7) | [Stereo.energy_proj](KimKusner/Stereographic.lean) uses the chord identity, speed factor and **integrated** intrinsic correction. [Stereo.motion](KimKusner/Conjugation.lean) conjugates the motion and inverse. [NegativeVariation.unstable](KimKusner/Transport.lean) transfers the derivatives, C² bounds and strict descent. |

### How the kernel checks the small windings

[Exact](KimKusner/Exact.lean) uses unbounded natural numbers, scale 10¹² and Taylor bounds of degrees 18 and 20. It covers 66 individual pairs and 40 strips in `h = p/q`, including arbitrarily small positive `h`. The cutoff is `10π` for `p = 3` and `3π` otherwise. There are 725,504 weighted cell bounds, counting the two slope tests and the latitude bands separately. The mixed field needs only the two slope tests on this mesh.

- [Exact.entry_bound](KimKusner/Entry.lean) bounds each integrand on a whole cell and band. [Mesh](KimKusner/Mesh.lean) sums the cells. [Margins](KimKusner/Margins.lean) accounts for the omitted tail.
- [Exact.Plan.signs](KimKusner/Tests.lean) turns passing integer tests into strict real bounds. [Certificate.coverage](KimKusner/Certificate.lean) selects a plan for every pair, by quotient and residue. [Grid.bracket](KimKusner/Small.lean) locates the minimizer. `knots_of_verify` reduces the theorem to `Exact.verify = true`.
- [Exact.checked](KimKusner/Checked.lean) proves this last equality. A metaprogram proposes row totals. The kernel recomputes the rows by reduction, checks the sums with their tail bounds and proves that every plan passed. A wrong proposal cannot serve as an axiom.

## Optional replays from proof exports

After the build and audit, export the two final theorems and their dependencies. The following tools need to support Lean 4.37's export format. `leanchecker-paranoid` uses the default Lean kernel for this replay.

```sh
export LEAN_NUM_THREADS=1
mkdir -p build
lake env leanexport Audit -- originalQuestion KimKusner.instability > build/full.export
lake env leanchecker-paranoid --from-export build/full.export
```

To check the reduction and its numerical premise separately, use the two exports below. The supplied Nanoda configuration reads `build/KK.export` and rejects any other axiom. Each invocation of `leanexport` replaces that file.

```sh
lake env leanexport KimKusner -- KimKusner.knots_of_verify KimKusner.unique_radius KimKusner.knots_large > build/KK.export
lake env nanoda_bin nanoda.json
lake env lean4lean --import build/KK.export
lake env leanexport KimKusner.Checked -- KimKusner.Exact.checked > build/KK.export
lake env nanoda_bin nanoda.json
```

Nanoda checked 52,780 declarations for the reduction and 2,422 for `Exact.checked`. Lean4Lean reported 50,697 declarations for the reduction. These counts refer to the respective tools and exports, which have shared dependencies.

## Scope and provenance

This revises the [v1.0.0 release (19 December 2026)](https://github.com/aliuyar1234/kim-kusner-torus-knot-instability-lean4/releases/tag/v1.0.0). That version used `native_decide` for the last test and formalized a topological ambient isotopy in S³. This revision closes the finite computation in the kernel and proves smooth ambient isotopy and the stereographic conclusion in Lean. The paper's §6 table is a separate calculation: Lean proves the required signs by §8, without certifying the C++ implementation or its printed margins.

AI assistance contributed to the argument, formalization, computations and exposition. Independent human review of the mathematics and the match to the original question is pending. No priority claim is made.
