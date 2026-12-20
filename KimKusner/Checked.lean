module

public import KimKusner.Exact
meta import KimKusner.Exact
meta import Lean

/-! Check a sector at a time to bound the kernel's memory use. The metaprogram
suggests the row totals. The kernel recomputes every one of them, then checks
the sums and tail margins. A wrong suggestion prevents the proof from checking. -/

namespace KimKusner.Exact

private def readRow (table : List (List Nat)) (a j : Nat) := (table.getD j []).getD a 0

private def matchesRow (w : Plan) (table : List (List Nat)) (j : Nat) :=
  (List.range (w.count+2)).all fun a => w.row a j == readRow table a j

private def passes (w : Plan) (table : List (List Nat)) :=
  (List.range (w.count+2)).all fun a =>
    decide (tally (readRow table a) w.box.p + w.margin a < w.budget)

private theorem combine (w : Plan) (table : List (List Nat))
    (h : ∀ j, j < w.box.p → matchesRow w table j = true) (hg : passes w table = true) :
    w.pass = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have he (n : Nat) (hn : n ≤ w.box.p) : tally (w.row a) n = tally (readRow table a) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hr := List.all_eq_true.mp (h n hn) a ha
      rw [tally,tally,ih (by omega),beq_iff_eq.mp hr]
  unfold Plan.test Plan.total
  rw [he _ (Nat.le_refl _)]
  exact List.all_eq_true.mp hg a ha

private def job (i : Nat) := plans.getD i (single 3 1 1)
private def result (i : Nat) := (job i).pass

private theorem complete (h : ∀ i, i < plans.length → result i = true) : verify = true := by
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hw
  simpa only [result,job,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    using h i hi

private theorem start (f : Nat → Bool) : ∀ i, i < 0 → f i = true := by omega

private theorem nextTest (f : Nat → Bool) (n : Nat) (h : ∀ i, i < n → f i = true)
    (hn : f n = true) : ∀ i, i < n+1 → f i = true := by
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
  · exact hn
  · exact h i hlt

open Lean Meta

-- As in `decide +kernel`, the auxiliary lemma is an ordinary proof by reduction.
private meta def check (b : Expr) : MetaM Expr := do
  let t ← mkEq b (mkConst ``true)
  return mkConst (← mkAuxLemma [] t (← mkDecideProof t))

private meta def enumerate (f : Expr) (n : Nat) (proof : Nat → MetaM Expr) : MetaM Expr := do
  let mut acc := mkApp (mkConst ``start) f
  for i in [:n] do
    acc := mkApp4 (mkConst ``nextTest) f (mkRawNatLit i) acc (← proof i)
  return acc

private meta def provePlan (i : Nat) : MetaM Expr := do
  let w := plans.getD i (single 3 1 1)
  let t := (List.range w.box.p).map fun j => (List.range (w.count+2)).map fun a => w.row a j
  let x := mkApp (mkConst ``job) (mkRawNatLit i)
  let u := toExpr t
  let f := mkApp2 (mkConst ``matchesRow) x u
  let rows ← enumerate f w.box.p fun j => check (mkApp f (mkRawNatLit j))
  let tests ← check (mkApp2 (mkConst ``passes) x u)
  return mkApp4 (mkConst ``combine) x u rows tests

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

public theorem checked : verify = true := by
  apply complete
  run_tac
    let pf ← enumerate (mkConst ``result) plans.length provePlan
    Lean.Elab.Tactic.closeMainGoal `checked pf

end KimKusner.Exact
