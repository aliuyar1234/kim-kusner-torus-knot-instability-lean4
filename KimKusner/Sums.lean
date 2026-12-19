module

public import KimKusner.Grid
public import KimKusner.Interval

/-! From the two nested list folds to `Grid.Upper`. The comparison uses the
upper end of each interval, not a choice of quadrature samples. -/

@[expose] public noncomputable section
namespace KimKusner.Compute
open Finset Set

variable {α : Type} {p N : ℕ} {f : α → I} {t : ℕ → ℕ → α} {M : ℕ → ℕ → ℝ}

private lemma row {v : ℕ → α} {m : ℕ → ℝ} {X : I} {x : ℝ} (hx : Holds X x)
    (h : ∀ i ∈ range N, Holds (f (v i)) (m i)) :
    let r := ((List.range N).map v).foldl (fun s z => s+f z) X
    Holds r (x+∑ i ∈ range N, m i) ∧ (r.ok → X.ok ∧ ∀ i ∈ range N, (f (v i)).ok) := by
  induction N with
  | zero => simpa using hx
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih (fun i hi => h i (mem_range.mpr (by have := mem_range.mp hi; omega)))
    simp only [List.range_succ,List.map_append,List.foldl_append,List.map_cons,List.map_nil,
      List.foldl_cons,List.foldl_nil,sum_range_succ,← add_assoc]
    refine ⟨ha.add (h n (mem_range.mpr (by omega))),fun ok => ?_⟩
    obtain ⟨ho,hi⟩ := Bool.and_eq_true _ _ |>.mp ok
    refine ⟨(hb ho).1,fun i hi' => ?_⟩
    rcases (mem_range_succ_iff.mp hi').eq_or_lt with rfl|he
    · exact hi
    · exact (hb ho).2 i (mem_range.mpr he)

private lemma total (h : ∀ j ∈ range p, ∀ i ∈ range N, Holds (f (t j i)) (M j i)) :
    let r := sum (table p N t) f
    Holds r (∑ j ∈ range p, ∑ i ∈ range N, M j i) ∧
      (r.ok → ∀ j ∈ range p, ∀ i ∈ range N, (f (t j i)).ok) := by
  induction p with
  | zero => simpa [sum,table] using Holds.zero
  | succ p ih =>
    have hp : p ∈ range (p+1) := mem_range.mpr (by omega)
    obtain ⟨ha,hb⟩ := ih (fun j hj => h j (mem_range.mpr (by have := mem_range.mp hj; omega)))
    obtain ⟨hr,ho⟩ := row ha (h p hp)
    have he : table (p+1) N t = table p N t ++ [(List.range N).map (t p)] := by
      simp [table,List.range_succ]
    simp only [sum,he,List.foldl_append,List.foldl_cons,List.foldl_nil,sum_range_succ]
    refine ⟨hr,fun ok j hj => ?_⟩
    rcases (mem_range_succ_iff.mp hj).eq_or_lt with rfl|h'
    · exact (ho ok).2
    · exact hb (ho ok).1 j (mem_range.mpr h')

variable {R e z : ℝ} {W D : I} {g : ℕ → ℝ → ℝ}

theorem test_sound (hn : 0 < N) (hr : 0 < R) (hw : Holds W (R/N)) (he : Holds D e)
    (ht : test (table p N t) W D f)
    (hb : ∀ j ∈ range p, ∀ i ∈ range N, ∀ z ∈ Ioc (i*(R/N)) ((i+1:ℕ)*(R/N)),
      Holds (f (t j i)) (g j z)) : Grid.Upper p R e g := by
  let m (j i : ℕ) := ((f (t j i)).hi:ℝ)/Q
  let b (j i : ℕ) := |((f (t j i)).lo:ℝ)/Q|
  have hm (j : ℕ) (hj : j ∈ range p) (i : ℕ) (hi : i ∈ range N) : Holds (f (t j i)) (m j i) := by
    intro ok
    have hs : (i:ℝ)*(R/N) < (i+1:ℕ)*(R/N) := by gcongr; omega
    have hv := hb j hj i hi _ (right_mem_Ioc.mpr hs) ok
    unfold m; rw [div_mul_cancel₀ _ Q_pos.ne']
    exact ⟨hv.1.trans hv.2,le_rfl⟩
  obtain ⟨hu,ho⟩ := total hm
  refine ⟨N,∑ j ∈ range p, ∑ i ∈ range N, b j i,m,hn,?_,((hu.mul hw).add he).neg ht⟩
  intro j hj i hi z hz
  have ok : (((sum (table p N t) f).ok && W.ok) && D.ok) &&
      decide ((sum (table p N t) f*W+D).hi < 0) := ht
  simp only [Bool.and_eq_true] at ok
  obtain ⟨hl,hh⟩ := hb j hj i hi z hz (ho ok.1.1.1 j hj i hi)
  refine ⟨?_,(le_div_iff₀ Q_pos).mpr hh⟩
  have h₁ : b j i ≤ ∑ i ∈ range N, b j i := single_le_sum (fun _ _ => abs_nonneg _) hi
  have h₂ : (∑ i ∈ range N, b j i) ≤ ∑ j ∈ range p, ∑ i ∈ range N, b j i :=
    single_le_sum (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _)) hj
  exact (neg_le_neg (h₁.trans h₂)).trans ((neg_abs_le _).trans ((div_le_iff₀ Q_pos).mpr hl))

theorem normalized {i : ℕ} (hr : 0 < R) (hz : z ∈ Ioc (i*(R/N)) ((i+1:ℕ)*(R/N))) :
    0 < z ∧ Holds (I.span i (i+1) N) (z/R) := by
  refine ⟨lt_of_le_of_lt (by positivity) hz.1,Holds.span ⟨?_,?_⟩⟩
  · rw [le_div_iff₀ hr,div_mul_eq_mul_div,mul_div_assoc]; exact hz.1.le
  · rw [div_le_iff₀ hr,div_mul_eq_mul_div,mul_div_assoc]; exact hz.2

end KimKusner.Compute
