module

public import KimKusner.Mixed
public import KimKusner.Tests

/-! Select a plan by residue and by the quotient q/p. Above the cutoff there
is no upper bound on q: the strips cover every 0 < h ≤ 1/cap. -/

@[expose] public noncomputable section
namespace KimKusner
open Set

namespace Certificate
open Exact

def k (p i : ℕ) : ℤ :=
  let v := (p/2*i)%p
  if p = 3 ∨ 2*v > p then (v:ℤ)-p else v

variable {p q : ℕ} {r : ℝ}

private lemma mode (hp : 3 ≤ p) (hc : p.Coprime q) : k p (q%p) ≠ 0 ∧ Aligned p q (k p (q%p)) := by
  let a := p/2*q
  have ha : 0 < a%p := residue_pos hp hc
  have hal := Nat.mod_lt a (show 0 < p by omega)
  have he : ((a%p : ℕ) : ℤ)+(p:ℤ)*(↑(a/p : ℕ)) = ((p/2:ℕ):ℤ)*q := by
    exact_mod_cast Nat.mod_add_div a p
  simp only [k,Nat.mul_mod_mod,Aligned,show p/2*q = a by rfl]
  split
  · refine ⟨by omega,-↑(a/p : ℕ)-1,?_⟩
    rw [mul_sub,mul_neg,mul_one]; omega
  · refine ⟨by omega,-↑(a/p : ℕ),?_⟩
    rw [mul_neg]; omega

private lemma fits {w : Plan} {u : Span} {T D N : ℕ} (hp : 0 < p) (hq : 0 < q)
    (he : w.box = plan p (q%p) u T D N) (hw : w ∈ plans) (hu : u.Covers (p/q)) :
    w.box.p = p ∧ w.box.Domain (p/q) ((k p (q%p):ℝ)/q) := by
  have hm := Nat.mod_lt (p/2*(q%p)) hp
  have h : w.box.p = p ∧ w.box.h = u ∧ w.box.signed = k p (q%p) := by
    rw [he,plan,k]; dsimp only
    split <;> simp only [Box.signed,ite_true,Bool.false_eq_true,ite_false,eq_self,true_and,
      Nat.cast_sub hm.le,Int.cast_sub,Int.cast_natCast]
    ring
  obtain ⟨hp',hk,hd⟩ := (Plan.settings hw).1
  refine ⟨h.1,hp',hk,h.2.1.symm ▸ hu,by positivity,hd,?_⟩
  rw [h.2.2,h.1]; field_simp

theorem coverage (hp : p ∈ Icc 3 9) (hpq : p < q) (hc : p.Coprime q) :
    ∃ w ∈ plans, w.box.p = p ∧ w.box.Domain (p/q) ((k p (q%p):ℝ)/q) := by
  have hp₀ : 0 < p := lt_of_lt_of_le (by decide) hp.1
  have hq := hp₀.trans hpq
  have hi : p.Coprime (q%p) := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]; exact hc
  have hi' : 0 < q%p := by
    by_contra! h
    rw [show q%p = 0 by omega,Nat.coprime_zero_right] at hi
    have := hp.1; omega
  have mem {w : Plan} (h : w ∈ ((List.range (cap p-1)).map fun j => single p (q%p) (j+1)) ++
      (List.range (pieces p)).map (strip p (q%p))) : w ∈ plans := by
    apply List.mem_flatMap.mpr
    refine ⟨p,List.mem_range.mpr (Nat.lt_succ_of_le hp.2),?_⟩
    rw [ite_eq_left hp.1]
    apply List.mem_flatMap.mpr
    refine ⟨q%p,List.mem_range.mpr (Nat.mod_lt _ hp₀),?_⟩
    rwa [ite_eq_left (show 0 < q%p ∧ p.gcd (q%p) = 1 from ⟨hi',hi⟩)]
  rcases lt_or_ge q (cap p*p) with h|h
  · have h₁ := (Nat.one_le_div_iff hp₀).mpr hpq.le
    have h₂ := (Nat.div_lt_iff_lt_mul hp₀).mpr h
    let w := single p (q%p) (q/p)
    have hw : w ∈ plans := mem (List.mem_append_left _ (List.mem_map.mpr
      ⟨q/p-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel h₁]⟩))
    have he : ∃ N, w.box = plan p (q%p) ⟨p,p,q⟩ q p N := by
      unfold w single; dsimp only; rw [Nat.mod_add_div]; split_ifs <;> exact ⟨_,rfl⟩
    obtain ⟨N,hN⟩ := he
    refine ⟨w,hw,fits hp₀ hq hN hw ⟨hq,?_,?_⟩⟩ <;> dsimp only <;> rw [div_mul_cancel₀ _ (by positivity)]
  · have hn : 0 < pieces p := by unfold pieces; split_ifs <;> decide
    have ht : 0 < cap p := by unfold cap; split <;> decide
    have hd := Nat.mul_pos ht hn
    have hx : (p:ℝ)/q ∈ Icc 0 ((pieces p:ℝ)/↑(cap p*pieces p:ℕ)) := by
      refine ⟨by positivity,?_⟩
      rw [Nat.cast_mul]; field_simp; rw [mul_comm]; exact_mod_cast h
    obtain ⟨j,hj,hl,hu⟩ := cover (a := 0) (s := 1) (d := ↑(cap p*pieces p:ℕ)) (x := (p:ℝ)/q)
      hn (by simpa using hx)
    simp only [zero_add,mul_one] at hl hu
    have hw := mem (List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))
    have he : ∃ N, (strip p (q%p) j).box = plan p (q%p) ⟨j,j+1,cap p*pieces p⟩ (cap p) 1 N := by
      unfold strip; dsimp only; split_ifs <;> exact ⟨_,rfl⟩
    obtain ⟨N,hN⟩ := he
    exact ⟨_,hw,fits hp₀ hq hN hw ⟨hd,(div_le_iff₀ (Nat.cast_pos.mpr hd)).mp hl,
      (le_div_iff₀ (Nat.cast_pos.mpr hd)).mp hu⟩⟩

theorem small (ht : verify = true) (hp : p ∈ Icc 3 9) (hpq : p < q) (hc : p.Coprime q) (hr : 0 < r)
    (hm : IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r) : NegativeVariation (gamma p q r) := by
  have hp₀ : 0 < p := lt_of_lt_of_le (by decide) hp.1
  have hp₂ : 2 ≤ p := hp.1.trans' (by decide)
  have hq := hp₀.trans hpq
  obtain ⟨hk,hal⟩ := mode hp.1 hc
  obtain ⟨w,hw,he,hg⟩ := coverage hp hpq hc
  have hs := Plan.settings hw
  obtain ⟨hl,hu,hL,hR,hQ⟩ := Plan.signs (List.all_eq_true.mp ht w hw) hs hg
  rw [he] at hL hR hQ
  rcases Nat.eq_zero_or_pos w.count with hz|hn
  · have h := Grid.bracket hp₂ hpq hc hal ((share_bij hp₀ hq).mapsTo hr)
      ((min_iff hp₀ hq hc hr).mp hm) hl hu hL hR
    obtain ⟨hp',h₁,h₂,h₃,h₄,h₅⟩ := hs.2.2.1 hz
    have : p = 3 := he.symm.trans hp'
    subst this
    have hh := le_antisymm hg.hh.hi ((h₁.trans h₂.symm) ▸ hg.hh.lo)
    rw [h₂,h₃] at hh
    have : q = 4 := by
      norm_num at hh; field_simp at hh
      exact_mod_cast (show (q:ℝ) = 4 by linarith only [hh])
    subst q
    apply Mixed.variation_of_share hr
    rw [h₄,h₅] at h
    norm_num at h ⊢; exact ⟨h.1.le,h.2.le⟩
  · exact Grid.variation_of_tests hp₂ hpq hc hk hal hl hu hL hR (hQ hn) hr hm

end Certificate

/-- Reduction to a single closed computation in ℕ. -/
theorem knots_of_verify (ht : Exact.verify = true) {p q : ℕ} {r : ℝ}
    (hp : 3 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hr : 0 < r)
    (hm : IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r) : Unstable (gamma p q r) := by
  rcases le_or_gt 10 p with h|h
  · exact knots_large h hpq hc hr hm
  · exact (Certificate.small ht ⟨hp,by omega⟩ hpq hc hr hm).unstable

end KimKusner
