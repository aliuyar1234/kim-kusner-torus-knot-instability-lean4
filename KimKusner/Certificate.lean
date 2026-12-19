module

public import KimKusner.Mixed

/-! Coverage of the external certificate, including q ≥ 8p. The single hypothesis
`Checks` of the final reduction asks for compact cell enclosures only. -/

@[expose] public noncomputable section
namespace KimKusner
open Set

namespace Certificate

def Strip (a s : ℝ) (n : ℕ) (P : ℝ → Prop) : Prop :=
  ∀ j : ℕ, j < n → ∀ x ∈ Icc (a+j*s) (a+(j+1:ℕ)*s), P x

private lemma cover {a s x : ℝ} {n : ℕ} {P : ℝ → Prop} (hs : Strip a s n P) (hn : 0 < n)
    (hx : x ∈ Icc a (a+n*s)) : P x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt (a+n*s) x with he|he
    · exact hs n (by omega) x ⟨he,hx.2⟩
    · have h : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact he.not_ge hx.1)
      exact ih (fun j hj => hs j (by omega)) h ⟨hx.1,he.le⟩

def k (p i : ℕ) : ℤ :=
  let v := (p/2*i)%p
  if p = 3 ∨ 2*v > p then (v:ℤ)-p else v

def Standard (p i : ℕ) (h : ℝ) : Prop :=
  let l := h*(k p i)/p
  Grid.Left p h l (360/1000) ∧
  if p = 3 then Grid.Right p h l (460/1000) ∧ Strip (360/1000) (2/1000) 50 (Grid.Quad p h l)
  else Grid.Right p h l (550/1000) ∧ Strip (360/1000) (10/1000) 19 (Grid.Quad p h l)

def Special : Prop :=
  Grid.Left 3 (3/4) (-2/4) (440/1000) ∧ Grid.Right 3 (3/4) (-2/4) (450/1000) ∧
  Strip (440/1000) (1/1000) 10 Mixed.Test

def Checks : Prop :=
  Special ∧ ∀ p ∈ Icc (3:ℕ) 9, ∀ i ∈ Ioo 0 p, p.Coprime i →
    (∀ j ∈ Icc (1:ℕ) 7, p ≠ 3 ∨ i+p*j ≠ 4 → Standard p i ((p:ℝ)/(↑(i+p*j : ℕ)))) ∧
    (let n : ℕ := if p = 3 then 16 else 4
     Strip 0 (1/(8*(n:ℝ))) n (fun h => 0 < h → Standard p i h))

variable {p q : ℕ} {r δ : ℝ}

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

private lemma standard_case (ht : Checks) (hp : p ∈ Icc 3 9) (hpq : p < q) (hc : p.Coprime q)
    (hne : p ≠ 3 ∨ q ≠ 4) : Standard p (q%p) (p/q) := by
  have hp₀ : 0 < p := lt_of_lt_of_le (by decide) hp.1
  have hq := hp₀.trans hpq
  have hi : p.Coprime (q%p) := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]; exact hc
  have hi' : 0 < q%p := by
    by_contra! h
    rw [show q%p = 0 by omega,Nat.coprime_zero_right] at hi
    have := hp.1; omega
  obtain ⟨h₁,h₂⟩ := ht.2 p hp _ ⟨hi',Nat.mod_lt _ hp₀⟩ hi
  rcases lt_or_ge q (8*p) with h|h
  · have hj : q/p ∈ Icc 1 7 := ⟨(Nat.one_le_div_iff hp₀).mpr hpq.le,
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp₀).mpr h)⟩
    have h' := h₁ _ hj (by rw [Nat.mod_add_div]; exact hne)
    rwa [Nat.mod_add_div] at h'
  · let n : ℕ := if p = 3 then 16 else 4
    have hn : 0 < n := by unfold n; split <;> decide
    have hh : 0 < (p:ℝ)/q := by positivity
    refine cover h₂ hn ⟨hh.le,?_⟩ hh
    change (p:ℝ)/q ≤ 0+n*(1/(8*(n:ℝ)))
    have hr : 8*(p:ℝ) ≤ q := by exact_mod_cast h
    field_simp; linarith

theorem small (ht : Checks) (hp : p ∈ Icc 3 9) (hpq : p < q) (hc : p.Coprime q) (hr : 0 < r)
    (hm : IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r) (hδ : 0 < δ) :
    ∃ η : ℝ → Space, Knot η ∧ Isotopic (gamma p q r) η ∧ AmbientIsotopic (gamma p q r) η ∧
      C2Close δ η (gamma p q r) ∧ energy η < energy (gamma p q r) := by
  have hp₀ : 0 < p := lt_of_lt_of_le (by decide) hp.1
  have hp₂ : 2 ≤ p := hp.1.trans' (by decide)
  have hq := hp₀.trans hpq
  rcases em (p = 3 ∧ q = 4) with ⟨rfl,rfl⟩|hne
  · obtain ⟨hl,hu,hg⟩ := ht.1
    have hal : Aligned 3 4 (-2) := ⟨-2,by norm_num⟩
    have h := Grid.bracket hp₂ hpq hc hal ((share_bij hp₀ hq).mapsTo hr)
      ((min_iff hp₀ hq hc hr).mp hm) (lo := 440/1000) (hi := 450/1000)
      (by norm_num) (by norm_num) (by simpa using hl) (by simpa using hu)
    apply Mixed.knots_of_test hr hδ
    exact cover hg (by decide) (by norm_num; norm_num at h; exact ⟨h.1.le,h.2.le⟩)
  obtain ⟨hk,hal⟩ := mode hp.1 hc
  have hs := standard_case ht hp hpq hc (not_and_or.mp hne)
  unfold Standard at hs; dsimp only at hs
  rw [show (p:ℝ)/q*k p (q%p)/p = (k p (q%p):ℝ)/q by field_simp] at hs
  obtain ⟨hl,hs⟩ := hs
  split at hs
  · apply Grid.knots_of_tests hp₂ hpq hc hk hal (by norm_num) (by norm_num) hl hs.1 _ hr hm hδ
    intro b hb; exact cover hs.2 (by decide) (by norm_num at hb ⊢; exact hb)
  · apply Grid.knots_of_tests hp₂ hpq hc hk hal (by norm_num) (by norm_num) hl hs.1 _ hr hm hδ
    intro b hb; exact cover hs.2 (by decide) (by norm_num at hb ⊢; exact hb)

end Certificate

/-- Conditional only on the external small-winding interval certificate. -/
theorem knots_of_certificate (ht : Certificate.Checks) {p q : ℕ} {r δ : ℝ}
    (hp : 3 ≤ p) (hpq : p < q) (hc : p.Coprime q) (hr : 0 < r)
    (hm : IsMinOn (fun x => energy (gamma p q x)) (Ioi 0) r) (hδ : 0 < δ) :
    ∃ η : ℝ → Space, Knot η ∧ Isotopic (gamma p q r) η ∧ AmbientIsotopic (gamma p q r) η ∧
      C2Close δ η (gamma p q r) ∧ energy η < energy (gamma p q r) := by
  rcases le_or_gt 10 p with h|h
  · exact knots_large h hpq hc hr hm hδ
  · exact Certificate.small ht ⟨hp,by omega⟩ hpq hc hr hm hδ

end KimKusner
