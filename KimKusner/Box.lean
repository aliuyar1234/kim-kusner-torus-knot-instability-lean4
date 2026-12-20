module

public import KimKusner.Angles
public import KimKusner.Circle

/-! Sector coordinates. For fixed z, (1 − cos(hz))/h² decreases with h.
This also gives a useful enclosure on the strip adjacent to h = 0. -/

@[expose] public noncomputable section
namespace KimKusner.Exact.Box
open Real

def signed (g : Box) : ℝ := if g.neg then -(g.k:ℝ) else g.k

structure Domain (g : Box) (h l : ℝ) : Prop where
  hp : 0 < g.p
  hk : g.k ≤ g.p
  hh : g.h.Covers h
  pos : 0 < h
  one : g.h.hi ≤ g.h.den
  hl : l = h*g.signed/g.p

variable {h l s : ℝ} {g : Box} {t : Span}

lemma Domain.hle (H : g.Domain h l) : h ≤ 1 :=
  H.hh.hi.trans ((div_le_one (Nat.cast_pos.mpr H.hh.pos)).mpr (Nat.cast_le.mpr H.one))

lemma Domain.abs_l (H : g.Domain h l) : |l| = h*g.k/g.p := by
  have hp := H.hp
  have hk : |g.signed| = g.k := by unfold signed; split <;> simp
  rw [H.hl,abs_div,abs_mul,abs_of_pos H.pos,hk,abs_of_pos (Nat.cast_pos.mpr hp)]

lemma Domain.lle (H : g.Domain h l) : |l| ≤ h := by
  rw [H.abs_l,div_le_iff₀ (Nat.cast_pos.mpr H.hp)]
  have := H.pos
  gcongr; exact H.hk

lemma Domain.lambda_le (H : g.Domain h l) : l^2 ≤ (g.lambda:ℝ)/Q := by
  have hp := H.hp
  have hd := H.hh.pos
  have hQ := Qpos
  rw [le_div_iff₀ hQ,← sq_abs,H.abs_l]
  apply le_trans _ (roundUp _ (pow_pos (Nat.mul_pos hp hd) 2))
  push_cast
  calc
    _ ≤ (g.h.hi/(g.h.den:ℝ)*g.k/g.p)^2*Q := by have := H.pos; gcongr; exact H.hh.hi
    _ = _ := by ring

lemma Domain.mass_le (H : g.Domain h l) {a : ℕ} {b : ℝ} (ha : a ≤ 1000) (hb : (a:ℝ)/1000 ≤ b) :
    1-b+b*h^2 ≤ (g.mass a:ℝ)/Q := by
  have hd := H.hh.pos
  have hQ := Qpos
  rw [le_div_iff₀ hQ]
  apply le_trans _ (roundUp _ (show 0 < 1000*g.h.den^2 by positivity))
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ha]
  push_cast
  have h₂ : h^2 ≤ 1 := by simpa using pow_le_pow_left₀ H.pos.le H.hle 2
  calc
    _ ≤ (1-a/1000+(a:ℝ)/1000*h^2)*Q := by
      apply mul_le_mul_of_nonneg_right _ hQ.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h₂)]
    _ ≤ (1-a/1000+(a:ℝ)/1000*((g.h.hi:ℝ)/g.h.den)^2)*Q := by
      have := H.pos; gcongr; exact H.hh.hi
    _ = _ := by field_simp

private lemma scaled_anti {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z)
    (hyz : y*z ≤ π) : scaled y z ≤ scaled x z := by
  have hy := hx.trans_le hxy
  have hc := chord_scale (div_nonneg hx.le hy.le) ((div_le_one hy).mpr hxy)
    (by rwa [abs_of_nonneg (mul_nonneg hy.le hz)] : |y*z| ≤ π)
  rw [← mul_assoc,div_mul_cancel₀ _ hy.ne',div_pow] at hc
  unfold scaled; rw [le_div_iff₀ (by positivity : 0 < x^2)]
  exact le_trans (le_of_eq (by ring)) hc

private lemma scaled_mono {x y z : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hyz : y ≤ z)
    (hz : x*z ≤ π) : scaled x y ≤ scaled x z :=
  div_le_div_of_nonneg_right (chord_mono (by positivity) (by gcongr) hz) (sq_nonneg _)

theorem Domain.scaled_bounds (H : g.Domain h l) (ht : t.Covers s)
    (hT : g.h.hi*t.hi ≤ g.h.den*t.den) :
    encl (g.lower t) (g.upper t) (scaled h (π*s)) := by
  have hd := Nat.mul_pos H.hh.pos ht.pos
  have hd₁ := H.hh.pos
  have hd₂ := ht.pos
  have hh := H.pos
  have hp : 0 < g.h.hi := by
    by_contra! hn
    have := H.hh.hi; rw [show g.h.hi = 0 by omega,Nat.cast_zero,zero_div] at this; linarith
  have hQ := Qpos
  have hs := ht.nonneg
  let a := (g.h.hi:ℝ)/g.h.den
  let b := (t.hi:ℝ)/t.den
  have ha : 0 < a := by unfold a; positivity
  have hb : s ≤ b := ht.hi
  have he : a*(π*b) ≤ π := by
    have h : a*b ≤ 1 := by
      unfold a b; rw [div_mul_div_comm,div_le_one (by positivity : 0 < (g.h.den:ℝ)*t.den)]
      exact_mod_cast hT
    rw [mul_left_comm]; exact mul_le_of_le_one_right pi_pos.le h
  rw [encl_iff]
  constructor
  · have he' : a*(π*s) ≤ π := le_trans (by gcongr : a*(π*s) ≤ a*(π*b)) he
    apply le_trans _ (mul_le_mul_of_nonneg_left (scaled_anti hh H.hh.hi (by positivity) he') hQ.le)
    apply le_trans _ (mul_le_mul_of_nonneg_left (scaled_mono ha (by positivity)
      (mul_le_mul_of_nonneg_left ht.lo pi_pos.le) he') hQ.le)
    let x := g.h.hi*t.lo
    let d := g.h.den*t.den
    have hu := (trig (x := x) hd ((Nat.mul_le_mul_left _ ht.order).trans hT)).1
    apply (Nat.cast_div_le (m := down x d*g.h.den^2) (n := g.h.hi^2)).trans
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) (sq_nonneg _)).trans
    rw [scaled,show π*(↑x/(d:ℝ)) = a*(π*(t.lo/(t.den:ℝ))) by unfold x d a; push_cast; ring]
    unfold a; exact le_of_eq (by field_simp)
  · have hb' : h*(π*b) ≤ π := (mul_le_mul_of_nonneg_right H.hh.hi
      (mul_nonneg pi_pos.le (hs.trans hb))).trans he
    apply (mul_le_mul_of_nonneg_left (scaled_mono hh (by positivity)
      (mul_le_mul_of_nonneg_left hb pi_pos.le) hb') hQ.le).trans
    rw [upper]; split
    · apply (mul_le_mul_of_nonneg_left (scaled_sq hh _) hQ.le).trans
      apply le_trans _ (roundUp _ (show 0 < 2*t.den^2 by positivity))
      push_cast
      rw [show (Q:ℝ)*((π*b)^2/2) = (π^2*Q)*t.hi^2/(2*t.den^2) by unfold b; ring]
      gcongr; exact piSq.2
    · next hn =>
      have hp' : 0 < g.h.lo := Nat.pos_of_ne_zero (by simpa using hn)
      let x := g.h.lo*t.hi
      let d := g.h.den*t.den
      have hu := (trig (x := x) hd ((Nat.mul_le_mul_right _ H.hh.order).trans hT)).2
      apply (mul_le_mul_of_nonneg_left (scaled_anti (by positivity) H.hh.lo
        (mul_nonneg pi_pos.le (hs.trans hb)) hb') hQ.le).trans
      apply le_trans _ (roundUp (up x d*g.h.den^2) (pow_pos hp' 2))
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
      apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) (sq_nonneg _))
      rw [scaled,show π*(↑x/(d:ℝ)) = ((g.h.lo:ℝ)/g.h.den)*(π*b) by unfold x d b; push_cast; ring]
      exact le_of_eq (by field_simp)

theorem Domain.phase_bounds (H : g.Domain h l) (ht : t.Covers s) (j : ℕ) :
    encl (g.phase j t).lower (g.phase j t).upper (chord (π*s+KimKusner.phase g.p j)) := by
  have hp := H.hp
  rw [show π*s+KimKusner.phase g.p j = π*(s+2*j/g.p) by unfold KimKusner.phase; ring]
  apply Span.Covers.trig
  refine ⟨Nat.mul_pos ht.pos hp,?_,?_⟩ <;> simp only [phase] <;> push_cast
  all_goals rw [show (s+2*(j:ℝ)/g.p)*(t.den*g.p) = s*t.den*g.p+2*j*t.den by field_simp]
  · gcongr; exact ht.left
  · gcongr; exact ht.right

theorem Domain.wave_bounds (H : g.Domain h l) (ht : t.Covers s)
    (hT : g.h.hi*t.hi ≤ g.h.den*t.den) (j : ℕ) :
    encl (g.wave j t).lower (g.wave j t).upper (chord (l*(π*s)+mode g.p j)) := by
  let n := g.h.den*t.den
  let d := g.p*n
  let c := (2*g.p+2*(g.p/2)*j)*n
  let x := g.h.lo*g.k*t.lo
  let y := g.h.hi*g.k*t.hi
  let u := h*g.h.den*(g.k:ℝ)*(s*t.den)
  have hp := H.hp
  have hd : 0 < d := Nat.mul_pos hp (Nat.mul_pos H.hh.pos ht.pos)
  have hx : (x:ℝ) ≤ u := by
    unfold x u; push_cast
    have := H.pos; gcongr
    · exact H.hh.left
    · exact ht.left
  have hy : u ≤ (y:ℝ) := by
    unfold y u; push_cast; have := H.pos; have := ht.nonneg; gcongr
    · exact H.hh.right
    · exact ht.right
  have hc : y ≤ c := by
    unfold y c n
    rw [mul_right_comm, mul_comm _ g.k]
    apply Nat.mul_le_mul _ hT
    have := H.hk; omega
  have hx' : x ≤ c := (Nat.cast_le.mp (hx.trans hy)).trans hc
  let r := 2+2*((g.p/2:ℕ):ℝ)*j/g.p+l*s
  have hr : π*r = l*(π*s)+mode g.p j+2*π := by unfold r mode KimKusner.phase; ring
  have e : r*d = (c:ℝ) + (if g.neg then -u else u) := by
    unfold r c d n u; rw [H.hl,signed]; push_cast
    split <;> field_simp
  have hr' : (g.wave j t).Covers r := by
    rw [wave]; dsimp only; split
    · next hn =>
      rw [ite_eq_left hn] at e
      change Span.Covers ⟨c-y,c-x,d⟩ r
      refine ⟨hd,?_,?_⟩ <;> dsimp only <;> rw [e]
      · rw [Nat.cast_sub hc]; linarith
      · rw [Nat.cast_sub hx']; linarith
    · next hn =>
      rw [ite_eq_right hn] at e
      change Span.Covers ⟨c+x,c+y,d⟩ r
      refine ⟨hd,?_,?_⟩ <;> dsimp only <;> rw [e,Nat.cast_add] <;> linarith
  have := hr'.trig
  rwa [hr,chord,cos_add_two_pi] at this

end KimKusner.Exact.Box
