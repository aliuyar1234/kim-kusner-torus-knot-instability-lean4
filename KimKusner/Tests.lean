module

public import KimKusner.Sums
public import KimKusner.PanelBound
public import KimKusner.Certificate

/-! The two slope tests, latitude test and mixed test on a box of parameters. -/

@[expose] public noncomputable section
namespace KimKusner.Compute
open Real Set I

variable {p N i : ℕ} {X Y T B D : I} {h l b c : ℝ}

private def mesh (p N : ℕ) (X Y T : I) :=
  table p N (fun j i => cell p X Y (T*span i (i+1) N) j)

private theorem sector_test {f : Cell → I} {F : ℝ → ℝ → ℝ → ℝ}
    (hn : 0 < N) (hp : 0 < h) (hh : Holds X h) (hl : Holds Y l)
    (ht : Holds T (Grid.cut h/π)) (hd : Holds D (p*Grid.rest h*c))
    (hc : test (mesh p N X Y T) (pi*T/point N) D f)
    (hf : ∀ C u v w, Encloses C u v w l → Holds (f C) (F u v w)) : Grid.Test p h l c F := by
  have hr : 0 < Grid.cut h := lt_min (by positivity) (by positivity)
  have hw := (Holds.pi.mul ht).div (Holds.nat N)
  rw [mul_div_cancel₀ _ pi_pos.ne'] at hw
  unfold mesh at hc
  refine test_sound hn hr hw hd hc ?_
  intro j _ i _ z hz
  obtain ⟨hz',hf'⟩ := normalized hr hz
  apply hf
  apply encloses hp hz' hh hl
  exact (ht.mul hf').congr (by field_simp)

private lemma slope_right (hn : 0 < N) (hp : 0 < h) (hh : Holds X h) (hl : Holds Y l)
    (ht : Holds T (Grid.cut h/π)) (hb : Holds B b)
    (hc : test (mesh p N X Y T) (pi*T/point N) 0 (fun x => 0-slope B x)) :
    Grid.Right p h l b := by
  refine sector_test hn hp hh hl ht (by rw [mul_zero]; exact Holds.zero) hc ?_
  intro C u v w he
  exact (Holds.zero.sub (he hb).1).congr (zero_sub _)

private lemma latitude_test (hn : 0 < N) (hp : 0 < h) (hh : Holds X h) (hl : Holds Y l)
    (ht : Holds T (Grid.cut h/π)) (hd : Holds D (p*Grid.rest h)) (hb : Holds B b)
    (hc : checkQuad (mesh p N X Y T) (pi*T/point N) D X Y B) : Grid.Quad p h l b := by
  have ha := Holds.one.sub hb
  have hm := ha.add (hb.mul hh.sq)
  have hu := ((Holds.lit 4).mul hb).add ((Holds.lit 2).div (ha.mul (Holds.lit 64)))
  have he := hd.mul (((hm.mul hu).div ha.sq).add (hl.sq.div ha))
  refine sector_test hn hp hh hl ht he hc ?_
  intro C u v w hg
  exact (hg hb).2 hm hl.sq

private lemma strips {lo s n : ℕ} {f : I → Bool} {P : ℝ → Prop} (hc : strip lo s n f)
    (hf : ∀ {X b}, Holds X b → f X → P b) : Certificate.Strip (lo/1000) (s/1000) n P := by
  intro j hj b hb
  have h := List.all_eq_true.mp hc j (List.mem_range.mpr hj)
  refine hf (Holds.span ?_) h
  rcases hb with ⟨h₁,h₂⟩
  push_cast at *; constructor <;> linarith

private lemma milli (n : ℕ) : Holds (frac n 1000) (n/1000) := by
  simpa only [Nat.cast_ofNat] using Holds.frac n 1000

theorem standard_sound (hp : 0 < h) (hh : Holds X h)
    (ht : Holds T (Grid.cut h/π)) (hd : Holds D (p*Grid.rest h))
    (hc : standard p i X T D) : Certificate.Standard p i h := by
  let N := (T.hi*(if p = 3 then 1024 else 256)/Q).toNat + 1
  have hn : 0 < N := Nat.succ_pos _
  let l := h*(Certificate.k p i)/p
  let L := X*point (mode p i)/point p
  have hl : Holds L l := (hh.mul (Holds.point (mode p i))).div (Holds.nat p)
  have hb : Holds (frac 360 1000) (360/1000) := by simpa only [Nat.cast_ofNat] using milli 360
  have he : Holds (D/(1-frac 360 1000).sq) (p*Grid.rest h*(1/(1-360/1000)^2)) := by
    rw [← mul_div_assoc,mul_one]; exact hd.div (Holds.one.sub hb).sq
  unfold standard at hc; dsimp only at hc
  obtain ⟨hs,hq⟩ := Bool.and_eq_true _ _ |>.mp hc
  let xs := mesh p N X L T
  let w := pi*T/point N
  let upper := fun u => test xs w 0 (fun c => 0-slope (frac u 1000) c)
  let f := checkQuad xs w D X L
  change (if p = 3 then upper 460 && strip 360 2 50 f else upper 550 && strip 360 10 19 f) = true at hq
  have hv {Z : I} {x : ℝ} (hx : Holds Z x) := latitude_test (p := p) hn hp hh hl ht hd hx
  have hu (n : ℕ) := slope_right (p := p) hn hp hh hl ht (milli n)
  unfold Certificate.Standard; dsimp only
  refine ⟨sector_test hn hp hh hl ht he hs (fun _ _ _ _ hg => (hg hb).1),?_⟩
  split_ifs at hq ⊢
  · obtain ⟨hr,hw⟩ := Bool.and_eq_true _ _ |>.mp hq
    exact ⟨by simpa only [Nat.cast_ofNat] using hu 460 hr,
      by simpa only [Nat.cast_ofNat] using strips hw hv⟩
  · obtain ⟨hr,hw⟩ := Bool.and_eq_true _ _ |>.mp hq
    exact ⟨by simpa only [Nat.cast_ofNat] using hu 550 hr,
      by simpa only [Nat.cast_ofNat] using strips hw hv⟩

private theorem mixed_test (hb : Holds B b)
    (ht : test (table 1 32768 (fun _ i => C (span i (i+1) 32768))) (pi/32768) 0 (mixed B)) :
    Mixed.Test b := by
  have hw : Holds (pi/32768) (π/((32768:ℕ):ℝ)) := by
    rw [Nat.cast_ofNat]; exact Holds.pi.div (Holds.lit 32768)
  refine test_sound (by decide) pi_pos hw Holds.zero ht ?_
  intro _ _ i _ z hz
  have hy := (normalized pi_pos hz).2.C
  rw [mul_div_cancel₀ _ pi_pos.ne'] at hy
  exact hb.mixed hy

theorem exceptional_sound (hc : exceptional) : Certificate.Special := by
  have hp : 0 < (3:ℝ)/4 := by norm_num
  have hh : Holds (frac 3 4) (3/4) := by simpa only [Nat.cast_ofNat] using Holds.frac 3 4
  have hl : Holds (0-frac 2 4) (-2/4) := by
    simpa only [Nat.cast_ofNat,zero_sub,neg_div] using Holds.zero.sub (Holds.frac 2 4)
  have hs : π/(3/4) ≤ 8*π := by linarith [pi_pos]
  have ht : Holds (frac 4 3) (Grid.cut (3/4)/π) := by
    rw [Grid.cut,min_eq_left hs,show π/(3/4)/π = 4/3 by field_simp]
    simpa only [Nat.cast_ofNat] using Holds.frac 4 3
  have hb : Holds (frac 440 1000) (440/1000) := by simpa only [Nat.cast_ofNat] using milli 440
  have hu : Holds (frac 450 1000) (450/1000) := by simpa only [Nat.cast_ofNat] using milli 450
  unfold exceptional at hc
  simp only [Bool.and_eq_true] at hc
  refine ⟨sector_test (N := 1366) (by decide) hp hh hl ht ?_ hc.1.1 (fun _ _ _ _ hg => (hg hb).1),
    slope_right (N := 1366) (by decide) hp hh hl ht hu hc.1.2,?_⟩
  · simp only [Grid.rest,ite_eq_left hs,mul_zero,zero_mul]; exact Holds.zero
  · simpa only [Nat.cast_one,Nat.cast_ofNat] using strips hc.2 (fun hb => mixed_test hb)

end KimKusner.Compute
