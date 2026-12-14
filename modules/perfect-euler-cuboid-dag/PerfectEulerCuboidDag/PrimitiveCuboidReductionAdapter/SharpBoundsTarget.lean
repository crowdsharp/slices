import PerfectEulerCuboidDag.Specs
import Mathlib.Algebra.Ring.Nat

open scoped Classical

namespace PerfectEulerCuboidDag.PrimitiveCuboidReductionAdapter


private lemma square_dvd {k x : ℕ} (h : k∣x) : k^2∣x^2 := by
  obtain ⟨y,rfl⟩ := h
  rw [Nat.mul_pow]
  exact Nat.dvd_mul_right _ _

private lemma divide_diagonal {k x y z d : ℕ} (hk : 0<k)
    (hx : k∣x) (hy : k∣y) (hz : k∣z) (he : x^2+y^2+z^2=d^2) :
    (x/k)^2+(y/k)^2+(z/k)^2=(d/k)^2 := by
  have hd : k∣d := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (he ▸ Nat.dvd_add (Nat.dvd_add (square_dvd hx) (square_dvd hy)) (square_dvd hz))
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) hk)
  simp only [Nat.mul_add, ← Nat.mul_pow,Nat.mul_div_cancel' hx,Nat.mul_div_cancel' hy,
    Nat.mul_div_cancel' hz,Nat.mul_div_cancel' hd]
  exact he

theorem primitive_cuboid_reduction_ok : PerfectEulerCuboidDag.Specs.PrimitiveCuboidReductionAdapterSpec := by

  rintro ⟨a,b,c,ha,hb,hc,⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩,⟨g,hg⟩⟩
  let k := Nat.gcd (Nat.gcd a b) c
  have hkAB : k ∣ Nat.gcd a b := Nat.gcd_dvd_left _ _
  have hkA : k ∣ a := hkAB.trans (Nat.gcd_dvd_left _ _)
  have hkB : k ∣ b := hkAB.trans (Nat.gcd_dvd_right _ _)
  have hkC : k ∣ c := Nat.gcd_dvd_right _ _
  have hkp : 0 < k := Nat.pos_of_dvd_of_pos hkA ha
  have pos (x : ℕ) (hx : 1 ≤ x) (h : k∣x) : 1 ≤ x/k :=
    Nat.div_pos (Nat.le_of_dvd hx h) hkp
  have haR := Nat.mul_div_cancel' hkA
  have hbR := Nat.mul_div_cancel' hkB
  have hcR := Nat.mul_div_cancel' hkC
  refine ⟨a/k,b/k,c/k,⟨pos a ha hkA,pos b hb hkB,pos c hc hkC,?_,?_,?_,?_⟩,?_⟩
  · refine ⟨d/k,?_⟩
    simpa using divide_diagonal hkp hkA hkB (Nat.dvd_zero k) (show a^2+b^2+0^2=d^2 by simpa using hd)
  · refine ⟨e/k,?_⟩
    simpa using divide_diagonal hkp hkA hkC (Nat.dvd_zero k) (show a^2+c^2+0^2=e^2 by simpa using he)
  · refine ⟨f/k,?_⟩
    simpa using divide_diagonal hkp hkB hkC (Nat.dvd_zero k) (show b^2+c^2+0^2=f^2 by simpa using hf)
  · exact ⟨g/k,divide_diagonal hkp hkA hkB hkC hg⟩
  · apply Nat.eq_of_mul_eq_mul_left hkp
    rw [← Nat.gcd_mul_left,← Nat.gcd_mul_left,haR,hbR,hcR,Nat.mul_one]


end PerfectEulerCuboidDag.PrimitiveCuboidReductionAdapter
