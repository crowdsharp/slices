/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23SophieGermainFirstCaseFltBound (p0 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23SophieGermainFirstCaseFltBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under so/b23-sophie-germain-first-case-flt/ (exclude .lake/) -/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.FLT.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/- @donor: odd-prime-fermat-factor-extraction | Extract coprime odd powers from the pair sums of a primitive first-case Fermat triple. -/
section CrowdSharpDonor
namespace CrowdSharpGermain

def sumQuotient (n : ℕ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, x ^ i * (-y) ^ (n - 1 - i)

theorem sumQuotient_mul {n : ℕ} (hn : Odd n) (x y : ℤ) :
    sumQuotient n x y * (x + y) = x ^ n + y ^ n := by
  simpa [sumQuotient, sub_neg_eq_add, hn.neg_pow] using geom_sum₂_mul x (-y) n

theorem sumQuotient_at_opposite (n q : ℕ) (x y : ℤ)
    (h : (x : ZMod q) = -(y : ZMod q)) :
    (sumQuotient n x y : ZMod q) = (n : ZMod q) * (-(y : ZMod q)) ^ (n - 1) := by
  simp only [sumQuotient, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, h, ← pow_add]
  have hsum : (∑ i ∈ Finset.range n, (-(y : ZMod q)) ^ (i + (n - 1 - i))) =
      ∑ _i ∈ Finset.range n, (-(y : ZMod q)) ^ (n - 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show i + (n - 1 - i) = n - 1 by omega]
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem oddPowerOfAssociated {n : ℕ} (hn : Odd n) {v : ℤ}
    (h : ∃ t : ℤ, Associated (t ^ n) v) : ∃ t : ℤ, t ^ n = v := by
  obtain ⟨t, u, hu⟩ := h
  rcases Int.isUnit_eq_one_or u.isUnit with hp | hp
  · exact ⟨t, by simpa [hp] using hu⟩
  · exact ⟨-t, by simpa [hp, hn.neg_pow] using hu⟩

theorem pairPowers {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) (x y z : ℤ)
    (hc : IsCoprime x y) (hz : ¬ (p : ℤ) ∣ z)
    (hxyz : x ^ p + y ^ p + z ^ p = 0) :
    (∃ t : ℤ, t ^ p = x+y) ∧ (∃ t : ℤ, t ^ p = sumQuotient p x y) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpsum : ¬ (p : ℤ) ∣ x+y := by
    intro hd
    apply hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
    have h₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x+y) p).2 hd
    have h₁ := congrArg (fun a : ℤ => (a : ZMod p)) hxyz
    push_cast at h₀ h₁
    simpa only [ZMod.pow_card, h₀, zero_add] using h₁
  have hcP : IsCoprime (x+y) (p : ℤ) :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpsum).symm
  have hcY : IsCoprime (x+y) (-y) := by simpa using (hc.add_mul_left_left (1 : ℤ)).neg_right
  have hc' : IsCoprime (x+y) ((p : ℤ) * (-y) ^ (p-1)) := hcP.mul_right hcY.pow_right
  let d := (x+y).natAbs
  have hd : (d : ℤ) ∣ x+y := Int.natAbs_dvd.mpr dvd_rfl
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).2 hd
  push_cast at hcast
  have hopp : (x : ZMod d) = -(y : ZMod d) := eq_neg_of_add_eq_zero_left hcast
  have hdif : (x+y) ∣ sumQuotient p x y - (p : ℤ) * (-y) ^ (p-1) := by
    apply Int.natAbs_dvd.mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).1
    push_cast
    rw [sumQuotient_at_opposite p d x y hopp, sub_self]
  obtain ⟨A,B,hAB⟩ := hc'
  obtain ⟨w,hw⟩ := hdif
  have hcop : IsCoprime (x+y) (sumQuotient p x y) := by
    refine ⟨A-B*w,B,?_⟩
    linear_combination hAB + B*hw
  have hm : (x+y) * sumQuotient p x y = (-z)^p := by
    rw [mul_comm, sumQuotient_mul hodd, hodd.neg_pow]
    exact eq_neg_of_add_eq_zero_left hxyz
  have hm' : sumQuotient p x y * (x+y) = (-z)^p := by rw [mul_comm]; exact hm
  exact ⟨oddPowerOfAssociated hodd (exists_associated_pow_of_mul_eq_pow' hcop hm),
    oddPowerOfAssociated hodd (exists_associated_pow_of_mul_eq_pow' hcop.symm hm')⟩

example : sumQuotient 3 2 1 * (2 + 1) = (2 : ℤ)^3 + 1^3 :=
  sumQuotient_mul (by decide) 2 1

end CrowdSharpGermain
end CrowdSharpDonor
/- @end_donor -/

namespace CrowdSharpGermain

private theorem powerSign {p : ℕ} [Fact (Nat.Prime (2*p+1))]
    {u : ZMod (2*p+1)} (hu : u ≠ 0) : u^p = 1 ∨ u^p = -1 := by
  apply sq_eq_one_iff.mp
  rw [← pow_mul, show p*2 = 2*p+1-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hu

private theorem smallCastNonzero {q n : ℕ} (hn : 0 < n) (hq : n < q) :
    (n : ZMod q) ≠ 0 := by
  intro hz
  have h := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hq, ZMod.val_zero] at h
  omega

private theorem someZero {p : ℕ} [Fact (Nat.Prime (2*p+1))] (hp : 3 ≤ p)
    (X Y Z : ZMod (2*p+1)) (h : X^p + Y^p + Z^p = 0) :
    X = 0 ∨ Y = 0 ∨ Z = 0 := by
  by_contra! hf
  have h3 : (3 : ZMod (2*p+1)) ≠ 0 := smallCastNonzero (n := 3) (by decide) (by omega)
  rcases powerSign hf.1 with hx | hx <;>
    rcases powerSign hf.2.1 with hy | hy <;>
    rcases powerSign hf.2.2 with hz | hz <;> rw [hx,hy,hz] at h <;>
    first | exact h3 (by linear_combination h) | exact h3 (by linear_combination -h)
          | exact one_ne_zero (by linear_combination h) | exact one_ne_zero (by linear_combination -h)

private theorem noZeroThird {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    [Fact (Nat.Prime (2*p+1))] (h3 : 3 ≤ p)
    (x y z : ℤ) (hcop : IsCoprime x y) (hnd : ¬ (p : ℤ) ∣ z)
    (h : x^p + y^p + z^p = 0) (hz : (z : ZMod (2*p+1)) = 0)
    (hXZ : ∃ u : ℤ, u^p = x+z) (hYZ : ∃ u : ℤ, u^p = y+z) : False := by
  let X : ZMod (2*p+1) := x
  let Y : ZMod (2*p+1) := y
  have hsum : X^p+Y^p = 0 := by
    have hh := congrArg (fun k : ℤ => (k : ZMod (2*p+1))) h
    push_cast at hh
    change X^p+Y^p+(z : ZMod (2*p+1))^p = 0 at hh
    simpa [hz, zero_pow hp.ne_zero] using hh
  have hcop' := hcop
  obtain ⟨a,b,hab⟩ := hcop'
  have hBez : (a : ZMod (2*p+1))*X + (b : ZMod (2*p+1))*Y = 1 := by
    have hh := congrArg (fun k : ℤ => (k : ZMod (2*p+1))) hab
    push_cast at hh
    exact hh
  have hx : X ≠ 0 := by
    intro hx
    have hy0 : Y^p = 0 := by simpa [hx, zero_pow hp.ne_zero] using hsum
    have hy : Y = 0 := by by_contra hn; exact (pow_ne_zero p hn) hy0
    simp [hx,hy] at hBez
  have hy : Y ≠ 0 := by
    intro hy
    exact (pow_ne_zero p hx) (by simpa [hy, zero_pow hp.ne_zero] using hsum)
  obtain ⟨U,hU⟩ := hXZ
  obtain ⟨V,hV⟩ := hYZ
  have hX : (U : ZMod (2*p+1))^p = X := by
    have hh := congrArg (fun k : ℤ => (k : ZMod (2*p+1))) hU
    push_cast at hh
    simpa [X,hz] using hh
  have hY : (V : ZMod (2*p+1))^p = Y := by
    have hh := congrArg (fun k : ℤ => (k : ZMod (2*p+1))) hV
    push_cast at hh
    simpa [Y,hz] using hh
  have hXsign : X = 1 ∨ X = -1 := by
    rw [← hX]
    exact powerSign (fun hu => hx (by rw [← hX,hu,zero_pow hp.ne_zero]))
  have hYsign : Y = 1 ∨ Y = -1 := by
    rw [← hY]
    exact powerSign (fun hv => hy (by rw [← hY,hv,zero_pow hp.ne_zero]))
  have hxPow : X^p = X := by rcases hXsign with e | e <;> simp [e,hodd.neg_pow]
  have hyPow : Y^p = Y := by rcases hYsign with e | e <;> simp [e,hodd.neg_pow]
  rw [hxPow,hyPow] at hsum
  have hop : X = -Y := eq_neg_of_add_eq_zero_left hsum
  have heven : Even (p-1) := by
    obtain ⟨k,hk⟩ := hodd
    exact ⟨k,by omega⟩
  obtain ⟨W,hW⟩ := (pairPowers hp hodd x y z hcop hnd h).2
  have hD := sumQuotient_at_opposite p (2*p+1) x y hop
  have hWD : (W : ZMod (2*p+1))^p = (sumQuotient p x y : ZMod (2*p+1)) := by
    have hh := congrArg (fun k : ℤ => (k : ZMod (2*p+1))) hW
    push_cast at hh
    exact hh
  have hWp : (W : ZMod (2*p+1))^p = (p : ZMod (2*p+1)) := by
    rw [hWD,hD]
    change (p : ZMod (2*p+1)) * (-Y)^(p-1) = _
    rcases hYsign with eY | eY <;> simp [eY,heven.neg_pow]
  have hp0 : (p : ZMod (2*p+1)) ≠ 0 := smallCastNonzero hp.pos (by omega)
  have hW0 : (W : ZMod (2*p+1)) ≠ 0 := by
    intro e
    exact hp0 (by rw [← hWp,e,zero_pow hp.ne_zero])
  have hp1 : ((p-1 : ℕ) : ZMod (2*p+1)) ≠ 0 := smallCastNonzero (by omega) (by omega)
  have hpp : ((p+1 : ℕ) : ZMod (2*p+1)) ≠ 0 := smallCastNonzero (by omega) (by omega)
  rcases powerSign hW0 with he | he
  · apply hp1
    rw [Nat.cast_sub (by omega), Nat.cast_one, ← hWp, he, sub_self]
  · apply hpp
    rw [Nat.cast_add, Nat.cast_one, ← hWp, he, neg_add_cancel]

private theorem primitiveImpossible {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hq : Nat.Prime (2*p+1)) (h3 : 3 ≤ p) (x y z : ℤ)
    (hgcd : ({x,y,z} : Finset ℤ).gcd id = 1) (hnd : ¬ (p : ℤ) ∣ x*y*z)
    (h : x^p+y^p+z^p = 0) : False := by
  let _ : Fact (Nat.Prime (2*p+1)) := ⟨hq⟩
  have hrot₁ : y^p+z^p+x^p = 0 := by linear_combination h
  have hrot₂ : z^p+x^p+y^p = 0 := by linear_combination h
  have hcXY := isCoprime_of_gcd_eq_one_of_FLT hgcd h
  have eYZ : ({y,z,x} : Finset ℤ) = {x,y,z} := by
    ext v
    simp [or_comm, or_left_comm]
  have eZX : ({z,x,y} : Finset ℤ) = {x,y,z} := by
    ext v
    simp [or_comm, or_left_comm]
  have hcYZ := isCoprime_of_gcd_eq_one_of_FLT (eYZ.symm ▸ hgcd) hrot₁
  have hcZX := isCoprime_of_gcd_eq_one_of_FLT (eZX.symm ▸ hgcd) hrot₂
  have hnX : ¬ (p : ℤ) ∣ x := fun ha => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha y) z)
  have hnY : ¬ (p : ℤ) ∣ y := fun ha => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha x) z)
  have hnZ : ¬ (p : ℤ) ∣ z := fun ha => hnd (dvd_mul_of_dvd_right ha (x*y))
  have hXY := (pairPowers hp hodd x y z hcXY hnZ h).1
  have hYZ := (pairPowers hp hodd y z x hcYZ hnX hrot₁).1
  have hZX := (pairPowers hp hodd z x y hcZX hnY hrot₂).1
  have hmod := congrArg (fun k : ℤ => (k : ZMod (2*p+1))) h
  push_cast at hmod
  rcases someZero h3 _ _ _ hmod with hX | hY | hZ
  · exact noZeroThird hp hodd h3 y z x hcYZ hnX hrot₁ hX (add_comm x y ▸ hXY) hZX
  · exact noZeroThird hp hodd h3 z x y hcZX hnY hrot₂ hY (add_comm y z ▸ hYZ) hXY
  · exact noZeroThird hp hodd h3 x y z hcXY hnZ h hZ (add_comm z x ▸ hZX) hYZ

theorem firstCase {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hq : Nat.Prime (2*p+1)) (h3 : 3 ≤ p) (x y z : ℤ)
    (hnd : ¬ (p : ℤ) ∣ x*y*z) (h : x^p+y^p+z^p = 0) : False := by
  let s : Finset ℤ := {x,y,z}
  let d : ℤ := s.gcd id
  obtain ⟨a,ha⟩ : d ∣ x := Finset.gcd_dvd (by simp [s])
  obtain ⟨b,hb⟩ : d ∣ y := Finset.gcd_dvd (by simp [s])
  obtain ⟨c,hc⟩ : d ∣ z := Finset.gcd_dvd (by simp [s])
  have hd : d ≠ 0 := by
    intro h0
    exact hnd (by simp [ha,h0])
  have hprod : x*y*z = d^3*(a*b*c) := by rw [ha,hb,hc]; ring
  have habc : ¬ (p : ℤ) ∣ a*b*c := fun hh => hnd (hprod ▸ dvd_mul_of_dvd_right hh (d^3))
  have hg : ({a,b,c} : Finset ℤ).gcd id = 1 := by
    rw [← Finset.normalize_gcd, normalize_eq_one]
    apply isUnit_of_associated_mul _ hd
    have him : ({a,b,c} : Finset ℤ).image (d * ·) = s := by simp [s,ha,hb,hc]
    have hscale := (Finset.gcd_mul_left' (s := ({a,b,c} : Finset ℤ)) (f := id) d)
    rw [Finset.gcd_eq_gcd_image] at hscale
    simp only [id_eq] at hscale
    rw [him] at hscale
    exact hscale.symm
  have eq : a^p + b^p + c^p = 0 := by
    have hc' : d^p * (a^p + b^p + c^p) = 0 := by
      simpa only [ha,hb,hc,mul_pow,← mul_add] using h
    exact (mul_eq_zero.mp hc').resolve_left (pow_ne_zero p hd)
  exact primitiveImpossible hp hodd hq h3 a b c hg habc eq

end CrowdSharpGermain


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Sophie Germain's 1823 theorem on Case I of Fermat's Last Theorem.
    For every odd prime `p ≥ p₀` (exact `p₀ = 3`) such that `2p + 1` is also prime,
    there are no integers `x, y, z` with `p ∤ x*y*z` and `x^p + y^p = z^p`. -/
def B23SophieGermainFirstCaseFltBound (p0 : ℝ) : Prop :=
  ∀ p : ℕ, p0 ≤ (p : ℝ) → Nat.Prime p → Odd p → Nat.Prime (2 * p + 1) →
    ∀ x y z : ℤ, ¬ ((p : ℤ) ∣ x * y * z) → x ^ p + y ^ p ≠ z ^ p

theorem target_bound : B23SophieGermainFirstCaseFltBound 3 := by
  intro p hP hp ho hq x y z hnd he
  have h3 : 3 ≤ p := by exact_mod_cast hP
  apply CrowdSharpGermain.firstCase hp ho hq h3 x y (-z)
  · intro hd
    exact hnd (dvd_neg.mp (by simpa [mul_neg] using hd))
  · rw [ho.neg_pow, he, add_neg_cancel]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
