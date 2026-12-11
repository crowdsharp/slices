/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23ErdosStrausMordellMod840Bound (K : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23ErdosStrausMordellMod840Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b23-erdos-straus-mordell-mod840/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- @donor: erdos-straus-mordell-mod840 | Divisibility identities covering the 834 nonexceptional classes modulo 840. -/
section CrowdSharpDonor
namespace CrowdSharpEgyptianFractions

abbrev HasFour (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

theorem ofCleared {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : 4*x*y*z = n*(x*y + x*z + y*z)) : HasFour n := by
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  have he' : (4 : ℚ)*x*y*z = n*((x : ℚ)*y+x*z+y*z) := by exact_mod_cast he
  field_simp [hn',hx',hy',hz']
  linear_combination he'

theorem mod24 (n : ℕ) (hn : 2 ≤ n) (hm : n % 24 ≠ 1) : HasFour n := by
  by_cases h₂ : n % 2 = 0
  · obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 2*k from ⟨n/2, by omega⟩
    exact ofCleared (by omega) (by omega : 0 < k) (by omega : 0 < 2*k)
      (by omega : 0 < 2*k) (by ring)
  by_cases h₃ : n % 3 = 0
  · obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 3*k from ⟨n/3, by omega⟩
    exact ofCleared (by omega) (by omega : 0 < k) (by omega : 0 < 6*k)
      (by omega : 0 < 6*k) (by ring)
  by_cases h₃' : n % 3 = 2
  · obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 3*k+2 from ⟨n/3, by omega⟩
    exact ofCleared (by positivity) (by positivity : 0 < k+1) (by positivity : 0 < 3*k+2)
      (by positivity : 0 < (3*k+2)*(k+1)) (by ring)
  by_cases h₄ : n % 4 = 3
  · obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 4*k+3 from ⟨n/4, by omega⟩
    exact ofCleared (by positivity) (by positivity : 0 < k+1)
      (by positivity : 0 < 2*(4*k+3)*(k+1))
      (by positivity : 0 < 2*(4*k+3)*(k+1)) (by ring)
  have h₈ : n % 8 = 5 := by omega
  obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 8*k+5 from ⟨n/8, by omega⟩
  exact ofCleared (by positivity) (by positivity : 0 < 2*k+2)
    (by positivity : 0 < (8*k+5)*(k+1))
    (by positivity : 0 < (8*k+5)*(2*k+2)) (by ring)

example : HasFour 13 := mod24 13 (by decide) (by decide)


theorem ofDivisors {n a x d e : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hd : 0 < d) (he : 0 < e) (hxa : 4*x = n+a) (hde : d+e = 4*a)
    (hD : d ∣ n*(n+a)) (hE : e ∣ n*(n+a)) : HasFour n := by
  obtain ⟨y, hy⟩ := hD
  obtain ⟨z, hz⟩ := hE
  have hya : 0 < y := by
    by_contra! h
    have h0 : y = 0 := by omega
    have hpos : 0 < n*(n+a) := by positivity
    simp [h0] at hy
    omega
  have hza : 0 < z := by
    by_contra! h
    have h0 : z = 0 := by omega
    have hpos : 0 < n*(n+a) := by positivity
    simp [h0] at hz
    omega
  refine ⟨x,y,z,hx,hya,hza,?_⟩
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : (0 : ℚ) < (n : ℚ) + a := by positivity
  have hxa' : 4*(x : ℚ) = (n : ℚ)+a := by exact_mod_cast hxa
  have hde' : (d : ℚ)+e = 4*(a : ℚ) := by exact_mod_cast hde
  have hy' : (n : ℚ)*((n : ℚ)+a) = (d : ℚ)*y := by exact_mod_cast hy
  have hz' : (n : ℚ)*((n : ℚ)+a) = (e : ℚ)*z := by exact_mod_cast hz
  have hX : (x : ℚ) = ((n : ℚ)+a)/4 := by
    apply (eq_div_iff (by norm_num : (4 : ℚ) ≠ 0)).2
    simpa [mul_comm] using hxa'
  have hY : (y : ℚ) = (n : ℚ)*((n : ℚ)+a)/d := by
    apply (eq_div_iff hdq).2
    simpa [mul_comm] using hy'.symm
  have hZ : (z : ℚ) = (n : ℚ)*((n : ℚ)+a)/e := by
    apply (eq_div_iff heq).2
    simpa [mul_comm] using hz'.symm
  rw [hX, hY, hZ]
  simp only [one_div_div, one_mul]
  rw [add_assoc, ← add_div, hde']
  field_simp [hq, ha.ne'] <;> ring

private theorem liftDivisor (m r a d k : ℕ)
    (hm : d ∣ m) (hr : d ∣ r*(r+a)) : d ∣ (m*k+r)*(m*k+r+a) := by
  have h : (m*k+r)*(m*k+r+a) = m*(k*(m*k+2*r+a)) + r*(r+a) := by ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hm _) hr

private def Fits (r a d e : ℕ) : Prop := d ∣ r*(r+a) ∧ e ∣ r*(r+a)

private instance (r a d e : ℕ) : Decidable (Fits r a d e) := by
  unfold Fits
  infer_instance

def mordellBad : Finset ℕ := {1,121,169,289,361,529}

private theorem cover (i : Fin 35) :
    let r := 24*i.val+1
    r ∈ mordellBad ∨ Fits r 3 2 10 ∨ Fits r 7 8 20 ∨ Fits r 11 2 42 ∨
      Fits r 15 4 56 ∨ Fits r 23 8 84 := by
  have checked : ∀ j : Fin 35,
      let r := 24*j.val+1
      r ∈ mordellBad ∨ Fits r 3 2 10 ∨ Fits r 7 8 20 ∨ Fits r 11 2 42 ∨
        Fits r 15 4 56 ∨ Fits r 23 8 84 := by decide +kernel
  exact checked i

theorem mod840 (n : ℕ) (hn : 2 ≤ n) (hm : n % 840 ∉ mordellBad) : HasFour n := by
  by_cases h24 : n % 24 = 1
  · let r := n % 840
    let k := n / 840
    have hr : r = 24*(r/24)+1 := by dsimp [r]; omega
    have hi : r/24 < 35 := by dsimp [r]; omega
    have hn' : n = 840*k+r := by dsimp [k,r]; omega
    have hc := cover ⟨r/24, hi⟩
    change (24*(r/24)+1) ∈ mordellBad ∨ Fits (24*(r/24)+1) 3 2 10 ∨
      Fits (24*(r/24)+1) 7 8 20 ∨ Fits (24*(r/24)+1) 11 2 42 ∨
      Fits (24*(r/24)+1) 15 4 56 ∨ Fits (24*(r/24)+1) 23 8 84 at hc
    rw [← hr] at hc
    have lift (a d e : ℕ) (h : Fits r a d e) (ha : a % 4 = 3)
        (hd : 0 < d) (he : 0 < e) (hde : d+e = 4*a)
        (hD : d ∣ 840) (hE : e ∣ 840) : HasFour n := by
      have hpos : 0 < (n+a)/4 := by omega
      apply ofDivisors (by omega) hpos hd he (by omega) hde
      · rw [hn']; exact liftDivisor 840 r a d k hD h.1
      · rw [hn']; exact liftDivisor 840 r a e k hE h.2
    rcases hc with h | h | h | h | h | h
    · exact (hm h).elim
    · exact lift 3 2 10 h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact lift 7 8 20 h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact lift 11 2 42 h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact lift 15 4 56 h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact lift 23 8 84 h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact mod24 n hn h24

example : HasFour 73 := mod840 73 (by decide) (by decide)

end CrowdSharpEgyptianFractions
end CrowdSharpDonor
/- @end_donor -/

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Mordell's (1967) mod-840 Erdős–Straus closure — every `n ≥ 2`
    not congruent to `{1, 121, 169, 289, 361, 529} mod 840` satisfies `4/n = 1/x + 1/y + 1/z` (`K = 6`). -/
noncomputable def B23ErdosStrausMordellMod840Bound (K : ℝ) : Prop :=
  ∃ R : Finset ℕ, (∀ r ∈ R, r < 840) ∧ (R.card : ℝ) ≤ K ∧
    ∀ n : ℕ, 2 ≤ n → n % 840 ∉ R →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

theorem target_bound : B23ErdosStrausMordellMod840Bound 6 := by
  let R := CrowdSharpEgyptianFractions.mordellBad
  have hl : ∀ r ∈ R, r < 840 := by
    intro r hr
    simp [R, CrowdSharpEgyptianFractions.mordellBad] at hr
    omega
  have hc : R.card = 6 := by decide
  exact ⟨R, hl, by rw [hc]; norm_num, CrowdSharpEgyptianFractions.mod840⟩

end SharpBounds

#print axioms SharpBounds.target_bound
