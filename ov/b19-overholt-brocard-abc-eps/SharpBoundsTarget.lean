import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Overholt's (1993) theorem linking weak `abc` to Brocard's problem
    `n! + 1 = m²`: assuming `c ≤ K * rad(abc)^(1 / θ)` (weak abc with `θ > 1/2`), there are only
    finitely many integer solutions `(n, m)` to `n! + 1 = m²` (Overholt proved `θ = 1/2`). -/
def B19OverholtBrocardAbcEpsBound (θ : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ,
    1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
      ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ≥ K * (c : ℝ) ^ (θ + ε)) →
  ∃ N0 : ℕ, ∀ n m : ℕ, N0 < n → Nat.factorial n + 1 ≠ m ^ 2

end SharpBounds
namespace SharpBounds
private def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p
private theorem rad_factorial (n : ℕ) : rad n.factorial ≤ 4^n := by
  apply le_trans _ (primorial_le_four_pow n)
  unfold rad primorial
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := pr.dvd_factorial.mp dv; omega),pr⟩
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2.one_le
private theorem brown_rad (n m : ℕ) (he : n.factorial+1=m^2) : rad (n.factorial*m^2) ≤ 4^n*m := by
  have hm : 0<m := by
    by_contra! hh
    have hz : m=0 := by omega
    rw [hz] at he
    omega
  have hc : Nat.Coprime n.factorial (m^2) := by rw [← he]; simp
  have h := Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul (f:=fun p:ℕ => p) n.factorial (m^2)
  simp only [hc.gcd_eq_one,Nat.primeFactors_one,Finset.prod_empty,one_mul,Nat.primeFactors_pow m (by decide : 2≠0)] at h
  unfold rad
  rw [h]
  exact Nat.mul_le_mul (rad_factorial n) (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
theorem target_bound : B19OverholtBrocardAbcEpsBound (1/2) := by
  intro habc
  obtain ⟨K,hK,H⟩ := habc (1/4) (by norm_num)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (FloorSemiring.eventually_mul_pow_lt_factorial_sub ((K^4)⁻¹) (256:ℝ) 0)
  refine ⟨N,?_⟩
  intro n m hn he
  have hm : 0<m := by
    by_contra! hh
    have hz : m=0 := by omega
    rw [hz] at he
    omega
  have H' := H 1 n.factorial (m^2) (by decide) n.factorial_pos (by omega) (by simp)
  have R : K * ((m:ℝ)^2) ^ (3/4:ℝ) ≤ (4:ℝ)^n*m := by
    have hh : K * ((m:ℝ)^2) ^ (3/4:ℝ) ≤ (rad (n.factorial*m^2):ℝ) := by
      norm_num [rad,show (1/2:ℝ)+1/4=3/4 by norm_num] at H' ⊢
      exact H'
    exact hh.trans (by exact_mod_cast brown_rad n m he)
  have Z := pow_le_pow_left₀ (by positivity) R 4
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (sq_nonneg (m:ℝ))] at Z
  norm_num at Z
  have A : K^4*(m:ℝ)^2 ≤ (256:ℝ)^n := by
    apply le_of_mul_le_mul_right (a:=(m:ℝ)^4) _ (by positivity)
    calc K^4*(m:ℝ)^2*(m:ℝ)^4 = K^4*((m:ℝ)^2)^3 := by ring
      _ ≤ ((4:ℝ)^n)^4*(m:ℝ)^4 := by convert Z using 1 <;> ring
      _ = _ := by rw [← pow_mul, Nat.mul_comm n, pow_mul]; norm_num
  have G : (256:ℝ)^n < (n.factorial:ℝ)*K^4 := by
    have hg := hN n hn.le
    simpa only [Nat.sub_zero,← div_eq_inv_mul,div_lt_iff₀ (by positivity : 0<K^4)] using hg
  have E : (n.factorial:ℝ)+1=(m:ℝ)^2 := by exact_mod_cast he
  nlinarith [pow_pos hK 4]
end SharpBounds
#print axioms SharpBounds.target_bound
