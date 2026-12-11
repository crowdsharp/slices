import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Classical

namespace SharpBounds

/-- Elementary Union-Bound Sieve Capacity: Covered Fraction of [1, N] by One Class Mod Each Prime in (y, z] ≤ ∑ 1/p + π(z)/N (`#{1 <= m <= N : exists p in S, m == a_p (mod p)} <= N * (sum_{p in S} 1/p) + C * |S|  (exact C = 1)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (N : ℕ) (S : Finset ℕ) (a : ℕ → ℕ), (∀ p ∈ S, 1 ≤ p) → (((Finset.Icc 1 N).filter (fun m => ∃ p ∈ S, m % p = a p % p)).card : ℝ) ≤ (N : ℝ) * (S.sum (fun p => (1 : ℝ) / (p : ℝ))) + C * (S.card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem residueClass_card_le (N p r : ℕ) (hp : 0 < p) :
    ((((Finset.Icc 1 N).filter (fun m => m % p = r)).card : ℕ) : ℝ) ≤ (N : ℝ) / p + 1 := by
  let T := (Finset.Icc 1 N).filter (fun m => m % p = r)
  have hnat : T.card ≤ N/p+1 := by
    rw [← Finset.card_range (N/p+1)]
    apply Finset.card_le_card_of_injOn (fun m : ℕ => m/p)
    · intro m hm
      have hmN := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).1).2
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmN)))
    · intro m hm k hk he
      change m / p = k / p at he
      have hmr := (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2
      have hkr := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
      calc
        m = m%p+p*(m/p) := (Nat.mod_add_div m p).symm
        _ = k%p+p*(k/p) := by rw [hmr,hkr,he]
        _ = k := Nat.mod_add_div k p
  have hc : (T.card : ℝ) ≤ (N/p : ℕ) + 1 := by exact_mod_cast hnat
  exact hc.trans (add_le_add_left Nat.cast_div_le _)

theorem target_bound : target_pred (1 : ℝ) := by
  classical
  refine ⟨by norm_num,?_⟩
  intro N S a hp
  let R (p : ℕ) := (Finset.Icc 1 N).filter (fun m => m%p=a p%p)
  have he : (Finset.Icc 1 N).filter (fun m => ∃ p ∈ S, m%p=a p%p) = S.biUnion R := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_biUnion,R]
    constructor
    · rintro ⟨hm,p,hp,hr⟩
      exact ⟨p,hp,hm,hr⟩
    · rintro ⟨p,hp,hm,hr⟩
      exact ⟨hm,p,hp,hr⟩
  rw [he]
  calc
    ((S.biUnion R).card : ℝ) ≤ ∑ p ∈ S, ((R p).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.card_biUnion_le (s := S) (t := R))
    _ ≤ ∑ p ∈ S, ((N : ℝ) / p + 1) := Finset.sum_le_sum fun p h =>
      residueClass_card_le N p (a p%p) (hp p h)
    _ = (N : ℝ) * (S.sum (fun p => (1 : ℝ) / (p : ℝ))) + 1 * (S.card : ℝ) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
        mul_one,one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      rw [div_eq_mul_inv, div_eq_mul_inv,one_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
