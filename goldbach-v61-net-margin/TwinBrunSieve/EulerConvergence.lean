import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp

namespace TwinBrunSieve
open scoped BigOperators
open Finset

theorem finite_euler_product_le_exp {f B : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hB : ∀ n, 0 ≤ B n) (hsB : Summable B)
    (hloc : ∀ p, p.Prime → (∑' k : ℕ, f (p^k)) ≤ 1+B p) (S : Finset ℕ) :
    (∏ p ∈ S with p.Prime, ∑' k : ℕ, f (p^k)) ≤ Real.exp (∑' n, B n) := by
  calc
    (∏ p ∈ S with p.Prime, ∑' k : ℕ, f (p^k)) ≤
        ∏ p ∈ S with p.Prime, Real.exp (B p) := by
      apply Finset.prod_le_prod
      · intro p hp; exact tsum_nonneg (fun k => hf (p^k))
      · intro p hp
        exact (hloc p (Finset.mem_filter.mp hp).2).trans
          (by simpa [add_comm] using Real.add_one_le_exp (B p))
    _ = Real.exp (∑ p ∈ S with p.Prime, B p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' n, B n) := Real.exp_le_exp.mpr
      (hsB.sum_le_tsum _ (fun n _ => hB n))

/-- A converse Euler-product criterion proved through bounded finite sums.
Only the local series and a summable majorant are assumed. -/
theorem nonnegative_multiplicative_summable {f B : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hf0 : f 0=0) (hf1 : f 1=1)
    (hmul : ∀ {m n}, Nat.Coprime m n → f (m*n)=f m*f n)
    (hlocal : ∀ {p}, p.Prime → Summable (fun k : ℕ => ‖f (p^k)‖))
    (hB : ∀ n, 0 ≤ B n) (hsB : Summable B)
    (hloc : ∀ p, p.Prime → (∑' k : ℕ, f (p^k)) ≤ 1+B p) : Summable f := by
  classical
  apply summable_of_sum_le (c:=Real.exp (∑' n, B n)) hf
  intro s
  let t := s.erase 0
  let S := t.biUnion Nat.primeFactors
  have ht : ∀ n ∈ t, n ∈ Nat.factoredNumbers S := by
    intro n hn
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (Finset.mem_erase.mp hn).1
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨n,hn,hp⟩
  have he : (∑ n ∈ t, f n) = ∑ n ∈ s, f n := by
    apply Finset.sum_subset (Finset.erase_subset 0 s)
    intro n hns hn
    have hn0 : n=0 := by
      simp only [t,Finset.mem_erase,hns,and_true,not_not] at hn
      exact hn
    simpa only [hn0] using hf0
  rw [← he, ← Finset.sum_subtype_of_mem f ht]
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf1 hmul hlocal S).2
  exact (sum_le_hasSum (t.subtype (fun n => n ∈ Nat.factoredNumbers S))
    (fun (n : Nat.factoredNumbers S) _ => hf n.1) hs).trans
    (finite_euler_product_le_exp hf hB hsB hloc S)

end TwinBrunSieve
