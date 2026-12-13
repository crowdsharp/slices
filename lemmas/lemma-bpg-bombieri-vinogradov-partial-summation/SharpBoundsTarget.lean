import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Stepping-Stone Lemma — Partial Summation Transfer: Bombieri–Vinogradov ψ(x;q,a) → π(x;q,a) / θ(x;q,a) (`lemma-bpg-bombieri-vinogradov-partial-summation`):
    Bounds the higher prime-power contribution ψ(x;q,a) - θ(x;q,a) = O(√x log x) uniformly in q and a, transferring Bombieri–Vinogradov from ψ to prime indicators. -/
def bombieri_vinogradov_partial_summation : Prop :=
  ∀ (x q a : ℕ), 2 ≤ x → 1 ≤ q →
    |((Finset.Icc 1 x).filter (fun n => n % q = a % q)).sum (fun n => ArithmeticFunction.vonMangoldt n) -
     ((Finset.Icc 1 x).filter (fun n => Nat.Prime n ∧ n % q = a % q)).sum (fun p => Real.log (p : ℝ))| ≤
    2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ)

theorem target_lemma : bombieri_vinogradov_partial_summation := by
  classical
  intro x q a hx _
  have hsum :
      (∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ (Finset.Icc 1 x).filter (fun n => Nat.Prime n ∧ n % q = a % q), Real.log n) =
      ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ n.Prime ∧ n % q = a % q),
        ArithmeticFunction.vonMangoldt n := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hp : Nat.Prime n <;> by_cases hr : n % q = a % q <;>
      simp [hp, hr, ArithmeticFunction.vonMangoldt_apply_prime]
  rw [hsum, abs_of_nonneg (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)]
  have hs : Finset.Ioc 0 (Nat.floor (x : ℝ)) = Finset.Icc 1 x := by
    rw [Nat.floor_natCast]
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hglobal := Chebyshev.psi_sub_theta_eq_sum_not_prime (x : ℝ)
  rw [hs] at hglobal
  calc
    _ ≤ ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro n hn
      obtain ⟨hnI, hnP, _⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hnI, hnP⟩
    _ = Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) := hglobal.symm
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ x by omega))

#print axioms target_lemma
end CrowdSharp.Lemmas
