import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset


namespace CrowdSharp.Lemmas

/-- Single-Term Binomial Expansion Bound: C(n, k) p^k (1-p)^{n-k} ≤ 1 -/
noncomputable def lemma_binomial_chernoff_term_spec : Prop :=
  ∀ (n k : ℕ) (p : ℝ), k ≤ n → 0 ≤ p → p ≤ 1 →
    (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ 1

theorem target_lemma : lemma_binomial_chernoff_term_spec := by
  intro n k p hk hp hp'
  let term (j : ℕ) : ℝ := p^j*(1-p)^(n-j)*(n.choose j:ℝ)
  have hpos (j : ℕ) : 0 ≤ term j :=
    mul_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)) (Nat.cast_nonneg _)
  have hle : term k ≤ ∑ j ∈ Finset.range (n+1), term j :=
    Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hsum : (∑ j ∈ Finset.range (n+1), term j) = 1 := by
    rw [show (∑ j ∈ Finset.range (n+1), term j)=(p+(1-p))^n from (add_pow p (1-p) n).symm]
    simp
  rw [hsum] at hle
  calc
    _ = term k := by unfold term; ac_rfl
    _ ≤ 1 := hle

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
