import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Multiplicity-counting core: ∑ m_ρ ≥ 1 and ∑ (m_ρ - 1)² ≥ 0 yield N_simple ≥ 2 N - ∑ m_ρ². -/
def bridge_simple_zero_count_spec : Prop :=
  ∀ (S : Finset ℕ) (m : ℕ → ℕ),
    (∀ ρ ∈ S, 1 ≤ m ρ) →
    (2 * (S.card : ℤ) - ∑ ρ ∈ S, ((m ρ : ℤ) ^ 2)) ≤ ((S.filter (fun ρ => m ρ = 1)).card : ℤ)

theorem target_lemma : bridge_simple_zero_count_spec := by
  intro S m hm
  classical
  have one (r) (hr : r ∈ S) : (2:ℤ) - (m r:ℤ)^2 ≤ (if m r=1 then 1 else 0) := by
    split
    · rename_i he; norm_num [he]
    · have h2 : (2:ℤ) ≤ m r := by exact_mod_cast (show 2 ≤ m r by have := hm r hr; omega)
      nlinarith only [h2,sq_nonneg ((m r:ℤ)-2)]
  have result := Finset.sum_le_sum one
  simpa [Finset.sum_sub_distrib, Finset.sum_boole, mul_comm] using result

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
