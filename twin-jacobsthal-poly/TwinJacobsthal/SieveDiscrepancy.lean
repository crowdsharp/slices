import TwinJacobsthal.TwoLevelSieve
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

namespace TwinJacobsthal
open scoped BigOperators

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- The complement-intersection form of a full finite-universe sieve. -/
theorem sieveSurvivors_univ_eq (Q : Finset ι) (bad : ι → Finset α) :
    sieveSurvivors Finset.univ Q bad = Q.inf (fun p => (bad p)ᶜ) := by
  rw [← Finset.compl_sup, Finset.sup_eq_biUnion]
  ext x
  simp [sieveSurvivors]

/-- Exact inclusion-exclusion for the actual survivor count, over the rationals. -/
theorem sieve_inclusion_exclusion (Q : Finset ι) (bad : ι → Finset α) :
    ((sieveSurvivors Finset.univ Q bad).card : ℚ) =
      ∑ T ∈ Q.powerset, (-1 : ℚ)^T.card * (T.inf bad).card := by
  rw [sieveSurvivors_univ_eq]
  exact_mod_cast Finset.inclusion_exclusion_card_inf_compl Q bad

/-- The difference between the exact sieve count and its product main term. -/
theorem sieve_error_expansion (Q : Finset ι) (bad : ι → Finset α)
    (L : ℚ) (density : ι → ℚ) :
    ((sieveSurvivors Finset.univ Q bad).card : ℚ) - L * ∏ p ∈ Q, (1-density p) =
      ∑ T ∈ Q.powerset, (-1 : ℚ)^T.card *
        (((T.inf bad).card : ℚ) - L * ∏ p ∈ T, density p) := by
  classical
  have hexp : (∏ p ∈ Q, (1-density p)) =
      ∑ T ∈ Q.powerset, (-1 : ℚ)^T.card * ∏ p ∈ T, density p := by
    simpa using Finset.prod_sub (fun _ : ι => (1 : ℚ)) density Q
  rw [sieve_inclusion_exclusion, hexp, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T _
  ring

/-- Summing strict intersection errors gives the product error used for tail counts. -/
theorem sieve_discrepancy_all_subsets (Q : Finset ι) (bad : ι → Finset α)
    (L W : ℚ) (density weight : ι → ℚ)
    (herror : ∀ T ∈ Q.powerset,
      |((T.inf bad).card : ℚ) - L * ∏ p ∈ T, density p| < W * ∏ p ∈ T, weight p) :
    |((sieveSurvivors Finset.univ Q bad).card : ℚ) - L * ∏ p ∈ Q, (1-density p)| <
      W * ∏ p ∈ Q, (1+weight p) := by
  classical
  rw [sieve_error_expansion]
  have hsum : (∑ T ∈ Q.powerset,
      |(-1 : ℚ)^T.card * (((T.inf bad).card : ℚ) - L * ∏ p ∈ T, density p)|) <
      ∑ T ∈ Q.powerset, W * ∏ p ∈ T, weight p := by
    apply Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset Q⟩
    intro T hT
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using herror T hT
  have hexp : (∏ p ∈ Q, (1+weight p)) =
      ∑ T ∈ Q.powerset, ∏ p ∈ T, weight p := by
    simpa only [Finset.prod_const_one, mul_one, add_comm] using
      Finset.prod_add weight (fun _ : ι => (1 : ℚ)) Q
  rw [hexp, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt hsum

/-- The empty subset has zero error, improving the full core error by one. -/
theorem sieve_core_discrepancy (Q : Finset ι) (bad : ι → Finset α)
    (density weight : ι → ℚ) (hQ : Q.Nonempty)
    (herror : ∀ T ∈ Q.powerset, T.Nonempty →
      |((T.inf bad).card : ℚ) - (Fintype.card α : ℚ) * ∏ p ∈ T, density p| <
        ∏ p ∈ T, weight p) :
    |((sieveSurvivors Finset.univ Q bad).card : ℚ) -
        (Fintype.card α : ℚ) * ∏ p ∈ Q, (1-density p)| <
      (∏ p ∈ Q, (1+weight p)) - 1 := by
  classical
  rw [sieve_error_expansion]
  have herase : (∑ T ∈ Q.powerset, (-1 : ℚ)^T.card *
      (((T.inf bad).card : ℚ) - (Fintype.card α : ℚ) * ∏ p ∈ T, density p)) =
      ∑ T ∈ Q.powerset.erase ∅, (-1 : ℚ)^T.card *
        (((T.inf bad).card : ℚ) - (Fintype.card α : ℚ) * ∏ p ∈ T, density p) := by
    rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset Q)]
    simp
  rw [herase]
  have hnonempty : (Q.powerset.erase ∅).Nonempty :=
    ⟨Q, Finset.mem_erase.mpr ⟨hQ.ne_empty, Finset.mem_powerset.mpr (Finset.Subset.refl Q)⟩⟩
  have hsum : (∑ T ∈ Q.powerset.erase ∅,
      |(-1 : ℚ)^T.card * (((T.inf bad).card : ℚ) -
        (Fintype.card α : ℚ) * ∏ p ∈ T, density p)|) <
      ∑ T ∈ Q.powerset.erase ∅, ∏ p ∈ T, weight p := by
    apply Finset.sum_lt_sum_of_nonempty hnonempty
    intro T hT
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hT
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
      herror T hsub (Finset.nonempty_iff_ne_empty.mpr hne)
  have hexp : (∏ p ∈ Q, (1+weight p)) =
      (∑ T ∈ Q.powerset.erase ∅, ∏ p ∈ T, weight p) + 1 := by
    have h : (∏ p ∈ Q, (1+weight p)) =
        ∑ T ∈ Q.powerset, ∏ p ∈ T, weight p := by
      simpa only [Finset.prod_const_one, mul_one, add_comm] using
        Finset.prod_add weight (fun _ : ι => (1 : ℚ)) Q
    rw [h, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset Q)]
    simp
  rw [hexp, add_sub_cancel_right]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt hsum

end TwinJacobsthal
