import Mathlib
import Goldbach.V61ExplicitEveningChecks

namespace SharpBounds

def GoldbachV61EprofBound (C actual : ℝ) : Prop :=
  actual ≤ C

end SharpBounds

namespace SharpBounds

open Goldbach.ExplicitP2P3

/-- The displayed profile-error budget at the manuscript's sieve cutoff. -/
noncomputable def profileBudgetAt (M : ℝ) : ℝ :=
  displayedProfileBudget (sieveCutoff M)

/-- The supremum of the displayed budgets on the explicit ray. -/
noncomputable def profileBudgetSup : ℝ :=
  sSup (profileBudgetAt '' Set.Ici ((10 : ℝ) ^ 2300))

theorem profileBudgetAt_lt {M : ℝ} (hM : 10 ^ 2300 ≤ M) :
    profileBudgetAt M < (165 / 10 ^ 8 : ℝ) :=
  (displayed_profile_budget_evening hM).2

theorem profileBudgetAt_le_sup {M : ℝ} (hM : 10 ^ 2300 ≤ M) :
    profileBudgetAt M ≤ profileBudgetSup := by
  apply le_csSup _ (Set.mem_image_of_mem _ (Set.mem_Ici.mpr hM))
  refine ⟨165 / 10 ^ 8, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  exact (profileBudgetAt_lt hM).le

theorem target_bound : GoldbachV61EprofBound (165 / 10 ^ 8) profileBudgetSup := by
  have hRay : (Set.Ici ((10 : ℝ) ^ 2300)).Nonempty :=
    ⟨(10 : ℝ) ^ 2300, Set.mem_Ici.mpr le_rfl⟩
  apply csSup_le (hRay.image profileBudgetAt)
  rintro _ ⟨M, hM, rfl⟩
  exact (profileBudgetAt_lt hM).le

end SharpBounds

#print axioms SharpBounds.target_bound
