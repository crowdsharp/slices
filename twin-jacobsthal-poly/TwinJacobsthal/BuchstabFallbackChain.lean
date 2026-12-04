import TwinJacobsthal.BuchstabFallbackBranch

namespace TwinJacobsthal

/-- Full budgets accumulate the full norm of each subbranch, including its root. -/
def buchstabChainBudget (Q : Finset ℕ) (ps : List ℕ) (ra : ℚ) (rb : ℕ → ℚ) : ℚ :=
  ra + ((buchstabStages Q ps).map (fun t => 2 * rb t.1)).sum

theorem buchstabChainBudget_nil (Q : Finset ℕ) (ra : ℚ) (rb : ℕ → ℚ) :
    buchstabChainBudget Q [] ra rb = ra := by simp [buchstabChainBudget, buchstabStages]

theorem buchstabChainBudget_cons (Q : Finset ℕ) (p : ℕ) (ps : List ℕ)
    (ra : ℚ) (rb : ℕ → ℚ) :
    buchstabChainBudget Q (p :: ps) ra rb =
      buchstabChainBudget (insert p Q) ps (ra + 2 * rb p) rb := by
  simp [buchstabChainBudget, buchstabStages, add_assoc]

theorem BuchstabExtendedBudget.lowerChain (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (b : ℕ → Finset ℕ → ℚ)
    (ra : ℚ) (rb : ℕ → ℚ) (ha : BuchstabExtendedBudget false Q a ra)
    (hb : ∀ t ∈ buchstabStages Q ps, BuchstabExtendedBudget true t.2 (b t.1) (rb t.1)) :
    BuchstabExtendedBudget false (buchstabChainSupport Q ps) (buchstabChain ps a b)
      (buchstabChainBudget Q ps ra rb) := by
  induction ps generalizing Q a ra with
  | nil => simpa [buchstabChainSupport, buchstabChain, buchstabChainBudget_nil] using ha
  | cons p ps ih =>
    rw [buchstabChainSupport, buchstabChain, buchstabChainBudget_cons]
    apply ih _ hf.2 _ _ (BuchstabExtendedBudget.lowerStep Q p hf.1 a (b p) ra (rb p)
      ha (hb (p, Q) (by simp [buchstabStages])))
    intro t ht
    exact hb t (by simp [buchstabStages, ht])

/-- An upper chain may mix normalized lower subbranches with zero fallbacks. -/
theorem BuchstabExtendedBudget.upperChain (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (b : ℕ → Finset ℕ → ℚ)
    (ra : ℚ) (rb : ℕ → ℚ) (ha : BuchstabExtendedBudget true Q a ra)
    (hb : ∀ t ∈ buchstabStages Q ps, BuchstabLowerBranch t.2 (b t.1) (rb t.1)) :
    BuchstabExtendedBudget true (buchstabChainSupport Q ps) (buchstabChain ps a b)
      (buchstabChainBudget Q ps ra rb) := by
  induction ps generalizing Q a ra with
  | nil => simpa [buchstabChainSupport, buchstabChain, buchstabChainBudget_nil] using ha
  | cons p ps ih =>
    rw [buchstabChainSupport, buchstabChain, buchstabChainBudget_cons]
    apply ih _ hf.2 _ _ (ha.upperStep_with_fallback hf.1
      (hb (p, Q) (by simp [buchstabStages])))
    intro t ht
    exact hb t (by simp [buchstabStages, ht])

theorem BuchstabExtendedBudget.upperChain_zero (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (ra : ℚ)
    (ha : BuchstabExtendedBudget true Q a ra) :
    BuchstabExtendedBudget true (buchstabChainSupport Q ps)
      (buchstabChain ps a (fun _ _ => 0)) ra := by
  have h := BuchstabExtendedBudget.upperChain Q ps hf a (fun _ _ => 0) ra (fun _ => 0)
    ha (fun t _ => BuchstabLowerBranch.zero t.2)
  simpa [buchstabChainBudget] using h

theorem buchstabChain_zero_main (Q : Finset ℕ) (ps : List ℕ) (hf : BuchstabFresh Q ps)
    (a : Finset ℕ → ℚ) (g : ℕ → ℚ) :
    sieveMain (buchstabChainSupport Q ps) (buchstabChain ps a (fun _ _ => 0)) g =
      sieveMain Q a g := by
  rw [sieveMain_buchstabChain Q ps hf]
  simp [sieveMain_zero]

theorem buchstabChain_zero_remainder (Q : Finset ℕ) (ps : List ℕ) (hf : BuchstabFresh Q ps)
    (a : Finset ℕ → ℚ) (w : ℕ → ℚ) :
    sieveRemainder (buchstabChainSupport Q ps) (buchstabChain ps a (fun _ _ => 0)) w =
      sieveRemainder Q a w := by
  rw [sieveRemainder_buchstabChain Q ps hf]
  simp [sieveRemainder_zero]

theorem buchstabChain_zero_nontrivialRemainder (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (w : ℕ → ℚ) :
    nontrivialSieveRemainder (buchstabChainSupport Q ps)
      (buchstabChain ps a (fun _ _ => 0)) w = nontrivialSieveRemainder Q a w := by
  rw [nontrivialSieveRemainder_buchstabChain Q ps hf]
  simp [sieveRemainder_zero]

/-- The paper's scaled upper-chain rule, with full budgets for all nonzero subbranches. -/
theorem BuchstabExtendedBudget.upperChain_normalized_error (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (b : ℕ → Finset ℕ → ℚ)
    (ra : ℚ) (rb : ℕ → ℚ) (ha : BuchstabExtendedBudget true Q a ra)
    (hb : ∀ t ∈ buchstabStages Q ps, BuchstabLowerBranch t.2 (b t.1) (rb t.1))
    (s : ℝ) {z z₁ : ℝ} (hz : 1 < z) (h₁ : 1 < z₁)
    (hp : ∀ t ∈ buchstabStages Q ps, 1 < (t.1 : ℝ)) :
    buchstabNormalizedError s z
      (nontrivialSieveRemainder (buchstabChainSupport Q ps) (buchstabChain ps a b) (fun _ => 2) : ℝ) ≤
      (Real.log z / Real.log z₁)^2 *
        buchstabNormalizedError (s * Real.log z / Real.log z₁) z₁ ((ra : ℝ) - 1) +
      ((buchstabStages Q ps).map (fun t => (2 / (t.1 : ℝ)) *
        (Real.log z / Real.log (t.1 : ℝ))^2 *
        buchstabNormalizedError (s * Real.log z / Real.log (t.1 : ℝ) - 1)
          (t.1 : ℝ) (rb t.1))).sum := by
  have hc := (BuchstabExtendedBudget.upperChain Q ps hf a b ra rb ha hb).nontrivial_remainder_le
  have hR : (nontrivialSieveRemainder (buchstabChainSupport Q ps)
      (buchstabChain ps a b) (fun _ => 2) : ℝ) ≤
      ((ra : ℝ) - 1) + ((buchstabStages Q ps).map (fun t => 2 * (rb t.1 : ℝ))).sum := by
    have hcast := (show (nontrivialSieveRemainder (buchstabChainSupport Q ps)
      (buchstabChain ps a b) (fun _ => 2) : ℝ) ≤ (buchstabChainBudget Q ps ra rb : ℝ) - 1 by
      exact_mod_cast hc)
    rw [buchstabChainBudget, Rat.cast_add, buchstab_remainder_sum_cast] at hcast
    linarith
  exact buchstabNormalizedError_transition_le s ((ra : ℝ) - 1) _ hz h₁ _
    (fun t : ℕ × Finset ℕ => (t.1 : ℝ)) (fun t => (rb t.1 : ℝ)) hp hR

end TwinJacobsthal
