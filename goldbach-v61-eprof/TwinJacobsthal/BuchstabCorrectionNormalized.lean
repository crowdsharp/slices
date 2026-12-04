import TwinJacobsthal.BuchstabRefinedCorrection

namespace TwinJacobsthal

theorem buchstab_doubled_units_sum {κ : Type*} (xs : List κ) (E : κ → ℝ) :
    (xs.map (fun k => 2 * (E k + 1))).sum =
      (xs.map (fun k => 2 * E k)).sum + 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

/-- The unit correction has an explicit normalized value; it cannot be dropped. -/
theorem buchstabNormalizedError_units (s z : ℝ) (n : ℕ) :
    buchstabNormalizedError s z (2 * n) = 2 * n * (Real.log z)^2 * z^(-s) := by
  unfold buchstabNormalizedError
  ring

theorem buchstabNormalizedError_corrected_transition {κ : Type*} (s A : ℝ) {z z₁ : ℝ}
    (hz : 1 < z) (h₁ : 1 < z₁) (xs : List κ) (p E : κ → ℝ)
    (hp : ∀ k ∈ xs, 1 < p k) :
    buchstabNormalizedError s z (A + (xs.map (fun k => 2 * (E k + 1))).sum) =
      (Real.log z / Real.log z₁)^2 *
        buchstabNormalizedError (s * Real.log z / Real.log z₁) z₁ A +
      (xs.map (fun k => (2 / p k) * (Real.log z / Real.log (p k))^2 *
        buchstabNormalizedError (s * Real.log z / Real.log (p k) - 1) (p k) (E k))).sum +
      2 * xs.length * (Real.log z)^2 * z^(-s) := by
  rw [buchstab_doubled_units_sum, ← add_assoc, buchstabNormalizedError_add,
    buchstabNormalizedError_transition s A hz h₁ xs p E hp, buchstabNormalizedError_units]

theorem nontrivialSieveRemainder_chain_normalized_corrected (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (b : ℕ → Finset ℕ → ℚ)
    (hb : ∀ t ∈ buchstabStages Q ps, b t.1 ∅ = 1) (s : ℝ) {z z₁ : ℝ}
    (hz : 1 < z) (h₁ : 1 < z₁) (hp : ∀ t ∈ buchstabStages Q ps, 1 < (t.1 : ℝ)) :
    buchstabNormalizedError s z
      (nontrivialSieveRemainder (buchstabChainSupport Q ps) (buchstabChain ps a b) (fun _ => 2) : ℝ) =
      (Real.log z / Real.log z₁)^2 * buchstabNormalizedError
        (s * Real.log z / Real.log z₁) z₁ (nontrivialSieveRemainder Q a (fun _ => 2) : ℝ) +
      ((buchstabStages Q ps).map (fun t => (2 / (t.1 : ℝ)) *
        (Real.log z / Real.log (t.1 : ℝ))^2 * buchstabNormalizedError
          (s * Real.log z / Real.log (t.1 : ℝ) - 1) (t.1 : ℝ)
          (nontrivialSieveRemainder t.2 (b t.1) (fun _ => 2) : ℝ))).sum +
      2 * ps.length * (Real.log z)^2 * z^(-s) := by
  rw [nontrivialSieveRemainder_chain_two_corrected Q ps hf a b hb,
    Rat.cast_add, Rat.cast_add, buchstab_remainder_sum_cast]
  push_cast
  rw [buchstabNormalizedError_add,
    buchstabNormalizedError_transition s _ hz h₁ _ (fun t : ℕ × Finset ℕ => (t.1 : ℝ)) _ hp,
    buchstabNormalizedError_units]

/-- The paper-form transfer when the subbranch families store refined budgets. -/
theorem buchstabRho_refined_transition_le (R A B : ℝ → ℝ → ℝ) (s : ℝ) {z z₁ : ℝ}
    (hz : 1 < z) (h₁ : 1 < z₁) (ps : List ℝ) (hp : ∀ p ∈ ps, 1 < p)
    (hR : R (z^s) z ≤ A (z^s) z₁ + (ps.map (fun p => 2 * (B (z^s / p) p + 1))).sum) :
    buchstabRho R s z ≤
      (Real.log z / Real.log z₁)^2 * buchstabRho A (s * Real.log z / Real.log z₁) z₁ +
      (ps.map (fun p => (2 / p) * (Real.log z / Real.log p)^2 *
        buchstabRho B (s * Real.log z / Real.log p - 1) p)).sum +
      2 * ps.length * (Real.log z)^2 * z^(-s) := by
  have h := (buchstabNormalizedError_mono s (by linarith : 0 ≤ z) hR).trans_eq
    (buchstabNormalizedError_corrected_transition s (A (z^s) z₁) hz h₁ ps id
      (fun p => B (z^s / p) p) hp)
  have hm : ps.map (fun p => (2 / p) * (Real.log z / Real.log p)^2 *
      buchstabRho B (s * Real.log z / Real.log p - 1) p) =
      ps.map (fun p => (2 / p) * (Real.log z / Real.log p)^2 *
      buchstabNormalizedError (s * Real.log z / Real.log p - 1) p (B (z^s / p) p)) := by
    apply List.map_congr_left
    intro p hmem
    rw [buchstabRho, buchstab_rpow_sub_scale s hz (hp p hmem)]
  rw [hm, buchstabRho, buchstabRho, buchstab_rpow_change_scale s hz h₁]
  exact h

end TwinJacobsthal
