import TwinJacobsthal.BuchstabNormalization
import TwinJacobsthal.BuchstabRemainderChain

namespace TwinJacobsthal

/-- Exact normalized transition for any finite list of actual error contributions. -/
theorem buchstabNormalizedError_transition {κ : Type*} (s A : ℝ) {z z₁ : ℝ}
    (hz : 1 < z) (h₁ : 1 < z₁) (xs : List κ) (p E : κ → ℝ)
    (hp : ∀ k ∈ xs, 1 < p k) :
    buchstabNormalizedError s z (A + (xs.map (fun k => 2 * E k)).sum) =
      (Real.log z / Real.log z₁)^2 *
        buchstabNormalizedError (s * Real.log z / Real.log z₁) z₁ A +
      (xs.map (fun k => (2 / p k) * (Real.log z / Real.log (p k))^2 *
        buchstabNormalizedError (s * Real.log z / Real.log (p k) - 1) (p k) (E k))).sum := by
  rw [buchstabNormalizedError_add, buchstabNormalizedError_anchor s A hz h₁,
    buchstabNormalizedError_list_sum]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  exact buchstabNormalizedError_subterm s (E k) hz (hp k hk)

/-- A bound on the finite unnormalized budget transfers with the same factors. -/
theorem buchstabNormalizedError_transition_le {κ : Type*} (s A R : ℝ) {z z₁ : ℝ}
    (hz : 1 < z) (h₁ : 1 < z₁) (xs : List κ) (p E : κ → ℝ)
    (hp : ∀ k ∈ xs, 1 < p k) (hR : R ≤ A + (xs.map (fun k => 2 * E k)).sum) :
    buchstabNormalizedError s z R ≤
      (Real.log z / Real.log z₁)^2 *
        buchstabNormalizedError (s * Real.log z / Real.log z₁) z₁ A +
      (xs.map (fun k => (2 / p k) * (Real.log z / Real.log (p k))^2 *
        buchstabNormalizedError (s * Real.log z / Real.log (p k) - 1) (p k) (E k))).sum := by
  exact (buchstabNormalizedError_mono s (by linarith) hR).trans_eq
    (buchstabNormalizedError_transition s A hz h₁ xs p E hp)

theorem buchstab_remainder_sum_cast {κ : Type*} (xs : List κ) (E : κ → ℚ) :
    (((xs.map (fun k => 2 * E k)).sum : ℚ) : ℝ) =
      (xs.map (fun k => 2 * (E k : ℝ))).sum := by
  induction xs with
  | nil => simp
  | cons k xs ih => simp [ih]

/-- No recurrence is assumed here: the terms are the norms of the constructed weights. -/
theorem nontrivialSieveRemainder_buchstabChain_normalized (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (b : ℕ → Finset ℕ → ℚ)
    (s : ℝ) {z z₁ : ℝ} (hz : 1 < z) (h₁ : 1 < z₁)
    (hp : ∀ t ∈ buchstabStages Q ps, 1 < (t.1 : ℝ)) :
    buchstabNormalizedError s z
      (nontrivialSieveRemainder (buchstabChainSupport Q ps) (buchstabChain ps a b) (fun _ => 2) : ℝ) =
      (Real.log z / Real.log z₁)^2 * buchstabNormalizedError
        (s * Real.log z / Real.log z₁) z₁ (nontrivialSieveRemainder Q a (fun _ => 2) : ℝ) +
      ((buchstabStages Q ps).map (fun t => (2 / (t.1 : ℝ)) *
        (Real.log z / Real.log (t.1 : ℝ))^2 * buchstabNormalizedError
          (s * Real.log z / Real.log (t.1 : ℝ) - 1) (t.1 : ℝ)
          (sieveRemainder t.2 (b t.1) (fun _ => 2) : ℝ))).sum := by
  rw [nontrivialSieveRemainder_buchstabChain Q ps hf, Rat.cast_add, buchstab_remainder_sum_cast]
  exact buchstabNormalizedError_transition s _ hz h₁ _ (fun t : ℕ × Finset ℕ => (t.1 : ℝ)) _ hp

theorem sieveRemainder_buchstabChain_normalized (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (b : ℕ → Finset ℕ → ℚ)
    (s : ℝ) {z z₁ : ℝ} (hz : 1 < z) (h₁ : 1 < z₁)
    (hp : ∀ t ∈ buchstabStages Q ps, 1 < (t.1 : ℝ)) :
    buchstabNormalizedError s z
      (sieveRemainder (buchstabChainSupport Q ps) (buchstabChain ps a b) (fun _ => 2) : ℝ) =
      (Real.log z / Real.log z₁)^2 * buchstabNormalizedError
        (s * Real.log z / Real.log z₁) z₁ (sieveRemainder Q a (fun _ => 2) : ℝ) +
      ((buchstabStages Q ps).map (fun t => (2 / (t.1 : ℝ)) *
        (Real.log z / Real.log (t.1 : ℝ))^2 * buchstabNormalizedError
          (s * Real.log z / Real.log (t.1 : ℝ) - 1) (t.1 : ℝ)
          (sieveRemainder t.2 (b t.1) (fun _ => 2) : ℝ))).sum := by
  rw [sieveRemainder_buchstabChain Q ps hf, Rat.cast_add, buchstab_remainder_sum_cast]
  exact buchstabNormalizedError_transition s _ hz h₁ _ (fun t : ℕ × Finset ℕ => (t.1 : ℝ)) _ hp

/-- A scale-dependent remainder family, with the paper's D = z^s convention. -/
noncomputable def buchstabRho (R : ℝ → ℝ → ℝ) (s z : ℝ) : ℝ :=
  buchstabNormalizedError s z (R (z^s) z)

/-- Transfer lemma for a specified family. Its budget inequality is an explicit premise;
the actual finite-weight recurrence is proved separately above. -/
theorem buchstabRho_transition_le (R A B : ℝ → ℝ → ℝ) (s : ℝ) {z z₁ : ℝ}
    (hz : 1 < z) (h₁ : 1 < z₁) (ps : List ℝ) (hp : ∀ p ∈ ps, 1 < p)
    (hR : R (z^s) z ≤ A (z^s) z₁ + (ps.map (fun p => 2 * B (z^s / p) p)).sum) :
    buchstabRho R s z ≤
      (Real.log z / Real.log z₁)^2 * buchstabRho A (s * Real.log z / Real.log z₁) z₁ +
      (ps.map (fun p => (2 / p) * (Real.log z / Real.log p)^2 *
        buchstabRho B (s * Real.log z / Real.log p - 1) p)).sum := by
  have h := buchstabNormalizedError_transition_le s (A (z^s) z₁) (R (z^s) z)
    hz h₁ ps id (fun p => B (z^s / p) p) hp hR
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
