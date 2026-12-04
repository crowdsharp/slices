import TwinJacobsthal.BuchstabBudgetCertificate

namespace TwinJacobsthal
variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem sieveTheta_zero (Q : Finset ι) : sieveTheta (fun _ => 0) Q = 0 := by
  simp [sieveTheta]

omit [DecidableEq ι] in
theorem sieveMain_zero (Q : Finset ι) (g : ι → ℚ) :
    sieveMain Q (fun _ => 0) g = 0 := by simp [sieveMain]

omit [DecidableEq ι] in
theorem sieveRemainder_zero (Q : Finset ι) (w : ι → ℚ) :
    sieveRemainder Q (fun _ => 0) w = 0 := by simp [sieveRemainder]

theorem nontrivialSieveRemainder_zero (Q : Finset ι) (w : ι → ℚ) :
    nontrivialSieveRemainder Q (fun _ => 0) w = 0 := by simp [nontrivialSieveRemainder]

omit [DecidableEq ι] in
theorem sieveWeightedCount_zero {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Finset ι) (bad : ι → Finset α) :
    sieveWeightedCount Q bad (fun _ => 0) = 0 := by simp [sieveWeightedCount]

omit [DecidableEq ι] in
/-- The zero function is a valid trivial counting lower bound, not a normalized lower weight. -/
theorem zero_not_SieveLower (Q : Finset ι) : ¬ SieveLower Q (fun _ => 0) := by
  intro h
  have hz := h.1
  norm_num at hz

omit [DecidableEq ι] in
theorem zero_not_SieveUpper (Q : Finset ι) : ¬ SieveUpper Q (fun _ => 0) := by
  intro h
  have hz := h.1
  norm_num at hz

omit [DecidableEq ι] in
theorem SieveUpper.theta_nonneg {Q : Finset ι} {a : Finset ι → ℚ}
    (h : SieveUpper Q a) {U : Finset ι} (hU : U ⊆ Q) : 0 ≤ sieveTheta a U := by
  by_cases hn : U.Nonempty
  · exact h.2 U hU hn
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, sieveTheta_empty, h.1]
    norm_num

/-- Omitting a lower subbranch preserves the upper sign, including the empty-prefix case. -/
theorem buchstabStep_upper_zero (Q : Finset ι) (p : ι) (a : Finset ι → ℚ)
    (ha : SieveUpper Q a) : SieveUpper (insert p Q) (buchstabStep p a (fun _ => 0)) := by
  refine ⟨by simpa [buchstabStep] using ha.1, ?_⟩
  intro U hU _
  by_cases hpu : p ∈ U
  · have he : U.erase p ⊆ Q := by
      intro q hq
      exact (Finset.mem_insert.mp (hU (Finset.mem_of_mem_erase hq))).resolve_left
        (Finset.ne_of_mem_erase hq)
    rw [← Finset.insert_erase hpu,
      buchstabStep_theta_insert _ _ _ _ (Finset.not_mem_erase _ _), sieveTheta_zero, sub_zero]
    exact ha.theta_nonneg he
  · rw [buchstabStep_theta_absent _ _ _ _ hpu]
    apply ha.theta_nonneg
    intro q hq
    exact (Finset.mem_insert.mp (hU hq)).resolve_left (fun he => hpu (he ▸ hq))

theorem buchstabStep_zero_sub_main (Q : Finset ι) (p : ι) (hp : p ∉ Q)
    (a : Finset ι → ℚ) (g : ι → ℚ) :
    sieveMain (insert p Q) (buchstabStep p a (fun _ => 0)) g = sieveMain Q a g := by
  rw [sieveMain_buchstabStep Q p hp, sieveMain_zero, mul_zero, sub_zero]

theorem buchstabStep_zero_sub_remainder (Q : Finset ι) (p : ι) (hp : p ∉ Q)
    (a : Finset ι → ℚ) (w : ι → ℚ) :
    sieveRemainder (insert p Q) (buchstabStep p a (fun _ => 0)) w = sieveRemainder Q a w := by
  rw [sieveRemainder_buchstabStep Q p hp, sieveRemainder_zero, mul_zero, add_zero]

theorem buchstabStep_zero_sub_nontrivialRemainder (Q : Finset ι) (p : ι) (hp : p ∉ Q)
    (a : Finset ι → ℚ) (w : ι → ℚ) :
    nontrivialSieveRemainder (insert p Q) (buchstabStep p a (fun _ => 0)) w =
      nontrivialSieveRemainder Q a w := by
  rw [nontrivialSieveRemainder_buchstabStep Q p hp, sieveRemainder_zero, mul_zero, add_zero]

/-- The same omission is generally invalid in a lower step. -/
theorem buchstabStep_zero_sub_not_lower (Q : Finset ι) (p : ι) (a : Finset ι → ℚ) :
    ¬ SieveLower (insert p Q) (buchstabStep p a (fun _ => 0)) := by
  intro h
  have hs := sieveLower_singleton_coefficient h (Finset.mem_insert_self p Q)
  norm_num [buchstabStep] at hs

end TwinJacobsthal
