import CollatzDynamicsDag.Specs

open CollatzDynamicsDag.Specs

namespace CollatzDynamicsDag.CollatzPrefixShard2

private def descends (bound : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, current =>
      let next := collatzStep current
      if 1 ≤ next ∧ next < bound then true else descends bound fuel next

private theorem descends_sound (bound fuel x : ℕ) (h : descends bound fuel x = true) :
    ∃ t, 1 ≤ t ∧ 1 ≤ Nat.iterate collatzStep t x ∧ Nat.iterate collatzStep t x < bound := by
  induction fuel generalizing x with
  | zero => simp [descends] at h
  | succ fuel ih =>
    by_cases ht : 1 ≤ collatzStep x ∧ collatzStep x < bound
    · exact ⟨1, le_rfl, ht⟩
    · have h' : descends bound fuel (collatzStep x) = true := by
        simpa [descends, ht] using h
      obtain ⟨t, _, hpos, hlt⟩ := ih (collatzStep x) h'
      refine ⟨t + 1, by omega, ?_⟩
      simpa only [Function.iterate_succ_apply] using And.intro hpos hlt

private def rangeCheck (base : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => descends (base + len) 160 (base + len) && rangeCheck base len

private theorem rangeCheck_sound (base len : ℕ) (h : rangeCheck base len = true)
    (n : ℕ) (hlo : base ≤ n) (hhi : n < base + len) : HasStrictDescent n := by
  induction len with
  | zero => omega
  | succ len ih =>
    simp only [rangeCheck, Bool.and_eq_true] at h
    by_cases heq : n = base + len
    · subst n
      exact descends_sound _ _ _ h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 14000000 in
private theorem first_verified : rangeCheck 2 4999 = true := rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 14000000 in
private theorem second_verified : rangeCheck 5001 5000 = true := rfl

private theorem verified_through_10000 :
    ∀ n, 1 ≤ n → n ≤ 10000 → ReachesOne n := by
  intro n hpos hsmall
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hone : n = 1
    · subst n
      exact ⟨0, rfl⟩
    have hdesc : HasStrictDescent n := by
      by_cases hcut : n ≤ 5000
      · exact rangeCheck_sound 2 4999 first_verified n (by omega) (by omega)
      · exact rangeCheck_sound 5001 5000 second_verified n (by omega) (by omega)
    obtain ⟨k, _, hnext, hlt⟩ := hdesc
    obtain ⟨j, hj⟩ := ih _ hlt hnext (by omega)
    refine ⟨j + k, ?_⟩
    rw [Function.iterate_add_apply]
    exact hj

theorem collatz_prefix_shard2_ok : CollatzPrefixShard2Spec := by
  intro n hlo hhi
  exact verified_through_10000 n (by omega) hhi

#print axioms collatz_prefix_shard2_ok

end CollatzDynamicsDag.CollatzPrefixShard2
