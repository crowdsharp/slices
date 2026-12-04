import TwinJacobsthal.BuchstabFallbackChain

namespace TwinJacobsthal

/-- For general subweights the correction is their actual empty-coefficient mass. -/
theorem nontrivialSieveRemainder_chain_root_correction (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (b : ℕ → Finset ℕ → ℚ)
    (w : ℕ → ℚ) :
    nontrivialSieveRemainder (buchstabChainSupport Q ps) (buchstabChain ps a b) w =
      nontrivialSieveRemainder Q a w +
        ((buchstabStages Q ps).map (fun t => w t.1 * nontrivialSieveRemainder t.2 (b t.1) w)).sum +
        ((buchstabStages Q ps).map (fun t => w t.1 * |b t.1 ∅|)).sum := by
  induction ps generalizing Q a with
  | nil => simp [buchstabChainSupport, buchstabChain, buchstabStages]
  | cons p ps ih =>
    rw [buchstabChainSupport, buchstabChain, ih _ hf.2,
      nontrivialSieveRemainder_buchstabStep Q p hf.1, sieveRemainder_eq_nontrivial]
    simp [buchstabStages]
    ring

def buchstabActiveLowerStages (ts : List (ℕ × Finset ℕ)) (b : ℕ → Finset ℕ → ℚ) : ℕ :=
  (ts.filter (fun t => decide (b t.1 ∅ = 1))).length

theorem buchstab_lower_root_sum (ts : List (ℕ × Finset ℕ))
    (b : ℕ → Finset ℕ → ℚ) (hb : ∀ t ∈ ts, b t.1 ∅ = 0 ∨ b t.1 ∅ = 1) :
    (ts.map (fun t => (2 : ℚ) * |b t.1 ∅|)).sum = 2 * buchstabActiveLowerStages ts b := by
  induction ts with
  | nil => simp [buchstabActiveLowerStages]
  | cons t ts ih =>
    have ht := hb t (by simp)
    have hi := ih (fun u hu => hb u (by simp [hu]))
    rcases ht with hz | hz
    · simpa [buchstabActiveLowerStages, hz] using hi
    · simp [buchstabActiveLowerStages, hz] at hi ⊢
      linarith

/-- Only normalized lower subbranches contribute the extra 2; zero fallbacks contribute 0. -/
theorem nontrivialSieveRemainder_upper_chain_active_correction (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (b : ℕ → Finset ℕ → ℚ) (rb : ℕ → ℚ)
    (hb : ∀ t ∈ buchstabStages Q ps, BuchstabLowerBranch t.2 (b t.1) (rb t.1)) :
    nontrivialSieveRemainder (buchstabChainSupport Q ps) (buchstabChain ps a b) (fun _ => 2) =
      nontrivialSieveRemainder Q a (fun _ => 2) +
        ((buchstabStages Q ps).map (fun t => 2 * nontrivialSieveRemainder t.2 (b t.1) (fun _ => 2))).sum +
        2 * buchstabActiveLowerStages (buchstabStages Q ps) b := by
  rw [nontrivialSieveRemainder_chain_root_correction Q ps hf]
  rw [buchstab_lower_root_sum _ b (fun t ht => (hb t ht).root_coefficient)]

theorem buchstabActiveLowerStages_le_length (ts : List (ℕ × Finset ℕ))
    (b : ℕ → Finset ℕ → ℚ) : buchstabActiveLowerStages ts b ≤ ts.length := by
  exact List.length_filter_le _ _

theorem buchstabActiveLowerStages_zero (ts : List (ℕ × Finset ℕ)) :
    buchstabActiveLowerStages ts (fun _ _ => 0) = 0 := by
  simp [buchstabActiveLowerStages]

theorem buchstabActiveLowerStages_normalized (ts : List (ℕ × Finset ℕ))
    (b : ℕ → Finset ℕ → ℚ) (hb : ∀ t ∈ ts, b t.1 ∅ = 1) :
    buchstabActiveLowerStages ts b = ts.length := by
  unfold buchstabActiveLowerStages
  congr 1
  exact List.filter_eq_self.mpr (by simpa using hb)

end TwinJacobsthal
