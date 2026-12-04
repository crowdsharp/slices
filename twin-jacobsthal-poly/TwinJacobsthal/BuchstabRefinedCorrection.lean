import TwinJacobsthal.BuchstabNormalizedChain

namespace TwinJacobsthal
variable {ι : Type*} [DecidableEq ι]

theorem sieveRemainder_eq_nontrivial_add_one (Q : Finset ι) (lam : Finset ι → ℚ)
    (w : ι → ℚ) (h : lam ∅ = 1) :
    sieveRemainder Q lam w = nontrivialSieveRemainder Q lam w + 1 := by
  rw [sieveRemainder_eq_nontrivial, h, abs_one]

/-- A normalized subbranch contributes its omitted empty-divisor term as well. -/
theorem nontrivialSieveRemainder_step_corrected (Q : Finset ι) (p : ι) (hp : p ∉ Q)
    (a b : Finset ι → ℚ) (w : ι → ℚ) (hb : b ∅ = 1) :
    nontrivialSieveRemainder (insert p Q) (buchstabStep p a b) w =
      nontrivialSieveRemainder Q a w + w p * nontrivialSieveRemainder Q b w + w p := by
  rw [nontrivialSieveRemainder_buchstabStep Q p hp,
    sieveRemainder_eq_nontrivial_add_one Q b w hb]
  ring

theorem buchstabStages_length (Q : Finset ι) (ps : List ι) :
    (buchstabStages Q ps).length = ps.length := by
  induction ps generalizing Q with
  | nil => rfl
  | cons p ps ih => simp [buchstabStages, ih]

/-- Expressing all subbranches by refined norms requires one weighted unit per stage. -/
theorem nontrivialSieveRemainder_chain_corrected (Q : Finset ι) (ps : List ι)
    (hf : BuchstabFresh Q ps) (a : Finset ι → ℚ) (b : ι → Finset ι → ℚ)
    (w : ι → ℚ) (hb : ∀ t ∈ buchstabStages Q ps, b t.1 ∅ = 1) :
    nontrivialSieveRemainder (buchstabChainSupport Q ps) (buchstabChain ps a b) w =
      nontrivialSieveRemainder Q a w +
        ((buchstabStages Q ps).map (fun t => w t.1 * nontrivialSieveRemainder t.2 (b t.1) w)).sum +
        ((buchstabStages Q ps).map (fun t => w t.1)).sum := by
  induction ps generalizing Q a with
  | nil => simp [buchstabChainSupport, buchstabChain, buchstabStages]
  | cons p ps ih =>
    rw [buchstabChainSupport, buchstabChain, ih _ hf.2 _ (by
      intro t ht
      exact hb t (by simp [buchstabStages, ht]))]
    rw [nontrivialSieveRemainder_step_corrected Q p hf.1 a (b p) w
      (hb (p, Q) (by simp [buchstabStages]))]
    simp [buchstabStages]
    ring

theorem nontrivialSieveRemainder_chain_two_corrected (Q : Finset ι) (ps : List ι)
    (hf : BuchstabFresh Q ps) (a : Finset ι → ℚ) (b : ι → Finset ι → ℚ)
    (hb : ∀ t ∈ buchstabStages Q ps, b t.1 ∅ = 1) :
    nontrivialSieveRemainder (buchstabChainSupport Q ps) (buchstabChain ps a b) (fun _ => 2) =
      nontrivialSieveRemainder Q a (fun _ => 2) +
        ((buchstabStages Q ps).map (fun t => 2 * nontrivialSieveRemainder t.2 (b t.1) (fun _ => 2))).sum +
        2 * ps.length := by
  rw [nontrivialSieveRemainder_chain_corrected Q ps hf a b (fun _ => 2) hb]
  simp [List.sum_replicate, buchstabStages_length, mul_comm]

theorem nontrivialSieveRemainder_chain_two_strict (Q : Finset ι) (ps : List ι)
    (hf : BuchstabFresh Q ps) (hne : ps ≠ []) (a : Finset ι → ℚ)
    (b : ι → Finset ι → ℚ) (hb : ∀ t ∈ buchstabStages Q ps, b t.1 ∅ = 1) :
    nontrivialSieveRemainder Q a (fun _ => 2) +
      ((buchstabStages Q ps).map (fun t => 2 * nontrivialSieveRemainder t.2 (b t.1) (fun _ => 2))).sum <
      nontrivialSieveRemainder (buchstabChainSupport Q ps) (buchstabChain ps a b) (fun _ => 2) := by
  rw [nontrivialSieveRemainder_chain_two_corrected Q ps hf a b hb]
  have hn : (0 : ℚ) < ps.length := by exact_mod_cast List.length_pos_iff.mpr hne
  linarith

end TwinJacobsthal
