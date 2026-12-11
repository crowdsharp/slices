/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b78_kolmogorov_counting_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b78_kolmogorov_counting_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b78-kolmogorov-counting`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b78-kolmogorov-counting/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Kolmogorov Incompressibility Pigeonhole Lemma: Drives incompressibility-method lower bounds across combinatorics and TCS. -/
noncomputable def lemma_b78_kolmogorov_counting_spec : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k ≤ n → (∑ l ∈ Finset.range (n - k), 2 ^ l) = 2 ^ (n - k) - 1 ∧ 2 ^ n - (2 ^ (n - k) - 1) > 2 ^ n - 2 ^ (n - k)

theorem target_lemma : lemma_b78_kolmogorov_counting_spec := by
  have geom (m : ℕ) : (∑ l ∈ Finset.range m, 2^l) + 1 = 2^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
  intro n k hk hkn
  have hp : 0 < 2 ^ (n-k) := Nat.pow_pos (by decide)
  have hle : 2 ^ (n-k) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n k)
  have hg := geom (n-k)
  exact ⟨by omega, by omega⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
