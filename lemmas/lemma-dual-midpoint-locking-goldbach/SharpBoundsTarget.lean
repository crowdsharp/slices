import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-dual-midpoint-locking-goldbach/ -/



namespace CrowdSharp.Lemmas

/-- Dual s² - d² midpoint locking: if s² - d² has ≤ r + 1 prime factors and s - d > 1 is prime, then 2s = (s - d) + (s + d) = p + P_r. -/
def dual_midpoint_locking_spec : Prop :=
  ∀ (s d r : ℕ), d < s → Nat.Prime (s - d) →
    (s ^ 2 - d ^ 2).primeFactorsList.length ≤ r + 1 →
    ∃ p m : ℕ, Nat.Prime p ∧ 1 ≤ m ∧ 2 * s = p + m ∧ m.primeFactorsList.length ≤ r

theorem target_lemma : dual_midpoint_locking_spec := by
  intro s d r hds hp hlen
  have hsd : d ≤ s := hds.le
  have hsq : d ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hsd _
  have hdiff : s ^ 2 - d ^ 2 = (s - d) * (s + d) := by
    zify [hsd, hsq]
    ring
  have hpos : 1 ≤ s + d := by omega
  have hnz : s + d ≠ 0 := by omega
  have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hnz
  rw [hdiff, hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp] at hlen
  simp only [List.length_cons, List.length_nil, zero_add] at hlen
  exact ⟨s - d, s + d, hp, hpos, by omega, by omega⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
