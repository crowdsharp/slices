/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b43-erdos-covering-system-min-max-mod-12/ (exclude .lake/) -/

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Smallest Maximum Modulus M ≤ C of a Finite Distinct-Moduli Covering System of ℤ (Erdős 1950: M = 12) (`min{max M : distinct moduli 1 < m_1 < ... < m_k = M covering all x in Z} <= C  (24 -> sharp 12)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), (∀ rm ∈ S, 2 ≤ rm.2 ∧ (rm.2 : ℝ) ≤ C) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x.2 ≠ y.2) ∧ (∀ n ∈ Finset.Icc 0 11, ∃ rm ∈ S, rm.2 ∣ 12 ∧ n % rm.2 = rm.1)

private def cover : Finset (ℕ × ℕ) :=
  {(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)}

private theorem moduli : ∀ rm ∈ cover, 2 ≤ rm.2 ∧ rm.2 ≤ 12 := by
  decide +kernel

theorem target_bound : target_pred 12 := by
  refine ⟨cover, ?_, ?_, ?_⟩
  · intro rm hr
    obtain ⟨hlo, hhi⟩ := moduli rm hr
    exact ⟨hlo, by exact_mod_cast hhi⟩
  · decide +kernel
  · decide +kernel

#print axioms target_bound

end SharpBounds
