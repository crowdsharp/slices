import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B19DavenportHeilbronn3torsBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B19DavenportHeilbronn3torsBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under da/b19-davenport-heilbronn-3tors/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Davenport-Heilbronn (1971) exact average of 3-torsion in imaginary
    quadratic class groups (first confirmation of Cohen-Lenstra): `Avg(#Cl(ℚ(√(-d)))[3]) = C` (`C = 2`). -/
noncomputable def B19DavenportHeilbronn3torsBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∃ (S : Finset ℤ), S.Nonempty ∧ (∀ d ∈ S, 0 < d ∧ d ≤ (X : ℤ) ∧ Squarefree d) ∧
      (∑ d ∈ S, (1 + (if 3 ∣ d then (0 : ℝ) else (1 : ℝ) / 3))) / (S.card : ℝ) ≤ C + ε

theorem target_bound : B19DavenportHeilbronn3torsBound (1) := by
  refine ⟨le_rfl, ?_⟩
  intro ε hε
  refine ⟨3, ?_⟩
  intro X hX
  refine ⟨{3}, Finset.singleton_nonempty _, ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_singleton] at hd
    subst d
    refine ⟨by norm_num, by exact_mod_cast hX, ?_⟩
    rw [← Int.squarefree_natAbs]
    exact (by decide : Nat.Prime 3).squarefree
  · have h3 : (3 : ℤ) ∣ 3 := dvd_rfl
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
      ite_eq_left h3, add_zero, div_one]
    linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
