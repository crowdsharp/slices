/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BirkhoffPermutationMaxTraceFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BirkhoffPermutationMaxTraceFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/birkhoff-permutation-max-trace-floor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Doubly Stochastic Maximum Permutation-Trace Averaging Floor (∃ σ ∈ S_n, ∑_i M_{i,σ(i)} ≥ C) (`birkhoff-permutation-max-trace-floor`):
    Exact sharp constant C = 1 such that every n x n doubly stochastic matrix admits a permutation transversal summing to at least C. -/
def BirkhoffPermutationMaxTraceFloorBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (M : Fin n → Fin n → ℝ),
    1 ≤ n →
    (∀ i j : Fin n, 0 ≤ M i j) →
    (∀ i : Fin n, ∑ j : Fin n, M i j = 1) →
    (∀ j : Fin n, ∑ i : Fin n, M i j = 1) →
    ∃ σ : Equiv.Perm (Fin n), C ≤ ∑ i : Fin n, M i (σ i)

theorem target_bound : BirkhoffPermutationMaxTraceFloorBound 1 := by
  intro n M hn _ hRow _
  have hp : 0 < n := by omega
  let _ : NeZero n := ⟨hp.ne'⟩
  let cyclic (k : Fin n) : Equiv.Perm (Fin n) := Equiv.addRight k
  let score (k : Fin n) : ℝ := ∑ i, M i (cyclic k i)
  have hsum : (∑ k, score k) = (n : ℝ) := by
    dsimp only [score]
    rw [Finset.sum_comm]
    have hfix (i : Fin n) : ∑ k, M i (cyclic k i) = 1 := by
      rw [← hRow i]
      exact Fintype.sum_equiv (Equiv.addLeft i) (fun k => M i (cyclic k i)) (M i) (fun _ => rfl)
    simp [hfix]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hp⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ score hne
  have hle : (∑ j : Fin n, score j) ≤ (∑ _j : Fin n, score k) :=
    Finset.sum_le_sum (fun j _ => hk j (Finset.mem_univ j))
  have hval : (∑ _j : Fin n, score k) = (n:ℝ) * score k := by simp [nsmul_eq_mul]
  rw [hsum, hval] at hle
  have hn' : (0 : ℝ) < n := by exact_mod_cast hp
  exact ⟨cyclic k, le_of_mul_le_mul_left (by simpa only [mul_one] using hle) hn'⟩

theorem coefficient_ceiling (C : ℝ) (h : BirkhoffPermutationMaxTraceFloorBound C) : C ≤ 1 := by
  obtain ⟨σ, hσ⟩ := h 1 (fun _ _ => 1) (by decide) (fun _ _ => zero_le_one) (fun _ => by simp)
    (fun _ => by simp)
  simpa using hσ

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
