/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.YaoMinimaxDistributionalRatioBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : YaoMinimaxDistributionalRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ya/yao-minimax-distributional-ratio/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Yao Distributional-to-Randomized Complexity Ratio Factor (`yao-minimax-distributional-ratio`):
    Exact sharp multiplier C = 1 in Yao's randomized-vs-distributional minimax inequality. -/
def YaoMinimaxDistributionalRatioBound (C : ℝ) : Prop :=
  ∀ (A X : ℕ) (cost : Fin A → Fin X → ℝ) (p : Fin A → ℝ) (μ : Fin X → ℝ),
    1 ≤ A → 1 ≤ X →
    (∀ (a : Fin A) (x : Fin X), 0 ≤ cost a x) →
    (∀ a : Fin A, 0 ≤ p a) → (∑ a : Fin A, p a = 1) →
    (∀ x : Fin X, 0 ≤ μ x) → (∑ x : Fin X, μ x = 1) →
    ∃ (a_best : Fin A) (x_worst : Fin X),
      C * (∑ x : Fin X, μ x * cost a_best x) ≤ (∑ a : Fin A, p a * cost a x_worst)

private theorem sandwich {m : ℕ} (w v : Fin m → ℝ) (hm : 1 ≤ m)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∃ i, v i ≤ ∑ j, w j * v j) ∧ (∃ k, (∑ j, w j * v j) ≤ v k) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ v hne
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ v hne
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (hw j))
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j)) (hw j))
  rw [← Finset.sum_mul, hs, one_mul] at hl hu
  exact ⟨⟨i, hl⟩, ⟨k, hu⟩⟩

private theorem swapAverage {A X : ℕ} (cost : Fin A → Fin X → ℝ)
    (p : Fin A → ℝ) (μ : Fin X → ℝ) :
    (∑ a, p a * (∑ x, μ x * cost a x)) = ∑ x, μ x * (∑ a, p a * cost a x) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring

theorem target_bound : YaoMinimaxDistributionalRatioBound 1 := by
  intro A X cost p μ hA hX _ hp hps hμ hμs
  obtain ⟨a, ha⟩ := (sandwich p (fun a => ∑ x, μ x * cost a x) hA hp hps).1
  obtain ⟨x, hx⟩ := (sandwich μ (fun x => ∑ a, p a * cost a x) hX hμ hμs).2
  rw [swapAverage cost p μ] at ha
  exact ⟨a, x, by simpa only [one_mul] using ha.trans hx⟩

theorem coefficient_ceiling (C : ℝ) (h : YaoMinimaxDistributionalRatioBound C) : C ≤ 1 := by
  obtain ⟨a, x, hx⟩ := h 1 1 (fun _ _ => 1) (fun _ => 1) (fun _ => 1)
    le_rfl le_rfl (fun _ _ => zero_le_one) (fun _ => zero_le_one) (by simp)
    (fun _ => zero_le_one) (by simp)
  simpa using hx

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
