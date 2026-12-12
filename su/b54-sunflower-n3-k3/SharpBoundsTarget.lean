import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

namespace Sunflower344

def triple : Fin 20 → Finset (Fin 12) :=
  ![{0, 1, 2},
    {0, 1, 3},
    {0, 2, 4},
    {0, 3, 5},
    {0, 4, 5},
    {1, 2, 5},
    {1, 3, 4},
    {1, 4, 5},
    {2, 3, 4},
    {2, 3, 5},
    {6, 7, 8},
    {6, 7, 9},
    {6, 8, 10},
    {6, 9, 11},
    {6, 10, 11},
    {7, 8, 11},
    {7, 9, 10},
    {7, 10, 11},
    {8, 9, 10},
    {8, 9, 11}]

def family : Finset (Finset (Fin 12)) :=
  Finset.univ.image triple

theorem triple_card (a : Fin 20) : (triple a).card = 3 := by
  fin_cases a <;> decide

theorem triple_inj : Function.Injective triple := by
  intro a b
  revert b
  fin_cases a <;> decide +kernel

set_option maxRecDepth 8192 in
theorem checked (a b c : Fin 20) :
    ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ triple a ∩ triple b = triple a ∩ triple c ∧
      triple a ∩ triple b = triple b ∩ triple c) := by
  revert b c
  fin_cases a <;> decide +kernel

end Sunflower344

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under su/b54-sunflower-n3-k3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Sunflower Number `f(3, 3) ≥ C` (exact `20`):
    existence of a family of 3-sets of cardinality `≥ C` containing no 3-petal sunflower. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (v : ℕ) (F : Finset (Finset (Fin v))),
    C ≤ (F.card : ℝ) ∧
    (∀ A ∈ F, A.card = 3) ∧
    ¬ ∃ A ∈ F, ∃ B ∈ F, ∃ D ∈ F,
      A ≠ B ∧ A ≠ D ∧ B ≠ D ∧ A ∩ B = A ∩ D ∧ A ∩ B = B ∩ D

theorem target_bound : target_pred (20) := by
  classical
  open Sunflower344 in
  refine ⟨12, family, ?_, ?_, ?_⟩
  · have hc : family.card = 20 := by
      rw [family, Finset.card_image_of_injective _ triple_inj, Finset.card_univ,
        Fintype.card_fin]
    rw [hc]
    norm_num
  · intro A hA
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
    exact triple_card a
  · rintro ⟨A, hA, B, hB, D, hD, hAB, hAD, hBD, h1, h2⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
    exact checked a b c ⟨fun h => hAB (congrArg triple h), fun h => hAD (congrArg triple h),
      fun h => hBD (congrArg triple h), h1, h2⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
