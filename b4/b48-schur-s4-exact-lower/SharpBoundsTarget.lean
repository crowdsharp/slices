import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Bitwise

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sc/b48-schur-s4-exact-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Schur number `S(4) ≥ C`:
    existence of a `4`-coloring of `{1, ..., N}` (`C ≤ N`) with no monochromatic solution to `x + y = z`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (N : ℕ) (c : Fin N → Fin 4),
    C ≤ (N : ℝ) ∧
    ∀ a b d : Fin N, (a.1 + 1) + (b.1 + 1) = (d.1 + 1) →
      ¬ (c a = c b ∧ c b = c d)

private def witness (a : Fin 44) : Fin 4 :=
  (#[0, 1, 1, 0, 2, 2, 3, 2, 0, 1, 1, 0, 3, 0, 1, 1, 2, 3, 2, 0, 3, 3, 3, 3, 0, 2, 3, 2, 1, 2, 0, 3, 0, 1, 1, 0, 2, 0, 2, 2, 0, 1, 1, 0] : Array (Fin 4)).getD a.val 0

private def mask (col : Fin 4) : ℕ :=
  (#[10072789362953, 6623108056582, 894058168496, 2230456384] : Array ℕ).getD col.val 0

private theorem witness_check (a : Fin 44) :
    (mask (witness a)).testBit a.val = true ∧
      mask (witness a) &&& (mask (witness a) >>> (a.val+1)) = 0 := by
  have h : ∀ a : Fin 44, (mask (witness a)).testBit a.val = true ∧
      mask (witness a) &&& (mask (witness a) >>> (a.val+1)) = 0 := by decide +kernel
  exact h a

theorem target_bound : target_pred (44) := by
  refine ⟨44,witness,le_rfl,?_⟩
  intro a b d hsum ⟨hab,hbd⟩
  have hB := (witness_check b).1
  have hD := (witness_check d).1
  rw [← hab] at hB
  rw [← hbd, ← hab] at hD
  have h := congrArg (fun x : ℕ => x.testBit b.val) (witness_check a).2
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.zero_testBit] at h
  rw [show a.val+1+b.val=d.val by omega,hB,hD] at h
  contradiction

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
