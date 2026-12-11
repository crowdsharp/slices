/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sh/b78-sheffer-stroke-count/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/- @donor: symmetric-sheffer-truth-tables | Exact classification of symmetric binary Boolean functions exchanging the diagonal truth values. -/
section CrowdSharpDonor

def crowdsharpNand (p : Bool × Bool) : Bool := !(p.1 && p.2)
def crowdsharpNor (p : Bool × Bool) : Bool := !(p.1 || p.2)

theorem crowdsharpNand_ne_nor : crowdsharpNand ≠ crowdsharpNor := by
  intro h
  have v := congrFun h (true,false)
  simp [crowdsharpNand, crowdsharpNor] at v

theorem crowdsharp_symmetric_truth_tables (f : Bool × Bool → Bool) :
    (f (false,false) = true ∧ f (true,true) = false ∧ f (false,true) = f (true,false)) ↔
    f = crowdsharpNand ∨ f = crowdsharpNor := by
  constructor
  · rintro ⟨h₀,h₁,hs⟩
    cases h : f (false,true)
    · right
      funext p
      rcases p with ⟨x,y⟩
      cases x <;> cases y <;> simp_all [crowdsharpNor]
    · left
      funext p
      rcases p with ⟨x,y⟩
      cases x <;> cases y <;> simp_all [crowdsharpNand]
  · rintro (rfl | rfl) <;> decide

example : crowdsharpNand (true,true) = false := rfl

end CrowdSharpDonor
/- @end_donor -/

namespace SharpBounds

/-- Count of functionally complete single binary connectives (`NAND`, `NOR`): `2 ≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (Bool × Bool → Bool),
    (∀ f, f ∈ S ↔ f (false, false) = true ∧ f (true, true) = false ∧ f (false, true) = f (true, false)) →
    C ≤ (S.card : ℝ)

theorem target_bound : target_pred 2 := by
  classical
  intro S h
  have hS : S = {crowdsharpNand, crowdsharpNor} := by
    ext f
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (h f).trans (crowdsharp_symmetric_truth_tables f)
  rw [hS, Finset.card_pair crowdsharpNand_ne_nor]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
