import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.HypercubeQ4AntipodalMengerPathsBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : HypercubeQ4AntipodalMengerPathsBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hy/hypercube-q4-antipodal-menger-paths/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 4-Dimensional Hypercube Q₄ Antipodal Internally Vertex-Disjoint Paths (0000 → 1111, k ≥ C = 4) (`hypercube-q4-antipodal-menger-paths`):
    Exact maximum count C = 4 of internally vertex-disjoint paths between antipodes of Q_4. -/
def HypercubeQ4AntipodalMengerPathsBound (C : ℝ) : Prop :=
  C ≤ 4 ∧
  ∃ (k : ℕ) (path : Fin k → Fin 5 → (Fin 4 → Bool)),
    C ≤ (k : ℝ) ∧
    (∀ r : Fin k, path r 0 = (fun _ => false) ∧ path r 4 = (fun _ => true)) ∧
    (∀ r : Fin k, ∀ j : Fin 4,
      (Finset.univ.filter (fun i : Fin 4 => path r j.castSucc i ≠ path r j.succ i)).card = 1) ∧
    (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      ∀ i₁ i₂ : Fin 3, path r₁ i₁.succ.castSucc ≠ path r₂ i₂.succ.castSucc)

private def cyclic_path (r : Fin 4) (j : Fin 5) (i : Fin 4) : Bool :=
  decide ((i.val + 4 - r.val) % 4 < j.val)

theorem target_bound : HypercubeQ4AntipodalMengerPathsBound (4) := by
  refine ⟨le_rfl, 4, cyclic_path, by norm_num, ?_, ?_, ?_⟩ <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
