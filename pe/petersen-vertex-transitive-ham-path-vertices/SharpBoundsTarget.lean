/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.PetersenVertexTransitiveHamPathVerticesBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : PetersenVertexTransitiveHamPathVerticesBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/petersen-vertex-transitive-ham-path-vertices/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Petersen Graph (Canonical Non-Hamiltonian-Cycle Vertex-Transitive Graph) Maximum Simple Path Vertex Count (C = 10) (`petersen-vertex-transitive-ham-path-vertices`):
    Exact maximum simple-path vertex count C = 10 on the 10-vertex Petersen graph. -/
def PetersenAdj (u v : Fin 10) : Bool :=
  let a := u.val
  let b := v.val
  (a < 5 ∧ b < 5 ∧ ((a + 1) % 5 == b ∨ (b + 1) % 5 == a)) ||
  (5 ≤ a ∧ 5 ≤ b ∧ (((a - 5 + 2) % 5 == b - 5) ∨ ((b - 5 + 2) % 5 == a - 5))) ||
  (a < 5 ∧ b == a + 5) || (b < 5 ∧ a == b + 5)

def PetersenVertexTransitiveHamPathVerticesBound (C : ℝ) : Prop :=
  C ≤ 10 ∧
  ∃ (L : ℕ) (p : Fin (L + 1) → Fin 10),
    Function.Injective p ∧ C ≤ ((L + 1 : ℕ) : ℝ) ∧
    ∀ j : Fin L, PetersenAdj (p j.castSucc) (p j.succ) = true

theorem target_bound : PetersenVertexTransitiveHamPathVerticesBound 10 := by
  let p : Fin 10 → Fin 10 := ![0,1,2,3,4,9,6,8,5,7]
  have hinj : ∀ i j : Fin 10, p i=p j → i=j := by decide +kernel
  refine ⟨by norm_num,9,p,(fun {i j} => hinj i j),by norm_num,?_⟩
  have h : ∀ j : Fin 9, PetersenAdj (p j.castSucc) (p j.succ)=true := by decide +kernel
  exact h

theorem coefficient_ceiling (C : ℝ) (h : PetersenVertexTransitiveHamPathVerticesBound C) : C ≤ 10 := h.1

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
