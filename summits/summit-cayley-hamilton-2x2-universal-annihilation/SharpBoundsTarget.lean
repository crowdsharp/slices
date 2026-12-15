/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-cayley-hamilton-2x2-universal-annihilation`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-cayley-hamilton-2x2-universal-annihilation/ (exclude .lake/) -/

import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Universal 2×2 Cayley–Hamilton Annihilation (A² − tr(A) A + det(A) I = 0 over Every Commutative Ring) (`summit-cayley-hamilton-2x2-universal-annihilation`):
    Every 2×2 matrix A over any commutative ring R (even with zero divisors and no eigenvalues!) identically satisfies its characteristic equation A² − (A₀₀ + A₁₁) A + (A₀₀ A₁₁ − A₀₁ A₁₀) I = 0, forcing A² = 0 whenever tr(A) = det(A) = 0!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-cayley-hamilton-2x2-universal-annihilation/`. -/
def tr2 {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : R := A 0 0 + A 1 1
def det2 {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : R := A 0 0 * A 1 1 - A 0 1 * A 1 0

def target_conjecture : Prop :=
  ∀ {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R),
    A * A - tr2 A • A + det2 A • (1 : Matrix (Fin 2) (Fin 2) R) = 0

theorem target_theorem : target_conjecture := by
  intro R hR A
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tr2, det2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
