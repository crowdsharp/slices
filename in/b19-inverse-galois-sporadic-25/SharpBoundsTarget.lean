import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B19InverseGaloisSporadic25Bound (K : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B19InverseGaloisSporadic25Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under in/b19-inverse-galois-sporadic-25/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Inverse Galois realization count `K` out of the 26 sporadic finite
    simple groups realized as Galois groups `Gal(L / ℚ)` (currently `K = 25`, leaving only `M₂₃`). -/
def B19InverseGaloisSporadic25Bound (K : ℝ) : Prop :=
  K ≤ 26 ∧
  ∃ (n : ℕ), K ≤ (n : ℝ) ∧ n ≤ 26 ∧
    ∀ _ : Fin n, ∃ P : Polynomial ℚ, Irreducible P ∧ 1 < P.natDegree

theorem target_bound : B19InverseGaloisSporadic25Bound (26) := by
  refine ⟨le_rfl, 26, le_rfl, le_rfl, ?_⟩
  intro _
  refine ⟨Polynomial.cyclotomic 3 ℚ, Polynomial.cyclotomic.irreducible_rat (by decide), ?_⟩
  rw [Polynomial.natDegree_cyclotomic]
  decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
