/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-erdos-ko-rado-intersecting-ksets`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-erdos-ko-rado-intersecting-ksets/ (exclude .lake/) -/

import Mathlib.Combinatorics.SetFamily.KruskalKatona

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Erdős–Ko–Rado Intersecting k-Uniform Family & Katona Circle-Counting Theorem (`summit-erdos-ko-rado-intersecting-ksets`):
    For every 1 ≤ k and n ≥ 2k, every pairwise-intersecting family F of k-element subsets of Fin n has cardinality |F| ≤ C(n − 1, k − 1), attained by stars {S : x₀ ∈ S}.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-erdos-ko-rado-intersecting-ksets/`. -/
def target_conjecture : Prop :=
  ∀ (n k : ℕ) (F : Finset (Finset (Fin n))),
    1 ≤ k → 2 * k ≤ n →
    (∀ A ∈ F, A.card = k) →
    (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
    F.card ≤ Nat.choose (n - 1) (k - 1)

theorem target_theorem : target_conjecture := by
  classical
  intro n k F _ hk hsize hinter
  apply Finset.erdos_ko_rado
  · intro A hA B hB hab
    obtain ⟨a,ha⟩ := hinter A hA B hB
    have h := Finset.mem_inter.mp ha
    exact Finset.disjoint_left.mp hab h.1 h.2
  · exact hsize
  · omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
