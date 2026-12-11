/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-vcg-truthful-mechanism-design`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-vcg-truthful-mechanism-design/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Grand Problem Specification — Vickrey–Clarke–Groves (VCG) Dominant-Strategy Truthfulness & Individual Rationality (`summit-vcg-truthful-mechanism-design`):
    Decomposed into Groves dominant-strategy incentive compatibility + Clarke pivot nonnegativity/IR: 100% welfare-optimal truthful auctions.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-vcg-truthful-mechanism-design/`. -/
def target_conjecture : Prop :=
  ∀ (n K : ℕ) (v b : Fin n → Fin K → ℝ) (ω_truth ω_lie : Fin K) (ω_without : Fin n → Fin K),
    1 ≤ K →
    (∀ (i : Fin n) (ω : Fin K), 0 ≤ v i ω) →
    (∀ ω : Fin K, (∑ j : Fin n, b j ω) ≤ (∑ j : Fin n, b j ω_lie)) →
    (∀ (i : Fin n) (ω : Fin K),
      (v i ω + ∑ j ∈ Finset.univ.erase i, b j ω) ≤ (v i ω_truth + ∑ j ∈ Finset.univ.erase i, b j ω_truth)) →
    (∀ (i : Fin n) (ω : Fin K),
      (∑ j ∈ Finset.univ.erase i, b j ω) ≤ (∑ j ∈ Finset.univ.erase i, b j (ω_without i))) →
    ∀ i : Fin n,
      let p_truth := (∑ j ∈ Finset.univ.erase i, b j (ω_without i)) - (∑ j ∈ Finset.univ.erase i, b j ω_truth)
      let p_lie   := (∑ j ∈ Finset.univ.erase i, b j (ω_without i)) - (∑ j ∈ Finset.univ.erase i, b j ω_lie)
      0 ≤ p_truth ∧ p_truth ≤ v i ω_truth ∧ (v i ω_lie - p_lie ≤ v i ω_truth - p_truth)

theorem target_theorem : target_conjecture := by
  intro n K v b truth lie without _ _ _ htruth hwithout i
  dsimp only
  refine ⟨sub_nonneg.mpr (hwithout i truth), ?_, ?_⟩
  · have h := htruth i (without i)
    have hv := ‹∀ (i : Fin n) (ω : Fin K), 0 ≤ v i ω› i (without i)
    linarith
  · linarith only [htruth i lie]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
