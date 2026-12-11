import Mathlib.Combinatorics.SetFamily.KruskalKatona

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-kruskal-katona-colex-shadow/ (exclude .lake/) -/



open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Kruskal–Katona Simplicial Lower-Shadow & Lovász Real-Binomial Bound Theorem (`summit-kruskal-katona-colex-shadow`):
    If F is a family of k-element subsets of size |F| ≥ C(m, k) (or Lovász real x ≥ k − 1 with |F| = C(x, k)), then its (k − 1)-element lower shadow ∂F = {B : |B| = k − 1, ∃ A ∈ F, B ⊆ A} has size |∂F| ≥ C(m, k − 1)!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-kruskal-katona-colex-shadow/`. -/
def target_conjecture : Prop :=
  ∀ (n m k : ℕ) (F : Finset (Finset (Fin n))),
    1 ≤ k → k ≤ m → m ≤ n →
    (∀ A ∈ F, A.card = k) →
    Nat.choose m k ≤ F.card →
    let shadow := (Finset.univ.powersetCard (k - 1)).filter (fun B => ∃ A ∈ F, B ⊆ A)
    Nat.choose m (k - 1) ≤ shadow.card

end SharpBounds

namespace SharpBounds

theorem target_theorem : target_conjecture := by
  intro n m k F hk hkm hmn hF hcard
  have hsized : (F : Set (Finset (Fin n))).Sized k := hF
  have hbound := Finset.kruskal_katona_lovasz_form hk hkm hmn hsized hcard
  change Nat.choose m (k - 1) ≤ (Finset.shadow F).card at hbound
  refine hbound.trans (Finset.card_le_card ?_)
  intro B hB
  obtain ⟨A, hA, hsub, hcards⟩ := Finset.mem_shadow_iff_exists_mem_card_add_one.mp hB
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ⟨A, hA, hsub⟩⟩
  have hkA := hF A hA
  omega

end SharpBounds

#print axioms SharpBounds.target_theorem
