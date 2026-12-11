import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_marcus_tardos_wide_column_pigeonhole/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Marcus–Tardos Wide-Column Pigeonhole Embedding Lemma (> (k − 1) C(b, k) Columns of Weight ≥ k Forces Any π ∈ S_k) (`lemma-marcus-tardos-wide-column-pigeonhole`): Proves the core pigeonhole step of Marcus & Tardos (2004): if more than (k − 1) · C(b, k) columns of a b-row binary matrix each contain at least k ones, some k-element row subset appears in at least k columns, forming a k × k all-ones submatrix that contains every k × k permutation pattern. -/
def lemma_marcus_tardos_wide_column_pigeonhole_spec : Prop :=
  ∀ (b m k : ℕ), 1 ≤ k → k ≤ b →
    (k - 1) * Nat.choose b k < m →
    ∀ (B : Fin b → Fin m → Bool),
      (∀ j : Fin m, k ≤ (Finset.univ.filter (fun i : Fin b => B i j = true)).card) →
      ∀ π : Equiv.Perm (Fin k),
        ∃ (r : Fin k → Fin b) (c : Fin k → Fin m),
          StrictMono r ∧ StrictMono c ∧
          ∀ i : Fin k, B (r i) (c (π i)) = true

theorem target_lemma : lemma_marcus_tardos_wide_column_pigeonhole_spec := by
  classical
  intro b m k hk hkb hm B hB π
  choose rows hsub hcard using fun j => Finset.exists_subset_card_eq (hB j)
  let R := (Finset.univ : Finset (Fin b)).powersetCard k
  have hmem (j : Fin m) (hj : j ∈ Finset.univ) : rows j ∈ R :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard j⟩
  have hsize : R.card * (k - 1) < (Finset.univ : Finset (Fin m)).card := by
    simpa only [R, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.mul_comm] using hm
  obtain ⟨S, hS, hfiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmem hsize
  have hkfiber : k ≤ (Finset.univ.filter fun j => rows j = S).card := by omega
  obtain ⟨T, hTsub, hT⟩ := Finset.exists_subset_card_eq hkfiber
  let r := S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2
  let c := T.orderEmbOfFin hT
  refine ⟨r, c, r.strictMono, c.strictMono, ?_⟩
  intro i
  have hcol : rows (c (π i)) = S :=
    (Finset.mem_filter.mp (hTsub (Finset.orderEmbOfFin_mem _ _ _))).2
  have hr : r i ∈ S := Finset.orderEmbOfFin_mem _ _ _
  rw [← hcol] at hr
  exact (Finset.mem_filter.mp (hsub _ hr)).2

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
