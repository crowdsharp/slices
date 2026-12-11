import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b77_stanley_gorenstein_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b77_stanley_gorenstein_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b77-stanley-gorenstein`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b77-stanley-gorenstein/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Stanley Gorenstein h-Vector Symmetry Criterion: Links Gorenstein commutative rings to Dehn–Sommerville polytope duality. -/
noncomputable def lemma_b77_stanley_gorenstein_spec : Prop :=
  ∀ (s : ℕ) (h : ℕ → ℤ), (∀ i ≤ s, h i = h (s - i)) → (∑ i ∈ Finset.range (s + 1), h i) = (∑ i ∈ Finset.range (s + 1), h (s - i))

theorem target_lemma : lemma_b77_stanley_gorenstein_spec := by
  intro s h hs
  apply Finset.sum_congr rfl
  intro i hi
  exact hs i (by have := Finset.mem_range.mp hi; omega)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
