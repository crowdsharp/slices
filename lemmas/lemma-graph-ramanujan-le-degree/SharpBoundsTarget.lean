import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_graph_ramanujan_le_degree_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_graph_ramanujan_le_degree_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-graph-ramanujan-le-degree`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-graph-ramanujan-le-degree/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Ramanujan Bound Lies Below Degree: 2√(d-1) ≤ d for d ≥ 1. -/
noncomputable def lemma_graph_ramanujan_le_degree_spec : Prop :=
  ∀ d : ℕ, 1 ≤ d → (2 : ℝ) * Real.sqrt ((d : ℝ) - 1) ≤ (d : ℝ)

theorem target_lemma : lemma_graph_ramanujan_le_degree_spec := by
  intro d hd
  have h : Real.sqrt ((d : ℝ)-1) ≤ (d : ℝ)/2 := by
    apply Real.sqrt_le_iff.mpr
    have h₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    exact ⟨by linarith, by nlinarith only [sq_nonneg ((d : ℝ)-2)]⟩
  linarith

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
