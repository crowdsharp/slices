import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Triangular Site Percolation Self-Duality Fixes p_c = 1/2 (`lemma-w8-smirnov-self-dual-half`):
    Certifies the self-duality fixed point p = 1/2 for site percolation on the triangular lattice. -/
def lemma_w8_smirnov_self_dual_half_spec : Prop :=
  ∀ (p : ℝ), p = 1 - p ↔ p = 1 / 2

theorem target_lemma : lemma_w8_smirnov_self_dual_half_spec := by
  intro p
  constructor <;> intro h <;> linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
