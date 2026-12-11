/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ThrackleBipartitePlanarEdgeRatioBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ThrackleBipartitePlanarEdgeRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/th/thrackle-bipartite-planar-edge-ratio/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Bipartite Planar Thrackle-Candidate Edge-to-Vertex Slope (|E| ≤ C · n for Bipartite C₄-Free Planar Graphs) (`thrackle-bipartite-planar-edge-ratio`):
    Exact sharp girth-6 Euler planar edge slope C = 3/2 underlying the Lovasz-Pach-Szegedy bipartite thrackle bound. -/
def ThrackleBipartitePlanarEdgeRatioBound (C : ℝ) : Prop :=
  ∀ (V E F : ℕ),
    6 ≤ V →
    V + F ≥ E + 2 →
    6 * F ≤ 2 * E →
    (E : ℝ) ≤ C * (V : ℝ)

theorem target_bound : ThrackleBipartitePlanarEdgeRatioBound (3 / 2) := by
  intro V E F _ hEuler hFace
  have h₁ : (E : ℝ) + 2 ≤ (V : ℝ) + F := by exact_mod_cast hEuler
  have h₂ : (6 : ℝ) * F ≤ 2 * E := by exact_mod_cast hFace
  linarith

theorem coefficient_floor (C : ℝ) (h : ThrackleBipartitePlanarEdgeRatioBound C) :
    (3 / 2 : ℝ) ≤ C := by
  by_contra! hc
  have hp : 0 < 3 - 2 * C := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (2*C/(3-2*C)))
  have hk₂ : 2 ≤ k := by
    exact_mod_cast (le_max_left (2:ℝ) (2*C/(3-2*C))).trans hk.le
  have hcontra : 2*C < (k:ℝ)*(3-2*C) :=
    (div_lt_iff₀ hp).mp ((le_max_right (2:ℝ) (2*C/(3-2*C))).trans_lt hk)
  have hbound := h (2*k+2) (3*k) k (by omega) (by omega) (by omega)
  push_cast at hbound
  linarith

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
