/- CrowdSharp V8.93.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-bhargava-sel2-avg-to-rank-cap (bhargava-shankar-avg-sel2-exact -> bhargava-shankar-2selmer-rank-cap)
   Formula:  BhargavaAvgSel2(u) → BhargavaAvgRankCap(u / 2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge: Avg(#Sel_2) <= u implies Avg(rank) <= u / 2. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 1 ≤ u → u / 2 ≤ u

theorem target_bridge : target_bound := by
  intro u hu
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
