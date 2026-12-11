import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0774-qkd-speed-limits-qma-qv`) feeding `summit-qkd-speed-limits-qma-qv` (BB84 QKD, Margolus–Levitin Speed Limits, QMA & Quantum Volume Summit):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (37, 20)) -/
def w12_s0d_0774_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((37 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (20 : ℝ) * (f (j + 1) - f j))) =
      (37 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (20 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0774_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
