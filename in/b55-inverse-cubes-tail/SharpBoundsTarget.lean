import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under in/b55-inverse-cubes-tail/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Telescoping Inverse-Cube Tail:
    for all `N ≥ 1` and `M : ℕ`, `∑_{k=N+1}^{N+M} 1/k³ ≤ C / (2 N²)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (N M : ℕ), 1 ≤ N →
    (∑ k ∈ Finset.Icc (N + 1) (N + M), (1 : ℝ) / ((k : ℝ) ^ 3)) ≤ C / (2 * (N : ℝ) ^ 2)

private noncomputable def inverseTailMajorant (x : ℝ) : ℝ := 1 / (2 * x^2)

private theorem inverseTailStep (x : ℝ) (hx : 1 ≤ x) :
    (1 : ℝ) / (x + 1)^3 ≤ inverseTailMajorant x - inverseTailMajorant (x+1) := by
  have hp : 0 < x := by linarith
  have hs : 0 < x + 1 := by linarith
  unfold inverseTailMajorant
  field_simp [hp, hs]
  nlinarith only [hx, sq_nonneg x, pow_nonneg hp.le 3, pow_nonneg hp.le 4]

private theorem inverseTailAux (N M : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc (N + 1) (N + M), (1 : ℝ) / ((k : ℝ)^3)) ≤
    inverseTailMajorant N - inverseTailMajorant (N+M : ℕ) := by
  induction M with
  | zero =>
    simp only [Nat.add_zero, sub_self]
    have hempty : Finset.Icc (N+1) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
  | succ M ih =>
    rw [show N + (M+1) = (N+M)+1 by omega]
    rw [Finset.sum_Icc_succ_top (a := N+1) (b := N+M) (by omega)]
    push_cast
    have hNM : (1 : ℝ) ≤ (N+M : ℕ) := by exact_mod_cast (show 1 ≤ N+M by omega)
    have hstep := inverseTailStep (↑(N+M : ℕ)) hNM
    push_cast at ih hstep
    linarith only [ih, hstep]

theorem target_bound : target_pred (1) := by
  intro N M hN
  exact (inverseTailAux N M hN).trans (sub_le_self _ (by unfold inverseTailMajorant; positivity))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
