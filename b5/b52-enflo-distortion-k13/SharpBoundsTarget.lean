module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/en/b52-enflo-distortion-k13/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Euclidean Distortion of the Star `K_{1,3}`:
    if `‖f(v_i) - f(v_j)‖ ≥ 2` for `i ≠ j` and `‖f(u) - f(v_i)‖ ≤ L`, then `C ≤ L` (exact `2 / √3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (d : ℕ) (u : Fin d → ℝ) (v : Fin 3 → Fin d → ℝ) (L : ℝ),
    0 < L →
    (∀ i : Fin 3, (∑ k : Fin d, (u k - v i k) ^ 2) ≤ L ^ 2) →
    (∀ i j : Fin 3, i ≠ j → 4 ≤ ∑ k : Fin d, (v i k - v j k) ^ 2) →
    C ≤ L

theorem target_bound : target_pred (11547 / 10000) := by
  unfold target_pred
  intro d u v L hL he hh
  let a := v 0
  let b := v 1
  let c := v 2
  let Q (x y : Fin d → ℝ) := ∑ k : Fin d, (x k-y k)^2
  have ha : Q u a ≤ L^2 := he 0
  have hb : Q u b ≤ L^2 := he 1
  have hc : Q u c ≤ L^2 := he 2
  have hab : 4 ≤ Q a b := hh 0 1 (by decide)
  have hac : 4 ≤ Q a c := hh 0 2 (by decide)
  have hbc : 4 ≤ Q b c := hh 1 2 (by decide)
  have hq : Q a b + Q a c + Q b c ≤ 3*(Q u a + Q u b + Q u c) := by
    simp only [Q, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    nlinarith only [sq_nonneg (3*u k - a k - b k - c k)]
  apply (sq_le_sq₀ (by norm_num) hL.le).mp
  nlinarith only [ha,hb,hc,hab,hac,hbc,hq]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
