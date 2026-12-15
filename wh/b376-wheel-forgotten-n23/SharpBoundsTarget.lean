import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Wheel Graph W_n Forgotten Index F(W_n) at n = 23 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((23 : ℝ) ^ 3) + 27 * (23 : ℝ))

end SharpBounds

namespace SharpBounds
/-- The hub is 0. The spokes and cycle edges are listed once for a rim of length at least three. -/
def wheelEdges (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).map (fun j => (0, j + 1)) ++
    (List.range m).map (fun j => (j + 1, (j + 1) % m + 1))

def wheelVertexDegree (edges : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (edges.map Prod.fst).count v + (edges.map Prod.snd).count v

def wheelForgottenIndex (m : ℕ) : ℕ :=
  let edges := wheelEdges m
  ((List.range (m + 1)).map (fun v => (wheelVertexDegree edges v)^3)).sum

theorem exact_wheel_forgotten_index : wheelForgottenIndex 23 = 12788 := rfl

private theorem exact_locked_value : ((23 : ℝ)^3) + 27 * (23 : ℝ) = (12788 : ℝ) := by
  norm_num

theorem target_bound : target_pred (12788 : ℝ) := by
  unfold target_pred
  rw [exact_locked_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (12788 : ℝ) := by
  simpa only [target_pred, exact_locked_value] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.exact_wheel_forgotten_index
