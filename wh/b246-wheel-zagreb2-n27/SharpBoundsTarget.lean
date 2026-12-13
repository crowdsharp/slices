import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Wheel Graph W_n Second Zagreb Index M₂(W_n) at n = 27 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (3 * (27 : ℝ) * ((27 : ℝ) + 3))

end SharpBounds

namespace SharpBounds
/-- The hub is 0. The spokes and cycle edges are listed once for a rim of length at least three. -/
def wheelEdges (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).map (fun j => (0, j + 1)) ++
    (List.range m).map (fun j => (j + 1, (j + 1) % m + 1))

def wheelVertexDegree (edges : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (edges.map Prod.fst).count v + (edges.map Prod.snd).count v

def wheelZagrebIndex (m : ℕ) : ℕ :=
  let edges := wheelEdges m
  (edges.map (fun e => wheelVertexDegree edges e.1 * wheelVertexDegree edges e.2)).sum

theorem exact_wheel_zagreb_index : wheelZagrebIndex 27 = 2430 := rfl

private theorem exact_locked_value : 3 * (27 : ℝ) * ((27 : ℝ) + 3) = (2430 : ℝ) := by
  norm_num

theorem target_bound : target_pred (2430 : ℝ) := by
  unfold target_pred
  rw [exact_locked_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (2430 : ℝ) := by
  simpa only [target_pred, exact_locked_value] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
#print axioms SharpBounds.exact_wheel_zagreb_index
