import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace SharpBounds

/-- Lehmer's 3 ∤ n Six-Prime Totient Index Ceiling ∏_{p∈{5,7,11,13,17,19}} p/(p − 1) ≤ C (< 2) (`prod_{p in {5, 7, 11, 13, 17, 19}} p / (p - 1) <= C  (2 -> sharp 323323/165888 ≈ 1.949044)`). -/
def target_pred (C : ℝ) : Prop :=
  ((({5, 7, 11, 13, 17, 19} : Finset ℕ)).prod (fun p => (p : ℝ) / ((p - 1 : ℕ) : ℝ))) ≤ C

end SharpBounds

namespace SharpBounds
private theorem index_insert (p : ℕ) (s : Finset ℕ) (hp : p ∉ s) :
    (insert p s).prod (fun q => (q:ℝ)/((q-1:ℕ):ℝ)) =
    ((p:ℝ)/((p-1:ℕ):ℝ)) * s.prod (fun q => (q:ℝ)/((q-1:ℕ):ℝ)) :=
  Finset.prod_insert hp
theorem target_bound : target_pred (323323/165888) := by
  unfold target_pred
  norm_num [index_insert,Finset.prod_singleton]
end SharpBounds
#print axioms SharpBounds.target_bound
