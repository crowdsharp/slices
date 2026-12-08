import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace SharpBounds

/-- Lehmer's 3 ∣ n Six-Prime Totient Ratio ∏_{p ∈ {3,5,11,17,23,29}} p/(p − 1) ≤ C (< 3) (`prod_{p in {3, 5, 11, 17, 23, 29}} p / (p - 1) <= C  (3 -> sharp 34017/14336 = 2.3728376...)`). -/
def target_pred (C : ℝ) : Prop :=
  ((({3, 5, 11, 17, 23, 29} : Finset ℕ)).prod (fun p => (p : ℝ) / ((p - 1 : ℕ) : ℝ))) ≤ C

end SharpBounds

namespace SharpBounds
private theorem index_insert (p : ℕ) (s : Finset ℕ) (hp : p ∉ s) :
    (insert p s).prod (fun q => (q:ℝ)/((q-1:ℕ):ℝ)) =
    ((p:ℝ)/((p-1:ℕ):ℝ)) * s.prod (fun q => (q:ℝ)/((q-1:ℕ):ℝ)) :=
  Finset.prod_insert hp
theorem target_bound : target_pred (34017/14336) := by
  unfold target_pred
  norm_num [index_insert,Finset.prod_singleton]
end SharpBounds
#print axioms SharpBounds.target_bound
