import WelchFrameCoherenceDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace WelchFrameCoherenceDag.GramFrobeniusFrameOperatorIdentityAdapter


theorem gram_frame_frob_id_ok : WelchFrameCoherenceDag.Specs.GramFrobeniusFrameOperatorIdentityAdapterSpec := by
  intro d N v
  let f (i j : Fin N) (a b : Fin d) := v i a * v j a * (v i b * v j b)
  have swap : (∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin d, ∑ b : Fin d, f i j a b) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin N, ∑ j : Fin N, f i j a b := by
    calc
      _ = ∑ i : Fin N, ∑ a : Fin d, ∑ j : Fin N, ∑ b : Fin d, f i j a b :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ a : Fin d, ∑ i : Fin N, ∑ j : Fin N, ∑ b : Fin d, f i j a b :=
        Finset.sum_comm
      _ = ∑ a : Fin d, ∑ i : Fin N, ∑ b : Fin d, ∑ j : Fin N, f i j a b :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  simp only [pow_two, Finset.sum_mul_sum]
  change (∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin d, ∑ b : Fin d, f i j a b) = _
  rw [swap]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_mul_mul_comm (v i a) (v j a) (v i b) (v j b)

end WelchFrameCoherenceDag.GramFrobeniusFrameOperatorIdentityAdapter
