import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Balanced r-Partite Edges Bounded by Complete Graph C(rm, 2). -/
noncomputable def lemma_w3_graph_multipartite_le_complete_spec : Prop :=
  ∀ r m : ℕ, Nat.choose r 2 * m ^ 2 ≤ Nat.choose (r * m) 2

theorem target_lemma : lemma_w3_graph_multipartite_le_complete_spec := by
  intro r m
  cases r with
  | zero => simp
  | succ r =>
    cases m with
    | zero => simp
    | succ m =>
      have hsub : (r+1)*(m+1)-1 = r*(m+1)+m := by
        rw [Nat.succ_mul]
        omega
      have hL : Nat.choose (r+1) 2 * 2 = (r+1)*r := by
        simpa using Nat.choose_succ_right_eq (r+1) 1
      have hR : Nat.choose ((r+1)*(m+1)) 2 * 2 = ((r+1)*(m+1))*(r*(m+1)+m) := by
        simpa only [Nat.choose_one_right, hsub] using Nat.choose_succ_right_eq ((r+1)*(m+1)) 1
      apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
      calc
        _ = (Nat.choose (r+1) 2 * 2)*(m+1)^2 := by ring
        _ = ((r+1)*r)*(m+1)^2 := by rw [hL]
        _ ≤ ((r+1)*r)*(m+1)^2 + ((r+1)*(m+1))*m := Nat.le_add_right _ _
        _ = ((r+1)*(m+1))*(r*(m+1)+m) := by ring
        _ = _ := hR.symm

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
