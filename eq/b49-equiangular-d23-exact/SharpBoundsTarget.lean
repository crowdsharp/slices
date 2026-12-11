import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Airtight Mathlib-bound spec for equiangular lines in `ℝ^23` (`N(23) ≥ C`):
    existence of `M` unit vectors (`C ≤ M`) and common angle cosine `α ∈ [0, 1)` such that
    `|⟨v_i, v_j⟩| = α` for all `i ≠ j`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (v : Fin M → Fin 23 → ℝ) (α : ℝ),
    C ≤ (M : ℝ) ∧ 0 ≤ α ∧ α < 1 ∧
    (∀ i : Fin M, (∑ k : Fin 23, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin M, i ≠ j → |∑ k : Fin 23, v i k * v j k| = α)

end SharpBounds

namespace SharpBounds
private def A : Fin 12 → Fin 23 → ℤ :=
  ![![44, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2], ![16, 16, -7, -7, -7, 16, 16, 16, -7, 16, -7, 16, -7, -7, -7, -7, -7, -7, -7, -7, -7, -7, -7], ![16, -7, -7, 16, -7, 16, -7, 16, -7, -7, 16, -7, 16, 16, -7, -7, -7, -7, -7, -7, -7, -7, -7], ![16, -7, 16, 16, 16, 16, -7, -7, -7, -7, -7, 16, -7, -7, 16, -7, -7, -7, -7, -7, -7, -7, -7], ![16, -7, 16, -7, 16, -7, -7, -7, 16, -7, -7, -7, 16, 16, -7, 16, -7, -7, -7, -7, -7, -7, -7], ![16, -7, -7, -7, -7, -7, -7, 16, 16, -7, 16, 16, -7, -7, 16, 16, -7, -7, -7, -7, -7, -7, -7], ![16, -7, 16, -7, -7, -7, 16, -7, 16, 16, -7, -7, -7, -7, 16, -7, 16, -7, -7, -7, -7, -7, -7], ![16, 16, 16, -7, -7, 16, -7, -7, -7, -7, 16, -7, -7, -7, -7, 16, 16, -7, -7, -7, -7, -7, -7], ![16, 16, -7, -7, 16, -7, -7, -7, -7, -7, 16, 16, 16, -7, -7, -7, -7, 16, -7, -7, -7, -7, -7], ![16, -7, -7, 16, 16, -7, 16, -7, -7, 16, -7, -7, -7, 16, -7, -7, -7, 16, -7, -7, -7, -7, -7], ![16, -7, -7, -7, -7, 16, -7, -7, 16, -7, -7, 16, -7, 16, -7, -7, 16, 16, -7, -7, -7, -7, -7], ![16, -7, -7, -7, 16, 16, -7, -7, -7, 16, -7, -7, 16, -7, -7, -7, 16, -7, 16, -7, -7, -7, -7]]
private def B : Fin 12 → ℤ := ![3, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]
private def corr (a b : Fin 12) (s : Fin 23) : ℤ :=
  (∑ k, A a k * A b (k+s)) + 69*B a*B b

private def Good (a b : Fin 12) (s : Fin 23) : Prop :=
  if a=b ∧ s=0 then corr a b s = 2645 else corr a b s = 529 ∨ corr a b s = -529

private instance (a b : Fin 12) (s : Fin 23) : Decidable (Good a b s) := by unfold Good; infer_instance

private theorem c_0_0 : ∀ s, Good 0 0 s := by decide
private theorem c_0_1 : ∀ s, Good 0 1 s := by decide
private theorem c_0_2 : ∀ s, Good 0 2 s := by decide
private theorem c_0_3 : ∀ s, Good 0 3 s := by decide
private theorem c_0_4 : ∀ s, Good 0 4 s := by decide
private theorem c_0_5 : ∀ s, Good 0 5 s := by decide
private theorem c_0_6 : ∀ s, Good 0 6 s := by decide
private theorem c_0_7 : ∀ s, Good 0 7 s := by decide
private theorem c_0_8 : ∀ s, Good 0 8 s := by decide
private theorem c_0_9 : ∀ s, Good 0 9 s := by decide
private theorem c_0_10 : ∀ s, Good 0 10 s := by decide
private theorem c_0_11 : ∀ s, Good 0 11 s := by decide
private theorem c_1_0 : ∀ s, Good 1 0 s := by decide
private theorem c_1_1 : ∀ s, Good 1 1 s := by decide
private theorem c_1_2 : ∀ s, Good 1 2 s := by decide
private theorem c_1_3 : ∀ s, Good 1 3 s := by decide
private theorem c_1_4 : ∀ s, Good 1 4 s := by decide
private theorem c_1_5 : ∀ s, Good 1 5 s := by decide
private theorem c_1_6 : ∀ s, Good 1 6 s := by decide
private theorem c_1_7 : ∀ s, Good 1 7 s := by decide
private theorem c_1_8 : ∀ s, Good 1 8 s := by decide
private theorem c_1_9 : ∀ s, Good 1 9 s := by decide
private theorem c_1_10 : ∀ s, Good 1 10 s := by decide
private theorem c_1_11 : ∀ s, Good 1 11 s := by decide
private theorem c_2_0 : ∀ s, Good 2 0 s := by decide
private theorem c_2_1 : ∀ s, Good 2 1 s := by decide
private theorem c_2_2 : ∀ s, Good 2 2 s := by decide
private theorem c_2_3 : ∀ s, Good 2 3 s := by decide
private theorem c_2_4 : ∀ s, Good 2 4 s := by decide
private theorem c_2_5 : ∀ s, Good 2 5 s := by decide
private theorem c_2_6 : ∀ s, Good 2 6 s := by decide
private theorem c_2_7 : ∀ s, Good 2 7 s := by decide
private theorem c_2_8 : ∀ s, Good 2 8 s := by decide
private theorem c_2_9 : ∀ s, Good 2 9 s := by decide
private theorem c_2_10 : ∀ s, Good 2 10 s := by decide
private theorem c_2_11 : ∀ s, Good 2 11 s := by decide
private theorem c_3_0 : ∀ s, Good 3 0 s := by decide
private theorem c_3_1 : ∀ s, Good 3 1 s := by decide
private theorem c_3_2 : ∀ s, Good 3 2 s := by decide
private theorem c_3_3 : ∀ s, Good 3 3 s := by decide
private theorem c_3_4 : ∀ s, Good 3 4 s := by decide
private theorem c_3_5 : ∀ s, Good 3 5 s := by decide
private theorem c_3_6 : ∀ s, Good 3 6 s := by decide
private theorem c_3_7 : ∀ s, Good 3 7 s := by decide
private theorem c_3_8 : ∀ s, Good 3 8 s := by decide
private theorem c_3_9 : ∀ s, Good 3 9 s := by decide
private theorem c_3_10 : ∀ s, Good 3 10 s := by decide
private theorem c_3_11 : ∀ s, Good 3 11 s := by decide
private theorem c_4_0 : ∀ s, Good 4 0 s := by decide
private theorem c_4_1 : ∀ s, Good 4 1 s := by decide
private theorem c_4_2 : ∀ s, Good 4 2 s := by decide
private theorem c_4_3 : ∀ s, Good 4 3 s := by decide
private theorem c_4_4 : ∀ s, Good 4 4 s := by decide
private theorem c_4_5 : ∀ s, Good 4 5 s := by decide
private theorem c_4_6 : ∀ s, Good 4 6 s := by decide
private theorem c_4_7 : ∀ s, Good 4 7 s := by decide
private theorem c_4_8 : ∀ s, Good 4 8 s := by decide
private theorem c_4_9 : ∀ s, Good 4 9 s := by decide
private theorem c_4_10 : ∀ s, Good 4 10 s := by decide
private theorem c_4_11 : ∀ s, Good 4 11 s := by decide
private theorem c_5_0 : ∀ s, Good 5 0 s := by decide
private theorem c_5_1 : ∀ s, Good 5 1 s := by decide
private theorem c_5_2 : ∀ s, Good 5 2 s := by decide
private theorem c_5_3 : ∀ s, Good 5 3 s := by decide
private theorem c_5_4 : ∀ s, Good 5 4 s := by decide
private theorem c_5_5 : ∀ s, Good 5 5 s := by decide
private theorem c_5_6 : ∀ s, Good 5 6 s := by decide
private theorem c_5_7 : ∀ s, Good 5 7 s := by decide
private theorem c_5_8 : ∀ s, Good 5 8 s := by decide
private theorem c_5_9 : ∀ s, Good 5 9 s := by decide
private theorem c_5_10 : ∀ s, Good 5 10 s := by decide
private theorem c_5_11 : ∀ s, Good 5 11 s := by decide
private theorem c_6_0 : ∀ s, Good 6 0 s := by decide
private theorem c_6_1 : ∀ s, Good 6 1 s := by decide
private theorem c_6_2 : ∀ s, Good 6 2 s := by decide
private theorem c_6_3 : ∀ s, Good 6 3 s := by decide
private theorem c_6_4 : ∀ s, Good 6 4 s := by decide
private theorem c_6_5 : ∀ s, Good 6 5 s := by decide
private theorem c_6_6 : ∀ s, Good 6 6 s := by decide
private theorem c_6_7 : ∀ s, Good 6 7 s := by decide
private theorem c_6_8 : ∀ s, Good 6 8 s := by decide
private theorem c_6_9 : ∀ s, Good 6 9 s := by decide
private theorem c_6_10 : ∀ s, Good 6 10 s := by decide
private theorem c_6_11 : ∀ s, Good 6 11 s := by decide
private theorem c_7_0 : ∀ s, Good 7 0 s := by decide
private theorem c_7_1 : ∀ s, Good 7 1 s := by decide
private theorem c_7_2 : ∀ s, Good 7 2 s := by decide
private theorem c_7_3 : ∀ s, Good 7 3 s := by decide
private theorem c_7_4 : ∀ s, Good 7 4 s := by decide
private theorem c_7_5 : ∀ s, Good 7 5 s := by decide
private theorem c_7_6 : ∀ s, Good 7 6 s := by decide
private theorem c_7_7 : ∀ s, Good 7 7 s := by decide
private theorem c_7_8 : ∀ s, Good 7 8 s := by decide
private theorem c_7_9 : ∀ s, Good 7 9 s := by decide
private theorem c_7_10 : ∀ s, Good 7 10 s := by decide
private theorem c_7_11 : ∀ s, Good 7 11 s := by decide
private theorem c_8_0 : ∀ s, Good 8 0 s := by decide
private theorem c_8_1 : ∀ s, Good 8 1 s := by decide
private theorem c_8_2 : ∀ s, Good 8 2 s := by decide
private theorem c_8_3 : ∀ s, Good 8 3 s := by decide
private theorem c_8_4 : ∀ s, Good 8 4 s := by decide
private theorem c_8_5 : ∀ s, Good 8 5 s := by decide
private theorem c_8_6 : ∀ s, Good 8 6 s := by decide
private theorem c_8_7 : ∀ s, Good 8 7 s := by decide
private theorem c_8_8 : ∀ s, Good 8 8 s := by decide
private theorem c_8_9 : ∀ s, Good 8 9 s := by decide
private theorem c_8_10 : ∀ s, Good 8 10 s := by decide
private theorem c_8_11 : ∀ s, Good 8 11 s := by decide
private theorem c_9_0 : ∀ s, Good 9 0 s := by decide
private theorem c_9_1 : ∀ s, Good 9 1 s := by decide
private theorem c_9_2 : ∀ s, Good 9 2 s := by decide
private theorem c_9_3 : ∀ s, Good 9 3 s := by decide
private theorem c_9_4 : ∀ s, Good 9 4 s := by decide
private theorem c_9_5 : ∀ s, Good 9 5 s := by decide
private theorem c_9_6 : ∀ s, Good 9 6 s := by decide
private theorem c_9_7 : ∀ s, Good 9 7 s := by decide
private theorem c_9_8 : ∀ s, Good 9 8 s := by decide
private theorem c_9_9 : ∀ s, Good 9 9 s := by decide
private theorem c_9_10 : ∀ s, Good 9 10 s := by decide
private theorem c_9_11 : ∀ s, Good 9 11 s := by decide
private theorem c_10_0 : ∀ s, Good 10 0 s := by decide
private theorem c_10_1 : ∀ s, Good 10 1 s := by decide
private theorem c_10_2 : ∀ s, Good 10 2 s := by decide
private theorem c_10_3 : ∀ s, Good 10 3 s := by decide
private theorem c_10_4 : ∀ s, Good 10 4 s := by decide
private theorem c_10_5 : ∀ s, Good 10 5 s := by decide
private theorem c_10_6 : ∀ s, Good 10 6 s := by decide
private theorem c_10_7 : ∀ s, Good 10 7 s := by decide
private theorem c_10_8 : ∀ s, Good 10 8 s := by decide
private theorem c_10_9 : ∀ s, Good 10 9 s := by decide
private theorem c_10_10 : ∀ s, Good 10 10 s := by decide
private theorem c_10_11 : ∀ s, Good 10 11 s := by decide
private theorem c_11_0 : ∀ s, Good 11 0 s := by decide
private theorem c_11_1 : ∀ s, Good 11 1 s := by decide
private theorem c_11_2 : ∀ s, Good 11 2 s := by decide
private theorem c_11_3 : ∀ s, Good 11 3 s := by decide
private theorem c_11_4 : ∀ s, Good 11 4 s := by decide
private theorem c_11_5 : ∀ s, Good 11 5 s := by decide
private theorem c_11_6 : ∀ s, Good 11 6 s := by decide
private theorem c_11_7 : ∀ s, Good 11 7 s := by decide
private theorem c_11_8 : ∀ s, Good 11 8 s := by decide
private theorem c_11_9 : ∀ s, Good 11 9 s := by decide
private theorem c_11_10 : ∀ s, Good 11 10 s := by decide
private theorem c_11_11 : ∀ s, Good 11 11 s := by decide
private theorem cert (a b : Fin 12) (s : Fin 23) : Good a b s := by
  fin_cases a <;> fin_cases b
  · exact c_0_0 s
  · exact c_0_1 s
  · exact c_0_2 s
  · exact c_0_3 s
  · exact c_0_4 s
  · exact c_0_5 s
  · exact c_0_6 s
  · exact c_0_7 s
  · exact c_0_8 s
  · exact c_0_9 s
  · exact c_0_10 s
  · exact c_0_11 s
  · exact c_1_0 s
  · exact c_1_1 s
  · exact c_1_2 s
  · exact c_1_3 s
  · exact c_1_4 s
  · exact c_1_5 s
  · exact c_1_6 s
  · exact c_1_7 s
  · exact c_1_8 s
  · exact c_1_9 s
  · exact c_1_10 s
  · exact c_1_11 s
  · exact c_2_0 s
  · exact c_2_1 s
  · exact c_2_2 s
  · exact c_2_3 s
  · exact c_2_4 s
  · exact c_2_5 s
  · exact c_2_6 s
  · exact c_2_7 s
  · exact c_2_8 s
  · exact c_2_9 s
  · exact c_2_10 s
  · exact c_2_11 s
  · exact c_3_0 s
  · exact c_3_1 s
  · exact c_3_2 s
  · exact c_3_3 s
  · exact c_3_4 s
  · exact c_3_5 s
  · exact c_3_6 s
  · exact c_3_7 s
  · exact c_3_8 s
  · exact c_3_9 s
  · exact c_3_10 s
  · exact c_3_11 s
  · exact c_4_0 s
  · exact c_4_1 s
  · exact c_4_2 s
  · exact c_4_3 s
  · exact c_4_4 s
  · exact c_4_5 s
  · exact c_4_6 s
  · exact c_4_7 s
  · exact c_4_8 s
  · exact c_4_9 s
  · exact c_4_10 s
  · exact c_4_11 s
  · exact c_5_0 s
  · exact c_5_1 s
  · exact c_5_2 s
  · exact c_5_3 s
  · exact c_5_4 s
  · exact c_5_5 s
  · exact c_5_6 s
  · exact c_5_7 s
  · exact c_5_8 s
  · exact c_5_9 s
  · exact c_5_10 s
  · exact c_5_11 s
  · exact c_6_0 s
  · exact c_6_1 s
  · exact c_6_2 s
  · exact c_6_3 s
  · exact c_6_4 s
  · exact c_6_5 s
  · exact c_6_6 s
  · exact c_6_7 s
  · exact c_6_8 s
  · exact c_6_9 s
  · exact c_6_10 s
  · exact c_6_11 s
  · exact c_7_0 s
  · exact c_7_1 s
  · exact c_7_2 s
  · exact c_7_3 s
  · exact c_7_4 s
  · exact c_7_5 s
  · exact c_7_6 s
  · exact c_7_7 s
  · exact c_7_8 s
  · exact c_7_9 s
  · exact c_7_10 s
  · exact c_7_11 s
  · exact c_8_0 s
  · exact c_8_1 s
  · exact c_8_2 s
  · exact c_8_3 s
  · exact c_8_4 s
  · exact c_8_5 s
  · exact c_8_6 s
  · exact c_8_7 s
  · exact c_8_8 s
  · exact c_8_9 s
  · exact c_8_10 s
  · exact c_8_11 s
  · exact c_9_0 s
  · exact c_9_1 s
  · exact c_9_2 s
  · exact c_9_3 s
  · exact c_9_4 s
  · exact c_9_5 s
  · exact c_9_6 s
  · exact c_9_7 s
  · exact c_9_8 s
  · exact c_9_9 s
  · exact c_9_10 s
  · exact c_9_11 s
  · exact c_10_0 s
  · exact c_10_1 s
  · exact c_10_2 s
  · exact c_10_3 s
  · exact c_10_4 s
  · exact c_10_5 s
  · exact c_10_6 s
  · exact c_10_7 s
  · exact c_10_8 s
  · exact c_10_9 s
  · exact c_10_10 s
  · exact c_10_11 s
  · exact c_11_0 s
  · exact c_11_1 s
  · exact c_11_2 s
  · exact c_11_3 s
  · exact c_11_4 s
  · exact c_11_5 s
  · exact c_11_6 s
  · exact c_11_7 s
  · exact c_11_8 s
  · exact c_11_9 s
  · exact c_11_10 s
  · exact c_11_11 s

private noncomputable def w (a : Fin 12) (k : Fin 23) : ℝ := (A a k : ℝ) + (B a : ℝ)*Real.sqrt 3

private theorem metric (a b : Fin 12) (s : Fin 23) :
    ∑ k, w a k * w b (k+s) = (corr a b s : ℝ) := by
  have hz : ∀ a, ∑ k, A a k = 0 := by decide
  have ha : ∑ k, (A a k : ℝ) = 0 := by exact_mod_cast hz a
  have hb : ∑ k, (A b (k+s) : ℝ) = 0 := by
    have e := Equiv.sum_comp (Equiv.addRight s) (fun k => (A b k : ℝ))
    exact e.trans (by exact_mod_cast hz b)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold w corr
  push_cast
  simp only [add_mul,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,ha,hb,mul_zero,zero_mul,add_zero,zero_add]
  norm_num only [Nat.cast_ofNat,Int.cast_ofNat]
  nlinarith only [congrArg (fun x : ℝ => (B a : ℝ)*B b*x) hs]

theorem target_bound : target_pred (276) := by
  let idc := (finProdFinEquiv : Fin 12 × Fin 23 ≃ Fin 276).symm
  let v (i : Fin 276) (k : Fin 23) := w (idc i).1 (k+(idc i).2) / Real.sqrt 2645
  have dot (i j : Fin 276) :
      ∑ k, v i k*v j k = (corr (idc i).1 (idc j).1 ((idc j).2-(idc i).2) : ℝ)/2645 := by
    let s := (idc j).2-(idc i).2
    have e := Equiv.sum_comp (Equiv.addRight (idc i).2) (fun k => w (idc i).1 k * w (idc j).1 (k+s))
    have h : ∑ k, w (idc i).1 (k+(idc i).2)*w (idc j).1 (k+(idc j).2) =
        (corr (idc i).1 (idc j).1 s : ℝ) := by
      simpa [s,add_assoc,add_comm,add_left_comm] using e.trans (metric _ _ s)
    unfold v
    simp only [div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2645), ← Finset.sum_div]
    rw [h]
  refine ⟨276,v,1/5,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · intro i
    have hc : corr (idc i).1 (idc i).1 0 = 2645 := by simpa [Good] using cert (idc i).1 (idc i).1 0
    simp only [sq, dot, sub_self, hc]
    norm_num
  · intro i j hij
    have hn : ¬ ((idc i).1 = (idc j).1 ∧ (idc j).2-(idc i).2=0) := by
      rintro ⟨h1,h2⟩
      exact hij (idc.injective (Prod.ext h1 (sub_eq_zero.mp h2).symm))
    have hc := cert (idc i).1 (idc j).1 ((idc j).2-(idc i).2)
    rw [Good,if_neg hn] at hc
    rw [dot]
    rcases hc with h | h <;> rw [h] <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
