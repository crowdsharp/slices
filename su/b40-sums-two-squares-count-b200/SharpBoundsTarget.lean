import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat

open Classical

namespace SharpBounds

/-- Landau–Ramanujan Counting Function B(200) = #{1 ≤ n ≤ 200 : n = a² + b²} ≥ C (`B(200) = |{1 <= n <= 200 : exists a, b in N, a^2 + b^2 = n}| >= C  (70 -> sharp 79)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 200).filter (fun n => ∃ a ∈ Finset.Icc 0 15, ∃ b ∈ Finset.Icc 0 15, a ^ 2 + b ^ 2 = n)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private theorem explicitFilterMember (s : Finset ℕ) (P : ℕ → Prop)
    (d : DecidablePred P) (n : ℕ) (h : n ∈ s ∧ P n) : n ∈ @Finset.filter ℕ P d s :=
  (@Finset.mem_filter ℕ P d s n).mpr h


private def squareSum (xy : ℕ × ℕ) : ℕ := xy.1 ^ 2 + xy.2 ^ 2

private def witnesses : List (ℕ × ℕ) :=
  [(0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 3), (1, 3), (2, 3),
   (0, 4), (1, 4), (3, 3), (2, 4), (3, 4), (1, 5), (2, 5), (4, 4),
   (3, 5), (0, 6), (1, 6), (2, 6), (4, 5), (3, 6), (0, 7), (5, 5),
   (4, 6), (2, 7), (3, 7), (5, 6), (0, 8), (4, 7), (2, 8), (6, 6),
   (3, 8), (5, 7), (4, 8), (0, 9), (1, 9), (6, 7), (5, 8), (3, 9),
   (4, 9), (7, 7), (6, 8), (1, 10), (2, 10), (5, 9), (3, 10), (7, 8),
   (4, 10), (6, 9), (0, 11), (1, 11), (5, 10), (8, 8), (7, 9), (6, 10),
   (4, 11), (0, 12), (8, 9), (5, 11), (2, 12), (7, 10), (3, 12), (6, 11),
   (4, 12), (9, 9), (8, 10), (5, 12), (7, 11), (2, 13), (3, 13), (6, 12),
   (9, 10), (8, 11), (7, 12), (5, 13), (0, 14), (1, 14), (10, 10)]

theorem target_bound : target_pred (79 : ℝ) := by
  have checked : witnesses.all (fun xy =>
      decide (xy.1 ≤ 15 ∧ xy.2 ≤ 15 ∧ 1 ≤ squareSum xy ∧ squareSum xy ≤ 200)) =
      true := by decide +kernel
  have hc : (witnesses.toFinset.image squareSum).card = 79 := by decide +kernel
  unfold target_pred
  apply (Nat.cast_le (α := ℝ)).2
  refine hc.ge.trans (Finset.card_le_card ?_)
  intro n hn
  obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hx, hy, hlo, hhi⟩ :=
    of_decide_eq_true (List.all_eq_true.mp checked xy (List.mem_toFinset.mp hxy))
  exact explicitFilterMember _ _ _ _ ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩,
    xy.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hx⟩,
    xy.2, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hy⟩, rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
