import BrouwerLaplacianSumDag.Specs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

namespace BrouwerLaplacianSumDag.TopRanksNMinusOneAndNBrouwerEliminator

open BrouwerLaplacianSumDag.Specs

theorem edge_bessel {n k : ℕ} (u : Fin k → Fin n → ℝ)
    (hu : ∀ a b, ∑ i, u a i * u b i = if a = b then 1 else 0)
    {x y : Fin n} (hxy : x ≠ y) :
    ∑ a, (u a x - u a y) ^ 2 ≤ 2 := by
  classical
  let v (a : Fin k) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (u a)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro a b
    change (∑ i, u b i * u a i) = _
    simpa only [mul_comm] using hu a b
  let d : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single x 1 - EuclideanSpace.single y 1
  have hd : ‖d‖ ^ 2 = 2 := by
    dsimp only [d]
    rw [@norm_sub_sq ℝ]
    norm_num [EuclideanSpace.inner_single_left, hxy, Ne.symm hxy]
  have hb := hv.sum_inner_products_le (s := Finset.univ) d
  rw [hd] at hb
  simpa [d, v, inner_sub_right, EuclideanSpace.inner_single_right, sq_abs] using hb

theorem top_ranks_brouwer_ok : TopRanksNMinusOneAndNBrouwerEliminatorSpec := by
  classical
  intro n k hk hkn ht G _ u hu
  let edges := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)
  change (∑ a : Fin k, ∑ p ∈ edges, (u a p.1 - u a p.2) ^ 2) ≤
    (edges.card : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 2
  have edgeCount : edges.card ≤ n.choose 2 := by
    refine (Finset.card_le_card_of_injOn (s := edges) (t := G.edgeFinset)
      (fun p => s(p.1,p.2)) ?_ ?_).trans ?_
    · intro p hp
      have he := (Finset.mem_filter.mp hp).2.2
      change s(p.1,p.2) ∈ G.edgeFinset
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact he
    · intro p hp q hq he
      have hpq := (Finset.mem_filter.mp hp).2.1
      have hqq := (Finset.mem_filter.mp hq).2.1
      rcases Sym2.eq_iff.mp he with h | h
      · exact Prod.ext h.1 h.2
      · exact False.elim (lt_asymm hpq (by simpa [h.1, h.2] using hqq))
    · simpa only [Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two
  have hcount : edges.card * 2 ≤ k * (k + 1) := calc
    edges.card * 2 ≤ n.choose 2 * 2 := Nat.mul_le_mul_right 2 edgeCount
    _ ≤ n * (n - 1) := by rw [Nat.choose_two_right]; exact Nat.div_mul_le_self _ _
    _ ≤ (k + 1) * k := Nat.mul_le_mul (by omega) ht
    _ = _ := Nat.mul_comm _ _
  have hreal : (edges.card : ℝ) * 2 ≤ ((k * (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hcount
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _p ∈ edges, (2 : ℝ) := Finset.sum_le_sum fun p hp =>
      edge_bessel u hu (Finset.mem_filter.mp hp).2.1.ne
    _ = (edges.card : ℝ) * 2 := by simp
    _ ≤ _ := by linarith

#print axioms top_ranks_brouwer_ok

end BrouwerLaplacianSumDag.TopRanksNMinusOneAndNBrouwerEliminator
