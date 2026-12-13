import LllBabaiDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace LllBabaiDag.LovaszGeometricDecayAdapter


theorem lovasz_geometric_decay_ok : LllBabaiDag.Specs.LovaszGeometricDecayAdapterSpec := by
  classical
  intro n b bs μ hn hμ hb hLov k
  let o : Fin n := ⟨0, hn⟩
  let q := fun i : Fin n => ∑ c : Fin n, (bs i c)^2
  have hq (i : Fin n) : 0 ≤ q i := Finset.sum_nonneg (fun c _ => sq_nonneg (bs i c))
  have hbase (c : Fin n) : b o c = bs o c := by
    rw [hb o c, Finset.sum_eq_single o]
    · rw [(hμ o).2.1, one_mul]
    · intro j _ hj
      rw [(hμ o).1 j (by have he : j.val ≠ 0 := fun h => hj (Fin.ext h); change 0 < j.val; omega), zero_mul]
    · simp
  have hstep (i j : Fin n) (hs : j.val + 1 = i.val) : q j ≤ 2 * q i := by
    have hj : j < i := by change j.val < i.val; omega
    have hm := abs_le.mp ((hμ i).2.2 j hj)
    have hm2 : (μ i j)^2 ≤ (1 / 4 : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm.2) (show 0 ≤ μ i j + 1 / 2 by linarith [hm.1])]
    have hv := hLov i j hs
    change (3 / 4 : ℝ) * q j ≤ q i + (μ i j)^2 * q j at hv
    linarith [mul_le_mul_of_nonneg_right hm2 (hq j)]
  have hpath (m : ℕ) (hm : m < n) : q o ≤ (2 : ℝ)^m * q ⟨m, hm⟩ := by
    induction m with
    | zero => simp [o]
    | succ m ih =>
      have hi : m < n := by omega
      calc
        _ ≤ (2 : ℝ)^m * q ⟨m, hi⟩ := ih hi
        _ ≤ (2 : ℝ)^m * (2 * q ⟨m + 1, hm⟩) :=
          mul_le_mul_of_nonneg_left (hstep ⟨m + 1, hm⟩ ⟨m, hi⟩ rfl) (by positivity)
        _ = _ := by rw [pow_succ]; ring
  change (∑ c : Fin n, (b o c) ^ 2) ≤ (2 : ℝ) ^ k.val * q k
  simp_rw [hbase]
  exact hpath k.val k.isLt

end LllBabaiDag.LovaszGeometricDecayAdapter
