import SpernerFixedPointDag.Specs
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SpernerFixedPointDag.LipschitzGridApproxFixedPointWitness

theorem lipschitz_grid_fixpt_ok : Specs.LipschitzGridApproxFixedPointWitnessSpec := by
  classical
  intro N L f hN hL h0 h1 hlip
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let g (k : ℕ) := f ((k : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ)
  have hg0 : 0 ≤ g 0 := by simpa [g] using h0
  have hgN : g N ≤ 0 := by simpa [g, div_self hn.ne'] using sub_nonpos.mpr h1
  let bound := (1 / 2 : ℝ) * (L + 1) / (N : ℝ)
  have hbound : 0 ≤ bound :=
    div_nonneg (mul_nonneg (by norm_num) (add_nonneg hL zero_le_one)) hn.le
  change ∃ k ∈ Finset.Icc 0 N, |g k| ≤ bound
  by_cases hzero : g N = 0
  · exact ⟨N, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, by simpa [hzero] using hbound⟩
  have hex : ∃ k, g k < 0 := ⟨N, lt_of_le_of_ne hgN hzero⟩
  let m := Nat.find hex
  have hm : g m < 0 := Nat.find_spec hex
  have hmN : m ≤ N := Nat.find_min' hex (lt_of_le_of_ne hgN hzero)
  have hmpos : 0 < m := Nat.pos_of_ne_zero (fun h => (not_lt_of_ge hg0) (h ▸ hm))
  let k := m - 1
  have hkm : k + 1 = m := by dsimp [k]; omega
  have hgn : 0 ≤ g k := le_of_not_gt (Nat.find_min hex (by omega))
  let x := (k : ℝ) / (N : ℝ)
  let y := (m : ℝ) / (N : ℝ)
  have hxy : y - x = 1 / (N : ℝ) := by
    dsimp [x, y]
    rw [← hkm]
    push_cast
    ring
  have hf : f x - f y ≤ L * (1 / (N : ℝ)) := by
    refine (le_abs_self _).trans ((hlip x y).trans_eq ?_)
    rw [abs_sub_comm, hxy, abs_of_nonneg (div_nonneg zero_le_one hn.le)]
  have hgap : g k - g m ≤ 2 * bound := by
    change (f x - x) - (f y - y) ≤ _
    calc
      _ = (f x - f y) + (y - x) := by ring
      _ ≤ L * (1 / (N : ℝ)) + (1 / (N : ℝ)) := by rw [hxy]; exact add_le_add hf le_rfl
      _ = _ := by dsimp [bound]; ring
  by_cases hk : g k ≤ bound
  · exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by rwa [abs_of_nonneg hgn]⟩
  · refine ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmN⟩, ?_⟩
    rw [abs_of_neg hm]
    linarith only [hgap, lt_of_not_ge hk]

#print axioms lipschitz_grid_fixpt_ok
end SpernerFixedPointDag.LipschitzGridApproxFixedPointWitness
