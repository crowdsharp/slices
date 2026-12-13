import SumsThreeCubesDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SumsThreeCubesDag.SmallNThreeCubesQuarterDensityShard100

private def triples : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 1), (0, 1, 1), (1, 1, 1), (0, 0, 2),
   (0, 1, 2), (1, 1, 2), (0, 2, 2), (1, 2, 2),
   (2, 2, 2), (0, 0, 3), (0, 1, 3), (1, 1, 3),
   (0, 2, 3), (1, 2, 3), (2, 2, 3), (0, 3, 3),
   (1, 3, 3), (2, 3, 3), (0, 0, 4), (0, 1, 4),
   (1, 1, 4), (0, 2, 4), (1, 2, 4), (2, 2, 4),
   (3, 3, 3), (0, 3, 4), (1, 3, 4), (2, 3, 4)]

private def cubeSum (t : ℕ × ℕ × ℕ) : ℕ := t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3

private def known (N : ℕ) : Finset ℕ := (triples.map cubeSum).toFinset.filter (· ≤ N)

private def check : ℕ → Bool
  | 0 => true
  | k + 1 => decide (k + 1 ≤ 4 * (known (k + 1)).card) && check k

private theorem check100 : check 100 = true := rfl

private theorem bound_from_check {cap : ℕ} (h : check cap = true) (N : ℕ) (hN : N ≤ cap) :
    N ≤ 4 * (known N).card := by
  induction cap with
  | zero => omega
  | succ cap ih =>
    rw [check, Bool.and_eq_true] at h
    by_cases he : N = cap + 1
    · simpa only [he] using of_decide_eq_true h.1
    · exact ih h.2 (by omega)

private theorem triples_positive : ∀ t ∈ triples, 0 < cubeSum t := by decide
theorem small_100_three_cubes_ok : SumsThreeCubesDag.Specs.SmallNThreeCubesQuarterDensityShard100Spec := by
  intro N _ hN
  classical
  have hsub : known N ⊆
      (Finset.Icc 1 N).filter (fun n =>
        ∃ x ∈ Finset.Icc 0 N, ∃ y ∈ Finset.Icc 0 N, ∃ z ∈ Finset.Icc 0 N,
          x ^ 3 + y ^ 3 + z ^ 3 = n) := by
    intro k hk
    obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hk
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    have hp := triples_positive t ht
    have hx : t.1 ≤ t.1 ^ 3 := Nat.le_pow (by decide)
    have hy : t.2.1 ≤ t.2.1 ^ 3 := Nat.le_pow (by decide)
    have hz : t.2.2 ≤ t.2.2 ^ 3 := Nat.le_pow (by decide)
    change t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 ≤ N at hle
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp, hle⟩, ?_⟩
    exact ⟨t.1, ⟨Nat.zero_le _, by omega⟩,
      t.2.1, ⟨Nat.zero_le _, by omega⟩,
      t.2.2, ⟨Nat.zero_le _, by omega⟩, rfl⟩
  have hc : (known N).card ≤ SumsThreeCubesDag.Specs.threeCubesCount N := Finset.card_le_card hsub
  have hN' : N ≤ 4 * SumsThreeCubesDag.Specs.threeCubesCount N :=
    (bound_from_check check100 N hN).trans (Nat.mul_le_mul_left _ hc)
  have hreal : (N : ℝ) ≤ (4 : ℝ) * (SumsThreeCubesDag.Specs.threeCubesCount N : ℝ) := by
    exact_mod_cast hN'
  linarith only [hreal]

end SumsThreeCubesDag.SmallNThreeCubesQuarterDensityShard100
