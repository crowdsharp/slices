import GrimmConjectureDag.Specs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open scoped Classical

namespace GrimmConjectureDag.GrimmPrefixShard100


private theorem shift_assignment {lo width n k : ℕ} (h : Specs.HasGrimmAssignment lo width)
    (hlo : lo ≤ n) (hhi : n + k ≤ lo + width) : Specs.HasGrimmAssignment n k := by
  obtain ⟨p, hInj, hp⟩ := h
  let f (i : Fin k) : Fin width := ⟨n - lo + i.val, by have := i.isLt; omega⟩
  refine ⟨p ∘ f, ?_, ?_⟩
  · apply hInj.comp
    intro i j hij
    apply Fin.ext
    have h := congrArg Fin.val hij
    change n - lo + i.val = n - lo + j.val at h
    omega
  · intro i
    obtain ⟨hPrime, hDvd⟩ := hp (f i)
    refine ⟨hPrime, ?_⟩
    have hh : lo + (f i).val + 1 = n + i.val + 1 := by dsimp [f]; omega
    exact hh ▸ hDvd

private theorem stop_before_prime {n k last : ℕ} (hn : n < last) (hp : Nat.Prime last)
    (h : ∀ j ∈ Finset.Icc 1 k, ¬ Nat.Prime (n + j)) : n + k < last := by
  by_contra! hle
  have hj : last - n ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  apply h (last - n) hj
  rwa [show n + (last - n) = last by omega]

private theorem block3 : Specs.HasGrimmAssignment 3 1 := by
  refine ⟨![2], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block5 : Specs.HasGrimmAssignment 5 1 := by
  refine ⟨![2], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block7 : Specs.HasGrimmAssignment 7 3 := by
  refine ⟨![2, 3, 5], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block11 : Specs.HasGrimmAssignment 11 1 := by
  refine ⟨![2], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block13 : Specs.HasGrimmAssignment 13 3 := by
  refine ⟨![7, 3, 2], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block17 : Specs.HasGrimmAssignment 17 1 := by
  refine ⟨![2], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block19 : Specs.HasGrimmAssignment 19 3 := by
  refine ⟨![2, 3, 11], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block23 : Specs.HasGrimmAssignment 23 5 := by
  refine ⟨![2, 5, 13, 3, 7], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block29 : Specs.HasGrimmAssignment 29 1 := by
  refine ⟨![2], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block31 : Specs.HasGrimmAssignment 31 5 := by
  refine ⟨![2, 11, 17, 5, 3], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block37 : Specs.HasGrimmAssignment 37 3 := by
  refine ⟨![2, 3, 5], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block41 : Specs.HasGrimmAssignment 41 1 := by
  refine ⟨![2], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block43 : Specs.HasGrimmAssignment 43 3 := by
  refine ⟨![2, 3, 23], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block47 : Specs.HasGrimmAssignment 47 5 := by
  refine ⟨![2, 7, 5, 3, 13], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block53 : Specs.HasGrimmAssignment 53 5 := by
  refine ⟨![2, 5, 7, 3, 29], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block59 : Specs.HasGrimmAssignment 59 1 := by
  refine ⟨![2], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block61 : Specs.HasGrimmAssignment 61 5 := by
  refine ⟨![31, 3, 2, 5, 11], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block67 : Specs.HasGrimmAssignment 67 3 := by
  refine ⟨![2, 3, 5], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block71 : Specs.HasGrimmAssignment 71 1 := by
  refine ⟨![2], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block73 : Specs.HasGrimmAssignment 73 5 := by
  refine ⟨![2, 3, 19, 7, 13], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block79 : Specs.HasGrimmAssignment 79 3 := by
  refine ⟨![2, 3, 41], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block83 : Specs.HasGrimmAssignment 83 5 := by
  refine ⟨![2, 5, 43, 3, 11], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block89 : Specs.HasGrimmAssignment 89 7 := by
  refine ⟨![2, 7, 23, 31, 47, 5, 3], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

private theorem block97 : Specs.HasGrimmAssignment 97 3 := by
  refine ⟨![2, 3, 5], ?_, ?_⟩
  · decide
  · intro i
    fin_cases i <;> decide

theorem grimm_prefix_100_ok : GrimmConjectureDag.Specs.GrimmPrefixShard100Spec := by
  intro n k hn hn100 hk hRun
  by_cases h2 : n < 2
  · have hStop := stop_before_prime h2 (by decide) hRun
    omega
  by_cases h3 : n < 3
  · have hStop := stop_before_prime h3 (by decide) hRun
    omega
  by_cases h5 : n < 5
  · have hStop := stop_before_prime h5 (by decide) hRun
    exact shift_assignment block3 (by omega) (by omega)
  by_cases h7 : n < 7
  · have hStop := stop_before_prime h7 (by decide) hRun
    exact shift_assignment block5 (by omega) (by omega)
  by_cases h11 : n < 11
  · have hStop := stop_before_prime h11 (by decide) hRun
    exact shift_assignment block7 (by omega) (by omega)
  by_cases h13 : n < 13
  · have hStop := stop_before_prime h13 (by decide) hRun
    exact shift_assignment block11 (by omega) (by omega)
  by_cases h17 : n < 17
  · have hStop := stop_before_prime h17 (by decide) hRun
    exact shift_assignment block13 (by omega) (by omega)
  by_cases h19 : n < 19
  · have hStop := stop_before_prime h19 (by decide) hRun
    exact shift_assignment block17 (by omega) (by omega)
  by_cases h23 : n < 23
  · have hStop := stop_before_prime h23 (by decide) hRun
    exact shift_assignment block19 (by omega) (by omega)
  by_cases h29 : n < 29
  · have hStop := stop_before_prime h29 (by decide) hRun
    exact shift_assignment block23 (by omega) (by omega)
  by_cases h31 : n < 31
  · have hStop := stop_before_prime h31 (by decide) hRun
    exact shift_assignment block29 (by omega) (by omega)
  by_cases h37 : n < 37
  · have hStop := stop_before_prime h37 (by decide) hRun
    exact shift_assignment block31 (by omega) (by omega)
  by_cases h41 : n < 41
  · have hStop := stop_before_prime h41 (by decide) hRun
    exact shift_assignment block37 (by omega) (by omega)
  by_cases h43 : n < 43
  · have hStop := stop_before_prime h43 (by decide) hRun
    exact shift_assignment block41 (by omega) (by omega)
  by_cases h47 : n < 47
  · have hStop := stop_before_prime h47 (by decide) hRun
    exact shift_assignment block43 (by omega) (by omega)
  by_cases h53 : n < 53
  · have hStop := stop_before_prime h53 (by decide) hRun
    exact shift_assignment block47 (by omega) (by omega)
  by_cases h59 : n < 59
  · have hStop := stop_before_prime h59 (by decide) hRun
    exact shift_assignment block53 (by omega) (by omega)
  by_cases h61 : n < 61
  · have hStop := stop_before_prime h61 (by decide) hRun
    exact shift_assignment block59 (by omega) (by omega)
  by_cases h67 : n < 67
  · have hStop := stop_before_prime h67 (by decide) hRun
    exact shift_assignment block61 (by omega) (by omega)
  by_cases h71 : n < 71
  · have hStop := stop_before_prime h71 (by decide) hRun
    exact shift_assignment block67 (by omega) (by omega)
  by_cases h73 : n < 73
  · have hStop := stop_before_prime h73 (by decide) hRun
    exact shift_assignment block71 (by omega) (by omega)
  by_cases h79 : n < 79
  · have hStop := stop_before_prime h79 (by decide) hRun
    exact shift_assignment block73 (by omega) (by omega)
  by_cases h83 : n < 83
  · have hStop := stop_before_prime h83 (by decide) hRun
    exact shift_assignment block79 (by omega) (by omega)
  by_cases h89 : n < 89
  · have hStop := stop_before_prime h89 (by decide) hRun
    exact shift_assignment block83 (by omega) (by omega)
  by_cases h97 : n < 97
  · have hStop := stop_before_prime h97 (by decide) hRun
    exact shift_assignment block89 (by omega) (by omega)
  by_cases h101 : n < 101
  · have hStop := stop_before_prime h101 (by decide) hRun
    exact shift_assignment block97 (by omega) (by omega)
  omega

end GrimmConjectureDag.GrimmPrefixShard100
