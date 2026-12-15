import CubicPrimeGapsDag.Specs
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

namespace CubicPrimeGapsDag.SmallCubesShard1
open CubicPrimeGapsDag.Specs

private theorem cert (p a : ℕ) (factors : List ℕ) (hprod : factors.prod = p - 1)
    (ha : (a : ZMod p) ^ (p - 1) = 1)
    (hf : ∀ q ∈ factors, Nat.Prime q ∧ (a : ZMod p) ^ ((p - 1) / q) ≠ 1) :
    Nat.Prime p := by
  apply lucas_primality p (a : ZMod p) ha
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨r, hr, hdvd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hf r hr).1).mp hdvd
  exact (hf q hr).2

private theorem witness1 : HasPrimeInCubeGap 1 := by
  refine ⟨3, by decide, by decide, ?_⟩
  apply cert 3 2 [2] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness2 : HasPrimeInCubeGap 2 := by
  refine ⟨11, by decide, by decide, ?_⟩
  apply cert 11 2 [2, 5] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness3 : HasPrimeInCubeGap 3 := by
  refine ⟨29, by decide, by decide, ?_⟩
  apply cert 29 2 [2, 2, 7] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness4 : HasPrimeInCubeGap 4 := by
  refine ⟨67, by decide, by decide, ?_⟩
  apply cert 67 2 [2, 3, 11] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness5 : HasPrimeInCubeGap 5 := by
  refine ⟨127, by decide, by decide, ?_⟩
  apply cert 127 3 [2, 3, 3, 7] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness6 : HasPrimeInCubeGap 6 := by
  refine ⟨223, by decide, by decide, ?_⟩
  apply cert 223 3 [2, 3, 37] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness7 : HasPrimeInCubeGap 7 := by
  refine ⟨347, by decide, by decide, ?_⟩
  apply cert 347 2 [2, 173] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness8 : HasPrimeInCubeGap 8 := by
  refine ⟨521, by decide, by decide, ?_⟩
  apply cert 521 3 [2, 2, 2, 5, 13] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness9 : HasPrimeInCubeGap 9 := by
  refine ⟨733, by decide, by decide, ?_⟩
  apply cert 733 6 [2, 2, 3, 61] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness10 : HasPrimeInCubeGap 10 := by
  refine ⟨1009, by decide, by decide, ?_⟩
  apply cert 1009 11 [2, 2, 2, 2, 3, 3, 7] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness11 : HasPrimeInCubeGap 11 := by
  refine ⟨1361, by decide, by decide, ?_⟩
  apply cert 1361 3 [2, 2, 2, 2, 5, 17] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness12 : HasPrimeInCubeGap 12 := by
  refine ⟨1733, by decide, by decide, ?_⟩
  apply cert 1733 2 [2, 2, 433] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness13 : HasPrimeInCubeGap 13 := by
  refine ⟨2203, by decide, by decide, ?_⟩
  apply cert 2203 5 [2, 3, 367] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness14 : HasPrimeInCubeGap 14 := by
  refine ⟨2749, by decide, by decide, ?_⟩
  apply cert 2749 6 [2, 2, 3, 229] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness15 : HasPrimeInCubeGap 15 := by
  refine ⟨3389, by decide, by decide, ?_⟩
  apply cert 3389 3 [2, 2, 7, 11, 11] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness16 : HasPrimeInCubeGap 16 := by
  refine ⟨4099, by decide, by decide, ?_⟩
  apply cert 4099 2 [2, 3, 683] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness17 : HasPrimeInCubeGap 17 := by
  refine ⟨4931, by decide, by decide, ?_⟩
  apply cert 4931 6 [2, 5, 17, 29] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness18 : HasPrimeInCubeGap 18 := by
  refine ⟨5839, by decide, by decide, ?_⟩
  apply cert 5839 6 [2, 3, 7, 139] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness19 : HasPrimeInCubeGap 19 := by
  refine ⟨6863, by decide, by decide, ?_⟩
  apply cert 6863 5 [2, 47, 73] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness20 : HasPrimeInCubeGap 20 := by
  refine ⟨8009, by decide, by decide, ?_⟩
  apply cert 8009 3 [2, 2, 2, 7, 11, 13] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness21 : HasPrimeInCubeGap 21 := by
  refine ⟨9277, by decide, by decide, ?_⟩
  apply cert 9277 5 [2, 2, 3, 773] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness22 : HasPrimeInCubeGap 22 := by
  refine ⟨10651, by decide, by decide, ?_⟩
  apply cert 10651 7 [2, 3, 5, 5, 71] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness23 : HasPrimeInCubeGap 23 := by
  refine ⟨12211, by decide, by decide, ?_⟩
  apply cert 12211 2 [2, 3, 5, 11, 37] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness24 : HasPrimeInCubeGap 24 := by
  refine ⟨13831, by decide, by decide, ?_⟩
  apply cert 13831 6 [2, 3, 5, 461] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness25 : HasPrimeInCubeGap 25 := by
  refine ⟨15641, by decide, by decide, ?_⟩
  apply cert 15641 3 [2, 2, 2, 5, 17, 23] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness26 : HasPrimeInCubeGap 26 := by
  refine ⟨17579, by decide, by decide, ?_⟩
  apply cert 17579 2 [2, 11, 17, 47] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness27 : HasPrimeInCubeGap 27 := by
  refine ⟨19687, by decide, by decide, ?_⟩
  apply cert 19687 5 [2, 3, 17, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness28 : HasPrimeInCubeGap 28 := by
  refine ⟨21961, by decide, by decide, ?_⟩
  apply cert 21961 17 [2, 2, 2, 3, 3, 5, 61] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness29 : HasPrimeInCubeGap 29 := by
  refine ⟨24391, by decide, by decide, ?_⟩
  apply cert 24391 3 [2, 3, 3, 5, 271] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness30 : HasPrimeInCubeGap 30 := by
  refine ⟨27011, by decide, by decide, ?_⟩
  apply cert 27011 2 [2, 5, 37, 73] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness31 : HasPrimeInCubeGap 31 := by
  refine ⟨29819, by decide, by decide, ?_⟩
  apply cert 29819 6 [2, 17, 877] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness32 : HasPrimeInCubeGap 32 := by
  refine ⟨32771, by decide, by decide, ?_⟩
  apply cert 32771 2 [2, 5, 29, 113] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness33 : HasPrimeInCubeGap 33 := by
  refine ⟨35951, by decide, by decide, ?_⟩
  apply cert 35951 11 [2, 5, 5, 719] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness34 : HasPrimeInCubeGap 34 := by
  refine ⟨39313, by decide, by decide, ?_⟩
  apply cert 39313 10 [2, 2, 2, 2, 3, 3, 3, 7, 13] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness35 : HasPrimeInCubeGap 35 := by
  refine ⟨42899, by decide, by decide, ?_⟩
  apply cert 42899 2 [2, 89, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness36 : HasPrimeInCubeGap 36 := by
  refine ⟨46663, by decide, by decide, ?_⟩
  apply cert 46663 5 [2, 3, 7, 11, 101] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness37 : HasPrimeInCubeGap 37 := by
  refine ⟨50671, by decide, by decide, ?_⟩
  apply cert 50671 11 [2, 3, 3, 5, 563] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness38 : HasPrimeInCubeGap 38 := by
  refine ⟨54877, by decide, by decide, ?_⟩
  apply cert 54877 2 [2, 2, 3, 17, 269] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness39 : HasPrimeInCubeGap 39 := by
  refine ⟨59333, by decide, by decide, ?_⟩
  apply cert 59333 2 [2, 2, 7, 13, 163] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness40 : HasPrimeInCubeGap 40 := by
  refine ⟨64033, by decide, by decide, ?_⟩
  apply cert 64033 5 [2, 2, 2, 2, 2, 3, 23, 29] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness41 : HasPrimeInCubeGap 41 := by
  refine ⟨68927, by decide, by decide, ?_⟩
  apply cert 68927 5 [2, 11, 13, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness42 : HasPrimeInCubeGap 42 := by
  refine ⟨74101, by decide, by decide, ?_⟩
  apply cert 74101 2 [2, 2, 3, 5, 5, 13, 19] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness43 : HasPrimeInCubeGap 43 := by
  refine ⟨79531, by decide, by decide, ?_⟩
  apply cert 79531 2 [2, 3, 5, 11, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness44 : HasPrimeInCubeGap 44 := by
  refine ⟨85193, by decide, by decide, ?_⟩
  apply cert 85193 3 [2, 2, 2, 23, 463] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness45 : HasPrimeInCubeGap 45 := by
  refine ⟨91127, by decide, by decide, ?_⟩
  apply cert 91127 5 [2, 7, 23, 283] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness46 : HasPrimeInCubeGap 46 := by
  refine ⟨97367, by decide, by decide, ?_⟩
  apply cert 97367 5 [2, 89, 547] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness47 : HasPrimeInCubeGap 47 := by
  refine ⟨103837, by decide, by decide, ?_⟩
  apply cert 103837 5 [2, 2, 3, 17, 509] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness48 : HasPrimeInCubeGap 48 := by
  refine ⟨110597, by decide, by decide, ?_⟩
  apply cert 110597 2 [2, 2, 43, 643] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness49 : HasPrimeInCubeGap 49 := by
  refine ⟨117659, by decide, by decide, ?_⟩
  apply cert 117659 2 [2, 89, 661] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness50 : HasPrimeInCubeGap 50 := by
  refine ⟨125029, by decide, by decide, ?_⟩
  apply cert 125029 10 [2, 2, 3, 3, 23, 151] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness51 : HasPrimeInCubeGap 51 := by
  refine ⟨132661, by decide, by decide, ?_⟩
  apply cert 132661 6 [2, 2, 3, 3, 5, 11, 67] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness52 : HasPrimeInCubeGap 52 := by
  refine ⟨140611, by decide, by decide, ?_⟩
  apply cert 140611 2 [2, 3, 5, 43, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness53 : HasPrimeInCubeGap 53 := by
  refine ⟨148891, by decide, by decide, ?_⟩
  apply cert 148891 2 [2, 3, 5, 7, 709] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness54 : HasPrimeInCubeGap 54 := by
  refine ⟨157483, by decide, by decide, ?_⟩
  apply cert 157483 2 [2, 3, 3, 13, 673] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness55 : HasPrimeInCubeGap 55 := by
  refine ⟨166403, by decide, by decide, ?_⟩
  apply cert 166403 2 [2, 19, 29, 151] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness56 : HasPrimeInCubeGap 56 := by
  refine ⟨175631, by decide, by decide, ?_⟩
  apply cert 175631 7 [2, 5, 7, 13, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness57 : HasPrimeInCubeGap 57 := by
  refine ⟨185221, by decide, by decide, ?_⟩
  apply cert 185221 2 [2, 2, 3, 3, 3, 5, 7, 7, 7] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness58 : HasPrimeInCubeGap 58 := by
  refine ⟨195121, by decide, by decide, ?_⟩
  apply cert 195121 17 [2, 2, 2, 2, 3, 3, 5, 271] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness59 : HasPrimeInCubeGap 59 := by
  refine ⟨205391, by decide, by decide, ?_⟩
  apply cert 205391 7 [2, 5, 19, 23, 47] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness60 : HasPrimeInCubeGap 60 := by
  refine ⟨216037, by decide, by decide, ?_⟩
  apply cert 216037 2 [2, 2, 3, 3, 17, 353] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness61 : HasPrimeInCubeGap 61 := by
  refine ⟨227011, by decide, by decide, ?_⟩
  apply cert 227011 3 [2, 3, 5, 7, 23, 47] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness62 : HasPrimeInCubeGap 62 := by
  refine ⟨238361, by decide, by decide, ?_⟩
  apply cert 238361 3 [2, 2, 2, 5, 59, 101] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness63 : HasPrimeInCubeGap 63 := by
  refine ⟨250057, by decide, by decide, ?_⟩
  apply cert 250057 13 [2, 2, 2, 3, 3, 23, 151] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness64 : HasPrimeInCubeGap 64 := by
  refine ⟨262151, by decide, by decide, ?_⟩
  apply cert 262151 13 [2, 5, 5, 7, 7, 107] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness65 : HasPrimeInCubeGap 65 := by
  refine ⟨274627, by decide, by decide, ?_⟩
  apply cert 274627 13 [2, 3, 3, 11, 19, 73] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness66 : HasPrimeInCubeGap 66 := by
  refine ⟨287501, by decide, by decide, ?_⟩
  apply cert 287501 2 [2, 2, 5, 5, 5, 5, 5, 23] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness67 : HasPrimeInCubeGap 67 := by
  refine ⟨300799, by decide, by decide, ?_⟩
  apply cert 300799 7 [2, 3, 3, 17, 983] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness68 : HasPrimeInCubeGap 68 := by
  refine ⟨314453, by decide, by decide, ?_⟩
  apply cert 314453 2 [2, 2, 127, 619] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness69 : HasPrimeInCubeGap 69 := by
  refine ⟨328511, by decide, by decide, ?_⟩
  apply cert 328511 17 [2, 5, 7, 13, 19, 19] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness70 : HasPrimeInCubeGap 70 := by
  refine ⟨343019, by decide, by decide, ?_⟩
  apply cert 343019 2 [2, 13, 79, 167] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness71 : HasPrimeInCubeGap 71 := by
  refine ⟨357967, by decide, by decide, ?_⟩
  apply cert 357967 10 [2, 3, 3, 3, 7, 947] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness72 : HasPrimeInCubeGap 72 := by
  refine ⟨373273, by decide, by decide, ?_⟩
  apply cert 373273 7 [2, 2, 2, 3, 103, 151] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness73 : HasPrimeInCubeGap 73 := by
  refine ⟨389047, by decide, by decide, ?_⟩
  apply cert 389047 5 [2, 3, 7, 59, 157] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness74 : HasPrimeInCubeGap 74 := by
  refine ⟨405241, by decide, by decide, ?_⟩
  apply cert 405241 13 [2, 2, 2, 3, 5, 11, 307] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness75 : HasPrimeInCubeGap 75 := by
  refine ⟨421891, by decide, by decide, ?_⟩
  apply cert 421891 7 [2, 3, 5, 7, 7, 7, 41] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness76 : HasPrimeInCubeGap 76 := by
  refine ⟨438989, by decide, by decide, ?_⟩
  apply cert 438989 2 [2, 2, 11, 11, 907] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness77 : HasPrimeInCubeGap 77 := by
  refine ⟨456553, by decide, by decide, ?_⟩
  apply cert 456553 5 [2, 2, 2, 3, 3, 17, 373] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness78 : HasPrimeInCubeGap 78 := by
  refine ⟨474569, by decide, by decide, ?_⟩
  apply cert 474569 3 [2, 2, 2, 137, 433] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness79 : HasPrimeInCubeGap 79 := by
  refine ⟨493043, by decide, by decide, ?_⟩
  apply cert 493043 2 [2, 11, 73, 307] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness80 : HasPrimeInCubeGap 80 := by
  refine ⟨512009, by decide, by decide, ?_⟩
  apply cert 512009 3 [2, 2, 2, 7, 41, 223] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness81 : HasPrimeInCubeGap 81 := by
  refine ⟨531457, by decide, by decide, ?_⟩
  apply cert 531457 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 173] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness82 : HasPrimeInCubeGap 82 := by
  refine ⟨551387, by decide, by decide, ?_⟩
  apply cert 551387 2 [2, 11, 71, 353] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness83 : HasPrimeInCubeGap 83 := by
  refine ⟨571801, by decide, by decide, ?_⟩
  apply cert 571801 11 [2, 2, 2, 3, 5, 5, 953] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness84 : HasPrimeInCubeGap 84 := by
  refine ⟨592723, by decide, by decide, ?_⟩
  apply cert 592723 2 [2, 3, 3, 13, 17, 149] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness85 : HasPrimeInCubeGap 85 := by
  refine ⟨614129, by decide, by decide, ?_⟩
  apply cert 614129 3 [2, 2, 2, 2, 131, 293] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness86 : HasPrimeInCubeGap 86 := by
  refine ⟨636107, by decide, by decide, ?_⟩
  apply cert 636107 2 [2, 17, 53, 353] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness87 : HasPrimeInCubeGap 87 := by
  refine ⟨658579, by decide, by decide, ?_⟩
  apply cert 658579 2 [2, 3, 19, 53, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness88 : HasPrimeInCubeGap 88 := by
  refine ⟨681481, by decide, by decide, ?_⟩
  apply cert 681481 7 [2, 2, 2, 3, 3, 3, 5, 631] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness89 : HasPrimeInCubeGap 89 := by
  refine ⟨705013, by decide, by decide, ?_⟩
  apply cert 705013 2 [2, 2, 3, 7, 7, 11, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness90 : HasPrimeInCubeGap 90 := by
  refine ⟨729019, by decide, by decide, ?_⟩
  apply cert 729019 2 [2, 3, 3, 101, 401] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness91 : HasPrimeInCubeGap 91 := by
  refine ⟨753589, by decide, by decide, ?_⟩
  apply cert 753589 6 [2, 2, 3, 3, 11, 11, 173] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness92 : HasPrimeInCubeGap 92 := by
  refine ⟨778697, by decide, by decide, ?_⟩
  apply cert 778697 3 [2, 2, 2, 19, 47, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness93 : HasPrimeInCubeGap 93 := by
  refine ⟨804409, by decide, by decide, ?_⟩
  apply cert 804409 13 [2, 2, 2, 3, 11, 11, 277] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness94 : HasPrimeInCubeGap 94 := by
  refine ⟨830587, by decide, by decide, ?_⟩
  apply cert 830587 2 [2, 3, 17, 17, 479] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness95 : HasPrimeInCubeGap 95 := by
  refine ⟨857411, by decide, by decide, ?_⟩
  apply cert 857411 2 [2, 5, 179, 479] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness96 : HasPrimeInCubeGap 96 := by
  refine ⟨884791, by decide, by decide, ?_⟩
  apply cert 884791 3 [2, 3, 3, 3, 5, 29, 113] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness97 : HasPrimeInCubeGap 97 := by
  refine ⟨912799, by decide, by decide, ?_⟩
  apply cert 912799 6 [2, 3, 3, 17, 19, 157] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness98 : HasPrimeInCubeGap 98 := by
  refine ⟨941201, by decide, by decide, ?_⟩
  apply cert 941201 3 [2, 2, 2, 2, 5, 5, 13, 181] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness99 : HasPrimeInCubeGap 99 := by
  refine ⟨970421, by decide, by decide, ?_⟩
  apply cert 970421 2 [2, 2, 5, 11, 11, 401] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness100 : HasPrimeInCubeGap 100 := by
  refine ⟨1000033, by decide, by decide, ?_⟩
  apply cert 1000033 5 [2, 2, 2, 2, 2, 3, 11, 947] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness101 : HasPrimeInCubeGap 101 := by
  refine ⟨1030411, by decide, by decide, ?_⟩
  apply cert 1030411 13 [2, 3, 3, 5, 107, 107] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness102 : HasPrimeInCubeGap 102 := by
  refine ⟨1061227, by decide, by decide, ?_⟩
  apply cert 1061227 3 [2, 3, 3, 19, 29, 107] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness103 : HasPrimeInCubeGap 103 := by
  refine ⟨1092779, by decide, by decide, ?_⟩
  apply cert 1092779 7 [2, 29, 83, 227] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness104 : HasPrimeInCubeGap 104 := by
  refine ⟨1124951, by decide, by decide, ?_⟩
  apply cert 1124951 7 [2, 5, 5, 149, 151] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness105 : HasPrimeInCubeGap 105 := by
  refine ⟨1157627, by decide, by decide, ?_⟩
  apply cert 1157627 2 [2, 53, 67, 163] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness106 : HasPrimeInCubeGap 106 := by
  refine ⟨1191031, by decide, by decide, ?_⟩
  apply cert 1191031 14 [2, 3, 5, 29, 37, 37] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness107 : HasPrimeInCubeGap 107 := by
  refine ⟨1225099, by decide, by decide, ?_⟩
  apply cert 1225099 2 [2, 3, 3, 3, 7, 7, 463] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness108 : HasPrimeInCubeGap 108 := by
  refine ⟨1259767, by decide, by decide, ?_⟩
  apply cert 1259767 3 [2, 3, 3, 3, 41, 569] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness109 : HasPrimeInCubeGap 109 := by
  refine ⟨1295051, by decide, by decide, ?_⟩
  apply cert 1295051 2 [2, 5, 5, 59, 439] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness110 : HasPrimeInCubeGap 110 := by
  refine ⟨1331023, by decide, by decide, ?_⟩
  apply cert 1331023 3 [2, 3, 7, 11, 43, 67] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness111 : HasPrimeInCubeGap 111 := by
  refine ⟨1367711, by decide, by decide, ?_⟩
  apply cert 1367711 7 [2, 5, 233, 587] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness112 : HasPrimeInCubeGap 112 := by
  refine ⟨1404937, by decide, by decide, ?_⟩
  apply cert 1404937 5 [2, 2, 2, 3, 3, 13, 19, 79] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness113 : HasPrimeInCubeGap 113 := by
  refine ⟨1442989, by decide, by decide, ?_⟩
  apply cert 1442989 2 [2, 2, 3, 3, 3, 31, 431] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness114 : HasPrimeInCubeGap 114 := by
  refine ⟨1481551, by decide, by decide, ?_⟩
  apply cert 1481551 13 [2, 3, 5, 5, 7, 17, 83] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness115 : HasPrimeInCubeGap 115 := by
  refine ⟨1520923, by decide, by decide, ?_⟩
  apply cert 1520923 2 [2, 3, 13, 17, 31, 37] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness116 : HasPrimeInCubeGap 116 := by
  refine ⟨1560901, by decide, by decide, ?_⟩
  apply cert 1560901 7 [2, 2, 3, 5, 5, 11, 11, 43] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness117 : HasPrimeInCubeGap 117 := by
  refine ⟨1601617, by decide, by decide, ?_⟩
  apply cert 1601617 5 [2, 2, 2, 2, 3, 61, 547] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness118 : HasPrimeInCubeGap 118 := by
  refine ⟨1643069, by decide, by decide, ?_⟩
  apply cert 1643069 2 [2, 2, 7, 7, 83, 101] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness119 : HasPrimeInCubeGap 119 := by
  refine ⟨1685207, by decide, by decide, ?_⟩
  apply cert 1685207 5 [2, 907, 929] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness120 : HasPrimeInCubeGap 120 := by
  refine ⟨1728061, by decide, by decide, ?_⟩
  apply cert 1728061 7 [2, 2, 3, 5, 83, 347] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness121 : HasPrimeInCubeGap 121 := by
  refine ⟨1771687, by decide, by decide, ?_⟩
  apply cert 1771687 3 [2, 3, 3, 3, 7, 43, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness122 : HasPrimeInCubeGap 122 := by
  refine ⟨1815907, by decide, by decide, ?_⟩
  apply cert 1815907 2 [2, 3, 17, 19, 937] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness123 : HasPrimeInCubeGap 123 := by
  refine ⟨1860869, by decide, by decide, ?_⟩
  apply cert 1860869 2 [2, 2, 31, 43, 349] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness124 : HasPrimeInCubeGap 124 := by
  refine ⟨1906673, by decide, by decide, ?_⟩
  apply cert 1906673 3 [2, 2, 2, 2, 269, 443] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness125 : HasPrimeInCubeGap 125 := by
  refine ⟨1953151, by decide, by decide, ?_⟩
  apply cert 1953151 3 [2, 3, 5, 5, 29, 449] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness126 : HasPrimeInCubeGap 126 := by
  refine ⟨2000413, by decide, by decide, ?_⟩
  apply cert 2000413 2 [2, 2, 3, 3, 181, 307] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness127 : HasPrimeInCubeGap 127 := by
  refine ⟨2048467, by decide, by decide, ?_⟩
  apply cert 2048467 3 [2, 3, 7, 17, 19, 151] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness128 : HasPrimeInCubeGap 128 := by
  refine ⟨2097223, by decide, by decide, ?_⟩
  apply cert 2097223 7 [2, 3, 17, 29, 709] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness129 : HasPrimeInCubeGap 129 := by
  refine ⟨2146691, by decide, by decide, ?_⟩
  apply cert 2146691 6 [2, 5, 7, 7, 13, 337] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness130 : HasPrimeInCubeGap 130 := by
  refine ⟨2197043, by decide, by decide, ?_⟩
  apply cert 2197043 2 [2, 43, 59, 433] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness131 : HasPrimeInCubeGap 131 := by
  refine ⟨2248139, by decide, by decide, ?_⟩
  apply cert 2248139 2 [2, 29, 83, 467] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness132 : HasPrimeInCubeGap 132 := by
  refine ⟨2300057, by decide, by decide, ?_⟩
  apply cert 2300057 3 [2, 2, 2, 11, 59, 443] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness133 : HasPrimeInCubeGap 133 := by
  refine ⟨2352641, by decide, by decide, ?_⟩
  apply cert 2352641 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 919] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness134 : HasPrimeInCubeGap 134 := by
  refine ⟨2406139, by decide, by decide, ?_⟩
  apply cert 2406139 2 [2, 3, 7, 59, 971] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness135 : HasPrimeInCubeGap 135 := by
  refine ⟨2460407, by decide, by decide, ?_⟩
  apply cert 2460407 5 [2, 13, 173, 547] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness136 : HasPrimeInCubeGap 136 := by
  refine ⟨2515537, by decide, by decide, ?_⟩
  apply cert 2515537 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 647] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness137 : HasPrimeInCubeGap 137 := by
  refine ⟨2571427, by decide, by decide, ?_⟩
  apply cert 2571427 3 [2, 3, 3, 3, 3, 3, 11, 13, 37] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness138 : HasPrimeInCubeGap 138 := by
  refine ⟨2628133, by decide, by decide, ?_⟩
  apply cert 2628133 2 [2, 2, 3, 13, 17, 991] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness139 : HasPrimeInCubeGap 139 := by
  refine ⟨2685629, by decide, by decide, ?_⟩
  apply cert 2685629 2 [2, 2, 11, 67, 911] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness140 : HasPrimeInCubeGap 140 := by
  refine ⟨2744039, by decide, by decide, ?_⟩
  apply cert 2744039 7 [2, 11, 11, 17, 23, 29] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness141 : HasPrimeInCubeGap 141 := by
  refine ⟨2803357, by decide, by decide, ?_⟩
  apply cert 2803357 5 [2, 2, 3, 3, 3, 101, 257] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness142 : HasPrimeInCubeGap 142 := by
  refine ⟨2863309, by decide, by decide, ?_⟩
  apply cert 2863309 2 [2, 2, 3, 7, 89, 383] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness143 : HasPrimeInCubeGap 143 := by
  refine ⟨2924209, by decide, by decide, ?_⟩
  apply cert 2924209 17 [2, 2, 2, 2, 3, 3, 3, 7, 967] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness144 : HasPrimeInCubeGap 144 := by
  refine ⟨2985991, by decide, by decide, ?_⟩
  apply cert 2985991 13 [2, 3, 5, 7, 59, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness145 : HasPrimeInCubeGap 145 := by
  refine ⟨3048629, by decide, by decide, ?_⟩
  apply cert 3048629 3 [2, 2, 11, 193, 359] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness146 : HasPrimeInCubeGap 146 := by
  refine ⟨3112247, by decide, by decide, ?_⟩
  apply cert 3112247 5 [2, 47, 113, 293] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness147 : HasPrimeInCubeGap 147 := by
  refine ⟨3176681, by decide, by decide, ?_⟩
  apply cert 3176681 3 [2, 2, 2, 5, 13, 41, 149] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness148 : HasPrimeInCubeGap 148 := by
  refine ⟨3241867, by decide, by decide, ?_⟩
  apply cert 3241867 5 [2, 3, 17, 37, 859] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness149 : HasPrimeInCubeGap 149 := by
  refine ⟨3308089, by decide, by decide, ?_⟩
  apply cert 3308089 23 [2, 2, 2, 3, 7, 7, 29, 97] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness150 : HasPrimeInCubeGap 150 := by
  refine ⟨3375037, by decide, by decide, ?_⟩
  apply cert 3375037 2 [2, 2, 3, 3, 7, 59, 227] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness151 : HasPrimeInCubeGap 151 := by
  refine ⟨3442963, by decide, by decide, ?_⟩
  apply cert 3442963 2 [2, 3, 23, 61, 409] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness152 : HasPrimeInCubeGap 152 := by
  refine ⟨3511841, by decide, by decide, ?_⟩
  apply cert 3511841 3 [2, 2, 2, 2, 2, 5, 47, 467] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness153 : HasPrimeInCubeGap 153 := by
  refine ⟨3581663, by decide, by decide, ?_⟩
  apply cert 3581663 7 [2, 7, 17, 101, 149] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness154 : HasPrimeInCubeGap 154 := by
  refine ⟨3652333, by decide, by decide, ?_⟩
  apply cert 3652333 2 [2, 2, 3, 19, 83, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness155 : HasPrimeInCubeGap 155 := by
  refine ⟨3723931, by decide, by decide, ?_⟩
  apply cert 3723931 3 [2, 3, 3, 5, 7, 23, 257] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness156 : HasPrimeInCubeGap 156 := by
  refine ⟨3796543, by decide, by decide, ?_⟩
  apply cert 3796543 3 [2, 3, 3, 17, 19, 653] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness157 : HasPrimeInCubeGap 157 := by
  refine ⟨3869917, by decide, by decide, ?_⟩
  apply cert 3869917 2 [2, 2, 3, 31, 101, 103] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness158 : HasPrimeInCubeGap 158 := by
  refine ⟨3944449, by decide, by decide, ?_⟩
  apply cert 3944449 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 107] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness159 : HasPrimeInCubeGap 159 := by
  refine ⟨4019707, by decide, by decide, ?_⟩
  apply cert 4019707 2 [2, 3, 3, 3, 3, 3, 3, 3, 919] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness160 : HasPrimeInCubeGap 160 := by
  refine ⟨4096049, by decide, by decide, ?_⟩
  apply cert 4096049 6 [2, 2, 2, 2, 11, 17, 37, 37] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness161 : HasPrimeInCubeGap 161 := by
  refine ⟨4173359, by decide, by decide, ?_⟩
  apply cert 4173359 7 [2, 7, 307, 971] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness162 : HasPrimeInCubeGap 162 := by
  refine ⟨4251553, by decide, by decide, ?_⟩
  apply cert 4251553 7 [2, 2, 2, 2, 2, 3, 67, 661] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness163 : HasPrimeInCubeGap 163 := by
  refine ⟨4330987, by decide, by decide, ?_⟩
  apply cert 4330987 2 [2, 3, 11, 211, 311] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness164 : HasPrimeInCubeGap 164 := by
  refine ⟨4410953, by decide, by decide, ?_⟩
  apply cert 4410953 3 [2, 2, 2, 7, 13, 73, 83] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness165 : HasPrimeInCubeGap 165 := by
  refine ⟨4492171, by decide, by decide, ?_⟩
  apply cert 4492171 3 [2, 3, 3, 5, 19, 37, 71] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness166 : HasPrimeInCubeGap 166 := by
  refine ⟨4574327, by decide, by decide, ?_⟩
  apply cert 4574327 5 [2, 17, 19, 73, 97] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness167 : HasPrimeInCubeGap 167 := by
  refine ⟨4657493, by decide, by decide, ?_⟩
  apply cert 4657493 2 [2, 2, 7, 181, 919] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness168 : HasPrimeInCubeGap 168 := by
  refine ⟨4741643, by decide, by decide, ?_⟩
  apply cert 4741643 2 [2, 47, 73, 691] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness169 : HasPrimeInCubeGap 169 := by
  refine ⟨4826923, by decide, by decide, ?_⟩
  apply cert 4826923 2 [2, 3, 43, 53, 353] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness170 : HasPrimeInCubeGap 170 := by
  refine ⟨4913009, by decide, by decide, ?_⟩
  apply cert 4913009 3 [2, 2, 2, 2, 37, 43, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness171 : HasPrimeInCubeGap 171 := by
  refine ⟨5000251, by decide, by decide, ?_⟩
  apply cert 5000251 2 [2, 3, 5, 5, 5, 59, 113] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness172 : HasPrimeInCubeGap 172 := by
  refine ⟨5088467, by decide, by decide, ?_⟩
  apply cert 5088467 2 [2, 19, 359, 373] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness173 : HasPrimeInCubeGap 173 := by
  refine ⟨5177719, by decide, by decide, ?_⟩
  apply cert 5177719 7 [2, 3, 3, 7, 13, 29, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness174 : HasPrimeInCubeGap 174 := by
  refine ⟨5268101, by decide, by decide, ?_⟩
  apply cert 5268101 2 [2, 2, 5, 5, 139, 379] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness175 : HasPrimeInCubeGap 175 := by
  refine ⟨5359489, by decide, by decide, ?_⟩
  apply cert 5359489 26 [2, 2, 2, 2, 2, 2, 2, 3, 17, 821] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness176 : HasPrimeInCubeGap 176 := by
  refine ⟨5451779, by decide, by decide, ?_⟩
  apply cert 5451779 2 [2, 101, 137, 197] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness177 : HasPrimeInCubeGap 177 := by
  refine ⟨5545411, by decide, by decide, ?_⟩
  apply cert 5545411 7 [2, 3, 5, 13, 59, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness178 : HasPrimeInCubeGap 178 := by
  refine ⟨5639813, by decide, by decide, ?_⟩
  apply cert 5639813 2 [2, 2, 47, 131, 229] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness179 : HasPrimeInCubeGap 179 := by
  refine ⟨5735393, by decide, by decide, ?_⟩
  apply cert 5735393 3 [2, 2, 2, 2, 2, 13, 17, 811] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness180 : HasPrimeInCubeGap 180 := by
  refine ⟨5832097, by decide, by decide, ?_⟩
  apply cert 5832097 10 [2, 2, 2, 2, 2, 3, 79, 769] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness181 : HasPrimeInCubeGap 181 := by
  refine ⟨5929747, by decide, by decide, ?_⟩
  apply cert 5929747 2 [2, 3, 29, 53, 643] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness182 : HasPrimeInCubeGap 182 := by
  refine ⟨6028597, by decide, by decide, ?_⟩
  apply cert 6028597 2 [2, 2, 3, 3, 7, 47, 509] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness183 : HasPrimeInCubeGap 183 := by
  refine ⟨6128501, by decide, by decide, ?_⟩
  apply cert 6128501 2 [2, 2, 5, 5, 5, 7, 17, 103] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness184 : HasPrimeInCubeGap 184 := by
  refine ⟨6229621, by decide, by decide, ?_⟩
  apply cert 6229621 2 [2, 2, 3, 3, 5, 53, 653] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness185 : HasPrimeInCubeGap 185 := by
  refine ⟨6331733, by decide, by decide, ?_⟩
  apply cert 6331733 2 [2, 2, 11, 151, 953] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness186 : HasPrimeInCubeGap 186 := by
  refine ⟨6435001, by decide, by decide, ?_⟩
  apply cert 6435001 31 [2, 2, 2, 3, 3, 5, 5, 5, 5, 11, 13] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness187 : HasPrimeInCubeGap 187 := by
  refine ⟨6539347, by decide, by decide, ?_⟩
  apply cert 6539347 2 [2, 3, 3, 3, 11, 101, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness188 : HasPrimeInCubeGap 188 := by
  refine ⟨6644873, by decide, by decide, ?_⟩
  apply cert 6644873 3 [2, 2, 2, 13, 181, 353] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness189 : HasPrimeInCubeGap 189 := by
  refine ⟨6751307, by decide, by decide, ?_⟩
  apply cert 6751307 2 [2, 41, 281, 293] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness190 : HasPrimeInCubeGap 190 := by
  refine ⟨6859009, by decide, by decide, ?_⟩
  apply cert 6859009 37 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 13, 229] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness191 : HasPrimeInCubeGap 191 := by
  refine ⟨6967897, by decide, by decide, ?_⟩
  apply cert 6967897 5 [2, 2, 2, 3, 13, 23, 971] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness192 : HasPrimeInCubeGap 192 := by
  refine ⟨7078033, by decide, by decide, ?_⟩
  apply cert 7078033 5 [2, 2, 2, 2, 3, 3, 13, 19, 199] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness193 : HasPrimeInCubeGap 193 := by
  refine ⟨7189081, by decide, by decide, ?_⟩
  apply cert 7189081 19 [2, 2, 2, 3, 5, 139, 431] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness194 : HasPrimeInCubeGap 194 := by
  refine ⟨7301401, by decide, by decide, ?_⟩
  apply cert 7301401 11 [2, 2, 2, 3, 5, 5, 43, 283] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness195 : HasPrimeInCubeGap 195 := by
  refine ⟨7414889, by decide, by decide, ?_⟩
  apply cert 7414889 3 [2, 2, 2, 13, 83, 859] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness196 : HasPrimeInCubeGap 196 := by
  refine ⟨7529603, by decide, by decide, ?_⟩
  apply cert 7529603 2 [2, 23, 191, 857] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness197 : HasPrimeInCubeGap 197 := by
  refine ⟨7645411, by decide, by decide, ?_⟩
  apply cert 7645411 2 [2, 3, 3, 5, 17, 19, 263] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness198 : HasPrimeInCubeGap 198 := by
  refine ⟨7762423, by decide, by decide, ?_⟩
  apply cert 7762423 6 [2, 3, 107, 107, 113] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness199 : HasPrimeInCubeGap 199 := by
  refine ⟨7880713, by decide, by decide, ?_⟩
  apply cert 7880713 5 [2, 2, 2, 3, 7, 61, 769] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness200 : HasPrimeInCubeGap 200 := by
  refine ⟨8000033, by decide, by decide, ?_⟩
  apply cert 8000033 3 [2, 2, 2, 2, 2, 53, 53, 89] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness201 : HasPrimeInCubeGap 201 := by
  refine ⟨8120641, by decide, by decide, ?_⟩
  apply cert 8120641 29 [2, 2, 2, 2, 2, 2, 3, 5, 11, 769] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness202 : HasPrimeInCubeGap 202 := by
  refine ⟨8242459, by decide, by decide, ?_⟩
  apply cert 8242459 3 [2, 3, 7, 443, 443] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness203 : HasPrimeInCubeGap 203 := by
  refine ⟨8365457, by decide, by decide, ?_⟩
  apply cert 8365457 3 [2, 2, 2, 2, 11, 11, 29, 149] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness204 : HasPrimeInCubeGap 204 := by
  refine ⟨8489839, by decide, by decide, ?_⟩
  apply cert 8489839 6 [2, 3, 7, 7, 67, 431] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness205 : HasPrimeInCubeGap 205 := by
  refine ⟨8615323, by decide, by decide, ?_⟩
  apply cert 8615323 2 [2, 3, 3, 3, 3, 3, 3, 19, 311] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness206 : HasPrimeInCubeGap 206 := by
  refine ⟨8741911, by decide, by decide, ?_⟩
  apply cert 8741911 21 [2, 3, 5, 17, 61, 281] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness207 : HasPrimeInCubeGap 207 := by
  refine ⟨8869747, by decide, by decide, ?_⟩
  apply cert 8869747 3 [2, 3, 47, 71, 443] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness208 : HasPrimeInCubeGap 208 := by
  refine ⟨8998991, by decide, by decide, ?_⟩
  apply cert 8998991 11 [2, 5, 7, 11, 13, 29, 31] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness209 : HasPrimeInCubeGap 209 := by
  refine ⟨9129331, by decide, by decide, ?_⟩
  apply cert 9129331 15 [2, 3, 3, 5, 7, 43, 337] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness210 : HasPrimeInCubeGap 210 := by
  refine ⟨9261143, by decide, by decide, ?_⟩
  apply cert 9261143 5 [2, 11, 61, 67, 103] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness211 : HasPrimeInCubeGap 211 := by
  refine ⟨9394001, by decide, by decide, ?_⟩
  apply cert 9394001 6 [2, 2, 2, 2, 5, 5, 5, 7, 11, 61] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness212 : HasPrimeInCubeGap 212 := by
  refine ⟨9528341, by decide, by decide, ?_⟩
  apply cert 9528341 2 [2, 2, 5, 53, 89, 101] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness213 : HasPrimeInCubeGap 213 := by
  refine ⟨9663727, by decide, by decide, ?_⟩
  apply cert 9663727 3 [2, 3, 23, 239, 293] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness214 : HasPrimeInCubeGap 214 := by
  refine ⟨9800467, by decide, by decide, ?_⟩
  apply cert 9800467 2 [2, 3, 13, 17, 19, 389] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness215 : HasPrimeInCubeGap 215 := by
  refine ⟨9938377, by decide, by decide, ?_⟩
  apply cert 9938377 5 [2, 2, 2, 3, 3, 3, 3, 7, 7, 313] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness216 : HasPrimeInCubeGap 216 := by
  refine ⟨10077721, by decide, by decide, ?_⟩
  apply cert 10077721 7 [2, 2, 2, 3, 5, 137, 613] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness217 : HasPrimeInCubeGap 217 := by
  refine ⟨10218349, by decide, by decide, ?_⟩
  apply cert 10218349 2 [2, 2, 3, 3, 7, 23, 41, 43] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness218 : HasPrimeInCubeGap 218 := by
  refine ⟨10360241, by decide, by decide, ?_⟩
  apply cert 10360241 3 [2, 2, 2, 2, 5, 11, 61, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness219 : HasPrimeInCubeGap 219 := by
  refine ⟨10503473, by decide, by decide, ?_⟩
  apply cert 10503473 5 [2, 2, 2, 2, 7, 191, 491] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness220 : HasPrimeInCubeGap 220 := by
  refine ⟨10648093, by decide, by decide, ?_⟩
  apply cert 10648093 2 [2, 2, 3, 7, 7, 7, 13, 199] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness221 : HasPrimeInCubeGap 221 := by
  refine ⟨10793953, by decide, by decide, ?_⟩
  apply cert 10793953 5 [2, 2, 2, 2, 2, 3, 3, 3, 13, 31, 31] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness222 : HasPrimeInCubeGap 222 := by
  refine ⟨10941061, by decide, by decide, ?_⟩
  apply cert 10941061 2 [2, 2, 3, 5, 13, 13, 13, 83] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness223 : HasPrimeInCubeGap 223 := by
  refine ⟨11089601, by decide, by decide, ?_⟩
  apply cert 11089601 3 [2, 2, 2, 2, 2, 2, 5, 5, 29, 239] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness224 : HasPrimeInCubeGap 224 := by
  refine ⟨11239427, by decide, by decide, ?_⟩
  apply cert 11239427 2 [2, 11, 43, 109, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness225 : HasPrimeInCubeGap 225 := by
  refine ⟨11390653, by decide, by decide, ?_⟩
  apply cert 11390653 6 [2, 2, 3, 3, 3, 7, 13, 19, 61] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness226 : HasPrimeInCubeGap 226 := by
  refine ⟨11543249, by decide, by decide, ?_⟩
  apply cert 11543249 3 [2, 2, 2, 2, 743, 971] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness227 : HasPrimeInCubeGap 227 := by
  refine ⟨11697251, by decide, by decide, ?_⟩
  apply cert 11697251 2 [2, 5, 5, 5, 71, 659] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness228 : HasPrimeInCubeGap 228 := by
  refine ⟨11852359, by decide, by decide, ?_⟩
  apply cert 11852359 3 [2, 3, 7, 29, 37, 263] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness229 : HasPrimeInCubeGap 229 := by
  refine ⟨12009031, by decide, by decide, ?_⟩
  apply cert 12009031 3 [2, 3, 5, 11, 151, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness230 : HasPrimeInCubeGap 230 := by
  refine ⟨12167021, by decide, by decide, ?_⟩
  apply cert 12167021 2 [2, 2, 5, 773, 787] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness231 : HasPrimeInCubeGap 231 := by
  refine ⟨12326393, by decide, by decide, ?_⟩
  apply cert 12326393 3 [2, 2, 2, 13, 29, 61, 67] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness232 : HasPrimeInCubeGap 232 := by
  refine ⟨12487201, by decide, by decide, ?_⟩
  apply cert 12487201 19 [2, 2, 2, 2, 2, 3, 5, 5, 11, 11, 43] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness233 : HasPrimeInCubeGap 233 := by
  refine ⟨12649447, by decide, by decide, ?_⟩
  apply cert 12649447 3 [2, 3, 3, 3, 3, 113, 691] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness234 : HasPrimeInCubeGap 234 := by
  refine ⟨12812993, by decide, by decide, ?_⟩
  apply cert 12812993 3 [2, 2, 2, 2, 2, 2, 19, 41, 257] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness235 : HasPrimeInCubeGap 235 := by
  refine ⟨12978073, by decide, by decide, ?_⟩
  apply cert 12978073 5 [2, 2, 2, 3, 3, 17, 23, 461] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness236 : HasPrimeInCubeGap 236 := by
  refine ⟨13144513, by decide, by decide, ?_⟩
  apply cert 13144513 11 [2, 2, 2, 2, 2, 2, 3, 223, 307] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness237 : HasPrimeInCubeGap 237 := by
  refine ⟨13312087, by decide, by decide, ?_⟩
  apply cert 13312087 6 [2, 3, 89, 97, 257] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness238 : HasPrimeInCubeGap 238 := by
  refine ⟨13481591, by decide, by decide, ?_⟩
  apply cert 13481591 7 [2, 5, 31, 157, 277] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness239 : HasPrimeInCubeGap 239 := by
  refine ⟨13651973, by decide, by decide, ?_⟩
  apply cert 13651973 2 [2, 2, 23, 179, 829] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness240 : HasPrimeInCubeGap 240 := by
  refine ⟨13824017, by decide, by decide, ?_⟩
  apply cert 13824017 3 [2, 2, 2, 2, 31, 47, 593] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness241 : HasPrimeInCubeGap 241 := by
  refine ⟨13997537, by decide, by decide, ?_⟩
  apply cert 13997537 5 [2, 2, 2, 2, 2, 7, 7, 79, 113] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness242 : HasPrimeInCubeGap 242 := by
  refine ⟨14172533, by decide, by decide, ?_⟩
  apply cert 14172533 2 [2, 2, 11, 29, 29, 383] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness243 : HasPrimeInCubeGap 243 := by
  refine ⟨14348909, by decide, by decide, ?_⟩
  apply cert 14348909 2 [2, 2, 7, 31, 61, 271] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness244 : HasPrimeInCubeGap 244 := by
  refine ⟨14526793, by decide, by decide, ?_⟩
  apply cert 14526793 10 [2, 2, 2, 3, 3, 7, 19, 37, 41] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness245 : HasPrimeInCubeGap 245 := by
  refine ⟨14706259, by decide, by decide, ?_⟩
  apply cert 14706259 2 [2, 3, 7, 17, 43, 479] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness246 : HasPrimeInCubeGap 246 := by
  refine ⟨14887027, by decide, by decide, ?_⟩
  apply cert 14887027 2 [2, 3, 3, 7, 11, 23, 467] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness247 : HasPrimeInCubeGap 247 := by
  refine ⟨15069251, by decide, by decide, ?_⟩
  apply cert 15069251 7 [2, 5, 5, 5, 7, 79, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness248 : HasPrimeInCubeGap 248 := by
  refine ⟨15253201, by decide, by decide, ?_⟩
  apply cert 15253201 14 [2, 2, 2, 2, 3, 3, 5, 5, 19, 223] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness249 : HasPrimeInCubeGap 249 := by
  refine ⟨15438457, by decide, by decide, ?_⟩
  apply cert 15438457 5 [2, 2, 2, 3, 3, 11, 101, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness250 : HasPrimeInCubeGap 250 := by
  refine ⟨15625117, by decide, by decide, ?_⟩
  apply cert 15625117 2 [2, 2, 3, 3, 3, 13, 31, 359] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness251 : HasPrimeInCubeGap 251 := by
  refine ⟨15813283, by decide, by decide, ?_⟩
  apply cert 15813283 5 [2, 3, 19, 23, 37, 163] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness252 : HasPrimeInCubeGap 252 := by
  refine ⟨16003061, by decide, by decide, ?_⟩
  apply cert 16003061 2 [2, 2, 5, 73, 97, 113] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness253 : HasPrimeInCubeGap 253 := by
  refine ⟨16194433, by decide, by decide, ?_⟩
  apply cert 16194433 7 [2, 2, 2, 2, 2, 2, 2, 3, 181, 233] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness254 : HasPrimeInCubeGap 254 := by
  refine ⟨16387321, by decide, by decide, ?_⟩
  apply cert 16387321 7 [2, 2, 2, 3, 5, 17, 29, 277] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness255 : HasPrimeInCubeGap 255 := by
  refine ⟨16581403, by decide, by decide, ?_⟩
  apply cert 16581403 3 [2, 3, 3, 3, 37, 43, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness256 : HasPrimeInCubeGap 256 := by
  refine ⟨16777337, by decide, by decide, ?_⟩
  apply cert 16777337 3 [2, 2, 2, 67, 113, 277] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness257 : HasPrimeInCubeGap 257 := by
  refine ⟨16974649, by decide, by decide, ?_⟩
  apply cert 16974649 11 [2, 2, 2, 3, 3, 281, 839] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness258 : HasPrimeInCubeGap 258 := by
  refine ⟨17173531, by decide, by decide, ?_⟩
  apply cert 17173531 7 [2, 3, 3, 5, 11, 11, 19, 83] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness259 : HasPrimeInCubeGap 259 := by
  refine ⟨17373997, by decide, by decide, ?_⟩
  apply cert 17373997 5 [2, 2, 3, 3, 41, 79, 149] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness260 : HasPrimeInCubeGap 260 := by
  refine ⟨17576021, by decide, by decide, ?_⟩
  apply cert 17576021 2 [2, 2, 5, 7, 11, 101, 113] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness261 : HasPrimeInCubeGap 261 := by
  refine ⟨17779631, by decide, by decide, ?_⟩
  apply cert 17779631 7 [2, 5, 11, 19, 47, 181] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness262 : HasPrimeInCubeGap 262 := by
  refine ⟨17984899, by decide, by decide, ?_⟩
  apply cert 17984899 2 [2, 3, 3, 31, 167, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness263 : HasPrimeInCubeGap 263 := by
  refine ⟨18191449, by decide, by decide, ?_⟩
  apply cert 18191449 21 [2, 2, 2, 3, 3, 11, 103, 223] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness264 : HasPrimeInCubeGap 264 := by
  refine ⟨18399781, by decide, by decide, ?_⟩
  apply cert 18399781 6 [2, 2, 3, 3, 5, 7, 17, 859] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness265 : HasPrimeInCubeGap 265 := by
  refine ⟨18609707, by decide, by decide, ?_⟩
  apply cert 18609707 2 [2, 29, 499, 643] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness266 : HasPrimeInCubeGap 266 := by
  refine ⟨18821119, by decide, by decide, ?_⟩
  apply cert 18821119 7 [2, 3, 59, 79, 673] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness267 : HasPrimeInCubeGap 267 := by
  refine ⟨19034311, by decide, by decide, ?_⟩
  apply cert 19034311 3 [2, 3, 5, 31, 97, 211] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness268 : HasPrimeInCubeGap 268 := by
  refine ⟨19248997, by decide, by decide, ?_⟩
  apply cert 19248997 6 [2, 2, 3, 13, 163, 757] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness269 : HasPrimeInCubeGap 269 := by
  refine ⟨19465129, by decide, by decide, ?_⟩
  apply cert 19465129 7 [2, 2, 2, 3, 3, 409, 661] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness270 : HasPrimeInCubeGap 270 := by
  refine ⟨19683067, by decide, by decide, ?_⟩
  apply cert 19683067 3 [2, 3, 13, 277, 911] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness271 : HasPrimeInCubeGap 271 := by
  refine ⟨19902583, by decide, by decide, ?_⟩
  apply cert 19902583 5 [2, 3, 3, 7, 191, 827] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness272 : HasPrimeInCubeGap 272 := by
  refine ⟨20123713, by decide, by decide, ?_⟩
  apply cert 20123713 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 23, 31] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness273 : HasPrimeInCubeGap 273 := by
  refine ⟨20346451, by decide, by decide, ?_⟩
  apply cert 20346451 2 [2, 3, 5, 5, 17, 79, 101] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness274 : HasPrimeInCubeGap 274 := by
  refine ⟨20571013, by decide, by decide, ?_⟩
  apply cert 20571013 2 [2, 2, 3, 3, 7, 11, 41, 181] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness275 : HasPrimeInCubeGap 275 := by
  refine ⟨20796901, by decide, by decide, ?_⟩
  apply cert 20796901 2 [2, 2, 3, 5, 5, 181, 383] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness276 : HasPrimeInCubeGap 276 := by
  refine ⟨21024589, by decide, by decide, ?_⟩
  apply cert 21024589 7 [2, 2, 3, 13, 307, 439] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness277 : HasPrimeInCubeGap 277 := by
  refine ⟨21253937, by decide, by decide, ?_⟩
  apply cert 21253937 5 [2, 2, 2, 2, 11, 197, 613] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness278 : HasPrimeInCubeGap 278 := by
  refine ⟨21485089, by decide, by decide, ?_⟩
  apply cert 21485089 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 307] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness279 : HasPrimeInCubeGap 279 := by
  refine ⟨21717667, by decide, by decide, ?_⟩
  apply cert 21717667 3 [2, 3, 3, 3, 43, 47, 199] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness280 : HasPrimeInCubeGap 280 := by
  refine ⟨21952207, by decide, by decide, ?_⟩
  apply cert 21952207 3 [2, 3, 3, 71, 89, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness281 : HasPrimeInCubeGap 281 := by
  refine ⟨22188053, by decide, by decide, ?_⟩
  apply cert 22188053 2 [2, 2, 41, 193, 701] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness282 : HasPrimeInCubeGap 282 := by
  refine ⟨22425877, by decide, by decide, ?_⟩
  apply cert 22425877 2 [2, 2, 3, 3, 3, 11, 43, 439] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness283 : HasPrimeInCubeGap 283 := by
  refine ⟨22665217, by decide, by decide, ?_⟩
  apply cert 22665217 15 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 17, 31] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness284 : HasPrimeInCubeGap 284 := by
  refine ⟨22906379, by decide, by decide, ?_⟩
  apply cert 22906379 2 [2, 11, 17, 73, 839] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness285 : HasPrimeInCubeGap 285 := by
  refine ⟨23149153, by decide, by decide, ?_⟩
  apply cert 23149153 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 13, 229] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness286 : HasPrimeInCubeGap 286 := by
  refine ⟨23393701, by decide, by decide, ?_⟩
  apply cert 23393701 2 [2, 2, 3, 3, 5, 5, 11, 17, 139] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness287 : HasPrimeInCubeGap 287 := by
  refine ⟨23639953, by decide, by decide, ?_⟩
  apply cert 23639953 5 [2, 2, 2, 2, 3, 7, 7, 19, 23, 23] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness288 : HasPrimeInCubeGap 288 := by
  refine ⟨23888047, by decide, by decide, ?_⟩
  apply cert 23888047 3 [2, 3, 7, 13, 67, 653] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness289 : HasPrimeInCubeGap 289 := by
  refine ⟨24137587, by decide, by decide, ?_⟩
  apply cert 24137587 2 [2, 3, 3, 11, 17, 71, 101] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness290 : HasPrimeInCubeGap 290 := by
  refine ⟨24389009, by decide, by decide, ?_⟩
  apply cert 24389009 3 [2, 2, 2, 2, 7, 19, 73, 157] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness291 : HasPrimeInCubeGap 291 := by
  refine ⟨24642203, by decide, by decide, ?_⟩
  apply cert 24642203 2 [2, 13, 19, 83, 601] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness292 : HasPrimeInCubeGap 292 := by
  refine ⟨24897107, by decide, by decide, ?_⟩
  apply cert 24897107 2 [2, 13, 19, 101, 499] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness293 : HasPrimeInCubeGap 293 := by
  refine ⟨25153801, by decide, by decide, ?_⟩
  apply cert 25153801 11 [2, 2, 2, 3, 5, 5, 7, 53, 113] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness294 : HasPrimeInCubeGap 294 := by
  refine ⟨25412311, by decide, by decide, ?_⟩
  apply cert 25412311 3 [2, 3, 3, 5, 7, 11, 19, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness295 : HasPrimeInCubeGap 295 := by
  refine ⟨25672417, by decide, by decide, ?_⟩
  apply cert 25672417 5 [2, 2, 2, 2, 2, 3, 7, 11, 23, 151] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness296 : HasPrimeInCubeGap 296 := by
  refine ⟨25934353, by decide, by decide, ?_⟩
  apply cert 25934353 5 [2, 2, 2, 2, 3, 29, 31, 601] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness297 : HasPrimeInCubeGap 297 := by
  refine ⟨26198083, by decide, by decide, ?_⟩
  apply cert 26198083 2 [2, 3, 3, 47, 173, 179] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness298 : HasPrimeInCubeGap 298 := by
  refine ⟨26463799, by decide, by decide, ?_⟩
  apply cert 26463799 3 [2, 3, 3, 17, 197, 439] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness299 : HasPrimeInCubeGap 299 := by
  refine ⟨26730961, by decide, by decide, ?_⟩
  apply cert 26730961 7 [2, 2, 2, 2, 3, 5, 127, 877] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness300 : HasPrimeInCubeGap 300 := by
  refine ⟨27000109, by decide, by decide, ?_⟩
  apply cert 27000109 2 [2, 2, 3, 3, 3, 53, 53, 89] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness301 : HasPrimeInCubeGap 301 := by
  refine ⟨27270959, by decide, by decide, ?_⟩
  apply cert 27270959 7 [2, 11, 13, 17, 71, 79] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness302 : HasPrimeInCubeGap 302 := by
  refine ⟨27543661, by decide, by decide, ?_⟩
  apply cert 27543661 6 [2, 2, 3, 5, 467, 983] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness303 : HasPrimeInCubeGap 303 := by
  refine ⟨27818249, by decide, by decide, ?_⟩
  apply cert 27818249 3 [2, 2, 2, 43, 193, 419] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness304 : HasPrimeInCubeGap 304 := by
  refine ⟨28094509, by decide, by decide, ?_⟩
  apply cert 28094509 2 [2, 2, 3, 3, 13, 173, 347] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness305 : HasPrimeInCubeGap 305 := by
  refine ⟨28372627, by decide, by decide, ?_⟩
  apply cert 28372627 22 [2, 3, 3, 3, 17, 31, 997] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness306 : HasPrimeInCubeGap 306 := by
  refine ⟨28652647, by decide, by decide, ?_⟩
  apply cert 28652647 3 [2, 3, 11, 19, 73, 313] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness307 : HasPrimeInCubeGap 307 := by
  refine ⟨28934491, by decide, by decide, ?_⟩
  apply cert 28934491 10 [2, 3, 5, 13, 13, 13, 439] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness308 : HasPrimeInCubeGap 308 := by
  refine ⟨29218309, by decide, by decide, ?_⟩
  apply cert 29218309 2 [2, 2, 3, 7, 7, 17, 37, 79] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness309 : HasPrimeInCubeGap 309 := by
  refine ⟨29503657, by decide, by decide, ?_⟩
  apply cert 29503657 10 [2, 2, 2, 3, 3, 3, 7, 13, 19, 79] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness310 : HasPrimeInCubeGap 310 := by
  refine ⟨29791009, by decide, by decide, ?_⟩
  apply cert 29791009 11 [2, 2, 2, 2, 2, 3, 3, 13, 73, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness311 : HasPrimeInCubeGap 311 := by
  refine ⟨30080311, by decide, by decide, ?_⟩
  apply cert 30080311 3 [2, 3, 5, 13, 13, 17, 349] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness312 : HasPrimeInCubeGap 312 := by
  refine ⟨30371377, by decide, by decide, ?_⟩
  apply cert 30371377 5 [2, 2, 2, 2, 3, 7, 7, 37, 349] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness313 : HasPrimeInCubeGap 313 := by
  refine ⟨30664427, by decide, by decide, ?_⟩
  apply cert 30664427 2 [2, 13, 29, 67, 607] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness314 : HasPrimeInCubeGap 314 := by
  refine ⟨30959167, by decide, by decide, ?_⟩
  apply cert 30959167 3 [2, 3, 7, 83, 83, 107] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness315 : HasPrimeInCubeGap 315 := by
  refine ⟨31255951, by decide, by decide, ?_⟩
  apply cert 31255951 6 [2, 3, 5, 5, 11, 19, 997] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness316 : HasPrimeInCubeGap 316 := by
  refine ⟨31554667, by decide, by decide, ?_⟩
  apply cert 31554667 2 [2, 3, 3, 11, 13, 13, 23, 41] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness317 : HasPrimeInCubeGap 317 := by
  refine ⟨31855099, by decide, by decide, ?_⟩
  apply cert 31855099 2 [2, 3, 11, 491, 983] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness318 : HasPrimeInCubeGap 318 := by
  refine ⟨32157451, by decide, by decide, ?_⟩
  apply cert 32157451 2 [2, 3, 3, 5, 5, 13, 23, 239] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness319 : HasPrimeInCubeGap 319 := by
  refine ⟨32461777, by decide, by decide, ?_⟩
  apply cert 32461777 5 [2, 2, 2, 2, 3, 3, 3, 163, 461] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness320 : HasPrimeInCubeGap 320 := by
  refine ⟨32768011, by decide, by decide, ?_⟩
  apply cert 32768011 3 [2, 3, 3, 3, 5, 11, 11, 17, 59] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness321 : HasPrimeInCubeGap 321 := by
  refine ⟨33076177, by decide, by decide, ?_⟩
  apply cert 33076177 5 [2, 2, 2, 2, 3, 7, 7, 7, 7, 7, 41] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness322 : HasPrimeInCubeGap 322 := by
  refine ⟨33386329, by decide, by decide, ?_⟩
  apply cert 33386329 13 [2, 2, 2, 3, 3, 509, 911] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness323 : HasPrimeInCubeGap 323 := by
  refine ⟨33698281, by decide, by decide, ?_⟩
  apply cert 33698281 26 [2, 2, 2, 3, 5, 7, 7, 11, 521] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness324 : HasPrimeInCubeGap 324 := by
  refine ⟨34012241, by decide, by decide, ?_⟩
  apply cert 34012241 3 [2, 2, 2, 2, 5, 17, 89, 281] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness325 : HasPrimeInCubeGap 325 := by
  refine ⟨34328137, by decide, by decide, ?_⟩
  apply cert 34328137 5 [2, 2, 2, 3, 19, 83, 907] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness326 : HasPrimeInCubeGap 326 := by
  refine ⟨34645997, by decide, by decide, ?_⟩
  apply cert 34645997 3 [2, 2, 7, 11, 197, 571] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness327 : HasPrimeInCubeGap 327 := by
  refine ⟨34965883, by decide, by decide, ?_⟩
  apply cert 34965883 3 [2, 3, 3, 7, 359, 773] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness328 : HasPrimeInCubeGap 328 := by
  refine ⟨35287561, by decide, by decide, ?_⟩
  apply cert 35287561 37 [2, 2, 2, 3, 3, 5, 7, 11, 19, 67] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness329 : HasPrimeInCubeGap 329 := by
  refine ⟨35611313, by decide, by decide, ?_⟩
  apply cert 35611313 3 [2, 2, 2, 2, 11, 31, 61, 107] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness330 : HasPrimeInCubeGap 330 := by
  refine ⟨35937047, by decide, by decide, ?_⟩
  apply cert 35937047 5 [2, 47, 443, 863] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness331 : HasPrimeInCubeGap 331 := by
  refine ⟨36264793, by decide, by decide, ?_⟩
  apply cert 36264793 10 [2, 2, 2, 3, 31, 79, 617] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness332 : HasPrimeInCubeGap 332 := by
  refine ⟨36594377, by decide, by decide, ?_⟩
  apply cert 36594377 3 [2, 2, 2, 7, 7, 13, 43, 167] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness333 : HasPrimeInCubeGap 333 := by
  refine ⟨36926401, by decide, by decide, ?_⟩
  apply cert 36926401 13 [2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 7, 157] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness334 : HasPrimeInCubeGap 334 := by
  refine ⟨37259899, by decide, by decide, ?_⟩
  apply cert 37259899 2 [2, 3, 13, 41, 61, 191] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness335 : HasPrimeInCubeGap 335 := by
  refine ⟨37595479, by decide, by decide, ?_⟩
  apply cert 37595479 3 [2, 3, 23, 37, 37, 199] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness336 : HasPrimeInCubeGap 336 := by
  refine ⟨37933087, by decide, by decide, ?_⟩
  apply cert 37933087 5 [2, 3, 17, 383, 971] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness337 : HasPrimeInCubeGap 337 := by
  refine ⟨38272849, by decide, by decide, ?_⟩
  apply cert 38272849 7 [2, 2, 2, 2, 3, 17, 17, 31, 89] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness338 : HasPrimeInCubeGap 338 := by
  refine ⟨38614651, by decide, by decide, ?_⟩
  apply cert 38614651 3 [2, 3, 5, 5, 17, 19, 797] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness339 : HasPrimeInCubeGap 339 := by
  refine ⟨38958431, by decide, by decide, ?_⟩
  apply cert 38958431 7 [2, 5, 7, 7, 43, 43, 43] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness340 : HasPrimeInCubeGap 340 := by
  refine ⟨39304039, by decide, by decide, ?_⟩
  apply cert 39304039 3 [2, 3, 71, 257, 359] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness341 : HasPrimeInCubeGap 341 := by
  refine ⟨39651991, by decide, by decide, ?_⟩
  apply cert 39651991 7 [2, 3, 5, 7, 17, 29, 383] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness342 : HasPrimeInCubeGap 342 := by
  refine ⟨40001831, by decide, by decide, ?_⟩
  apply cert 40001831 7 [2, 5, 11, 23, 97, 163] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness343 : HasPrimeInCubeGap 343 := by
  refine ⟨40353793, by decide, by decide, ?_⟩
  apply cert 40353793 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 821] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness344 : HasPrimeInCubeGap 344 := by
  refine ⟨40707661, by decide, by decide, ?_⟩
  apply cert 40707661 6 [2, 2, 3, 5, 7, 103, 941] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness345 : HasPrimeInCubeGap 345 := by
  refine ⟨41063713, by decide, by decide, ?_⟩
  apply cert 41063713 5 [2, 2, 2, 2, 2, 3, 19, 47, 479] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness346 : HasPrimeInCubeGap 346 := by
  refine ⟨41422001, by decide, by decide, ?_⟩
  apply cert 41422001 15 [2, 2, 2, 2, 5, 5, 5, 139, 149] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness347 : HasPrimeInCubeGap 347 := by
  refine ⟨41782003, by decide, by decide, ?_⟩
  apply cert 41782003 2 [2, 3, 107, 151, 431] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness348 : HasPrimeInCubeGap 348 := by
  refine ⟨42144253, by decide, by decide, ?_⟩
  apply cert 42144253 2 [2, 2, 3, 31, 193, 587] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness349 : HasPrimeInCubeGap 349 := by
  refine ⟨42508637, by decide, by decide, ?_⟩
  apply cert 42508637 2 [2, 2, 17, 41, 79, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness350 : HasPrimeInCubeGap 350 := by
  refine ⟨42875093, by decide, by decide, ?_⟩
  apply cert 42875093 2 [2, 2, 13, 47, 53, 331] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness351 : HasPrimeInCubeGap 351 := by
  refine ⟨43243649, by decide, by decide, ?_⟩
  apply cert 43243649 3 [2, 2, 2, 2, 2, 2, 2, 7, 17, 17, 167] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness352 : HasPrimeInCubeGap 352 := by
  refine ⟨43614343, by decide, by decide, ?_⟩
  apply cert 43614343 3 [2, 3, 3, 3, 37, 83, 263] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness353 : HasPrimeInCubeGap 353 := by
  refine ⟨43987133, by decide, by decide, ?_⟩
  apply cert 43987133 3 [2, 2, 7, 23, 167, 409] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness354 : HasPrimeInCubeGap 354 := by
  refine ⟨44362069, by decide, by decide, ?_⟩
  apply cert 44362069 2 [2, 2, 3, 43, 149, 577] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness355 : HasPrimeInCubeGap 355 := by
  refine ⟨44738891, by decide, by decide, ?_⟩
  apply cert 44738891 6 [2, 5, 7, 31, 53, 389] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness356 : HasPrimeInCubeGap 356 := by
  refine ⟨45118121, by decide, by decide, ?_⟩
  apply cert 45118121 3 [2, 2, 2, 5, 47, 103, 233] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness357 : HasPrimeInCubeGap 357 := by
  refine ⟨45499507, by decide, by decide, ?_⟩
  apply cert 45499507 5 [2, 3, 13, 31, 31, 607] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness358 : HasPrimeInCubeGap 358 := by
  refine ⟨45882737, by decide, by decide, ?_⟩
  apply cert 45882737 3 [2, 2, 2, 2, 53, 61, 887] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness359 : HasPrimeInCubeGap 359 := by
  refine ⟨46268353, by decide, by decide, ?_⟩
  apply cert 46268353 5 [2, 2, 2, 2, 2, 2, 3, 3, 13, 37, 167] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness360 : HasPrimeInCubeGap 360 := by
  refine ⟨46656361, by decide, by decide, ?_⟩
  apply cert 46656361 17 [2, 2, 2, 3, 3, 5, 29, 41, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness361 : HasPrimeInCubeGap 361 := by
  refine ⟨47045909, by decide, by decide, ?_⟩
  apply cert 47045909 2 [2, 2, 7, 13, 307, 421] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness362 : HasPrimeInCubeGap 362 := by
  refine ⟨47437969, by decide, by decide, ?_⟩
  apply cert 47437969 7 [2, 2, 2, 2, 3, 29, 53, 643] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness363 : HasPrimeInCubeGap 363 := by
  refine ⟨47832149, by decide, by decide, ?_⟩
  apply cert 47832149 3 [2, 2, 7, 13, 331, 397] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness364 : HasPrimeInCubeGap 364 := by
  refine ⟨48228553, by decide, by decide, ?_⟩
  apply cert 48228553 10 [2, 2, 2, 3, 3, 61, 79, 139] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness365 : HasPrimeInCubeGap 365 := by
  refine ⟨48627211, by decide, by decide, ?_⟩
  apply cert 48627211 2 [2, 3, 5, 59, 83, 331] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness366 : HasPrimeInCubeGap 366 := by
  refine ⟨49028029, by decide, by decide, ?_⟩
  apply cert 49028029 2 [2, 2, 3, 7, 7, 199, 419] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness367 : HasPrimeInCubeGap 367 := by
  refine ⟨49431017, by decide, by decide, ?_⟩
  apply cert 49431017 3 [2, 2, 2, 101, 131, 467] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness368 : HasPrimeInCubeGap 368 := by
  refine ⟨49836541, by decide, by decide, ?_⟩
  apply cert 49836541 2 [2, 2, 3, 5, 13, 181, 353] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness369 : HasPrimeInCubeGap 369 := by
  refine ⟨50243527, by decide, by decide, ?_⟩
  apply cert 50243527 6 [2, 3, 3, 79, 89, 397] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness370 : HasPrimeInCubeGap 370 := by
  refine ⟨50653123, by decide, by decide, ?_⟩
  apply cert 50653123 2 [2, 3, 13, 41, 47, 337] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness371 : HasPrimeInCubeGap 371 := by
  refine ⟨51064927, by decide, by decide, ?_⟩
  apply cert 51064927 11 [2, 3, 11, 41, 113, 167] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness372 : HasPrimeInCubeGap 372 := by
  refine ⟨51478871, by decide, by decide, ?_⟩
  apply cert 51478871 11 [2, 5, 73, 97, 727] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness373 : HasPrimeInCubeGap 373 := by
  refine ⟨51895411, by decide, by decide, ?_⟩
  apply cert 51895411 2 [2, 3, 5, 7, 7, 43, 821] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness374 : HasPrimeInCubeGap 374 := by
  refine ⟨52313857, by decide, by decide, ?_⟩
  apply cert 52313857 13 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 37, 263] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness375 : HasPrimeInCubeGap 375 := by
  refine ⟨52734529, by decide, by decide, ?_⟩
  apply cert 52734529 31 [2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 29, 41] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness376 : HasPrimeInCubeGap 376 := by
  refine ⟨53157437, by decide, by decide, ?_⟩
  apply cert 53157437 2 [2, 2, 17, 31, 151, 167] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness377 : HasPrimeInCubeGap 377 := by
  refine ⟨53582857, by decide, by decide, ?_⟩
  apply cert 53582857 5 [2, 2, 2, 3, 59, 79, 479] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness378 : HasPrimeInCubeGap 378 := by
  refine ⟨54010181, by decide, by decide, ?_⟩
  apply cert 54010181 14 [2, 2, 5, 7, 29, 53, 251] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness379 : HasPrimeInCubeGap 379 := by
  refine ⟨54439961, by decide, by decide, ?_⟩
  apply cert 54439961 6 [2, 2, 2, 5, 29, 71, 661] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness380 : HasPrimeInCubeGap 380 := by
  refine ⟨54872197, by decide, by decide, ?_⟩
  apply cert 54872197 2 [2, 2, 3, 67, 139, 491] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness381 : HasPrimeInCubeGap 381 := by
  refine ⟨55306609, by decide, by decide, ?_⟩
  apply cert 55306609 11 [2, 2, 2, 2, 3, 7, 241, 683] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness382 : HasPrimeInCubeGap 382 := by
  refine ⟨55743161, by decide, by decide, ?_⟩
  apply cert 55743161 3 [2, 2, 2, 5, 11, 151, 839] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness383 : HasPrimeInCubeGap 383 := by
  refine ⟨56182673, by decide, by decide, ?_⟩
  apply cert 56182673 3 [2, 2, 2, 2, 7, 13, 47, 821] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness384 : HasPrimeInCubeGap 384 := by
  refine ⟨56623319, by decide, by decide, ?_⟩
  apply cert 56623319 7 [2, 139, 353, 577] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness385 : HasPrimeInCubeGap 385 := by
  refine ⟨57066661, by decide, by decide, ?_⟩
  apply cert 57066661 13 [2, 2, 3, 3, 3, 5, 7, 31, 487] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness386 : HasPrimeInCubeGap 386 := by
  refine ⟨57512701, by decide, by decide, ?_⟩
  apply cert 57512701 2 [2, 2, 3, 3, 3, 5, 5, 7, 17, 179] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness387 : HasPrimeInCubeGap 387 := by
  refine ⟨57960631, by decide, by decide, ?_⟩
  apply cert 57960631 3 [2, 3, 3, 3, 5, 7, 7, 13, 337] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness388 : HasPrimeInCubeGap 388 := by
  refine ⟨58411279, by decide, by decide, ?_⟩
  apply cert 58411279 6 [2, 3, 3, 29, 149, 751] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness389 : HasPrimeInCubeGap 389 := by
  refine ⟨58863901, by decide, by decide, ?_⟩
  apply cert 58863901 7 [2, 2, 3, 5, 5, 19, 23, 449] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness390 : HasPrimeInCubeGap 390 := by
  refine ⟨59319041, by decide, by decide, ?_⟩
  apply cert 59319041 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 11, 383] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness391 : HasPrimeInCubeGap 391 := by
  refine ⟨59776597, by decide, by decide, ?_⟩
  apply cert 59776597 2 [2, 2, 3, 3, 3, 11, 67, 751] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness392 : HasPrimeInCubeGap 392 := by
  refine ⟨60236401, by decide, by decide, ?_⟩
  apply cert 60236401 17 [2, 2, 2, 2, 3, 5, 5, 7, 71, 101] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness393 : HasPrimeInCubeGap 393 := by
  refine ⟨60698569, by decide, by decide, ?_⟩
  apply cert 60698569 19 [2, 2, 2, 3, 7, 17, 53, 401] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness394 : HasPrimeInCubeGap 394 := by
  refine ⟨61163227, by decide, by decide, ?_⟩
  apply cert 61163227 2 [2, 3, 3, 41, 179, 463] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness395 : HasPrimeInCubeGap 395 := by
  refine ⟨61629991, by decide, by decide, ?_⟩
  apply cert 61629991 6 [2, 3, 5, 53, 83, 467] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness396 : HasPrimeInCubeGap 396 := by
  refine ⟨62099221, by decide, by decide, ?_⟩
  apply cert 62099221 6 [2, 2, 3, 5, 19, 19, 47, 61] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness397 : HasPrimeInCubeGap 397 := by
  refine ⟨62570821, by decide, by decide, ?_⟩
  apply cert 62570821 10 [2, 2, 3, 5, 13, 97, 827] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness398 : HasPrimeInCubeGap 398 := by
  refine ⟨63044881, by decide, by decide, ?_⟩
  apply cert 63044881 17 [2, 2, 2, 2, 3, 5, 41, 43, 149] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness399 : HasPrimeInCubeGap 399 := by
  refine ⟨63521317, by decide, by decide, ?_⟩
  apply cert 63521317 5 [2, 2, 3, 3, 17, 271, 383] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness400 : HasPrimeInCubeGap 400 := by
  refine ⟨64000109, by decide, by decide, ?_⟩
  apply cert 64000109 2 [2, 2, 157, 223, 457] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness401 : HasPrimeInCubeGap 401 := by
  refine ⟨64481251, by decide, by decide, ?_⟩
  apply cert 64481251 3 [2, 3, 5, 5, 5, 5, 5, 19, 181] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness402 : HasPrimeInCubeGap 402 := by
  refine ⟨64964831, by decide, by decide, ?_⟩
  apply cert 64964831 17 [2, 5, 7, 43, 113, 191] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness403 : HasPrimeInCubeGap 403 := by
  refine ⟨65451049, by decide, by decide, ?_⟩
  apply cert 65451049 7 [2, 2, 2, 3, 13, 19, 61, 181] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness404 : HasPrimeInCubeGap 404 := by
  refine ⟨65939303, by decide, by decide, ?_⟩
  apply cert 65939303 5 [2, 11, 13, 307, 751] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness405 : HasPrimeInCubeGap 405 := by
  refine ⟨66430211, by decide, by decide, ?_⟩
  apply cert 66430211 2 [2, 5, 7, 11, 11, 11, 23, 31] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness406 : HasPrimeInCubeGap 406 := by
  refine ⟨66923473, by decide, by decide, ?_⟩
  apply cert 66923473 23 [2, 2, 2, 2, 3, 7, 11, 19, 953] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness407 : HasPrimeInCubeGap 407 := by
  refine ⟨67419181, by decide, by decide, ?_⟩
  apply cert 67419181 14 [2, 2, 3, 3, 5, 37, 53, 191] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness408 : HasPrimeInCubeGap 408 := by
  refine ⟨67917401, by decide, by decide, ?_⟩
  apply cert 67917401 3 [2, 2, 2, 5, 5, 19, 61, 293] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness409 : HasPrimeInCubeGap 409 := by
  refine ⟨68418001, by decide, by decide, ?_⟩
  apply cert 68418001 17 [2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 7, 181] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness410 : HasPrimeInCubeGap 410 := by
  refine ⟨68921117, by decide, by decide, ?_⟩
  apply cert 68921117 2 [2, 2, 11, 11, 157, 907] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness411 : HasPrimeInCubeGap 411 := by
  refine ⟨69426583, by decide, by decide, ?_⟩
  apply cert 69426583 6 [2, 3, 127, 179, 509] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness412 : HasPrimeInCubeGap 412 := by
  refine ⟨69934621, by decide, by decide, ?_⟩
  apply cert 69934621 18 [2, 2, 3, 5, 7, 269, 619] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness413 : HasPrimeInCubeGap 413 := by
  refine ⟨70445201, by decide, by decide, ?_⟩
  apply cert 70445201 12 [2, 2, 2, 2, 5, 5, 7, 139, 181] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness414 : HasPrimeInCubeGap 414 := by
  refine ⟨70957969, by decide, by decide, ?_⟩
  apply cert 70957969 7 [2, 2, 2, 2, 3, 47, 71, 443] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness415 : HasPrimeInCubeGap 415 := by
  refine ⟨71473481, by decide, by decide, ?_⟩
  apply cert 71473481 3 [2, 2, 2, 5, 13, 13, 97, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness416 : HasPrimeInCubeGap 416 := by
  refine ⟨71991397, by decide, by decide, ?_⟩
  apply cert 71991397 5 [2, 2, 3, 3, 3, 17, 113, 347] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness417 : HasPrimeInCubeGap 417 := by
  refine ⟨72511913, by decide, by decide, ?_⟩
  apply cert 72511913 3 [2, 2, 2, 11, 11, 173, 433] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness418 : HasPrimeInCubeGap 418 := by
  refine ⟨73034711, by decide, by decide, ?_⟩
  apply cert 73034711 14 [2, 5, 7, 47, 79, 281] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness419 : HasPrimeInCubeGap 419 := by
  refine ⟨73560061, by decide, by decide, ?_⟩
  apply cert 73560061 6 [2, 2, 3, 3, 5, 7, 79, 739] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness420 : HasPrimeInCubeGap 420 := by
  refine ⟨74088169, by decide, by decide, ?_⟩
  apply cert 74088169 37 [2, 2, 2, 3, 7, 11, 47, 853] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness421 : HasPrimeInCubeGap 421 := by
  refine ⟨74618587, by decide, by decide, ?_⟩
  apply cert 74618587 5 [2, 3, 3, 7, 19, 71, 439] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness422 : HasPrimeInCubeGap 422 := by
  refine ⟨75151457, by decide, by decide, ?_⟩
  apply cert 75151457 3 [2, 2, 2, 2, 2, 53, 73, 607] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness423 : HasPrimeInCubeGap 423 := by
  refine ⟨75687041, by decide, by decide, ?_⟩
  apply cert 75687041 3 [2, 2, 2, 2, 2, 2, 2, 5, 11, 13, 827] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness424 : HasPrimeInCubeGap 424 := by
  refine ⟨76225081, by decide, by decide, ?_⟩
  apply cert 76225081 23 [2, 2, 2, 3, 5, 797, 797] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness425 : HasPrimeInCubeGap 425 := by
  refine ⟨76765721, by decide, by decide, ?_⟩
  apply cert 76765721 3 [2, 2, 2, 5, 23, 181, 461] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness426 : HasPrimeInCubeGap 426 := by
  refine ⟨77308961, by decide, by decide, ?_⟩
  apply cert 77308961 3 [2, 2, 2, 2, 2, 5, 61, 89, 89] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness427 : HasPrimeInCubeGap 427 := by
  refine ⟨77854501, by decide, by decide, ?_⟩
  apply cert 77854501 2 [2, 2, 3, 3, 3, 5, 5, 5, 73, 79] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness428 : HasPrimeInCubeGap 428 := by
  refine ⟨78402761, by decide, by decide, ?_⟩
  apply cert 78402761 3 [2, 2, 2, 5, 43, 79, 577] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness429 : HasPrimeInCubeGap 429 := by
  refine ⟨78953617, by decide, by decide, ?_⟩
  apply cert 78953617 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 967] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness430 : HasPrimeInCubeGap 430 := by
  refine ⟨79507081, by decide, by decide, ?_⟩
  apply cert 79507081 7 [2, 2, 2, 3, 3, 5, 37, 47, 127] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness431 : HasPrimeInCubeGap 431 := by
  refine ⟨80062993, by decide, by decide, ?_⟩
  apply cert 80062993 5 [2, 2, 2, 2, 3, 3, 3, 3, 163, 379] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness432 : HasPrimeInCubeGap 432 := by
  refine ⟨80621713, by decide, by decide, ?_⟩
  apply cert 80621713 5 [2, 2, 2, 2, 3, 3, 19, 79, 373] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness433 : HasPrimeInCubeGap 433 := by
  refine ⟨81182791, by decide, by decide, ?_⟩
  apply cert 81182791 7 [2, 3, 3, 3, 5, 13, 101, 229] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness434 : HasPrimeInCubeGap 434 := by
  refine ⟨81746701, by decide, by decide, ?_⟩
  apply cert 81746701 2 [2, 2, 3, 5, 5, 7, 7, 67, 83] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness435 : HasPrimeInCubeGap 435 := by
  refine ⟨82312957, by decide, by decide, ?_⟩
  apply cert 82312957 7 [2, 2, 3, 3, 3, 11, 193, 359] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness436 : HasPrimeInCubeGap 436 := by
  refine ⟨82882073, by decide, by decide, ?_⟩
  apply cert 82882073 3 [2, 2, 2, 7, 13, 17, 37, 181] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness437 : HasPrimeInCubeGap 437 := by
  refine ⟨83453501, by decide, by decide, ?_⟩
  apply cert 83453501 7 [2, 2, 5, 5, 5, 13, 37, 347] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness438 : HasPrimeInCubeGap 438 := by
  refine ⟨84027751, by decide, by decide, ?_⟩
  apply cert 84027751 6 [2, 3, 5, 5, 5, 199, 563] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness439 : HasPrimeInCubeGap 439 := by
  refine ⟨84604873, by decide, by decide, ?_⟩
  apply cert 84604873 10 [2, 2, 2, 3, 11, 19, 101, 167] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness440 : HasPrimeInCubeGap 440 := by
  refine ⟨85184149, by decide, by decide, ?_⟩
  apply cert 85184149 10 [2, 2, 3, 7, 7, 277, 523] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness441 : HasPrimeInCubeGap 441 := by
  refine ⟨85766293, by decide, by decide, ?_⟩
  apply cert 85766293 5 [2, 2, 3, 3, 17, 353, 397] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness442 : HasPrimeInCubeGap 442 := by
  refine ⟨86351017, by decide, by decide, ?_⟩
  apply cert 86351017 5 [2, 2, 2, 3, 23, 311, 503] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness443 : HasPrimeInCubeGap 443 := by
  refine ⟨86938333, by decide, by decide, ?_⟩
  apply cert 86938333 19 [2, 2, 3, 13, 13, 163, 263] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness444 : HasPrimeInCubeGap 444 := by
  refine ⟨87528659, by decide, by decide, ?_⟩
  apply cert 87528659 2 [2, 7, 71, 173, 509] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness445 : HasPrimeInCubeGap 445 := by
  refine ⟨88121203, by decide, by decide, ?_⟩
  apply cert 88121203 3 [2, 3, 13, 19, 97, 613] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness446 : HasPrimeInCubeGap 446 := by
  refine ⟨88716751, by decide, by decide, ?_⟩
  apply cert 88716751 6 [2, 3, 5, 5, 5, 23, 37, 139] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness447 : HasPrimeInCubeGap 447 := by
  refine ⟨89314679, by decide, by decide, ?_⟩
  apply cert 89314679 11 [2, 197, 397, 571] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness448 : HasPrimeInCubeGap 448 := by
  refine ⟨89915489, by decide, by decide, ?_⟩
  apply cert 89915489 3 [2, 2, 2, 2, 2, 13, 331, 653] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness449 : HasPrimeInCubeGap 449 := by
  refine ⟨90518861, by decide, by decide, ?_⟩
  apply cert 90518861 3 [2, 2, 5, 29, 239, 653] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness450 : HasPrimeInCubeGap 450 := by
  refine ⟨91125217, by decide, by decide, ?_⟩
  apply cert 91125217 5 [2, 2, 2, 2, 2, 3, 3, 3, 7, 13, 19, 61] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness451 : HasPrimeInCubeGap 451 := by
  refine ⟨91733953, by decide, by decide, ?_⟩
  apply cert 91733953 7 [2, 2, 2, 2, 2, 2, 3, 37, 37, 349] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness452 : HasPrimeInCubeGap 452 := by
  refine ⟨92345417, by decide, by decide, ?_⟩
  apply cert 92345417 3 [2, 2, 2, 211, 227, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness453 : HasPrimeInCubeGap 453 := by
  refine ⟨92959807, by decide, by decide, ?_⟩
  apply cert 92959807 3 [2, 3, 73, 373, 569] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness454 : HasPrimeInCubeGap 454 := by
  refine ⟨93576871, by decide, by decide, ?_⟩
  apply cert 93576871 6 [2, 3, 3, 3, 3, 3, 5, 97, 397] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness455 : HasPrimeInCubeGap 455 := by
  refine ⟨94196521, by decide, by decide, ?_⟩
  apply cert 94196521 29 [2, 2, 2, 3, 3, 3, 3, 3, 5, 11, 881] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness456 : HasPrimeInCubeGap 456 := by
  refine ⟨94818859, by decide, by decide, ?_⟩
  apply cert 94818859 2 [2, 3, 97, 197, 827] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness457 : HasPrimeInCubeGap 457 := by
  refine ⟨95444203, by decide, by decide, ?_⟩
  apply cert 95444203 2 [2, 3, 7, 53, 53, 809] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness458 : HasPrimeInCubeGap 458 := by
  refine ⟨96072211, by decide, by decide, ?_⟩
  apply cert 96072211 2 [2, 3, 3, 3, 5, 13, 101, 271] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness459 : HasPrimeInCubeGap 459 := by
  refine ⟨96702701, by decide, by decide, ?_⟩
  apply cert 96702701 2 [2, 2, 5, 5, 43, 43, 523] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness460 : HasPrimeInCubeGap 460 := by
  refine ⟨97336051, by decide, by decide, ?_⟩
  apply cert 97336051 3 [2, 3, 5, 5, 7, 7, 17, 19, 41] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness461 : HasPrimeInCubeGap 461 := by
  refine ⟨97972253, by decide, by decide, ?_⟩
  apply cert 97972253 2 [2, 2, 7, 47, 109, 683] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness462 : HasPrimeInCubeGap 462 := by
  refine ⟨98611351, by decide, by decide, ?_⟩
  apply cert 98611351 11 [2, 3, 5, 5, 23, 101, 283] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness463 : HasPrimeInCubeGap 463 := by
  refine ⟨99252931, by decide, by decide, ?_⟩
  apply cert 99252931 3 [2, 3, 5, 7, 7, 251, 269] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness464 : HasPrimeInCubeGap 464 := by
  refine ⟨99897359, by decide, by decide, ?_⟩
  apply cert 99897359 7 [2, 11, 11, 509, 811] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness465 : HasPrimeInCubeGap 465 := by
  refine ⟨100544923, by decide, by decide, ?_⟩
  apply cert 100544923 3 [2, 3, 3, 3, 19, 43, 43, 53] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness466 : HasPrimeInCubeGap 466 := by
  refine ⟨101194937, by decide, by decide, ?_⟩
  apply cert 101194937 3 [2, 2, 2, 73, 241, 719] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness467 : HasPrimeInCubeGap 467 := by
  refine ⟨101848339, by decide, by decide, ?_⟩
  apply cert 101848339 2 [2, 3, 3, 43, 181, 727] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness468 : HasPrimeInCubeGap 468 := by
  refine ⟨102503281, by decide, by decide, ?_⟩
  apply cert 102503281 14 [2, 2, 2, 2, 3, 5, 11, 41, 947] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness469 : HasPrimeInCubeGap 469 := by
  refine ⟨103161857, by decide, by decide, ?_⟩
  apply cert 103161857 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 257] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness470 : HasPrimeInCubeGap 470 := by
  refine ⟨103823017, by decide, by decide, ?_⟩
  apply cert 103823017 10 [2, 2, 2, 3, 11, 29, 71, 191] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness471 : HasPrimeInCubeGap 471 := by
  refine ⟨104487269, by decide, by decide, ?_⟩
  apply cert 104487269 2 [2, 2, 157, 379, 439] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness472 : HasPrimeInCubeGap 472 := by
  refine ⟨105154223, by decide, by decide, ?_⟩
  apply cert 105154223 5 [2, 37, 67, 127, 167] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness473 : HasPrimeInCubeGap 473 := by
  refine ⟨105823973, by decide, by decide, ?_⟩
  apply cert 105823973 2 [2, 2, 149, 277, 641] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness474 : HasPrimeInCubeGap 474 := by
  refine ⟨106496569, by decide, by decide, ?_⟩
  apply cert 106496569 23 [2, 2, 2, 3, 3, 17, 167, 521] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness475 : HasPrimeInCubeGap 475 := by
  refine ⟨107172001, by decide, by decide, ?_⟩
  apply cert 107172001 23 [2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 13, 229] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness476 : HasPrimeInCubeGap 476 := by
  refine ⟨107850331, by decide, by decide, ?_⟩
  apply cert 107850331 7 [2, 3, 3, 5, 7, 193, 887] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness477 : HasPrimeInCubeGap 477 := by
  refine ⟨108531361, by decide, by decide, ?_⟩
  apply cert 108531361 17 [2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 37, 97] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness478 : HasPrimeInCubeGap 478 := by
  refine ⟨109215593, by decide, by decide, ?_⟩
  apply cert 109215593 3 [2, 2, 2, 23, 47, 73, 173] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness479 : HasPrimeInCubeGap 479 := by
  refine ⟨109902421, by decide, by decide, ?_⟩
  apply cert 109902421 6 [2, 2, 3, 3, 3, 3, 5, 179, 379] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness480 : HasPrimeInCubeGap 480 := by
  refine ⟨110592389, by decide, by decide, ?_⟩
  apply cert 110592389 2 [2, 2, 19, 43, 43, 787] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness481 : HasPrimeInCubeGap 481 := by
  refine ⟨111284753, by decide, by decide, ?_⟩
  apply cert 111284753 3 [2, 2, 2, 2, 37, 317, 593] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness482 : HasPrimeInCubeGap 482 := by
  refine ⟨111980203, by decide, by decide, ?_⟩
  apply cert 111980203 2 [2, 3, 53, 397, 887] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness483 : HasPrimeInCubeGap 483 := by
  refine ⟨112678751, by decide, by decide, ?_⟩
  apply cert 112678751 11 [2, 5, 5, 5, 5, 109, 827] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness484 : HasPrimeInCubeGap 484 := by
  refine ⟨113380079, by decide, by decide, ?_⟩
  apply cert 113380079 7 [2, 7, 43, 331, 569] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness485 : HasPrimeInCubeGap 485 := by
  refine ⟨114084251, by decide, by decide, ?_⟩
  apply cert 114084251 2 [2, 5, 5, 5, 7, 7, 67, 139] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness486 : HasPrimeInCubeGap 486 := by
  refine ⟨114791311, by decide, by decide, ?_⟩
  apply cert 114791311 3 [2, 3, 3, 3, 5, 17, 89, 281] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness487 : HasPrimeInCubeGap 487 := by
  refine ⟨115501541, by decide, by decide, ?_⟩
  apply cert 115501541 12 [2, 2, 5, 7, 11, 179, 419] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness488 : HasPrimeInCubeGap 488 := by
  refine ⟨116214481, by decide, by decide, ?_⟩
  apply cert 116214481 7 [2, 2, 2, 2, 3, 3, 3, 5, 173, 311] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness489 : HasPrimeInCubeGap 489 := by
  refine ⟨116930339, by decide, by decide, ?_⟩
  apply cert 116930339 2 [2, 7, 103, 131, 619] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness490 : HasPrimeInCubeGap 490 := by
  refine ⟨117649141, by decide, by decide, ?_⟩
  apply cert 117649141 2 [2, 2, 3, 5, 7, 19, 23, 641] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness491 : HasPrimeInCubeGap 491 := by
  refine ⟨118370773, by decide, by decide, ?_⟩
  apply cert 118370773 5 [2, 2, 3, 3, 13, 31, 41, 199] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness492 : HasPrimeInCubeGap 492 := by
  refine ⟨119095513, by decide, by decide, ?_⟩
  apply cert 119095513 7 [2, 2, 2, 3, 59, 151, 557] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness493 : HasPrimeInCubeGap 493 := by
  refine ⟨119823343, by decide, by decide, ?_⟩
  apply cert 119823343 3 [2, 3, 131, 157, 971] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness494 : HasPrimeInCubeGap 494 := by
  refine ⟨120553801, by decide, by decide, ?_⟩
  apply cert 120553801 29 [2, 2, 2, 3, 5, 5, 17, 53, 223] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness495 : HasPrimeInCubeGap 495 := by
  refine ⟨121287377, by decide, by decide, ?_⟩
  apply cert 121287377 6 [2, 2, 2, 2, 7, 31, 181, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness496 : HasPrimeInCubeGap 496 := by
  refine ⟨122023939, by decide, by decide, ?_⟩
  apply cert 122023939 2 [2, 3, 29, 43, 47, 347] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness497 : HasPrimeInCubeGap 497 := by
  refine ⟨122763703, by decide, by decide, ?_⟩
  apply cert 122763703 3 [2, 3, 197, 283, 367] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness498 : HasPrimeInCubeGap 498 := by
  refine ⟨123506321, by decide, by decide, ?_⟩
  apply cert 123506321 3 [2, 2, 2, 2, 5, 7, 23, 43, 223] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness499 : HasPrimeInCubeGap 499 := by
  refine ⟨124251641, by decide, by decide, ?_⟩
  apply cert 124251641 13 [2, 2, 2, 5, 17, 19, 59, 163] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness500 : HasPrimeInCubeGap 500 := by
  refine ⟨125000209, by decide, by decide, ?_⟩
  apply cert 125000209 7 [2, 2, 2, 2, 3, 3, 29, 37, 809] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem chunk1 (n : ℕ) (h₁ : 1 ≤ n) (h₂ : n ≤ 25) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness1
  · exact witness2
  · exact witness3
  · exact witness4
  · exact witness5
  · exact witness6
  · exact witness7
  · exact witness8
  · exact witness9
  · exact witness10
  · exact witness11
  · exact witness12
  · exact witness13
  · exact witness14
  · exact witness15
  · exact witness16
  · exact witness17
  · exact witness18
  · exact witness19
  · exact witness20
  · exact witness21
  · exact witness22
  · exact witness23
  · exact witness24
  · exact witness25

private theorem chunk26 (n : ℕ) (h₁ : 26 ≤ n) (h₂ : n ≤ 50) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness26
  · exact witness27
  · exact witness28
  · exact witness29
  · exact witness30
  · exact witness31
  · exact witness32
  · exact witness33
  · exact witness34
  · exact witness35
  · exact witness36
  · exact witness37
  · exact witness38
  · exact witness39
  · exact witness40
  · exact witness41
  · exact witness42
  · exact witness43
  · exact witness44
  · exact witness45
  · exact witness46
  · exact witness47
  · exact witness48
  · exact witness49
  · exact witness50

private theorem chunk51 (n : ℕ) (h₁ : 51 ≤ n) (h₂ : n ≤ 75) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness51
  · exact witness52
  · exact witness53
  · exact witness54
  · exact witness55
  · exact witness56
  · exact witness57
  · exact witness58
  · exact witness59
  · exact witness60
  · exact witness61
  · exact witness62
  · exact witness63
  · exact witness64
  · exact witness65
  · exact witness66
  · exact witness67
  · exact witness68
  · exact witness69
  · exact witness70
  · exact witness71
  · exact witness72
  · exact witness73
  · exact witness74
  · exact witness75

private theorem chunk76 (n : ℕ) (h₁ : 76 ≤ n) (h₂ : n ≤ 100) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness76
  · exact witness77
  · exact witness78
  · exact witness79
  · exact witness80
  · exact witness81
  · exact witness82
  · exact witness83
  · exact witness84
  · exact witness85
  · exact witness86
  · exact witness87
  · exact witness88
  · exact witness89
  · exact witness90
  · exact witness91
  · exact witness92
  · exact witness93
  · exact witness94
  · exact witness95
  · exact witness96
  · exact witness97
  · exact witness98
  · exact witness99
  · exact witness100

private theorem chunk101 (n : ℕ) (h₁ : 101 ≤ n) (h₂ : n ≤ 125) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness101
  · exact witness102
  · exact witness103
  · exact witness104
  · exact witness105
  · exact witness106
  · exact witness107
  · exact witness108
  · exact witness109
  · exact witness110
  · exact witness111
  · exact witness112
  · exact witness113
  · exact witness114
  · exact witness115
  · exact witness116
  · exact witness117
  · exact witness118
  · exact witness119
  · exact witness120
  · exact witness121
  · exact witness122
  · exact witness123
  · exact witness124
  · exact witness125

private theorem chunk126 (n : ℕ) (h₁ : 126 ≤ n) (h₂ : n ≤ 150) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness126
  · exact witness127
  · exact witness128
  · exact witness129
  · exact witness130
  · exact witness131
  · exact witness132
  · exact witness133
  · exact witness134
  · exact witness135
  · exact witness136
  · exact witness137
  · exact witness138
  · exact witness139
  · exact witness140
  · exact witness141
  · exact witness142
  · exact witness143
  · exact witness144
  · exact witness145
  · exact witness146
  · exact witness147
  · exact witness148
  · exact witness149
  · exact witness150

private theorem chunk151 (n : ℕ) (h₁ : 151 ≤ n) (h₂ : n ≤ 175) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness151
  · exact witness152
  · exact witness153
  · exact witness154
  · exact witness155
  · exact witness156
  · exact witness157
  · exact witness158
  · exact witness159
  · exact witness160
  · exact witness161
  · exact witness162
  · exact witness163
  · exact witness164
  · exact witness165
  · exact witness166
  · exact witness167
  · exact witness168
  · exact witness169
  · exact witness170
  · exact witness171
  · exact witness172
  · exact witness173
  · exact witness174
  · exact witness175

private theorem chunk176 (n : ℕ) (h₁ : 176 ≤ n) (h₂ : n ≤ 200) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness176
  · exact witness177
  · exact witness178
  · exact witness179
  · exact witness180
  · exact witness181
  · exact witness182
  · exact witness183
  · exact witness184
  · exact witness185
  · exact witness186
  · exact witness187
  · exact witness188
  · exact witness189
  · exact witness190
  · exact witness191
  · exact witness192
  · exact witness193
  · exact witness194
  · exact witness195
  · exact witness196
  · exact witness197
  · exact witness198
  · exact witness199
  · exact witness200

private theorem chunk201 (n : ℕ) (h₁ : 201 ≤ n) (h₂ : n ≤ 225) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness201
  · exact witness202
  · exact witness203
  · exact witness204
  · exact witness205
  · exact witness206
  · exact witness207
  · exact witness208
  · exact witness209
  · exact witness210
  · exact witness211
  · exact witness212
  · exact witness213
  · exact witness214
  · exact witness215
  · exact witness216
  · exact witness217
  · exact witness218
  · exact witness219
  · exact witness220
  · exact witness221
  · exact witness222
  · exact witness223
  · exact witness224
  · exact witness225

private theorem chunk226 (n : ℕ) (h₁ : 226 ≤ n) (h₂ : n ≤ 250) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness226
  · exact witness227
  · exact witness228
  · exact witness229
  · exact witness230
  · exact witness231
  · exact witness232
  · exact witness233
  · exact witness234
  · exact witness235
  · exact witness236
  · exact witness237
  · exact witness238
  · exact witness239
  · exact witness240
  · exact witness241
  · exact witness242
  · exact witness243
  · exact witness244
  · exact witness245
  · exact witness246
  · exact witness247
  · exact witness248
  · exact witness249
  · exact witness250

private theorem chunk251 (n : ℕ) (h₁ : 251 ≤ n) (h₂ : n ≤ 275) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness251
  · exact witness252
  · exact witness253
  · exact witness254
  · exact witness255
  · exact witness256
  · exact witness257
  · exact witness258
  · exact witness259
  · exact witness260
  · exact witness261
  · exact witness262
  · exact witness263
  · exact witness264
  · exact witness265
  · exact witness266
  · exact witness267
  · exact witness268
  · exact witness269
  · exact witness270
  · exact witness271
  · exact witness272
  · exact witness273
  · exact witness274
  · exact witness275

private theorem chunk276 (n : ℕ) (h₁ : 276 ≤ n) (h₂ : n ≤ 300) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness276
  · exact witness277
  · exact witness278
  · exact witness279
  · exact witness280
  · exact witness281
  · exact witness282
  · exact witness283
  · exact witness284
  · exact witness285
  · exact witness286
  · exact witness287
  · exact witness288
  · exact witness289
  · exact witness290
  · exact witness291
  · exact witness292
  · exact witness293
  · exact witness294
  · exact witness295
  · exact witness296
  · exact witness297
  · exact witness298
  · exact witness299
  · exact witness300

private theorem chunk301 (n : ℕ) (h₁ : 301 ≤ n) (h₂ : n ≤ 325) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness301
  · exact witness302
  · exact witness303
  · exact witness304
  · exact witness305
  · exact witness306
  · exact witness307
  · exact witness308
  · exact witness309
  · exact witness310
  · exact witness311
  · exact witness312
  · exact witness313
  · exact witness314
  · exact witness315
  · exact witness316
  · exact witness317
  · exact witness318
  · exact witness319
  · exact witness320
  · exact witness321
  · exact witness322
  · exact witness323
  · exact witness324
  · exact witness325

private theorem chunk326 (n : ℕ) (h₁ : 326 ≤ n) (h₂ : n ≤ 350) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness326
  · exact witness327
  · exact witness328
  · exact witness329
  · exact witness330
  · exact witness331
  · exact witness332
  · exact witness333
  · exact witness334
  · exact witness335
  · exact witness336
  · exact witness337
  · exact witness338
  · exact witness339
  · exact witness340
  · exact witness341
  · exact witness342
  · exact witness343
  · exact witness344
  · exact witness345
  · exact witness346
  · exact witness347
  · exact witness348
  · exact witness349
  · exact witness350

private theorem chunk351 (n : ℕ) (h₁ : 351 ≤ n) (h₂ : n ≤ 375) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness351
  · exact witness352
  · exact witness353
  · exact witness354
  · exact witness355
  · exact witness356
  · exact witness357
  · exact witness358
  · exact witness359
  · exact witness360
  · exact witness361
  · exact witness362
  · exact witness363
  · exact witness364
  · exact witness365
  · exact witness366
  · exact witness367
  · exact witness368
  · exact witness369
  · exact witness370
  · exact witness371
  · exact witness372
  · exact witness373
  · exact witness374
  · exact witness375

private theorem chunk376 (n : ℕ) (h₁ : 376 ≤ n) (h₂ : n ≤ 400) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness376
  · exact witness377
  · exact witness378
  · exact witness379
  · exact witness380
  · exact witness381
  · exact witness382
  · exact witness383
  · exact witness384
  · exact witness385
  · exact witness386
  · exact witness387
  · exact witness388
  · exact witness389
  · exact witness390
  · exact witness391
  · exact witness392
  · exact witness393
  · exact witness394
  · exact witness395
  · exact witness396
  · exact witness397
  · exact witness398
  · exact witness399
  · exact witness400

private theorem chunk401 (n : ℕ) (h₁ : 401 ≤ n) (h₂ : n ≤ 425) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness401
  · exact witness402
  · exact witness403
  · exact witness404
  · exact witness405
  · exact witness406
  · exact witness407
  · exact witness408
  · exact witness409
  · exact witness410
  · exact witness411
  · exact witness412
  · exact witness413
  · exact witness414
  · exact witness415
  · exact witness416
  · exact witness417
  · exact witness418
  · exact witness419
  · exact witness420
  · exact witness421
  · exact witness422
  · exact witness423
  · exact witness424
  · exact witness425

private theorem chunk426 (n : ℕ) (h₁ : 426 ≤ n) (h₂ : n ≤ 450) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness426
  · exact witness427
  · exact witness428
  · exact witness429
  · exact witness430
  · exact witness431
  · exact witness432
  · exact witness433
  · exact witness434
  · exact witness435
  · exact witness436
  · exact witness437
  · exact witness438
  · exact witness439
  · exact witness440
  · exact witness441
  · exact witness442
  · exact witness443
  · exact witness444
  · exact witness445
  · exact witness446
  · exact witness447
  · exact witness448
  · exact witness449
  · exact witness450

private theorem chunk451 (n : ℕ) (h₁ : 451 ≤ n) (h₂ : n ≤ 475) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness451
  · exact witness452
  · exact witness453
  · exact witness454
  · exact witness455
  · exact witness456
  · exact witness457
  · exact witness458
  · exact witness459
  · exact witness460
  · exact witness461
  · exact witness462
  · exact witness463
  · exact witness464
  · exact witness465
  · exact witness466
  · exact witness467
  · exact witness468
  · exact witness469
  · exact witness470
  · exact witness471
  · exact witness472
  · exact witness473
  · exact witness474
  · exact witness475

private theorem chunk476 (n : ℕ) (h₁ : 476 ≤ n) (h₂ : n ≤ 500) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness476
  · exact witness477
  · exact witness478
  · exact witness479
  · exact witness480
  · exact witness481
  · exact witness482
  · exact witness483
  · exact witness484
  · exact witness485
  · exact witness486
  · exact witness487
  · exact witness488
  · exact witness489
  · exact witness490
  · exact witness491
  · exact witness492
  · exact witness493
  · exact witness494
  · exact witness495
  · exact witness496
  · exact witness497
  · exact witness498
  · exact witness499
  · exact witness500

theorem small_cubes_shard1_ok : SmallCubesShard1Spec := by
  intro n hn₁ hn₂
  by_cases h25 : n ≤ 25
  · exact chunk1 n (by omega) h25
  by_cases h50 : n ≤ 50
  · exact chunk26 n (by omega) h50
  by_cases h75 : n ≤ 75
  · exact chunk51 n (by omega) h75
  by_cases h100 : n ≤ 100
  · exact chunk76 n (by omega) h100
  by_cases h125 : n ≤ 125
  · exact chunk101 n (by omega) h125
  by_cases h150 : n ≤ 150
  · exact chunk126 n (by omega) h150
  by_cases h175 : n ≤ 175
  · exact chunk151 n (by omega) h175
  by_cases h200 : n ≤ 200
  · exact chunk176 n (by omega) h200
  by_cases h225 : n ≤ 225
  · exact chunk201 n (by omega) h225
  by_cases h250 : n ≤ 250
  · exact chunk226 n (by omega) h250
  by_cases h275 : n ≤ 275
  · exact chunk251 n (by omega) h275
  by_cases h300 : n ≤ 300
  · exact chunk276 n (by omega) h300
  by_cases h325 : n ≤ 325
  · exact chunk301 n (by omega) h325
  by_cases h350 : n ≤ 350
  · exact chunk326 n (by omega) h350
  by_cases h375 : n ≤ 375
  · exact chunk351 n (by omega) h375
  by_cases h400 : n ≤ 400
  · exact chunk376 n (by omega) h400
  by_cases h425 : n ≤ 425
  · exact chunk401 n (by omega) h425
  by_cases h450 : n ≤ 450
  · exact chunk426 n (by omega) h450
  by_cases h475 : n ≤ 475
  · exact chunk451 n (by omega) h475
  exact chunk476 n (by omega) hn₂

#print axioms small_cubes_shard1_ok
end CubicPrimeGapsDag.SmallCubesShard1
