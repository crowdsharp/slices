import CubicPrimeGapsDag.Specs
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

namespace CubicPrimeGapsDag.SmallCubesShard2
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

private theorem witness501 : HasPrimeInCubeGap 501 := by
  refine ⟨125751727, by decide, by decide, ?_⟩
  apply cert 125751727 17 [2, 3, 3, 79, 191, 463] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness502 : HasPrimeInCubeGap 502 := by
  refine ⟨126506101, by decide, by decide, ?_⟩
  apply cert 126506101 2 [2, 2, 3, 5, 5, 7, 107, 563] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness503 : HasPrimeInCubeGap 503 := by
  refine ⟨127263907, by decide, by decide, ?_⟩
  apply cert 127263907 3 [2, 3, 3, 3, 7, 11, 127, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness504 : HasPrimeInCubeGap 504 := by
  refine ⟨128024129, by decide, by decide, ?_⟩
  apply cert 128024129 3 [2, 2, 2, 2, 2, 2, 19, 127, 829] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness505 : HasPrimeInCubeGap 505 := by
  refine ⟨128787641, by decide, by decide, ?_⟩
  apply cert 128787641 3 [2, 2, 2, 5, 31, 283, 367] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness506 : HasPrimeInCubeGap 506 := by
  refine ⟨129554309, by decide, by decide, ?_⟩
  apply cert 129554309 3 [2, 2, 13, 23, 149, 727] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness507 : HasPrimeInCubeGap 507 := by
  refine ⟨130323889, by decide, by decide, ?_⟩
  apply cert 130323889 14 [2, 2, 2, 2, 3, 3, 19, 19, 23, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness508 : HasPrimeInCubeGap 508 := by
  refine ⟨131096759, by decide, by decide, ?_⟩
  apply cert 131096759 23 [2, 13, 17, 17, 73, 239] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness509 : HasPrimeInCubeGap 509 := by
  refine ⟨131872241, by decide, by decide, ?_⟩
  apply cert 131872241 6 [2, 2, 2, 2, 5, 61, 61, 443] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness510 : HasPrimeInCubeGap 510 := by
  refine ⟨132651047, by decide, by decide, ?_⟩
  apply cert 132651047 5 [2, 11, 19, 29, 31, 353] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness511 : HasPrimeInCubeGap 511 := by
  refine ⟨133432879, by decide, by decide, ?_⟩
  apply cert 133432879 3 [2, 3, 37, 619, 971] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness512 : HasPrimeInCubeGap 512 := by
  refine ⟨134217773, by decide, by decide, ?_⟩
  apply cert 134217773 2 [2, 2, 13, 13, 367, 541] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness513 : HasPrimeInCubeGap 513 := by
  refine ⟨135005921, by decide, by decide, ?_⟩
  apply cert 135005921 3 [2, 2, 2, 2, 2, 5, 7, 149, 809] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness514 : HasPrimeInCubeGap 514 := by
  refine ⟨135796753, by decide, by decide, ?_⟩
  apply cert 135796753 15 [2, 2, 2, 2, 3, 3, 7, 13, 43, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness515 : HasPrimeInCubeGap 515 := by
  refine ⟨136591001, by decide, by decide, ?_⟩
  apply cert 136591001 6 [2, 2, 2, 5, 5, 5, 7, 13, 19, 79] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness516 : HasPrimeInCubeGap 516 := by
  refine ⟨137388161, by decide, by decide, ?_⟩
  apply cert 137388161 6 [2, 2, 2, 2, 2, 2, 2, 5, 7, 7, 13, 337] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness517 : HasPrimeInCubeGap 517 := by
  refine ⟨138188521, by decide, by decide, ?_⟩
  apply cert 138188521 29 [2, 2, 2, 3, 3, 5, 19, 89, 227] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness518 : HasPrimeInCubeGap 518 := by
  refine ⟨138992069, by decide, by decide, ?_⟩
  apply cert 138992069 2 [2, 2, 17, 19, 179, 601] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness519 : HasPrimeInCubeGap 519 := by
  refine ⟨139798387, by decide, by decide, ?_⟩
  apply cert 139798387 5 [2, 3, 3, 3, 3, 3, 7, 13, 29, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness520 : HasPrimeInCubeGap 520 := by
  refine ⟨140608021, by decide, by decide, ?_⟩
  apply cert 140608021 13 [2, 2, 3, 5, 7, 17, 47, 419] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness521 : HasPrimeInCubeGap 521 := by
  refine ⟨141420809, by decide, by decide, ?_⟩
  apply cert 141420809 3 [2, 2, 2, 37, 41, 43, 271] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness522 : HasPrimeInCubeGap 522 := by
  refine ⟨142237027, by decide, by decide, ?_⟩
  apply cert 142237027 2 [2, 3, 3, 3, 103, 107, 239] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness523 : HasPrimeInCubeGap 523 := by
  refine ⟨143055817, by decide, by decide, ?_⟩
  apply cert 143055817 10 [2, 2, 2, 3, 17, 547, 641] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness524 : HasPrimeInCubeGap 524 := by
  refine ⟨143877889, by decide, by decide, ?_⟩
  apply cert 143877889 29 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 811] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness525 : HasPrimeInCubeGap 525 := by
  refine ⟨144703171, by decide, by decide, ?_⟩
  apply cert 144703171 7 [2, 3, 3, 5, 43, 139, 269] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness526 : HasPrimeInCubeGap 526 := by
  refine ⟨145532041, by decide, by decide, ?_⟩
  apply cert 145532041 11 [2, 2, 2, 3, 5, 23, 67, 787] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness527 : HasPrimeInCubeGap 527 := by
  refine ⟨146363401, by decide, by decide, ?_⟩
  apply cert 146363401 13 [2, 2, 2, 3, 3, 5, 5, 31, 43, 61] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness528 : HasPrimeInCubeGap 528 := by
  refine ⟨147198151, by decide, by decide, ?_⟩
  apply cert 147198151 6 [2, 3, 3, 5, 5, 11, 131, 227] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness529 : HasPrimeInCubeGap 529 := by
  refine ⟨148035917, by decide, by decide, ?_⟩
  apply cert 148035917 2 [2, 2, 7, 19, 463, 601] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness530 : HasPrimeInCubeGap 530 := by
  refine ⟨148877023, by decide, by decide, ?_⟩
  apply cert 148877023 5 [2, 3, 7, 23, 229, 673] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness531 : HasPrimeInCubeGap 531 := by
  refine ⟨149721391, by decide, by decide, ?_⟩
  apply cert 149721391 3 [2, 3, 3, 5, 7, 13, 101, 181] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness532 : HasPrimeInCubeGap 532 := by
  refine ⟨150568903, by decide, by decide, ?_⟩
  apply cert 150568903 3 [2, 3, 3, 3, 11, 23, 103, 107] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness533 : HasPrimeInCubeGap 533 := by
  refine ⟨151419617, by decide, by decide, ?_⟩
  apply cert 151419617 3 [2, 2, 2, 2, 2, 79, 89, 673] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness534 : HasPrimeInCubeGap 534 := by
  refine ⟨152273521, by decide, by decide, ?_⟩
  apply cert 152273521 23 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 7, 373] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness535 : HasPrimeInCubeGap 535 := by
  refine ⟨153130391, by decide, by decide, ?_⟩
  apply cert 153130391 13 [2, 5, 7, 7, 17, 31, 593] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness536 : HasPrimeInCubeGap 536 := by
  refine ⟨153990721, by decide, by decide, ?_⟩
  apply cert 153990721 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 13, 457] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness537 : HasPrimeInCubeGap 537 := by
  refine ⟨154854451, by decide, by decide, ?_⟩
  apply cert 154854451 3 [2, 3, 3, 3, 5, 5, 251, 457] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness538 : HasPrimeInCubeGap 538 := by
  refine ⟨155720953, by decide, by decide, ?_⟩
  apply cert 155720953 7 [2, 2, 2, 3, 3, 17, 29, 41, 107] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness539 : HasPrimeInCubeGap 539 := by
  refine ⟨156590851, by decide, by decide, ?_⟩
  apply cert 156590851 10 [2, 3, 5, 5, 13, 131, 613] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness540 : HasPrimeInCubeGap 540 := by
  refine ⟨157464061, by decide, by decide, ?_⟩
  apply cert 157464061 6 [2, 2, 3, 5, 13, 13, 53, 293] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness541 : HasPrimeInCubeGap 541 := by
  refine ⟨158340449, by decide, by decide, ?_⟩
  apply cert 158340449 3 [2, 2, 2, 2, 2, 7, 17, 43, 967] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness542 : HasPrimeInCubeGap 542 := by
  refine ⟨159220231, by decide, by decide, ?_⟩
  apply cert 159220231 7 [2, 3, 5, 13, 631, 647] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness543 : HasPrimeInCubeGap 543 := by
  refine ⟨160103017, by decide, by decide, ?_⟩
  apply cert 160103017 5 [2, 2, 2, 3, 3, 73, 83, 367] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness544 : HasPrimeInCubeGap 544 := by
  refine ⟨160989203, by decide, by decide, ?_⟩
  apply cert 160989203 2 [2, 11, 79, 211, 439] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness545 : HasPrimeInCubeGap 545 := by
  refine ⟨161878897, by decide, by decide, ?_⟩
  apply cert 161878897 5 [2, 2, 2, 2, 3, 3, 17, 89, 743] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness546 : HasPrimeInCubeGap 546 := by
  refine ⟨162771443, by decide, by decide, ?_⟩
  apply cert 162771443 2 [2, 19, 59, 79, 919] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness547 : HasPrimeInCubeGap 547 := by
  refine ⟨163667519, by decide, by decide, ?_⟩
  apply cert 163667519 7 [2, 7, 97, 191, 631] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness548 : HasPrimeInCubeGap 548 := by
  refine ⟨164566697, by decide, by decide, ?_⟩
  apply cert 164566697 3 [2, 2, 2, 7, 7, 53, 89, 89] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness549 : HasPrimeInCubeGap 549 := by
  refine ⟨165469253, by decide, by decide, ?_⟩
  apply cert 165469253 2 [2, 2, 13, 13, 13, 19, 991] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness550 : HasPrimeInCubeGap 550 := by
  refine ⟨166375177, by decide, by decide, ?_⟩
  apply cert 166375177 5 [2, 2, 2, 3, 11, 73, 89, 97] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness551 : HasPrimeInCubeGap 551 := by
  refine ⟨167284177, by decide, by decide, ?_⟩
  apply cert 167284177 10 [2, 2, 2, 2, 3, 83, 199, 211] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness552 : HasPrimeInCubeGap 552 := by
  refine ⟨168197119, by decide, by decide, ?_⟩
  apply cert 168197119 3 [2, 3, 101, 433, 641] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness553 : HasPrimeInCubeGap 553 := by
  refine ⟨169112497, by decide, by decide, ?_⟩
  apply cert 169112497 10 [2, 2, 2, 2, 3, 7, 37, 61, 223] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness554 : HasPrimeInCubeGap 554 := by
  refine ⟨170031529, by decide, by decide, ?_⟩
  apply cert 170031529 13 [2, 2, 2, 3, 3, 3, 31, 67, 379] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness555 : HasPrimeInCubeGap 555 := by
  refine ⟨170953997, by decide, by decide, ?_⟩
  apply cert 170953997 2 [2, 2, 193, 229, 967] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness556 : HasPrimeInCubeGap 556 := by
  refine ⟨171879709, by decide, by decide, ?_⟩
  apply cert 171879709 2 [2, 2, 3, 7, 11, 13, 41, 349] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness557 : HasPrimeInCubeGap 557 := by
  refine ⟨172808747, by decide, by decide, ?_⟩
  apply cert 172808747 2 [2, 11, 71, 317, 349] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness558 : HasPrimeInCubeGap 558 := by
  refine ⟨173741209, by decide, by decide, ?_⟩
  apply cert 173741209 7 [2, 2, 2, 3, 53, 137, 997] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness559 : HasPrimeInCubeGap 559 := by
  refine ⟨174676897, by decide, by decide, ?_⟩
  apply cert 174676897 7 [2, 2, 2, 2, 2, 3, 3, 761, 797] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness560 : HasPrimeInCubeGap 560 := by
  refine ⟨175616533, by decide, by decide, ?_⟩
  apply cert 175616533 23 [2, 2, 3, 3, 3, 7, 13, 107, 167] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness561 : HasPrimeInCubeGap 561 := by
  refine ⟨176558537, by decide, by decide, ?_⟩
  apply cert 176558537 5 [2, 2, 2, 7, 11, 443, 647] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness562 : HasPrimeInCubeGap 562 := by
  refine ⟨177504451, by decide, by decide, ?_⟩
  apply cert 177504451 2 [2, 3, 5, 5, 31, 59, 647] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness563 : HasPrimeInCubeGap 563 := by
  refine ⟨178453591, by decide, by decide, ?_⟩
  apply cert 178453591 6 [2, 3, 5, 7, 7, 17, 37, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness564 : HasPrimeInCubeGap 564 := by
  refine ⟨179406319, by decide, by decide, ?_⟩
  apply cert 179406319 7 [2, 3, 7, 13, 457, 719] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness565 : HasPrimeInCubeGap 565 := by
  refine ⟨180362137, by decide, by decide, ?_⟩
  apply cert 180362137 5 [2, 2, 2, 3, 19, 23, 29, 593] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness566 : HasPrimeInCubeGap 566 := by
  refine ⟨181321729, by decide, by decide, ?_⟩
  apply cert 181321729 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 17, 31] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness567 : HasPrimeInCubeGap 567 := by
  refine ⟨182284279, by decide, by decide, ?_⟩
  apply cert 182284279 3 [2, 3, 11, 31, 41, 41, 53] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness568 : HasPrimeInCubeGap 568 := by
  refine ⟨183250597, by decide, by decide, ?_⟩
  apply cert 183250597 7 [2, 2, 3, 103, 173, 857] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness569 : HasPrimeInCubeGap 569 := by
  refine ⟨184220033, by decide, by decide, ?_⟩
  apply cert 184220033 3 [2, 2, 2, 2, 2, 2, 2, 89, 103, 157] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness570 : HasPrimeInCubeGap 570 := by
  refine ⟨185193037, by decide, by decide, ?_⟩
  apply cert 185193037 5 [2, 2, 3, 3, 7, 17, 139, 311] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness571 : HasPrimeInCubeGap 571 := by
  refine ⟨186169523, by decide, by decide, ?_⟩
  apply cert 186169523 2 [2, 7, 7, 11, 373, 463] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness572 : HasPrimeInCubeGap 572 := by
  refine ⟨187149421, by decide, by decide, ?_⟩
  apply cert 187149421 2 [2, 2, 3, 3, 3, 5, 41, 79, 107] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness573 : HasPrimeInCubeGap 573 := by
  refine ⟨188132537, by decide, by decide, ?_⟩
  apply cert 188132537 3 [2, 2, 2, 107, 271, 811] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness574 : HasPrimeInCubeGap 574 := by
  refine ⟨189119729, by decide, by decide, ?_⟩
  apply cert 189119729 3 [2, 2, 2, 2, 7, 37, 47, 971] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness575 : HasPrimeInCubeGap 575 := by
  refine ⟨190109683, by decide, by decide, ?_⟩
  apply cert 190109683 3 [2, 3, 3, 7, 59, 107, 239] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness576 : HasPrimeInCubeGap 576 := by
  refine ⟨191103361, by decide, by decide, ?_⟩
  apply cert 191103361 13 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 59, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness577 : HasPrimeInCubeGap 577 := by
  refine ⟨192100091, by decide, by decide, ?_⟩
  apply cert 192100091 2 [2, 5, 7, 7, 13, 53, 569] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness578 : HasPrimeInCubeGap 578 := by
  refine ⟨193100689, by decide, by decide, ?_⟩
  apply cert 193100689 19 [2, 2, 2, 2, 3, 3, 11, 17, 71, 101] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness579 : HasPrimeInCubeGap 579 := by
  refine ⟨194104753, by decide, by decide, ?_⟩
  apply cert 194104753 5 [2, 2, 2, 2, 3, 43, 157, 599] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness580 : HasPrimeInCubeGap 580 := by
  refine ⟨195112217, by decide, by decide, ?_⟩
  apply cert 195112217 3 [2, 2, 2, 13, 19, 293, 337] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness581 : HasPrimeInCubeGap 581 := by
  refine ⟨196123163, by decide, by decide, ?_⟩
  apply cert 196123163 2 [2, 23, 37, 139, 829] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness582 : HasPrimeInCubeGap 582 := by
  refine ⟨197138089, by decide, by decide, ?_⟩
  apply cert 197138089 13 [2, 2, 2, 3, 3, 7, 599, 653] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness583 : HasPrimeInCubeGap 583 := by
  refine ⟨198155701, by decide, by decide, ?_⟩
  apply cert 198155701 6 [2, 2, 3, 3, 3, 5, 5, 79, 929] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness584 : HasPrimeInCubeGap 584 := by
  refine ⟨199176713, by decide, by decide, ?_⟩
  apply cert 199176713 3 [2, 2, 2, 7, 61, 199, 293] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness585 : HasPrimeInCubeGap 585 := by
  refine ⟨200201977, by decide, by decide, ?_⟩
  apply cert 200201977 5 [2, 2, 2, 3, 3, 3, 13, 83, 859] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness586 : HasPrimeInCubeGap 586 := by
  refine ⟨201230369, by decide, by decide, ?_⟩
  apply cert 201230369 3 [2, 2, 2, 2, 2, 19, 43, 43, 179] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness587 : HasPrimeInCubeGap 587 := by
  refine ⟨202262149, by decide, by decide, ?_⟩
  apply cert 202262149 6 [2, 2, 3, 3, 11, 11, 59, 787] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness588 : HasPrimeInCubeGap 588 := by
  refine ⟨203297629, by decide, by decide, ?_⟩
  apply cert 203297629 2 [2, 2, 3, 17, 17, 31, 31, 61] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness589 : HasPrimeInCubeGap 589 := by
  refine ⟨204336703, by decide, by decide, ?_⟩
  apply cert 204336703 5 [2, 3, 3, 3, 17, 41, 61, 89] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness590 : HasPrimeInCubeGap 590 := by
  refine ⟨205379521, by decide, by decide, ?_⟩
  apply cert 205379521 11 [2, 2, 2, 2, 2, 2, 3, 5, 349, 613] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness591 : HasPrimeInCubeGap 591 := by
  refine ⟨206425313, by decide, by decide, ?_⟩
  apply cert 206425313 3 [2, 2, 2, 2, 2, 73, 97, 911] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness592 : HasPrimeInCubeGap 592 := by
  refine ⟨207474859, by decide, by decide, ?_⟩
  apply cert 207474859 2 [2, 3, 3, 3, 3, 3, 3, 23, 23, 269] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness593 : HasPrimeInCubeGap 593 := by
  refine ⟨208528079, by decide, by decide, ?_⟩
  apply cert 208528079 11 [2, 11, 19, 37, 97, 139] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness594 : HasPrimeInCubeGap 594 := by
  refine ⟨209584657, by decide, by decide, ?_⟩
  apply cert 209584657 5 [2, 2, 2, 2, 3, 3, 47, 173, 179] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness595 : HasPrimeInCubeGap 595 := by
  refine ⟨210645041, by decide, by decide, ?_⟩
  apply cert 210645041 3 [2, 2, 2, 2, 5, 23, 239, 479] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness596 : HasPrimeInCubeGap 596 := by
  refine ⟨211708751, by decide, by decide, ?_⟩
  apply cert 211708751 7 [2, 5, 5, 5, 5, 11, 89, 173] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness597 : HasPrimeInCubeGap 597 := by
  refine ⟨212776313, by decide, by decide, ?_⟩
  apply cert 212776313 5 [2, 2, 2, 7, 23, 31, 73, 73] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness598 : HasPrimeInCubeGap 598 := by
  refine ⟨213847483, by decide, by decide, ?_⟩
  apply cert 213847483 2 [2, 3, 149, 251, 953] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness599 : HasPrimeInCubeGap 599 := by
  refine ⟨214921841, by decide, by decide, ?_⟩
  apply cert 214921841 3 [2, 2, 2, 2, 5, 7, 7, 109, 503] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness600 : HasPrimeInCubeGap 600 := by
  refine ⟨216000251, by decide, by decide, ?_⟩
  apply cert 216000251 2 [2, 5, 5, 5, 31, 47, 593] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness601 : HasPrimeInCubeGap 601 := by
  refine ⟨217081841, by decide, by decide, ?_⟩
  apply cert 217081841 3 [2, 2, 2, 2, 5, 17, 19, 31, 271] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness602 : HasPrimeInCubeGap 602 := by
  refine ⟨218167223, by decide, by decide, ?_⟩
  apply cert 218167223 5 [2, 7, 13, 17, 107, 659] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness603 : HasPrimeInCubeGap 603 := by
  refine ⟨219256277, by decide, by decide, ?_⟩
  apply cert 219256277 2 [2, 2, 17, 19, 223, 761] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness604 : HasPrimeInCubeGap 604 := by
  refine ⟨220348879, by decide, by decide, ?_⟩
  apply cert 220348879 6 [2, 3, 23, 47, 53, 641] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness605 : HasPrimeInCubeGap 605 := by
  refine ⟨221445253, by decide, by decide, ?_⟩
  apply cert 221445253 6 [2, 2, 3, 3, 3, 3, 7, 251, 389] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness606 : HasPrimeInCubeGap 606 := by
  refine ⟨222545051, by decide, by decide, ?_⟩
  apply cert 222545051 2 [2, 5, 5, 7, 13, 59, 829] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness607 : HasPrimeInCubeGap 607 := by
  refine ⟨223648669, by decide, by decide, ?_⟩
  apply cert 223648669 2 [2, 2, 3, 3, 3, 17, 181, 673] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness608 : HasPrimeInCubeGap 608 := by
  refine ⟨224755879, by decide, by decide, ?_⟩
  apply cert 224755879 12 [2, 3, 17, 17, 227, 571] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness609 : HasPrimeInCubeGap 609 := by
  refine ⟨225866939, by decide, by decide, ?_⟩
  apply cert 225866939 2 [2, 11, 139, 233, 317] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness610 : HasPrimeInCubeGap 610 := by
  refine ⟨226981121, by decide, by decide, ?_⟩
  apply cert 226981121 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 383, 463] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness611 : HasPrimeInCubeGap 611 := by
  refine ⟨228099301, by decide, by decide, ?_⟩
  apply cert 228099301 6 [2, 2, 3, 5, 5, 11, 13, 13, 409] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness612 : HasPrimeInCubeGap 612 := by
  refine ⟨229221511, by decide, by decide, ?_⟩
  apply cert 229221511 3 [2, 3, 5, 7, 7, 19, 29, 283] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness613 : HasPrimeInCubeGap 613 := by
  refine ⟨230347147, by decide, by decide, ?_⟩
  apply cert 230347147 3 [2, 3, 19, 71, 149, 191] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness614 : HasPrimeInCubeGap 614 := by
  refine ⟨231475681, by decide, by decide, ?_⟩
  apply cert 231475681 7 [2, 2, 2, 2, 2, 3, 3, 5, 23, 29, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness615 : HasPrimeInCubeGap 615 := by
  refine ⟨232608923, by decide, by decide, ?_⟩
  apply cert 232608923 2 [2, 7, 13, 47, 71, 383] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness616 : HasPrimeInCubeGap 616 := by
  refine ⟨233744911, by decide, by decide, ?_⟩
  apply cert 233744911 7 [2, 3, 5, 7, 37, 67, 449] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness617 : HasPrimeInCubeGap 617 := by
  refine ⟨234885373, by decide, by decide, ?_⟩
  apply cert 234885373 5 [2, 2, 3, 19, 19, 59, 919] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness618 : HasPrimeInCubeGap 618 := by
  refine ⟨236029081, by decide, by decide, ?_⟩
  apply cert 236029081 11 [2, 2, 2, 3, 5, 7, 7, 137, 293] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness619 : HasPrimeInCubeGap 619 := by
  refine ⟨237176909, by decide, by decide, ?_⟩
  apply cert 237176909 2 [2, 2, 31, 53, 151, 239] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness620 : HasPrimeInCubeGap 620 := by
  refine ⟨238328591, by decide, by decide, ?_⟩
  apply cert 238328591 13 [2, 5, 19, 19, 107, 617] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness621 : HasPrimeInCubeGap 621 := by
  refine ⟨239483287, by decide, by decide, ?_⟩
  apply cert 239483287 6 [2, 3, 3, 7, 7, 7, 79, 491] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness622 : HasPrimeInCubeGap 622 := by
  refine ⟨240641917, by decide, by decide, ?_⟩
  apply cert 240641917 2 [2, 2, 3, 19, 23, 109, 421] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness623 : HasPrimeInCubeGap 623 := by
  refine ⟨241804517, by decide, by decide, ?_⟩
  apply cert 241804517 2 [2, 2, 131, 569, 811] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness624 : HasPrimeInCubeGap 624 := by
  refine ⟨242970713, by decide, by decide, ?_⟩
  apply cert 242970713 3 [2, 2, 2, 23, 37, 89, 401] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness625 : HasPrimeInCubeGap 625 := by
  refine ⟨244140749, by decide, by decide, ?_⟩
  apply cert 244140749 2 [2, 2, 31, 47, 163, 257] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness626 : HasPrimeInCubeGap 626 := by
  refine ⟨245315071, by decide, by decide, ?_⟩
  apply cert 245315071 3 [2, 3, 3, 5, 7, 7, 11, 13, 389] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness627 : HasPrimeInCubeGap 627 := by
  refine ⟨246491939, by decide, by decide, ?_⟩
  apply cert 246491939 2 [2, 7, 11, 29, 97, 569] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness628 : HasPrimeInCubeGap 628 := by
  refine ⟨247673401, by decide, by decide, ?_⟩
  apply cert 247673401 7 [2, 2, 2, 3, 5, 5, 13, 113, 281] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness629 : HasPrimeInCubeGap 629 := by
  refine ⟨248858237, by decide, by decide, ?_⟩
  apply cert 248858237 2 [2, 2, 11, 83, 83, 821] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness630 : HasPrimeInCubeGap 630 := by
  refine ⟨250047253, by decide, by decide, ?_⟩
  apply cert 250047253 5 [2, 2, 3, 3, 7, 13, 127, 601] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness631 : HasPrimeInCubeGap 631 := by
  refine ⟨251239661, by decide, by decide, ?_⟩
  apply cert 251239661 11 [2, 2, 5, 7, 7, 19, 103, 131] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness632 : HasPrimeInCubeGap 632 := by
  refine ⟨252436351, by decide, by decide, ?_⟩
  apply cert 252436351 3 [2, 3, 5, 5, 53, 113, 281] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness633 : HasPrimeInCubeGap 633 := by
  refine ⟨253636321, by decide, by decide, ?_⟩
  apply cert 253636321 17 [2, 2, 2, 2, 2, 3, 5, 7, 19, 29, 137] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness634 : HasPrimeInCubeGap 634 := by
  refine ⟨254840449, by decide, by decide, ?_⟩
  apply cert 254840449 7 [2, 2, 2, 2, 2, 2, 2, 3, 769, 863] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness635 : HasPrimeInCubeGap 635 := by
  refine ⟨256048409, by decide, by decide, ?_⟩
  apply cert 256048409 3 [2, 2, 2, 7, 11, 19, 131, 167] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness636 : HasPrimeInCubeGap 636 := by
  refine ⟨257259571, by decide, by decide, ?_⟩
  apply cert 257259571 2 [2, 3, 5, 61, 257, 547] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness637 : HasPrimeInCubeGap 637 := by
  refine ⟨258474971, by decide, by decide, ?_⟩
  apply cert 258474971 6 [2, 5, 13, 17, 29, 37, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness638 : HasPrimeInCubeGap 638 := by
  refine ⟨259694359, by decide, by decide, ?_⟩
  apply cert 259694359 3 [2, 3, 7, 11, 683, 823] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness639 : HasPrimeInCubeGap 639 := by
  refine ⟨260917121, by decide, by decide, ?_⟩
  apply cert 260917121 3 [2, 2, 2, 2, 2, 2, 2, 5, 19, 43, 499] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness640 : HasPrimeInCubeGap 640 := by
  refine ⟨262144081, by decide, by decide, ?_⟩
  apply cert 262144081 7 [2, 2, 2, 2, 3, 3, 3, 5, 11, 11, 17, 59] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness641 : HasPrimeInCubeGap 641 := by
  refine ⟨263374849, by decide, by decide, ?_⟩
  apply cert 263374849 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 11, 433] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness642 : HasPrimeInCubeGap 642 := by
  refine ⟨264609931, by decide, by decide, ?_⟩
  apply cert 264609931 3 [2, 3, 5, 13, 17, 107, 373] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness643 : HasPrimeInCubeGap 643 := by
  refine ⟨265847831, by decide, by decide, ?_⟩
  apply cert 265847831 7 [2, 5, 127, 353, 593] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness644 : HasPrimeInCubeGap 644 := by
  refine ⟨267090253, by decide, by decide, ?_⟩
  apply cert 267090253 5 [2, 2, 3, 11, 13, 317, 491] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness645 : HasPrimeInCubeGap 645 := by
  refine ⟨268336129, by decide, by decide, ?_⟩
  apply cert 268336129 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 113, 773] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness646 : HasPrimeInCubeGap 646 := by
  refine ⟨269586227, by decide, by decide, ?_⟩
  apply cert 269586227 2 [2, 7, 13, 73, 103, 197] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness647 : HasPrimeInCubeGap 647 := by
  refine ⟨270840133, by decide, by decide, ?_⟩
  apply cert 270840133 5 [2, 2, 3, 3, 3, 47, 229, 233] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness648 : HasPrimeInCubeGap 648 := by
  refine ⟨272098051, by decide, by decide, ?_⟩
  apply cert 272098051 7 [2, 3, 5, 5, 7, 19, 23, 593] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness649 : HasPrimeInCubeGap 649 := by
  refine ⟨273359797, by decide, by decide, ?_⟩
  apply cert 273359797 2 [2, 2, 3, 17, 53, 131, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness650 : HasPrimeInCubeGap 650 := by
  refine ⟨274625479, by decide, by decide, ?_⟩
  apply cert 274625479 6 [2, 3, 3, 3, 3, 3, 709, 797] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness651 : HasPrimeInCubeGap 651 := by
  refine ⟨275894477, by decide, by decide, ?_⟩
  apply cert 275894477 2 [2, 2, 11, 13, 23, 67, 313] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness652 : HasPrimeInCubeGap 652 := by
  refine ⟨277168013, by decide, by decide, ?_⟩
  apply cert 277168013 2 [2, 2, 11, 67, 149, 631] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness653 : HasPrimeInCubeGap 653 := by
  refine ⟨278445191, by decide, by decide, ?_⟩
  apply cert 278445191 13 [2, 5, 19, 59, 59, 421] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness654 : HasPrimeInCubeGap 654 := by
  refine ⟨279726467, by decide, by decide, ?_⟩
  apply cert 279726467 2 [2, 17, 89, 97, 953] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness655 : HasPrimeInCubeGap 655 := by
  refine ⟨281012041, by decide, by decide, ?_⟩
  apply cert 281012041 11 [2, 2, 2, 3, 3, 5, 17, 17, 37, 73] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness656 : HasPrimeInCubeGap 656 := by
  refine ⟨282300481, by decide, by decide, ?_⟩
  apply cert 282300481 17 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 19, 67] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness657 : HasPrimeInCubeGap 657 := by
  refine ⟨283593613, by decide, by decide, ?_⟩
  apply cert 283593613 2 [2, 2, 3, 73, 523, 619] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness658 : HasPrimeInCubeGap 658 := by
  refine ⟨284890381, by decide, by decide, ?_⟩
  apply cert 284890381 2 [2, 2, 3, 5, 37, 181, 709] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness659 : HasPrimeInCubeGap 659 := by
  refine ⟨286191247, by decide, by decide, ?_⟩
  apply cert 286191247 3 [2, 3, 11, 79, 131, 419] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness660 : HasPrimeInCubeGap 660 := by
  refine ⟨287496193, by decide, by decide, ?_⟩
  apply cert 287496193 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 73, 641] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness661 : HasPrimeInCubeGap 661 := by
  refine ⟨288804833, by decide, by decide, ?_⟩
  apply cert 288804833 3 [2, 2, 2, 2, 2, 37, 353, 691] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness662 : HasPrimeInCubeGap 662 := by
  refine ⟨290117909, by decide, by decide, ?_⟩
  apply cert 290117909 2 [2, 2, 337, 373, 577] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness663 : HasPrimeInCubeGap 663 := by
  refine ⟨291434537, by decide, by decide, ?_⟩
  apply cert 291434537 3 [2, 2, 2, 17, 17, 233, 541] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness664 : HasPrimeInCubeGap 664 := by
  refine ⟨292755053, by decide, by decide, ?_⟩
  apply cert 292755053 2 [2, 2, 293, 439, 569] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness665 : HasPrimeInCubeGap 665 := by
  refine ⟨294079969, by decide, by decide, ?_⟩
  apply cert 294079969 11 [2, 2, 2, 2, 2, 3, 3, 7, 7, 7, 13, 229] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness666 : HasPrimeInCubeGap 666 := by
  refine ⟨295408327, by decide, by decide, ?_⟩
  apply cert 295408327 3 [2, 3, 29, 53, 103, 311] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness667 : HasPrimeInCubeGap 667 := by
  refine ⟨296740991, by decide, by decide, ?_⟩
  apply cert 296740991 7 [2, 5, 7, 13, 31, 67, 157] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness668 : HasPrimeInCubeGap 668 := by
  refine ⟨298077701, by decide, by decide, ?_⟩
  apply cert 298077701 3 [2, 2, 5, 5, 19, 19, 23, 359] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness669 : HasPrimeInCubeGap 669 := by
  refine ⟨299418547, by decide, by decide, ?_⟩
  apply cert 299418547 7 [2, 3, 7, 43, 317, 523] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness670 : HasPrimeInCubeGap 670 := by
  refine ⟨300763007, by decide, by decide, ?_⟩
  apply cert 300763007 5 [2, 383, 431, 911] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness671 : HasPrimeInCubeGap 671 := by
  refine ⟨302111779, by decide, by decide, ?_⟩
  apply cert 302111779 2 [2, 3, 193, 317, 823] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness672 : HasPrimeInCubeGap 672 := by
  refine ⟨303464933, by decide, by decide, ?_⟩
  apply cert 303464933 2 [2, 2, 29, 43, 83, 733] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness673 : HasPrimeInCubeGap 673 := by
  refine ⟨304821343, by decide, by decide, ?_⟩
  apply cert 304821343 7 [2, 3, 3, 7, 79, 113, 271] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness674 : HasPrimeInCubeGap 674 := by
  refine ⟨306182197, by decide, by decide, ?_⟩
  apply cert 306182197 5 [2, 2, 3, 3, 79, 199, 541] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness675 : HasPrimeInCubeGap 675 := by
  refine ⟨307547689, by decide, by decide, ?_⟩
  apply cert 307547689 26 [2, 2, 2, 3, 7, 67, 89, 307] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness676 : HasPrimeInCubeGap 676 := by
  refine ⟨308916331, by decide, by decide, ?_⟩
  apply cert 308916331 2 [2, 3, 5, 37, 53, 59, 89] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness677 : HasPrimeInCubeGap 677 := by
  refine ⟨310288789, by decide, by decide, ?_⟩
  apply cert 310288789 6 [2, 2, 3, 3, 59, 347, 421] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness678 : HasPrimeInCubeGap 678 := by
  refine ⟨311666203, by decide, by decide, ?_⟩
  apply cert 311666203 2 [2, 3, 3, 17, 59, 61, 283] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness679 : HasPrimeInCubeGap 679 := by
  refine ⟨313047389, by decide, by decide, ?_⟩
  apply cert 313047389 2 [2, 2, 23, 23, 337, 439] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness680 : HasPrimeInCubeGap 680 := by
  refine ⟨314432219, by decide, by decide, ?_⟩
  apply cert 314432219 2 [2, 23, 113, 241, 251] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness681 : HasPrimeInCubeGap 681 := by
  refine ⟨315821251, by decide, by decide, ?_⟩
  apply cert 315821251 2 [2, 3, 3, 5, 5, 5, 5, 67, 419] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness682 : HasPrimeInCubeGap 682 := by
  refine ⟨317214691, by decide, by decide, ?_⟩
  apply cert 317214691 3 [2, 3, 5, 13, 13, 19, 37, 89] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness683 : HasPrimeInCubeGap 683 := by
  refine ⟨318612533, by decide, by decide, ?_⟩
  apply cert 318612533 2 [2, 2, 7, 199, 211, 271] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness684 : HasPrimeInCubeGap 684 := by
  refine ⟨320013667, by decide, by decide, ?_⟩
  apply cert 320013667 3 [2, 3, 3, 3, 3, 7, 29, 37, 263] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness685 : HasPrimeInCubeGap 685 := by
  refine ⟨321419173, by decide, by decide, ?_⟩
  apply cert 321419173 2 [2, 2, 3, 41, 757, 863] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness686 : HasPrimeInCubeGap 686 := by
  refine ⟨322828871, by decide, by decide, ?_⟩
  apply cert 322828871 7 [2, 5, 7, 13, 13, 29, 941] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness687 : HasPrimeInCubeGap 687 := by
  refine ⟨324242749, by decide, by decide, ?_⟩
  apply cert 324242749 6 [2, 2, 3, 3, 67, 179, 751] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness688 : HasPrimeInCubeGap 688 := by
  refine ⟨325661023, by decide, by decide, ?_⟩
  apply cert 325661023 5 [2, 3, 3, 131, 167, 827] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness689 : HasPrimeInCubeGap 689 := by
  refine ⟨327082879, by decide, by decide, ?_⟩
  apply cert 327082879 3 [2, 3, 3, 67, 367, 739] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness690 : HasPrimeInCubeGap 690 := by
  refine ⟨328509257, by decide, by decide, ?_⟩
  apply cert 328509257 3 [2, 2, 2, 269, 293, 521] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness691 : HasPrimeInCubeGap 691 := by
  refine ⟨329939381, by decide, by decide, ?_⟩
  apply cert 329939381 2 [2, 2, 5, 29, 619, 919] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness692 : HasPrimeInCubeGap 692 := by
  refine ⟨331373993, by decide, by decide, ?_⟩
  apply cert 331373993 5 [2, 2, 2, 229, 277, 653] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness693 : HasPrimeInCubeGap 693 := by
  refine ⟨332812841, by decide, by decide, ?_⟩
  apply cert 332812841 3 [2, 2, 2, 5, 73, 293, 389] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness694 : HasPrimeInCubeGap 694 := by
  refine ⟨334255699, by decide, by decide, ?_⟩
  apply cert 334255699 2 [2, 3, 3, 7, 41, 89, 727] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness695 : HasPrimeInCubeGap 695 := by
  refine ⟨335702993, by decide, by decide, ?_⟩
  apply cert 335702993 3 [2, 2, 2, 2, 101, 293, 709] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness696 : HasPrimeInCubeGap 696 := by
  refine ⟨337154021, by decide, by decide, ?_⟩
  apply cert 337154021 2 [2, 2, 5, 7, 103, 103, 227] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness697 : HasPrimeInCubeGap 697 := by
  refine ⟨338609441, by decide, by decide, ?_⟩
  apply cert 338609441 3 [2, 2, 2, 2, 2, 5, 13, 173, 941] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness698 : HasPrimeInCubeGap 698 := by
  refine ⟨340068457, by decide, by decide, ?_⟩
  apply cert 340068457 5 [2, 2, 2, 3, 3, 3, 3, 7, 13, 73, 79] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness699 : HasPrimeInCubeGap 699 := by
  refine ⟨341532421, by decide, by decide, ?_⟩
  apply cert 341532421 2 [2, 2, 3, 5, 29, 331, 593] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness700 : HasPrimeInCubeGap 700 := by
  refine ⟨343000373, by decide, by decide, ?_⟩
  apply cert 343000373 2 [2, 2, 11, 13, 13, 193, 239] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness701 : HasPrimeInCubeGap 701 := by
  refine ⟨344472571, by decide, by decide, ?_⟩
  apply cert 344472571 29 [2, 3, 3, 5, 13, 41, 43, 167] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness702 : HasPrimeInCubeGap 702 := by
  refine ⟨345948593, by decide, by decide, ?_⟩
  apply cert 345948593 3 [2, 2, 2, 2, 11, 31, 163, 389] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness703 : HasPrimeInCubeGap 703 := by
  refine ⟨347428999, by decide, by decide, ?_⟩
  apply cert 347428999 6 [2, 3, 3, 7, 41, 109, 617] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness704 : HasPrimeInCubeGap 704 := by
  refine ⟨348914017, by decide, by decide, ?_⟩
  apply cert 348914017 15 [2, 2, 2, 2, 2, 3, 3, 11, 241, 457] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness705 : HasPrimeInCubeGap 705 := by
  refine ⟨350402651, by decide, by decide, ?_⟩
  apply cert 350402651 2 [2, 5, 5, 13, 29, 29, 641] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness706 : HasPrimeInCubeGap 706 := by
  refine ⟨351895861, by decide, by decide, ?_⟩
  apply cert 351895861 2 [2, 2, 3, 3, 3, 5, 23, 29, 977] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness707 : HasPrimeInCubeGap 707 := by
  refine ⟨353394361, by decide, by decide, ?_⟩
  apply cert 353394361 14 [2, 2, 2, 3, 3, 3, 5, 11, 151, 197] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness708 : HasPrimeInCubeGap 708 := by
  refine ⟨354894997, by decide, by decide, ?_⟩
  apply cert 354894997 5 [2, 2, 3, 19, 43, 53, 683] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness709 : HasPrimeInCubeGap 709 := by
  refine ⟨356401117, by decide, by decide, ?_⟩
  apply cert 356401117 5 [2, 2, 3, 3, 127, 137, 569] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness710 : HasPrimeInCubeGap 710 := by
  refine ⟨357911233, by decide, by decide, ?_⟩
  apply cert 357911233 10 [2, 2, 2, 2, 2, 2, 3, 7, 283, 941] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness711 : HasPrimeInCubeGap 711 := by
  refine ⟨359425711, by decide, by decide, ?_⟩
  apply cert 359425711 7 [2, 3, 3, 5, 7, 29, 103, 191] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness712 : HasPrimeInCubeGap 712 := by
  refine ⟨360944641, by decide, by decide, ?_⟩
  apply cert 360944641 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 373] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness713 : HasPrimeInCubeGap 713 := by
  refine ⟨362467393, by decide, by decide, ?_⟩
  apply cert 362467393 5 [2, 2, 2, 2, 2, 2, 3, 7, 37, 37, 197] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness714 : HasPrimeInCubeGap 714 := by
  refine ⟨363994643, by decide, by decide, ?_⟩
  apply cert 363994643 2 [2, 11, 23, 811, 887] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness715 : HasPrimeInCubeGap 715 := by
  refine ⟨365526409, by decide, by decide, ?_⟩
  apply cert 365526409 21 [2, 2, 2, 3, 13, 19, 197, 313] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness716 : HasPrimeInCubeGap 716 := by
  refine ⟨367061749, by decide, by decide, ?_⟩
  apply cert 367061749 2 [2, 2, 3, 139, 337, 653] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness717 : HasPrimeInCubeGap 717 := by
  refine ⟨368601949, by decide, by decide, ?_⟩
  apply cert 368601949 2 [2, 2, 3, 3, 3, 11, 13, 29, 823] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness718 : HasPrimeInCubeGap 718 := by
  refine ⟨370146289, by decide, by decide, ?_⟩
  apply cert 370146289 23 [2, 2, 2, 2, 3, 71, 313, 347] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness719 : HasPrimeInCubeGap 719 := by
  refine ⟨371695151, by decide, by decide, ?_⟩
  apply cert 371695151 7 [2, 5, 5, 89, 101, 827] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness720 : HasPrimeInCubeGap 720 := by
  refine ⟨373248023, by decide, by decide, ?_⟩
  apply cert 373248023 7 [2, 7, 17, 67, 89, 263] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness721 : HasPrimeInCubeGap 721 := by
  refine ⟨374805439, by decide, by decide, ?_⟩
  apply cert 374805439 6 [2, 3, 7, 19, 31, 109, 139] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness722 : HasPrimeInCubeGap 722 := by
  refine ⟨376367501, by decide, by decide, ?_⟩
  apply cert 376367501 2 [2, 2, 5, 5, 5, 5, 151, 997] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness723 : HasPrimeInCubeGap 723 := by
  refine ⟨377933333, by decide, by decide, ?_⟩
  apply cert 377933333 2 [2, 2, 7, 19, 23, 67, 461] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness724 : HasPrimeInCubeGap 724 := by
  refine ⟨379504381, by decide, by decide, ?_⟩
  apply cert 379504381 14 [2, 2, 3, 5, 53, 131, 911] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness725 : HasPrimeInCubeGap 725 := by
  refine ⟨381078127, by decide, by decide, ?_⟩
  apply cert 381078127 3 [2, 3, 3, 11, 11, 13, 43, 313] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness726 : HasPrimeInCubeGap 726 := by
  refine ⟨382657241, by decide, by decide, ?_⟩
  apply cert 382657241 6 [2, 2, 2, 5, 7, 73, 97, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness727 : HasPrimeInCubeGap 727 := by
  refine ⟨384240641, by decide, by decide, ?_⟩
  apply cert 384240641 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 71, 151] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness728 : HasPrimeInCubeGap 728 := by
  refine ⟨385828361, by decide, by decide, ?_⟩
  apply cert 385828361 6 [2, 2, 2, 5, 73, 229, 577] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness729 : HasPrimeInCubeGap 729 := by
  refine ⟨387420713, by decide, by decide, ?_⟩
  apply cert 387420713 17 [2, 2, 2, 7, 43, 349, 461] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness730 : HasPrimeInCubeGap 730 := by
  refine ⟨389017121, by decide, by decide, ?_⟩
  apply cert 389017121 3 [2, 2, 2, 2, 2, 5, 17, 17, 47, 179] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness731 : HasPrimeInCubeGap 731 := by
  refine ⟨390618103, by decide, by decide, ?_⟩
  apply cert 390618103 10 [2, 3, 7, 7, 37, 149, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness732 : HasPrimeInCubeGap 732 := by
  refine ⟨392223467, by decide, by decide, ?_⟩
  apply cert 392223467 2 [2, 41, 79, 191, 317] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness733 : HasPrimeInCubeGap 733 := by
  refine ⟨393832843, by decide, by decide, ?_⟩
  apply cert 393832843 5 [2, 3, 13, 83, 127, 479] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness734 : HasPrimeInCubeGap 734 := by
  refine ⟨395447141, by decide, by decide, ?_⟩
  apply cert 395447141 2 [2, 2, 5, 11, 61, 79, 373] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness735 : HasPrimeInCubeGap 735 := by
  refine ⟨397065601, by decide, by decide, ?_⟩
  apply cert 397065601 19 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 17, 811] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness736 : HasPrimeInCubeGap 736 := by
  refine ⟨398688293, by decide, by decide, ?_⟩
  apply cert 398688293 2 [2, 2, 379, 409, 643] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness737 : HasPrimeInCubeGap 737 := by
  refine ⟨400316317, by decide, by decide, ?_⟩
  apply cert 400316317 2 [2, 2, 3, 179, 227, 821] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness738 : HasPrimeInCubeGap 738 := by
  refine ⟨401947291, by decide, by decide, ?_⟩
  apply cert 401947291 10 [2, 3, 3, 5, 47, 167, 569] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness739 : HasPrimeInCubeGap 739 := by
  refine ⟨403583941, by decide, by decide, ?_⟩
  apply cert 403583941 6 [2, 2, 3, 3, 5, 19, 199, 593] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness740 : HasPrimeInCubeGap 740 := by
  refine ⟨405224623, by decide, by decide, ?_⟩
  apply cert 405224623 3 [2, 3, 3, 11, 31, 107, 617] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness741 : HasPrimeInCubeGap 741 := by
  refine ⟨406869037, by decide, by decide, ?_⟩
  apply cert 406869037 14 [2, 2, 3, 7, 47, 257, 401] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness742 : HasPrimeInCubeGap 742 := by
  refine ⟨408518657, by decide, by decide, ?_⟩
  apply cert 408518657 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 13, 137] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness743 : HasPrimeInCubeGap 743 := by
  refine ⟨410172877, by decide, by decide, ?_⟩
  apply cert 410172877 2 [2, 2, 3, 3, 3, 89, 139, 307] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness744 : HasPrimeInCubeGap 744 := by
  refine ⟨411831109, by decide, by decide, ?_⟩
  apply cert 411831109 6 [2, 2, 3, 3, 3, 13, 47, 79, 79] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness745 : HasPrimeInCubeGap 745 := by
  refine ⟨413493823, by decide, by decide, ?_⟩
  apply cert 413493823 3 [2, 3, 3, 3, 3, 7, 17, 89, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness746 : HasPrimeInCubeGap 746 := by
  refine ⟨415160953, by decide, by decide, ?_⟩
  apply cert 415160953 10 [2, 2, 2, 3, 197, 277, 317] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness747 : HasPrimeInCubeGap 747 := by
  refine ⟨416832967, by decide, by decide, ?_⟩
  apply cert 416832967 6 [2, 3, 3, 3, 3, 3, 11, 103, 757] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness748 : HasPrimeInCubeGap 748 := by
  refine ⟨418509731, by decide, by decide, ?_⟩
  apply cert 418509731 2 [2, 5, 29, 53, 73, 373] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness749 : HasPrimeInCubeGap 749 := by
  refine ⟨420190361, by decide, by decide, ?_⟩
  apply cert 420190361 3 [2, 2, 2, 5, 17, 53, 89, 131] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness750 : HasPrimeInCubeGap 750 := by
  refine ⟨421875169, by decide, by decide, ?_⟩
  apply cert 421875169 29 [2, 2, 2, 2, 2, 3, 11, 13, 79, 389] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness751 : HasPrimeInCubeGap 751 := by
  refine ⟨423564871, by decide, by decide, ?_⟩
  apply cert 423564871 3 [2, 3, 5, 53, 271, 983] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness752 : HasPrimeInCubeGap 752 := by
  refine ⟨425259217, by decide, by decide, ?_⟩
  apply cert 425259217 5 [2, 2, 2, 2, 3, 3, 17, 19, 41, 223] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness753 : HasPrimeInCubeGap 753 := by
  refine ⟨426957961, by decide, by decide, ?_⟩
  apply cert 426957961 7 [2, 2, 2, 3, 5, 11, 13, 139, 179] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness754 : HasPrimeInCubeGap 754 := by
  refine ⟨428661379, by decide, by decide, ?_⟩
  apply cert 428661379 3 [2, 3, 3, 149, 277, 577] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness755 : HasPrimeInCubeGap 755 := by
  refine ⟨430369129, by decide, by decide, ?_⟩
  apply cert 430369129 13 [2, 2, 2, 3, 3, 7, 41, 59, 353] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness756 : HasPrimeInCubeGap 756 := by
  refine ⟨432081409, by decide, by decide, ?_⟩
  apply cert 432081409 26 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 107, 239] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness757 : HasPrimeInCubeGap 757 := by
  refine ⟨433798201, by decide, by decide, ?_⟩
  apply cert 433798201 39 [2, 2, 2, 3, 3, 3, 5, 5, 11, 67, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness758 : HasPrimeInCubeGap 758 := by
  refine ⟨435519529, by decide, by decide, ?_⟩
  apply cert 435519529 34 [2, 2, 2, 3, 109, 229, 727] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness759 : HasPrimeInCubeGap 759 := by
  refine ⟨437245507, by decide, by decide, ?_⟩
  apply cert 437245507 2 [2, 3, 3, 3, 103, 127, 619] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness760 : HasPrimeInCubeGap 760 := by
  refine ⟨438976423, by decide, by decide, ?_⟩
  apply cert 438976423 3 [2, 3, 3, 3, 3, 29, 41, 43, 53] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness761 : HasPrimeInCubeGap 761 := by
  refine ⟨440711741, by decide, by decide, ?_⟩
  apply cert 440711741 2 [2, 2, 5, 7, 17, 23, 83, 97] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness762 : HasPrimeInCubeGap 762 := by
  refine ⟨442451351, by decide, by decide, ?_⟩
  apply cert 442451351 11 [2, 5, 5, 11, 17, 79, 599] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness763 : HasPrimeInCubeGap 763 := by
  refine ⟨444194983, by decide, by decide, ?_⟩
  apply cert 444194983 10 [2, 3, 3, 3, 7, 11, 317, 337] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness764 : HasPrimeInCubeGap 764 := by
  refine ⟨445943963, by decide, by decide, ?_⟩
  apply cert 445943963 2 [2, 29, 41, 277, 677] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness765 : HasPrimeInCubeGap 765 := by
  refine ⟨447697351, by decide, by decide, ?_⟩
  apply cert 447697351 6 [2, 3, 3, 5, 5, 31, 67, 479] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness766 : HasPrimeInCubeGap 766 := by
  refine ⟨449455477, by decide, by decide, ?_⟩
  apply cert 449455477 2 [2, 2, 3, 53, 751, 941] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness767 : HasPrimeInCubeGap 767 := by
  refine ⟨451217911, by decide, by decide, ?_⟩
  apply cert 451217911 6 [2, 3, 5, 11, 13, 17, 23, 269] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness768 : HasPrimeInCubeGap 768 := by
  refine ⟨452984897, by decide, by decide, ?_⟩
  apply cert 452984897 3 [2, 2, 2, 2, 2, 2, 7, 13, 13, 31, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness769 : HasPrimeInCubeGap 769 := by
  refine ⟨454756721, by decide, by decide, ?_⟩
  apply cert 454756721 14 [2, 2, 2, 2, 5, 11, 11, 109, 431] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness770 : HasPrimeInCubeGap 770 := by
  refine ⟨456533009, by decide, by decide, ?_⟩
  apply cert 456533009 3 [2, 2, 2, 2, 163, 193, 907] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness771 : HasPrimeInCubeGap 771 := by
  refine ⟨458314117, by decide, by decide, ?_⟩
  apply cert 458314117 2 [2, 2, 3, 13, 37, 271, 293] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness772 : HasPrimeInCubeGap 772 := by
  refine ⟨460100033, by decide, by decide, ?_⟩
  apply cert 460100033 5 [2, 2, 2, 2, 2, 2, 7, 37, 41, 677] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness773 : HasPrimeInCubeGap 773 := by
  refine ⟨461889919, by decide, by decide, ?_⟩
  apply cert 461889919 3 [2, 3, 3, 3, 7, 43, 157, 181] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness774 : HasPrimeInCubeGap 774 := by
  refine ⟨463684997, by decide, by decide, ?_⟩
  apply cert 463684997 2 [2, 2, 17, 43, 347, 457] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness775 : HasPrimeInCubeGap 775 := by
  refine ⟨465484651, by decide, by decide, ?_⟩
  apply cert 465484651 11 [2, 3, 5, 5, 17, 277, 659] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness776 : HasPrimeInCubeGap 776 := by
  refine ⟨467288623, by decide, by decide, ?_⟩
  apply cert 467288623 5 [2, 3, 3, 3, 17, 19, 73, 367] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness777 : HasPrimeInCubeGap 777 := by
  refine ⟨469097483, by decide, by decide, ?_⟩
  apply cert 469097483 2 [2, 7, 7, 41, 313, 373] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness778 : HasPrimeInCubeGap 778 := by
  refine ⟨470911081, by decide, by decide, ?_⟩
  apply cert 470911081 17 [2, 2, 2, 3, 5, 31, 277, 457] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness779 : HasPrimeInCubeGap 779 := by
  refine ⟨472729891, by decide, by decide, ?_⟩
  apply cert 472729891 2 [2, 3, 5, 67, 479, 491] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness780 : HasPrimeInCubeGap 780 := by
  refine ⟨474552053, by decide, by decide, ?_⟩
  apply cert 474552053 2 [2, 2, 13, 79, 331, 349] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness781 : HasPrimeInCubeGap 781 := by
  refine ⟨476379689, by decide, by decide, ?_⟩
  apply cert 476379689 3 [2, 2, 2, 53, 59, 137, 139] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness782 : HasPrimeInCubeGap 782 := by
  refine ⟨478211941, by decide, by decide, ?_⟩
  apply cert 478211941 2 [2, 2, 3, 3, 5, 61, 97, 449] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness783 : HasPrimeInCubeGap 783 := by
  refine ⟨480048757, by decide, by decide, ?_⟩
  apply cert 480048757 2 [2, 2, 3, 11, 19, 277, 691] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness784 : HasPrimeInCubeGap 784 := by
  refine ⟨481890763, by decide, by decide, ?_⟩
  apply cert 481890763 7 [2, 3, 3, 3, 97, 197, 467] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness785 : HasPrimeInCubeGap 785 := by
  refine ⟨483736691, by decide, by decide, ?_⟩
  apply cert 483736691 2 [2, 5, 23, 47, 73, 613] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness786 : HasPrimeInCubeGap 786 := by
  refine ⟨485587819, by decide, by decide, ?_⟩
  apply cert 485587819 2 [2, 3, 3, 3, 59, 173, 881] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness787 : HasPrimeInCubeGap 787 := by
  refine ⟨487443457, by decide, by decide, ?_⟩
  apply cert 487443457 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 227, 233] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness788 : HasPrimeInCubeGap 788 := by
  refine ⟨489303937, by decide, by decide, ?_⟩
  apply cert 489303937 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 11, 61, 211] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness789 : HasPrimeInCubeGap 789 := by
  refine ⟨491169101, by decide, by decide, ?_⟩
  apply cert 491169101 2 [2, 2, 5, 5, 17, 59, 59, 83] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness790 : HasPrimeInCubeGap 790 := by
  refine ⟨493039033, by decide, by decide, ?_⟩
  apply cert 493039033 10 [2, 2, 2, 3, 17, 43, 157, 179] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness791 : HasPrimeInCubeGap 791 := by
  refine ⟨494913871, by decide, by decide, ?_⟩
  apply cert 494913871 11 [2, 3, 3, 5, 11, 41, 89, 137] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness792 : HasPrimeInCubeGap 792 := by
  refine ⟨496794013, by decide, by decide, ?_⟩
  apply cert 496794013 2 [2, 2, 3, 11, 13, 29, 67, 149] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness793 : HasPrimeInCubeGap 793 := by
  refine ⟨498677761, by decide, by decide, ?_⟩
  apply cert 498677761 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 773] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness794 : HasPrimeInCubeGap 794 := by
  refine ⟨500566193, by decide, by decide, ?_⟩
  apply cert 500566193 3 [2, 2, 2, 2, 7, 37, 199, 607] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness795 : HasPrimeInCubeGap 795 := by
  refine ⟨502460017, by decide, by decide, ?_⟩
  apply cert 502460017 10 [2, 2, 2, 2, 3, 19, 19, 107, 271] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness796 : HasPrimeInCubeGap 796 := by
  refine ⟨504358471, by decide, by decide, ?_⟩
  apply cert 504358471 6 [2, 3, 3, 5, 7, 7, 11, 37, 281] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness797 : HasPrimeInCubeGap 797 := by
  refine ⟨506261629, by decide, by decide, ?_⟩
  apply cert 506261629 2 [2, 2, 3, 3, 47, 547, 547] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness798 : HasPrimeInCubeGap 798 := by
  refine ⟨508170017, by decide, by decide, ?_⟩
  apply cert 508170017 3 [2, 2, 2, 2, 2, 29, 47, 61, 191] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness799 : HasPrimeInCubeGap 799 := by
  refine ⟨510082619, by decide, by decide, ?_⟩
  apply cert 510082619 2 [2, 31, 79, 223, 467] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness800 : HasPrimeInCubeGap 800 := by
  refine ⟨512000057, by decide, by decide, ?_⟩
  apply cert 512000057 3 [2, 2, 2, 23, 23, 337, 359] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness801 : HasPrimeInCubeGap 801 := by
  refine ⟨513922817, by decide, by decide, ?_⟩
  apply cert 513922817 3 [2, 2, 2, 2, 2, 2, 2, 2, 11, 11, 47, 353] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness802 : HasPrimeInCubeGap 802 := by
  refine ⟨515849881, by decide, by decide, ?_⟩
  apply cert 515849881 17 [2, 2, 2, 3, 5, 7, 13, 97, 487] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness803 : HasPrimeInCubeGap 803 := by
  refine ⟨517781701, by decide, by decide, ?_⟩
  apply cert 517781701 2 [2, 2, 3, 3, 3, 5, 5, 37, 71, 73] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness804 : HasPrimeInCubeGap 804 := by
  refine ⟨519719383, by decide, by decide, ?_⟩
  apply cert 519719383 3 [2, 3, 3, 3, 7, 7, 13, 29, 521] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness805 : HasPrimeInCubeGap 805 := by
  refine ⟨521660329, by decide, by decide, ?_⟩
  apply cert 521660329 13 [2, 2, 2, 3, 7, 89, 139, 251] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness806 : HasPrimeInCubeGap 806 := by
  refine ⟨523607311, by decide, by decide, ?_⟩
  apply cert 523607311 3 [2, 3, 3, 5, 17, 17, 41, 491] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness807 : HasPrimeInCubeGap 807 := by
  refine ⟨525558301, by decide, by decide, ?_⟩
  apply cert 525558301 6 [2, 2, 3, 5, 5, 29, 193, 313] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness808 : HasPrimeInCubeGap 808 := by
  refine ⟨527514469, by decide, by decide, ?_⟩
  apply cert 527514469 2 [2, 2, 3, 13, 83, 131, 311] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness809 : HasPrimeInCubeGap 809 := by
  refine ⟨529475743, by decide, by decide, ?_⟩
  apply cert 529475743 5 [2, 3, 3, 139, 431, 491] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness810 : HasPrimeInCubeGap 810 := by
  refine ⟨531441121, by decide, by decide, ?_⟩
  apply cert 531441121 17 [2, 2, 2, 2, 2, 3, 5, 7, 277, 571] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness811 : HasPrimeInCubeGap 811 := by
  refine ⟨533411939, by decide, by decide, ?_⟩
  apply cert 533411939 2 [2, 61, 127, 173, 199] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness812 : HasPrimeInCubeGap 812 := by
  refine ⟨535387841, by decide, by decide, ?_⟩
  apply cert 535387841 3 [2, 2, 2, 2, 2, 2, 5, 13, 41, 43, 73] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness813 : HasPrimeInCubeGap 813 := by
  refine ⟨537368497, by decide, by decide, ?_⟩
  apply cert 537368497 5 [2, 2, 2, 2, 3, 7, 7, 7, 127, 257] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness814 : HasPrimeInCubeGap 814 := by
  refine ⟨539353663, by decide, by decide, ?_⟩
  apply cert 539353663 5 [2, 3, 17, 37, 241, 593] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness815 : HasPrimeInCubeGap 815 := by
  refine ⟨541343531, by decide, by decide, ?_⟩
  apply cert 541343531 2 [2, 5, 7, 13, 653, 911] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness816 : HasPrimeInCubeGap 816 := by
  refine ⟨543338657, by decide, by decide, ?_⟩
  apply cert 543338657 3 [2, 2, 2, 2, 2, 7, 7, 373, 929] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness817 : HasPrimeInCubeGap 817 := by
  refine ⟨545338553, by decide, by decide, ?_⟩
  apply cert 545338553 3 [2, 2, 2, 11, 83, 197, 379] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness818 : HasPrimeInCubeGap 818 := by
  refine ⟨547343501, by decide, by decide, ?_⟩
  apply cert 547343501 2 [2, 2, 5, 5, 5, 11, 11, 83, 109] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness819 : HasPrimeInCubeGap 819 := by
  refine ⟨549354151, by decide, by decide, ?_⟩
  apply cert 549354151 11 [2, 3, 3, 3, 3, 5, 5, 17, 79, 101] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness820 : HasPrimeInCubeGap 820 := by
  refine ⟨551368243, by decide, by decide, ?_⟩
  apply cert 551368243 2 [2, 3, 3, 3, 17, 29, 139, 149] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness821 : HasPrimeInCubeGap 821 := by
  refine ⟨553388023, by decide, by decide, ?_⟩
  apply cert 553388023 3 [2, 3, 3, 11, 59, 127, 373] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness822 : HasPrimeInCubeGap 822 := by
  refine ⟨555412721, by decide, by decide, ?_⟩
  apply cert 555412721 7 [2, 2, 2, 2, 5, 163, 191, 223] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness823 : HasPrimeInCubeGap 823 := by
  refine ⟨557442001, by decide, by decide, ?_⟩
  apply cert 557442001 11 [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 5, 31, 37] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness824 : HasPrimeInCubeGap 824 := by
  refine ⟨559476233, by decide, by decide, ?_⟩
  apply cert 559476233 3 [2, 2, 2, 7, 59, 313, 541] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness825 : HasPrimeInCubeGap 825 := by
  refine ⟨561515791, by decide, by decide, ?_⟩
  apply cert 561515791 3 [2, 3, 5, 11, 23, 167, 443] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness826 : HasPrimeInCubeGap 826 := by
  refine ⟨563560001, by decide, by decide, ?_⟩
  apply cert 563560001 3 [2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 73, 193] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness827 : HasPrimeInCubeGap 827 := by
  refine ⟨565609433, by decide, by decide, ?_⟩
  apply cert 565609433 3 [2, 2, 2, 41, 41, 137, 307] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness828 : HasPrimeInCubeGap 828 := by
  refine ⟨567663727, by decide, by decide, ?_⟩
  apply cert 567663727 6 [2, 3, 7, 7, 43, 83, 541] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness829 : HasPrimeInCubeGap 829 := by
  refine ⟨569723213, by decide, by decide, ?_⟩
  apply cert 569723213 2 [2, 2, 29, 107, 197, 233] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness830 : HasPrimeInCubeGap 830 := by
  refine ⟨571787329, by decide, by decide, ?_⟩
  apply cert 571787329 23 [2, 2, 2, 2, 2, 2, 3, 7, 467, 911] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness831 : HasPrimeInCubeGap 831 := by
  refine ⟨573856583, by decide, by decide, ?_⟩
  apply cert 573856583 5 [2, 13, 19, 29, 41, 977] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness832 : HasPrimeInCubeGap 832 := by
  refine ⟨575931313, by decide, by decide, ?_⟩
  apply cert 575931313 5 [2, 2, 2, 2, 3, 3, 11, 599, 607] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness833 : HasPrimeInCubeGap 833 := by
  refine ⟨578010137, by decide, by decide, ?_⟩
  apply cert 578010137 3 [2, 2, 2, 11, 29, 47, 61, 79] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness834 : HasPrimeInCubeGap 834 := by
  refine ⟨580093819, by decide, by decide, ?_⟩
  apply cert 580093819 3 [2, 3, 401, 461, 523] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness835 : HasPrimeInCubeGap 835 := by
  refine ⟨582183269, by decide, by decide, ?_⟩
  apply cert 582183269 2 [2, 2, 23, 61, 227, 457] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness836 : HasPrimeInCubeGap 836 := by
  refine ⟨584277893, by decide, by decide, ?_⟩
  apply cert 584277893 2 [2, 2, 11, 19, 701, 997] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness837 : HasPrimeInCubeGap 837 := by
  refine ⟨586377023, by decide, by decide, ?_⟩
  apply cert 586377023 7 [2, 7, 7, 7, 7, 11, 17, 653] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness838 : HasPrimeInCubeGap 838 := by
  refine ⟨588480703, by decide, by decide, ?_⟩
  apply cert 588480703 6 [2, 3, 29, 47, 227, 317] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness839 : HasPrimeInCubeGap 839 := by
  refine ⟨590589781, by decide, by decide, ?_⟩
  apply cert 590589781 7 [2, 2, 3, 5, 11, 47, 79, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness840 : HasPrimeInCubeGap 840 := by
  refine ⟨592704611, by decide, by decide, ?_⟩
  apply cert 592704611 2 [2, 5, 29, 41, 79, 631] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness841 : HasPrimeInCubeGap 841 := by
  refine ⟨594823351, by decide, by decide, ?_⟩
  apply cert 594823351 3 [2, 3, 5, 5, 11, 29, 31, 401] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness842 : HasPrimeInCubeGap 842 := by
  refine ⟨596947709, by decide, by decide, ?_⟩
  apply cert 596947709 3 [2, 2, 7, 61, 373, 937] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness843 : HasPrimeInCubeGap 843 := by
  refine ⟨599077147, by decide, by decide, ?_⟩
  apply cert 599077147 2 [2, 3, 157, 769, 827] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness844 : HasPrimeInCubeGap 844 := by
  refine ⟨601211771, by decide, by decide, ?_⟩
  apply cert 601211771 2 [2, 5, 59, 67, 67, 227] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness845 : HasPrimeInCubeGap 845 := by
  refine ⟨603351197, by decide, by decide, ?_⟩
  apply cert 603351197 2 [2, 2, 7, 193, 311, 359] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness846 : HasPrimeInCubeGap 846 := by
  refine ⟨605495791, by decide, by decide, ?_⟩
  apply cert 605495791 12 [2, 3, 3, 3, 5, 41, 83, 659] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness847 : HasPrimeInCubeGap 847 := by
  refine ⟨607647119, by decide, by decide, ?_⟩
  apply cert 607647119 14 [2, 13, 139, 383, 439] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness848 : HasPrimeInCubeGap 848 := by
  refine ⟨609800381, by decide, by decide, ?_⟩
  apply cert 609800381 2 [2, 2, 5, 7, 23, 31, 41, 149] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness849 : HasPrimeInCubeGap 849 := by
  refine ⟨611960221, by decide, by decide, ?_⟩
  apply cert 611960221 2 [2, 2, 3, 3, 5, 17, 227, 881] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness850 : HasPrimeInCubeGap 850 := by
  refine ⟨614125621, by decide, by decide, ?_⟩
  apply cert 614125621 6 [2, 2, 3, 3, 5, 109, 113, 277] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness851 : HasPrimeInCubeGap 851 := by
  refine ⟨616295131, by decide, by decide, ?_⟩
  apply cert 616295131 2 [2, 3, 5, 11, 53, 167, 211] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness852 : HasPrimeInCubeGap 852 := by
  refine ⟨618470393, by decide, by decide, ?_⟩
  apply cert 618470393 3 [2, 2, 2, 37, 37, 149, 379] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness853 : HasPrimeInCubeGap 853 := by
  refine ⟨620650867, by decide, by decide, ?_⟩
  apply cert 620650867 2 [2, 3, 11, 11, 29, 41, 719] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness854 : HasPrimeInCubeGap 854 := by
  refine ⟨622836001, by decide, by decide, ?_⟩
  apply cert 622836001 11 [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 73, 79] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness855 : HasPrimeInCubeGap 855 := by
  refine ⟨625026491, by decide, by decide, ?_⟩
  apply cert 625026491 2 [2, 5, 11, 71, 191, 419] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness856 : HasPrimeInCubeGap 856 := by
  refine ⟨627222151, by decide, by decide, ?_⟩
  apply cert 627222151 6 [2, 3, 3, 3, 5, 5, 29, 37, 433] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness857 : HasPrimeInCubeGap 857 := by
  refine ⟨629423251, by decide, by decide, ?_⟩
  apply cert 629423251 3 [2, 3, 5, 5, 5, 29, 43, 673] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness858 : HasPrimeInCubeGap 858 := by
  refine ⟨631628839, by decide, by decide, ?_⟩
  apply cert 631628839 7 [2, 3, 3, 83, 619, 683] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness859 : HasPrimeInCubeGap 859 := by
  refine ⟨633839827, by decide, by decide, ?_⟩
  apply cert 633839827 2 [2, 3, 31, 53, 113, 569] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness860 : HasPrimeInCubeGap 860 := by
  refine ⟨636056353, by decide, by decide, ?_⟩
  apply cert 636056353 10 [2, 2, 2, 2, 2, 3, 3, 23, 131, 733] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness861 : HasPrimeInCubeGap 861 := by
  refine ⟨638277589, by decide, by decide, ?_⟩
  apply cert 638277589 7 [2, 2, 3, 3, 13, 29, 131, 359] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness862 : HasPrimeInCubeGap 862 := by
  refine ⟨640504349, by decide, by decide, ?_⟩
  apply cert 640504349 2 [2, 2, 11, 71, 421, 487] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness863 : HasPrimeInCubeGap 863 := by
  refine ⟨642735701, by decide, by decide, ?_⟩
  apply cert 642735701 2 [2, 2, 5, 5, 29, 251, 883] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness864 : HasPrimeInCubeGap 864 := by
  refine ⟨644972767, by decide, by decide, ?_⟩
  apply cert 644972767 21 [2, 3, 383, 467, 601] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness865 : HasPrimeInCubeGap 865 := by
  refine ⟨647215273, by decide, by decide, ?_⟩
  apply cert 647215273 5 [2, 2, 2, 3, 3, 3, 3, 11, 29, 31, 101] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness866 : HasPrimeInCubeGap 866 := by
  refine ⟨649462321, by decide, by decide, ?_⟩
  apply cert 649462321 11 [2, 2, 2, 2, 3, 3, 3, 5, 13, 101, 229] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness867 : HasPrimeInCubeGap 867 := by
  refine ⟨651714823, by decide, by decide, ?_⟩
  apply cert 651714823 5 [2, 3, 3, 3, 3, 3, 11, 17, 71, 101] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness868 : HasPrimeInCubeGap 868 := by
  refine ⟨653972203, by decide, by decide, ?_⟩
  apply cert 653972203 5 [2, 3, 3, 13, 13, 13, 23, 719] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness869 : HasPrimeInCubeGap 869 := by
  refine ⟨656235031, by decide, by decide, ?_⟩
  apply cert 656235031 6 [2, 3, 5, 11, 11, 293, 617] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness870 : HasPrimeInCubeGap 870 := by
  refine ⟨658503049, by decide, by decide, ?_⟩
  apply cert 658503049 11 [2, 2, 2, 3, 7, 139, 163, 173] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness871 : HasPrimeInCubeGap 871 := by
  refine ⟨660776401, by decide, by decide, ?_⟩
  apply cert 660776401 7 [2, 2, 2, 2, 3, 3, 3, 5, 5, 17, 59, 61] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness872 : HasPrimeInCubeGap 872 := by
  refine ⟨663054949, by decide, by decide, ?_⟩
  apply cert 663054949 10 [2, 2, 3, 3, 23, 23, 37, 941] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness873 : HasPrimeInCubeGap 873 := by
  refine ⟨665338753, by decide, by decide, ?_⟩
  apply cert 665338753 10 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 13, 59, 251] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness874 : HasPrimeInCubeGap 874 := by
  refine ⟨667627777, by decide, by decide, ?_⟩
  apply cert 667627777 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 19, 101, 151] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness875 : HasPrimeInCubeGap 875 := by
  refine ⟨669922129, by decide, by decide, ?_⟩
  apply cert 669922129 11 [2, 2, 2, 2, 3, 3, 17, 283, 967] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness876 : HasPrimeInCubeGap 876 := by
  refine ⟨672221551, by decide, by decide, ?_⟩
  apply cert 672221551 3 [2, 3, 5, 5, 7, 11, 11, 11, 13, 37] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness877 : HasPrimeInCubeGap 877 := by
  refine ⟨674526361, by decide, by decide, ?_⟩
  apply cert 674526361 13 [2, 2, 2, 3, 5, 97, 167, 347] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness878 : HasPrimeInCubeGap 878 := by
  refine ⟨676836403, by decide, by decide, ?_⟩
  apply cert 676836403 2 [2, 3, 11, 17, 719, 839] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness879 : HasPrimeInCubeGap 879 := by
  refine ⟨679151617, by decide, by decide, ?_⟩
  apply cert 679151617 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 13, 773] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness880 : HasPrimeInCubeGap 880 := by
  refine ⟨681472201, by decide, by decide, ?_⟩
  apply cert 681472201 13 [2, 2, 2, 3, 5, 5, 17, 71, 941] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness881 : HasPrimeInCubeGap 881 := by
  refine ⟨683798251, by decide, by decide, ?_⟩
  apply cert 683798251 2 [2, 3, 5, 5, 5, 29, 149, 211] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness882 : HasPrimeInCubeGap 882 := by
  refine ⟨686129179, by decide, by decide, ?_⟩
  apply cert 686129179 13 [2, 3, 7, 19, 41, 67, 313] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness883 : HasPrimeInCubeGap 883 := by
  refine ⟨688465411, by decide, by decide, ?_⟩
  apply cert 688465411 22 [2, 3, 5, 157, 313, 467] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness884 : HasPrimeInCubeGap 884 := by
  refine ⟨690807113, by decide, by decide, ?_⟩
  apply cert 690807113 3 [2, 2, 2, 421, 443, 463] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness885 : HasPrimeInCubeGap 885 := by
  refine ⟨693154177, by decide, by decide, ?_⟩
  apply cert 693154177 10 [2, 2, 2, 2, 2, 2, 2, 3, 11, 13, 13, 971] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness886 : HasPrimeInCubeGap 886 := by
  refine ⟨695506531, by decide, by decide, ?_⟩
  apply cert 695506531 3 [2, 3, 5, 137, 197, 859] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness887 : HasPrimeInCubeGap 887 := by
  refine ⟨697864273, by decide, by decide, ?_⟩
  apply cert 697864273 5 [2, 2, 2, 2, 3, 7, 7, 47, 59, 107] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness888 : HasPrimeInCubeGap 888 := by
  refine ⟨700227137, by decide, by decide, ?_⟩
  apply cert 700227137 3 [2, 2, 2, 2, 2, 2, 7, 43, 163, 223] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness889 : HasPrimeInCubeGap 889 := by
  refine ⟨702595381, by decide, by decide, ?_⟩
  apply cert 702595381 2 [2, 2, 3, 5, 17, 821, 839] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness890 : HasPrimeInCubeGap 890 := by
  refine ⟨704969459, by decide, by decide, ?_⟩
  apply cert 704969459 2 [2, 23, 163, 167, 563] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness891 : HasPrimeInCubeGap 891 := by
  refine ⟨707347999, by decide, by decide, ?_⟩
  apply cert 707347999 15 [2, 3, 3, 3, 7, 19, 149, 661] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness892 : HasPrimeInCubeGap 892 := by
  refine ⟨709733113, by decide, by decide, ?_⟩
  apply cert 709733113 5 [2, 2, 2, 3, 11, 37, 113, 643] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness893 : HasPrimeInCubeGap 893 := by
  refine ⟨712122031, by decide, by decide, ?_⟩
  apply cert 712122031 3 [2, 3, 3, 3, 3, 5, 41, 41, 523] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness894 : HasPrimeInCubeGap 894 := by
  refine ⟨714516991, by decide, by decide, ?_⟩
  apply cert 714516991 6 [2, 3, 5, 11, 37, 139, 421] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness895 : HasPrimeInCubeGap 895 := by
  refine ⟨716917477, by decide, by decide, ?_⟩
  apply cert 716917477 2 [2, 2, 3, 11, 37, 229, 641] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness896 : HasPrimeInCubeGap 896 := by
  refine ⟨719323333, by decide, by decide, ?_⟩
  apply cert 719323333 5 [2, 2, 3, 7, 7, 13, 139, 677] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness897 : HasPrimeInCubeGap 897 := by
  refine ⟨721734751, by decide, by decide, ?_⟩
  apply cert 721734751 3 [2, 3, 3, 5, 5, 5, 11, 11, 11, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness898 : HasPrimeInCubeGap 898 := by
  refine ⟨724151377, by decide, by decide, ?_⟩
  apply cert 724151377 10 [2, 2, 2, 2, 3, 3, 13, 587, 659] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness899 : HasPrimeInCubeGap 899 := by
  refine ⟨726572881, by decide, by decide, ?_⟩
  apply cert 726572881 7 [2, 2, 2, 2, 3, 3, 5, 11, 199, 461] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness900 : HasPrimeInCubeGap 900 := by
  refine ⟨729000551, by decide, by decide, ?_⟩
  apply cert 729000551 11 [2, 5, 5, 19, 29, 47, 563] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness901 : HasPrimeInCubeGap 901 := by
  refine ⟨731432791, by decide, by decide, ?_⟩
  apply cert 731432791 3 [2, 3, 3, 5, 11, 811, 911] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness902 : HasPrimeInCubeGap 902 := by
  refine ⟨733870993, by decide, by decide, ?_⟩
  apply cert 733870993 5 [2, 2, 2, 2, 3, 61, 263, 953] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness903 : HasPrimeInCubeGap 903 := by
  refine ⟨736314409, by decide, by decide, ?_⟩
  apply cert 736314409 11 [2, 2, 2, 3, 3, 3, 29, 41, 47, 61] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness904 : HasPrimeInCubeGap 904 := by
  refine ⟨738763351, by decide, by decide, ?_⟩
  apply cert 738763351 6 [2, 3, 5, 5, 13, 457, 829] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness905 : HasPrimeInCubeGap 905 := by
  refine ⟨741217651, by decide, by decide, ?_⟩
  apply cert 741217651 12 [2, 3, 5, 5, 67, 131, 563] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness906 : HasPrimeInCubeGap 906 := by
  refine ⟨743677523, by decide, by decide, ?_⟩
  apply cert 743677523 2 [2, 7, 47, 47, 139, 173] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness907 : HasPrimeInCubeGap 907 := by
  refine ⟨746142713, by decide, by decide, ?_⟩
  apply cert 746142713 3 [2, 2, 2, 7, 103, 277, 467] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness908 : HasPrimeInCubeGap 908 := by
  refine ⟨748613477, by decide, by decide, ?_⟩
  apply cert 748613477 2 [2, 2, 13, 23, 59, 103, 103] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness909 : HasPrimeInCubeGap 909 := by
  refine ⟨751089431, by decide, by decide, ?_⟩
  apply cert 751089431 7 [2, 5, 7, 13, 67, 97, 127] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness910 : HasPrimeInCubeGap 910 := by
  refine ⟨753571139, by decide, by decide, ?_⟩
  apply cert 753571139 2 [2, 17, 71, 487, 641] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness911 : HasPrimeInCubeGap 911 := by
  refine ⟨756058441, by decide, by decide, ?_⟩
  apply cert 756058441 7 [2, 2, 2, 3, 5, 79, 173, 461] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness912 : HasPrimeInCubeGap 912 := by
  refine ⟨758550937, by decide, by decide, ?_⟩
  apply cert 758550937 10 [2, 2, 2, 3, 11, 11, 13, 71, 283] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness913 : HasPrimeInCubeGap 913 := by
  refine ⟨761048567, by decide, by decide, ?_⟩
  apply cert 761048567 5 [2, 29, 61, 251, 857] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness914 : HasPrimeInCubeGap 914 := by
  refine ⟨763552001, by decide, by decide, ?_⟩
  apply cert 763552001 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 107, 223] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness915 : HasPrimeInCubeGap 915 := by
  refine ⟨766060891, by decide, by decide, ?_⟩
  apply cert 766060891 3 [2, 3, 5, 7, 71, 191, 269] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness916 : HasPrimeInCubeGap 916 := by
  refine ⟨768575377, by decide, by decide, ?_⟩
  apply cert 768575377 5 [2, 2, 2, 2, 3, 3, 113, 149, 317] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness917 : HasPrimeInCubeGap 917 := by
  refine ⟨771095557, by decide, by decide, ?_⟩
  apply cert 771095557 5 [2, 2, 3, 3, 7, 7, 7, 7, 11, 811] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness918 : HasPrimeInCubeGap 918 := by
  refine ⟨773620651, by decide, by decide, ?_⟩
  apply cert 773620651 2 [2, 3, 3, 5, 5, 11, 373, 419] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness919 : HasPrimeInCubeGap 919 := by
  refine ⟨776152081, by decide, by decide, ?_⟩
  apply cert 776152081 28 [2, 2, 2, 2, 3, 3, 5, 11, 11, 59, 151] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness920 : HasPrimeInCubeGap 920 := by
  refine ⟨778688149, by decide, by decide, ?_⟩
  apply cert 778688149 11 [2, 2, 3, 7, 79, 271, 433] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness921 : HasPrimeInCubeGap 921 := by
  refine ⟨781230061, by decide, by decide, ?_⟩
  apply cert 781230061 2 [2, 2, 3, 3, 5, 13, 563, 593] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness922 : HasPrimeInCubeGap 922 := by
  refine ⟨783778123, by decide, by decide, ?_⟩
  apply cert 783778123 2 [2, 3, 3, 251, 283, 613] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness923 : HasPrimeInCubeGap 923 := by
  refine ⟨786331261, by decide, by decide, ?_⟩
  apply cert 786331261 2 [2, 2, 3, 3, 3, 5, 11, 13, 17, 599] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness924 : HasPrimeInCubeGap 924 := by
  refine ⟨788889089, by decide, by decide, ?_⟩
  apply cert 788889089 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 29, 61, 67] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness925 : HasPrimeInCubeGap 925 := by
  refine ⟨791453263, by decide, by decide, ?_⟩
  apply cert 791453263 5 [2, 3, 337, 509, 769] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness926 : HasPrimeInCubeGap 926 := by
  refine ⟨794022877, by decide, by decide, ?_⟩
  apply cert 794022877 2 [2, 2, 3, 3, 17, 17, 167, 457] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness927 : HasPrimeInCubeGap 927 := by
  refine ⟨796598377, by decide, by decide, ?_⟩
  apply cert 796598377 31 [2, 2, 2, 3, 7, 17, 23, 67, 181] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness928 : HasPrimeInCubeGap 928 := by
  refine ⟨799178927, by decide, by decide, ?_⟩
  apply cert 799178927 7 [2, 7, 7, 13, 29, 97, 223] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness929 : HasPrimeInCubeGap 929 := by
  refine ⟨801765277, by decide, by decide, ?_⟩
  apply cert 801765277 2 [2, 2, 3, 13, 31, 317, 523] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness930 : HasPrimeInCubeGap 930 := by
  refine ⟨804357667, by decide, by decide, ?_⟩
  apply cert 804357667 7 [2, 3, 3, 7, 19, 337, 997] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness931 : HasPrimeInCubeGap 931 := by
  refine ⟨806954761, by decide, by decide, ?_⟩
  apply cert 806954761 11 [2, 2, 2, 3, 3, 5, 71, 131, 241] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness932 : HasPrimeInCubeGap 932 := by
  refine ⟨809557633, by decide, by decide, ?_⟩
  apply cert 809557633 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 13, 37, 487] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness933 : HasPrimeInCubeGap 933 := by
  refine ⟨812166631, by decide, by decide, ?_⟩
  apply cert 812166631 12 [2, 3, 5, 11, 67, 109, 337] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness934 : HasPrimeInCubeGap 934 := by
  refine ⟨814780627, by decide, by decide, ?_⟩
  apply cert 814780627 2 [2, 3, 11, 31, 37, 47, 229] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness935 : HasPrimeInCubeGap 935 := by
  refine ⟨817400407, by decide, by decide, ?_⟩
  apply cert 817400407 3 [2, 3, 19, 47, 373, 409] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness936 : HasPrimeInCubeGap 936 := by
  refine ⟨820026133, by decide, by decide, ?_⟩
  apply cert 820026133 2 [2, 2, 3, 59, 59, 67, 293] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness937 : HasPrimeInCubeGap 937 := by
  refine ⟨822657089, by decide, by decide, ?_⟩
  apply cert 822657089 3 [2, 2, 2, 2, 2, 2, 11, 67, 107, 163] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness938 : HasPrimeInCubeGap 938 := by
  refine ⟨825294097, by decide, by decide, ?_⟩
  apply cert 825294097 10 [2, 2, 2, 2, 3, 3, 3, 3, 3, 11, 23, 839] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness939 : HasPrimeInCubeGap 939 := by
  refine ⟨827936449, by decide, by decide, ?_⟩
  apply cert 827936449 13 [2, 2, 2, 2, 2, 2, 3, 17, 17, 43, 347] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness940 : HasPrimeInCubeGap 940 := by
  refine ⟨830584129, by decide, by decide, ?_⟩
  apply cert 830584129 19 [2, 2, 2, 2, 2, 2, 3, 11, 29, 71, 191] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness941 : HasPrimeInCubeGap 941 := by
  refine ⟨833237893, by decide, by decide, ?_⟩
  apply cert 833237893 2 [2, 2, 3, 3, 173, 337, 397] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness942 : HasPrimeInCubeGap 942 := by
  refine ⟨835897333, by decide, by decide, ?_⟩
  apply cert 835897333 5 [2, 2, 3, 271, 401, 641] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness943 : HasPrimeInCubeGap 943 := by
  refine ⟨838562141, by decide, by decide, ?_⟩
  apply cert 838562141 2 [2, 2, 5, 13, 103, 173, 181] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness944 : HasPrimeInCubeGap 944 := by
  refine ⟨841232449, by decide, by decide, ?_⟩
  apply cert 841232449 11 [2, 2, 2, 2, 2, 2, 3, 3, 7, 19, 79, 139] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness945 : HasPrimeInCubeGap 945 := by
  refine ⟨843908969, by decide, by decide, ?_⟩
  apply cert 843908969 6 [2, 2, 2, 7, 7, 7, 17, 79, 229] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness946 : HasPrimeInCubeGap 946 := by
  refine ⟨846590561, by decide, by decide, ?_⟩
  apply cert 846590561 6 [2, 2, 2, 2, 2, 5, 67, 151, 523] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness947 : HasPrimeInCubeGap 947 := by
  refine ⟨849278249, by decide, by decide, ?_⟩
  apply cert 849278249 12 [2, 2, 2, 7, 13, 17, 163, 421] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness948 : HasPrimeInCubeGap 948 := by
  refine ⟨851971429, by decide, by decide, ?_⟩
  apply cert 851971429 2 [2, 2, 3, 3, 7, 7, 11, 23, 23, 83] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness949 : HasPrimeInCubeGap 949 := by
  refine ⟨854670391, by decide, by decide, ?_⟩
  apply cert 854670391 22 [2, 3, 5, 7, 61, 137, 487] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness950 : HasPrimeInCubeGap 950 := by
  refine ⟨857375693, by decide, by decide, ?_⟩
  apply cert 857375693 2 [2, 2, 23, 23, 37, 47, 233] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness951 : HasPrimeInCubeGap 951 := by
  refine ⟨860085433, by decide, by decide, ?_⟩
  apply cert 860085433 5 [2, 2, 2, 3, 3, 3, 67, 103, 577] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness952 : HasPrimeInCubeGap 952 := by
  refine ⟨862801661, by decide, by decide, ?_⟩
  apply cert 862801661 3 [2, 2, 5, 7, 79, 181, 431] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness953 : HasPrimeInCubeGap 953 := by
  refine ⟨865523179, by decide, by decide, ?_⟩
  apply cert 865523179 3 [2, 3, 3, 3, 13, 43, 53, 541] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness954 : HasPrimeInCubeGap 954 := by
  refine ⟨868250857, by decide, by decide, ?_⟩
  apply cert 868250857 5 [2, 2, 2, 3, 11, 67, 191, 257] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness955 : HasPrimeInCubeGap 955 := by
  refine ⟨870983917, by decide, by decide, ?_⟩
  apply cert 870983917 6 [2, 2, 3, 11, 17, 487, 797] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness956 : HasPrimeInCubeGap 956 := by
  refine ⟨873722851, by decide, by decide, ?_⟩
  apply cert 873722851 3 [2, 3, 5, 5, 7, 11, 11, 13, 23, 23] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness957 : HasPrimeInCubeGap 957 := by
  refine ⟨876467737, by decide, by decide, ?_⟩
  apply cert 876467737 7 [2, 2, 2, 3, 3, 3, 67, 71, 853] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness958 : HasPrimeInCubeGap 958 := by
  refine ⟨879217993, by decide, by decide, ?_⟩
  apply cert 879217993 5 [2, 2, 2, 3, 3, 71, 293, 587] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness959 : HasPrimeInCubeGap 959 := by
  refine ⟨881974451, by decide, by decide, ?_⟩
  apply cert 881974451 2 [2, 5, 5, 7, 17, 227, 653] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness960 : HasPrimeInCubeGap 960 := by
  refine ⟨884736011, by decide, by decide, ?_⟩
  apply cert 884736011 2 [2, 5, 79, 83, 103, 131] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness961 : HasPrimeInCubeGap 961 := by
  refine ⟨887503913, by decide, by decide, ?_⟩
  apply cert 887503913 3 [2, 2, 2, 197, 601, 937] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness962 : HasPrimeInCubeGap 962 := by
  refine ⟨890277571, by decide, by decide, ?_⟩
  apply cert 890277571 12 [2, 3, 3, 5, 7, 7, 13, 53, 293] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness963 : HasPrimeInCubeGap 963 := by
  refine ⟨893056651, by decide, by decide, ?_⟩
  apply cert 893056651 2 [2, 3, 5, 5, 23, 379, 683] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness964 : HasPrimeInCubeGap 964 := by
  refine ⟨895841561, by decide, by decide, ?_⟩
  apply cert 895841561 6 [2, 2, 2, 5, 97, 373, 619] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness965 : HasPrimeInCubeGap 965 := by
  refine ⟨898632173, by decide, by decide, ?_⟩
  apply cert 898632173 2 [2, 2, 17, 23, 37, 53, 293] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness966 : HasPrimeInCubeGap 966 := by
  refine ⟨901428809, by decide, by decide, ?_⟩
  apply cert 901428809 3 [2, 2, 2, 7, 17, 29, 103, 317] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness967 : HasPrimeInCubeGap 967 := by
  refine ⟨904231087, by decide, by decide, ?_⟩
  apply cert 904231087 6 [2, 3, 11, 37, 379, 977] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness968 : HasPrimeInCubeGap 968 := by
  refine ⟨907039823, by decide, by decide, ?_⟩
  apply cert 907039823 5 [2, 13, 19, 23, 97, 823] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness969 : HasPrimeInCubeGap 969 := by
  refine ⟨909853309, by decide, by decide, ?_⟩
  apply cert 909853309 14 [2, 2, 3, 3, 7, 13, 29, 61, 157] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness970 : HasPrimeInCubeGap 970 := by
  refine ⟨912673217, by decide, by decide, ?_⟩
  apply cert 912673217 3 [2, 2, 2, 2, 2, 2, 7, 7, 13, 61, 367] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness971 : HasPrimeInCubeGap 971 := by
  refine ⟨915499069, by decide, by decide, ?_⟩
  apply cert 915499069 6 [2, 2, 3, 11, 11, 11, 31, 43, 43] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness972 : HasPrimeInCubeGap 972 := by
  refine ⟨918330113, by decide, by decide, ?_⟩
  apply cert 918330113 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 31, 61, 271] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness973 : HasPrimeInCubeGap 973 := by
  refine ⟨921168401, by decide, by decide, ?_⟩
  apply cert 921168401 3 [2, 2, 2, 2, 5, 5, 23, 223, 449] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness974 : HasPrimeInCubeGap 974 := by
  refine ⟨924010621, by decide, by decide, ?_⟩
  apply cert 924010621 6 [2, 2, 3, 5, 13, 37, 101, 317] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness975 : HasPrimeInCubeGap 975 := by
  refine ⟨926859443, by decide, by decide, ?_⟩
  apply cert 926859443 2 [2, 53, 79, 151, 733] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness976 : HasPrimeInCubeGap 976 := by
  refine ⟨929714353, by decide, by decide, ?_⟩
  apply cert 929714353 5 [2, 2, 2, 2, 3, 7, 43, 229, 281] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness977 : HasPrimeInCubeGap 977 := by
  refine ⟨932575051, by decide, by decide, ?_⟩
  apply cert 932575051 3 [2, 3, 3, 5, 5, 11, 293, 643] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness978 : HasPrimeInCubeGap 978 := by
  refine ⟨935441557, by decide, by decide, ?_⟩
  apply cert 935441557 2 [2, 2, 3, 7, 7, 23, 263, 263] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness979 : HasPrimeInCubeGap 979 := by
  refine ⟨938314477, by decide, by decide, ?_⟩
  apply cert 938314477 2 [2, 2, 3, 3, 3, 11, 797, 991] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness980 : HasPrimeInCubeGap 980 := by
  refine ⟨941192279, by decide, by decide, ?_⟩
  apply cert 941192279 11 [2, 13, 83, 587, 743] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness981 : HasPrimeInCubeGap 981 := by
  refine ⟨944076299, by decide, by decide, ?_⟩
  apply cert 944076299 6 [2, 11, 199, 223, 967] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness982 : HasPrimeInCubeGap 982 := by
  refine ⟨946966301, by decide, by decide, ?_⟩
  apply cert 946966301 2 [2, 2, 5, 5, 7, 17, 17, 31, 151] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness983 : HasPrimeInCubeGap 983 := by
  refine ⟨949862821, by decide, by decide, ?_⟩
  apply cert 949862821 2 [2, 2, 3, 5, 19, 53, 79, 199] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness984 : HasPrimeInCubeGap 984 := by
  refine ⟨952764061, by decide, by decide, ?_⟩
  apply cert 952764061 6 [2, 2, 3, 5, 37, 467, 919] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness985 : HasPrimeInCubeGap 985 := by
  refine ⟨955671697, by decide, by decide, ?_⟩
  apply cert 955671697 5 [2, 2, 2, 2, 3, 3, 3, 3, 7, 7, 101, 149] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness986 : HasPrimeInCubeGap 986 := by
  refine ⟨958586011, by decide, by decide, ?_⟩
  apply cert 958586011 2 [2, 3, 5, 29, 37, 97, 307] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness987 : HasPrimeInCubeGap 987 := by
  refine ⟨961504993, by decide, by decide, ?_⟩
  apply cert 961504993 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 197, 269] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness988 : HasPrimeInCubeGap 988 := by
  refine ⟨964430449, by decide, by decide, ?_⟩
  apply cert 964430449 7 [2, 2, 2, 2, 3, 73, 449, 613] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness989 : HasPrimeInCubeGap 989 := by
  refine ⟨967361893, by decide, by decide, ?_⟩
  apply cert 967361893 2 [2, 2, 3, 7, 37, 409, 761] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness990 : HasPrimeInCubeGap 990 := by
  refine ⟨970299107, by decide, by decide, ?_⟩
  apply cert 970299107 2 [2, 7, 17, 19, 229, 937] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness991 : HasPrimeInCubeGap 991 := by
  refine ⟨973242397, by decide, by decide, ?_⟩
  apply cert 973242397 6 [2, 2, 3, 3, 7, 19, 31, 79, 83] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness992 : HasPrimeInCubeGap 992 := by
  refine ⟨976191817, by decide, by decide, ?_⟩
  apply cert 976191817 5 [2, 2, 2, 3, 17, 59, 107, 379] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness993 : HasPrimeInCubeGap 993 := by
  refine ⟨979147009, by decide, by decide, ?_⟩
  apply cert 979147009 19 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 7, 7, 7, 59] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness994 : HasPrimeInCubeGap 994 := by
  refine ⟨982108297, by decide, by decide, ?_⟩
  apply cert 982108297 5 [2, 2, 2, 3, 3, 13, 61, 103, 167] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness995 : HasPrimeInCubeGap 995 := by
  refine ⟨985074997, by decide, by decide, ?_⟩
  apply cert 985074997 2 [2, 2, 3, 17, 17, 479, 593] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness996 : HasPrimeInCubeGap 996 := by
  refine ⟨988048261, by decide, by decide, ?_⟩
  apply cert 988048261 2 [2, 2, 3, 3, 3, 5, 19, 23, 53, 79] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness997 : HasPrimeInCubeGap 997 := by
  refine ⟨991027073, by decide, by decide, ?_⟩
  apply cert 991027073 3 [2, 2, 2, 2, 2, 2, 2, 7, 41, 53, 509] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness998 : HasPrimeInCubeGap 998 := by
  refine ⟨994012031, by decide, by decide, ?_⟩
  apply cert 994012031 22 [2, 5, 11, 37, 283, 863] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness999 : HasPrimeInCubeGap 999 := by
  refine ⟨997003099, by decide, by decide, ?_⟩
  apply cert 997003099 26 [2, 3, 3, 7, 7, 13, 89, 977] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem witness1000 : HasPrimeInCubeGap 1000 := by
  refine ⟨1000000009, by decide, by decide, ?_⟩
  apply cert 1000000009 13 [2, 2, 2, 3, 3, 7, 109, 109, 167] rfl
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by reduce_mod_char <;> decide⟩

private theorem chunk501 (n : ℕ) (h₁ : 501 ≤ n) (h₂ : n ≤ 525) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness501
  · exact witness502
  · exact witness503
  · exact witness504
  · exact witness505
  · exact witness506
  · exact witness507
  · exact witness508
  · exact witness509
  · exact witness510
  · exact witness511
  · exact witness512
  · exact witness513
  · exact witness514
  · exact witness515
  · exact witness516
  · exact witness517
  · exact witness518
  · exact witness519
  · exact witness520
  · exact witness521
  · exact witness522
  · exact witness523
  · exact witness524
  · exact witness525

private theorem chunk526 (n : ℕ) (h₁ : 526 ≤ n) (h₂ : n ≤ 550) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness526
  · exact witness527
  · exact witness528
  · exact witness529
  · exact witness530
  · exact witness531
  · exact witness532
  · exact witness533
  · exact witness534
  · exact witness535
  · exact witness536
  · exact witness537
  · exact witness538
  · exact witness539
  · exact witness540
  · exact witness541
  · exact witness542
  · exact witness543
  · exact witness544
  · exact witness545
  · exact witness546
  · exact witness547
  · exact witness548
  · exact witness549
  · exact witness550

private theorem chunk551 (n : ℕ) (h₁ : 551 ≤ n) (h₂ : n ≤ 575) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness551
  · exact witness552
  · exact witness553
  · exact witness554
  · exact witness555
  · exact witness556
  · exact witness557
  · exact witness558
  · exact witness559
  · exact witness560
  · exact witness561
  · exact witness562
  · exact witness563
  · exact witness564
  · exact witness565
  · exact witness566
  · exact witness567
  · exact witness568
  · exact witness569
  · exact witness570
  · exact witness571
  · exact witness572
  · exact witness573
  · exact witness574
  · exact witness575

private theorem chunk576 (n : ℕ) (h₁ : 576 ≤ n) (h₂ : n ≤ 600) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness576
  · exact witness577
  · exact witness578
  · exact witness579
  · exact witness580
  · exact witness581
  · exact witness582
  · exact witness583
  · exact witness584
  · exact witness585
  · exact witness586
  · exact witness587
  · exact witness588
  · exact witness589
  · exact witness590
  · exact witness591
  · exact witness592
  · exact witness593
  · exact witness594
  · exact witness595
  · exact witness596
  · exact witness597
  · exact witness598
  · exact witness599
  · exact witness600

private theorem chunk601 (n : ℕ) (h₁ : 601 ≤ n) (h₂ : n ≤ 625) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness601
  · exact witness602
  · exact witness603
  · exact witness604
  · exact witness605
  · exact witness606
  · exact witness607
  · exact witness608
  · exact witness609
  · exact witness610
  · exact witness611
  · exact witness612
  · exact witness613
  · exact witness614
  · exact witness615
  · exact witness616
  · exact witness617
  · exact witness618
  · exact witness619
  · exact witness620
  · exact witness621
  · exact witness622
  · exact witness623
  · exact witness624
  · exact witness625

private theorem chunk626 (n : ℕ) (h₁ : 626 ≤ n) (h₂ : n ≤ 650) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness626
  · exact witness627
  · exact witness628
  · exact witness629
  · exact witness630
  · exact witness631
  · exact witness632
  · exact witness633
  · exact witness634
  · exact witness635
  · exact witness636
  · exact witness637
  · exact witness638
  · exact witness639
  · exact witness640
  · exact witness641
  · exact witness642
  · exact witness643
  · exact witness644
  · exact witness645
  · exact witness646
  · exact witness647
  · exact witness648
  · exact witness649
  · exact witness650

private theorem chunk651 (n : ℕ) (h₁ : 651 ≤ n) (h₂ : n ≤ 675) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness651
  · exact witness652
  · exact witness653
  · exact witness654
  · exact witness655
  · exact witness656
  · exact witness657
  · exact witness658
  · exact witness659
  · exact witness660
  · exact witness661
  · exact witness662
  · exact witness663
  · exact witness664
  · exact witness665
  · exact witness666
  · exact witness667
  · exact witness668
  · exact witness669
  · exact witness670
  · exact witness671
  · exact witness672
  · exact witness673
  · exact witness674
  · exact witness675

private theorem chunk676 (n : ℕ) (h₁ : 676 ≤ n) (h₂ : n ≤ 700) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness676
  · exact witness677
  · exact witness678
  · exact witness679
  · exact witness680
  · exact witness681
  · exact witness682
  · exact witness683
  · exact witness684
  · exact witness685
  · exact witness686
  · exact witness687
  · exact witness688
  · exact witness689
  · exact witness690
  · exact witness691
  · exact witness692
  · exact witness693
  · exact witness694
  · exact witness695
  · exact witness696
  · exact witness697
  · exact witness698
  · exact witness699
  · exact witness700

private theorem chunk701 (n : ℕ) (h₁ : 701 ≤ n) (h₂ : n ≤ 725) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness701
  · exact witness702
  · exact witness703
  · exact witness704
  · exact witness705
  · exact witness706
  · exact witness707
  · exact witness708
  · exact witness709
  · exact witness710
  · exact witness711
  · exact witness712
  · exact witness713
  · exact witness714
  · exact witness715
  · exact witness716
  · exact witness717
  · exact witness718
  · exact witness719
  · exact witness720
  · exact witness721
  · exact witness722
  · exact witness723
  · exact witness724
  · exact witness725

private theorem chunk726 (n : ℕ) (h₁ : 726 ≤ n) (h₂ : n ≤ 750) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness726
  · exact witness727
  · exact witness728
  · exact witness729
  · exact witness730
  · exact witness731
  · exact witness732
  · exact witness733
  · exact witness734
  · exact witness735
  · exact witness736
  · exact witness737
  · exact witness738
  · exact witness739
  · exact witness740
  · exact witness741
  · exact witness742
  · exact witness743
  · exact witness744
  · exact witness745
  · exact witness746
  · exact witness747
  · exact witness748
  · exact witness749
  · exact witness750

private theorem chunk751 (n : ℕ) (h₁ : 751 ≤ n) (h₂ : n ≤ 775) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness751
  · exact witness752
  · exact witness753
  · exact witness754
  · exact witness755
  · exact witness756
  · exact witness757
  · exact witness758
  · exact witness759
  · exact witness760
  · exact witness761
  · exact witness762
  · exact witness763
  · exact witness764
  · exact witness765
  · exact witness766
  · exact witness767
  · exact witness768
  · exact witness769
  · exact witness770
  · exact witness771
  · exact witness772
  · exact witness773
  · exact witness774
  · exact witness775

private theorem chunk776 (n : ℕ) (h₁ : 776 ≤ n) (h₂ : n ≤ 800) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness776
  · exact witness777
  · exact witness778
  · exact witness779
  · exact witness780
  · exact witness781
  · exact witness782
  · exact witness783
  · exact witness784
  · exact witness785
  · exact witness786
  · exact witness787
  · exact witness788
  · exact witness789
  · exact witness790
  · exact witness791
  · exact witness792
  · exact witness793
  · exact witness794
  · exact witness795
  · exact witness796
  · exact witness797
  · exact witness798
  · exact witness799
  · exact witness800

private theorem chunk801 (n : ℕ) (h₁ : 801 ≤ n) (h₂ : n ≤ 825) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness801
  · exact witness802
  · exact witness803
  · exact witness804
  · exact witness805
  · exact witness806
  · exact witness807
  · exact witness808
  · exact witness809
  · exact witness810
  · exact witness811
  · exact witness812
  · exact witness813
  · exact witness814
  · exact witness815
  · exact witness816
  · exact witness817
  · exact witness818
  · exact witness819
  · exact witness820
  · exact witness821
  · exact witness822
  · exact witness823
  · exact witness824
  · exact witness825

private theorem chunk826 (n : ℕ) (h₁ : 826 ≤ n) (h₂ : n ≤ 850) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness826
  · exact witness827
  · exact witness828
  · exact witness829
  · exact witness830
  · exact witness831
  · exact witness832
  · exact witness833
  · exact witness834
  · exact witness835
  · exact witness836
  · exact witness837
  · exact witness838
  · exact witness839
  · exact witness840
  · exact witness841
  · exact witness842
  · exact witness843
  · exact witness844
  · exact witness845
  · exact witness846
  · exact witness847
  · exact witness848
  · exact witness849
  · exact witness850

private theorem chunk851 (n : ℕ) (h₁ : 851 ≤ n) (h₂ : n ≤ 875) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness851
  · exact witness852
  · exact witness853
  · exact witness854
  · exact witness855
  · exact witness856
  · exact witness857
  · exact witness858
  · exact witness859
  · exact witness860
  · exact witness861
  · exact witness862
  · exact witness863
  · exact witness864
  · exact witness865
  · exact witness866
  · exact witness867
  · exact witness868
  · exact witness869
  · exact witness870
  · exact witness871
  · exact witness872
  · exact witness873
  · exact witness874
  · exact witness875

private theorem chunk876 (n : ℕ) (h₁ : 876 ≤ n) (h₂ : n ≤ 900) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness876
  · exact witness877
  · exact witness878
  · exact witness879
  · exact witness880
  · exact witness881
  · exact witness882
  · exact witness883
  · exact witness884
  · exact witness885
  · exact witness886
  · exact witness887
  · exact witness888
  · exact witness889
  · exact witness890
  · exact witness891
  · exact witness892
  · exact witness893
  · exact witness894
  · exact witness895
  · exact witness896
  · exact witness897
  · exact witness898
  · exact witness899
  · exact witness900

private theorem chunk901 (n : ℕ) (h₁ : 901 ≤ n) (h₂ : n ≤ 925) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness901
  · exact witness902
  · exact witness903
  · exact witness904
  · exact witness905
  · exact witness906
  · exact witness907
  · exact witness908
  · exact witness909
  · exact witness910
  · exact witness911
  · exact witness912
  · exact witness913
  · exact witness914
  · exact witness915
  · exact witness916
  · exact witness917
  · exact witness918
  · exact witness919
  · exact witness920
  · exact witness921
  · exact witness922
  · exact witness923
  · exact witness924
  · exact witness925

private theorem chunk926 (n : ℕ) (h₁ : 926 ≤ n) (h₂ : n ≤ 950) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness926
  · exact witness927
  · exact witness928
  · exact witness929
  · exact witness930
  · exact witness931
  · exact witness932
  · exact witness933
  · exact witness934
  · exact witness935
  · exact witness936
  · exact witness937
  · exact witness938
  · exact witness939
  · exact witness940
  · exact witness941
  · exact witness942
  · exact witness943
  · exact witness944
  · exact witness945
  · exact witness946
  · exact witness947
  · exact witness948
  · exact witness949
  · exact witness950

private theorem chunk951 (n : ℕ) (h₁ : 951 ≤ n) (h₂ : n ≤ 975) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness951
  · exact witness952
  · exact witness953
  · exact witness954
  · exact witness955
  · exact witness956
  · exact witness957
  · exact witness958
  · exact witness959
  · exact witness960
  · exact witness961
  · exact witness962
  · exact witness963
  · exact witness964
  · exact witness965
  · exact witness966
  · exact witness967
  · exact witness968
  · exact witness969
  · exact witness970
  · exact witness971
  · exact witness972
  · exact witness973
  · exact witness974
  · exact witness975

private theorem chunk976 (n : ℕ) (h₁ : 976 ≤ n) (h₂ : n ≤ 1000) :
    HasPrimeInCubeGap n := by
  interval_cases n
  · exact witness976
  · exact witness977
  · exact witness978
  · exact witness979
  · exact witness980
  · exact witness981
  · exact witness982
  · exact witness983
  · exact witness984
  · exact witness985
  · exact witness986
  · exact witness987
  · exact witness988
  · exact witness989
  · exact witness990
  · exact witness991
  · exact witness992
  · exact witness993
  · exact witness994
  · exact witness995
  · exact witness996
  · exact witness997
  · exact witness998
  · exact witness999
  · exact witness1000

theorem small_cubes_shard2_ok : SmallCubesShard2Spec := by
  intro n hn₁ hn₂
  by_cases h525 : n ≤ 525
  · exact chunk501 n (by omega) h525
  by_cases h550 : n ≤ 550
  · exact chunk526 n (by omega) h550
  by_cases h575 : n ≤ 575
  · exact chunk551 n (by omega) h575
  by_cases h600 : n ≤ 600
  · exact chunk576 n (by omega) h600
  by_cases h625 : n ≤ 625
  · exact chunk601 n (by omega) h625
  by_cases h650 : n ≤ 650
  · exact chunk626 n (by omega) h650
  by_cases h675 : n ≤ 675
  · exact chunk651 n (by omega) h675
  by_cases h700 : n ≤ 700
  · exact chunk676 n (by omega) h700
  by_cases h725 : n ≤ 725
  · exact chunk701 n (by omega) h725
  by_cases h750 : n ≤ 750
  · exact chunk726 n (by omega) h750
  by_cases h775 : n ≤ 775
  · exact chunk751 n (by omega) h775
  by_cases h800 : n ≤ 800
  · exact chunk776 n (by omega) h800
  by_cases h825 : n ≤ 825
  · exact chunk801 n (by omega) h825
  by_cases h850 : n ≤ 850
  · exact chunk826 n (by omega) h850
  by_cases h875 : n ≤ 875
  · exact chunk851 n (by omega) h875
  by_cases h900 : n ≤ 900
  · exact chunk876 n (by omega) h900
  by_cases h925 : n ≤ 925
  · exact chunk901 n (by omega) h925
  by_cases h950 : n ≤ 950
  · exact chunk926 n (by omega) h950
  by_cases h975 : n ≤ 975
  · exact chunk951 n (by omega) h975
  exact chunk976 n (by omega) hn₂

#print axioms small_cubes_shard2_ok
end CubicPrimeGapsDag.SmallCubesShard2
