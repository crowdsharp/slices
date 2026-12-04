import BrunTitchmarsh.OriginCountBlock7
import BrunTitchmarsh.OriginCountBlock6
import BrunTitchmarsh.OriginCountBlock5
import BrunTitchmarsh.OriginCountBlock4
import BrunTitchmarsh.OriginCountBlock3
import BrunTitchmarsh.OriginCountBlock2
import BrunTitchmarsh.OriginCountBlock1
import BrunTitchmarsh.OriginCountBlock0
import BrunTitchmarsh.ConstantCountCell
import BrunTitchmarsh.ExtendedPrimeList

/-! Generated segmented prime-count certificates. Every segment is evaluated
by Lean's kernel; the append identity proves complete contiguous coverage. -/
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
namespace BrunTitchmarsh

theorem primeCounting_eq_add_segment {B M N : ℕ} (hMN : M ≤ N)
    (hN : N < (B + 1)^2) :
    Nat.primeCounting N = Nat.primeCounting M +
      (wheelPrimeSegment B 1 (M + 1) (N - M)).length := by
  rw [primeCounting_eq_trial_length hN,
    primeCounting_eq_trial_length (hMN.trans_lt hN),
    wheelPrimesThrough_eq_segment, wheelPrimesThrough_eq_segment]
  have he : N + 1 = (M + 1) + (N - M) := by omega
  rw [he, wheelPrimeSegment_append B 1 0 (M + 1) (N - M), List.length_append]
  simp only [Nat.zero_add]

theorem wheelPrimeSegment_length_split {B M a a' len m n c d : ℕ}
    (hstart : a + m = a') (hlen : m + n = len)
    (hc : (wheelPrimeSegment B M a m).length = c)
    (hd : (wheelPrimeSegment B M a' n).length = d) :
    (wheelPrimeSegment B M a len).length = c + d := by
  subst a'
  subst len
  rw [wheelPrimeSegment_append, List.length_append, hc, hd]

theorem primeCounting_le_of_segment {B M N a len c d bound : ℕ}
    (hMN : M ≤ N) (hN : N < (B + 1)^2)
    (hstart : M + 1 = a) (hlen : N - M = len)
    (hc : Nat.primeCounting M = c)
    (hd : (wheelPrimeSegment B 1 a len).length = d)
    (hbound : c + d ≤ bound) : Nat.primeCounting N ≤ bound := by
  rw [primeCounting_eq_add_segment hMN hN, hstart, hlen, hc, hd]
  exact hbound

theorem originPrimePartial20052_length :
    (wheelPrimeSegment 161 1 20001 52).length = 6 := by decide +kernel

theorem originPrimePartial26070_length :
    (wheelPrimeSegment 161 1 26001 70).length = 6 := by decide +kernel

theorem primeCounting_20052_le : Nat.primeCounting 20052 ≤ 2300 := by
  have hbase : Nat.primeCounting 10000 = 1229 := by
    rw [primeCounting_eq_length_of_covers certifiedPrimes10000_covers
      (certifiedPrimes10000_sorted.imp Nat.ne_of_lt)]
    decide +kernel
  have h19 : (wheelPrimeSegment 161 1 19501 552).length = 56 :=
    wheelPrimeSegment_length_split (a' := 20001) (m := 500) (n := 52)
      (by norm_num) (by norm_num) originPrimeBlock19_length originPrimePartial20052_length
  have h18 : (wheelPrimeSegment 161 1 19001 1052).length = 110 :=
    wheelPrimeSegment_length_split (a' := 19501) (m := 500) (n := 552)
      (by norm_num) (by norm_num) originPrimeBlock18_length h19
  have h17 : (wheelPrimeSegment 161 1 18501 1552).length = 150 :=
    wheelPrimeSegment_length_split (a' := 19001) (m := 500) (n := 1052)
      (by norm_num) (by norm_num) originPrimeBlock17_length h18
  have h16 : (wheelPrimeSegment 161 1 18001 2052).length = 204 :=
    wheelPrimeSegment_length_split (a' := 18501) (m := 500) (n := 1552)
      (by norm_num) (by norm_num) originPrimeBlock16_length h17
  have h15 : (wheelPrimeSegment 161 1 17501 2552).length = 254 :=
    wheelPrimeSegment_length_split (a' := 18001) (m := 500) (n := 2052)
      (by norm_num) (by norm_num) originPrimeBlock15_length h16
  have h14 : (wheelPrimeSegment 161 1 17001 3052).length = 308 :=
    wheelPrimeSegment_length_split (a' := 17501) (m := 500) (n := 2552)
      (by norm_num) (by norm_num) originPrimeBlock14_length h15
  have h13 : (wheelPrimeSegment 161 1 16501 3552).length = 356 :=
    wheelPrimeSegment_length_split (a' := 17001) (m := 500) (n := 3052)
      (by norm_num) (by norm_num) originPrimeBlock13_length h14
  have h12 : (wheelPrimeSegment 161 1 16001 4052).length = 406 :=
    wheelPrimeSegment_length_split (a' := 16501) (m := 500) (n := 3552)
      (by norm_num) (by norm_num) originPrimeBlock12_length h13
  have h11 : (wheelPrimeSegment 161 1 15501 4552).length = 458 :=
    wheelPrimeSegment_length_split (a' := 16001) (m := 500) (n := 4052)
      (by norm_num) (by norm_num) originPrimeBlock11_length h12
  have h10 : (wheelPrimeSegment 161 1 15001 5052).length = 514 :=
    wheelPrimeSegment_length_split (a' := 15501) (m := 500) (n := 4552)
      (by norm_num) (by norm_num) originPrimeBlock10_length h11
  have h9 : (wheelPrimeSegment 161 1 14501 5552).length = 570 :=
    wheelPrimeSegment_length_split (a' := 15001) (m := 500) (n := 5052)
      (by norm_num) (by norm_num) originPrimeBlock9_length h10
  have h8 : (wheelPrimeSegment 161 1 14001 6052).length = 616 :=
    wheelPrimeSegment_length_split (a' := 14501) (m := 500) (n := 5552)
      (by norm_num) (by norm_num) originPrimeBlock8_length h9
  have h7 : (wheelPrimeSegment 161 1 13501 6552).length = 668 :=
    wheelPrimeSegment_length_split (a' := 14001) (m := 500) (n := 6052)
      (by norm_num) (by norm_num) originPrimeBlock7_length h8
  have h6 : (wheelPrimeSegment 161 1 13001 7052).length = 721 :=
    wheelPrimeSegment_length_split (a' := 13501) (m := 500) (n := 6552)
      (by norm_num) (by norm_num) originPrimeBlock6_length h7
  have h5 : (wheelPrimeSegment 161 1 12501 7552).length = 776 :=
    wheelPrimeSegment_length_split (a' := 13001) (m := 500) (n := 7052)
      (by norm_num) (by norm_num) originPrimeBlock5_length h6
  have h4 : (wheelPrimeSegment 161 1 12001 8052).length = 830 :=
    wheelPrimeSegment_length_split (a' := 12501) (m := 500) (n := 7552)
      (by norm_num) (by norm_num) originPrimeBlock4_length h5
  have h3 : (wheelPrimeSegment 161 1 11501 8552).length = 881 :=
    wheelPrimeSegment_length_split (a' := 12001) (m := 500) (n := 8052)
      (by norm_num) (by norm_num) originPrimeBlock3_length h4
  have h2 : (wheelPrimeSegment 161 1 11001 9052).length = 933 :=
    wheelPrimeSegment_length_split (a' := 11501) (m := 500) (n := 8552)
      (by norm_num) (by norm_num) originPrimeBlock2_length h3
  have h1 : (wheelPrimeSegment 161 1 10501 9552).length = 984 :=
    wheelPrimeSegment_length_split (a' := 11001) (m := 500) (n := 9052)
      (by norm_num) (by norm_num) originPrimeBlock1_length h2
  have h0 : (wheelPrimeSegment 161 1 10001 10052).length = 1039 :=
    wheelPrimeSegment_length_split (a' := 10501) (m := 500) (n := 9552)
      (by norm_num) (by norm_num) originPrimeBlock0_length h1
  exact primeCounting_le_of_segment (B := 161) (M := 10000)
    (a := 10001) (len := 10052)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbase h0 (by norm_num)

theorem primeCounting_26070_le : Nat.primeCounting 26070 ≤ 3000 := by
  have hbase : Nat.primeCounting 10000 = 1229 := by
    rw [primeCounting_eq_length_of_covers certifiedPrimes10000_covers
      (certifiedPrimes10000_sorted.imp Nat.ne_of_lt)]
    decide +kernel
  have h31 : (wheelPrimeSegment 161 1 25501 570).length = 56 :=
    wheelPrimeSegment_length_split (a' := 26001) (m := 500) (n := 70)
      (by norm_num) (by norm_num) originPrimeBlock31_length originPrimePartial26070_length
  have h30 : (wheelPrimeSegment 161 1 25001 1070).length = 104 :=
    wheelPrimeSegment_length_split (a' := 25501) (m := 500) (n := 570)
      (by norm_num) (by norm_num) originPrimeBlock30_length h31
  have h29 : (wheelPrimeSegment 161 1 24501 1570).length = 148 :=
    wheelPrimeSegment_length_split (a' := 25001) (m := 500) (n := 1070)
      (by norm_num) (by norm_num) originPrimeBlock29_length h30
  have h28 : (wheelPrimeSegment 161 1 24001 2070).length = 198 :=
    wheelPrimeSegment_length_split (a' := 24501) (m := 500) (n := 1570)
      (by norm_num) (by norm_num) originPrimeBlock28_length h29
  have h27 : (wheelPrimeSegment 161 1 23501 2570).length = 253 :=
    wheelPrimeSegment_length_split (a' := 24001) (m := 500) (n := 2070)
      (by norm_num) (by norm_num) originPrimeBlock27_length h28
  have h26 : (wheelPrimeSegment 161 1 23001 3070).length = 302 :=
    wheelPrimeSegment_length_split (a' := 23501) (m := 500) (n := 2570)
      (by norm_num) (by norm_num) originPrimeBlock26_length h27
  have h25 : (wheelPrimeSegment 161 1 22501 3570).length = 351 :=
    wheelPrimeSegment_length_split (a' := 23001) (m := 500) (n := 3070)
      (by norm_num) (by norm_num) originPrimeBlock25_length h26
  have h24 : (wheelPrimeSegment 161 1 22001 4070).length = 402 :=
    wheelPrimeSegment_length_split (a' := 22501) (m := 500) (n := 3570)
      (by norm_num) (by norm_num) originPrimeBlock24_length h25
  have h23 : (wheelPrimeSegment 161 1 21501 4570).length = 454 :=
    wheelPrimeSegment_length_split (a' := 22001) (m := 500) (n := 4070)
      (by norm_num) (by norm_num) originPrimeBlock23_length h24
  have h22 : (wheelPrimeSegment 161 1 21001 5070).length = 506 :=
    wheelPrimeSegment_length_split (a' := 21501) (m := 500) (n := 4570)
      (by norm_num) (by norm_num) originPrimeBlock22_length h23
  have h21 : (wheelPrimeSegment 161 1 20501 5570).length = 553 :=
    wheelPrimeSegment_length_split (a' := 21001) (m := 500) (n := 5070)
      (by norm_num) (by norm_num) originPrimeBlock21_length h22
  have h20 : (wheelPrimeSegment 161 1 20001 6070).length = 604 :=
    wheelPrimeSegment_length_split (a' := 20501) (m := 500) (n := 5570)
      (by norm_num) (by norm_num) originPrimeBlock20_length h21
  have h19 : (wheelPrimeSegment 161 1 19501 6570).length = 654 :=
    wheelPrimeSegment_length_split (a' := 20001) (m := 500) (n := 6070)
      (by norm_num) (by norm_num) originPrimeBlock19_length h20
  have h18 : (wheelPrimeSegment 161 1 19001 7070).length = 708 :=
    wheelPrimeSegment_length_split (a' := 19501) (m := 500) (n := 6570)
      (by norm_num) (by norm_num) originPrimeBlock18_length h19
  have h17 : (wheelPrimeSegment 161 1 18501 7570).length = 748 :=
    wheelPrimeSegment_length_split (a' := 19001) (m := 500) (n := 7070)
      (by norm_num) (by norm_num) originPrimeBlock17_length h18
  have h16 : (wheelPrimeSegment 161 1 18001 8070).length = 802 :=
    wheelPrimeSegment_length_split (a' := 18501) (m := 500) (n := 7570)
      (by norm_num) (by norm_num) originPrimeBlock16_length h17
  have h15 : (wheelPrimeSegment 161 1 17501 8570).length = 852 :=
    wheelPrimeSegment_length_split (a' := 18001) (m := 500) (n := 8070)
      (by norm_num) (by norm_num) originPrimeBlock15_length h16
  have h14 : (wheelPrimeSegment 161 1 17001 9070).length = 906 :=
    wheelPrimeSegment_length_split (a' := 17501) (m := 500) (n := 8570)
      (by norm_num) (by norm_num) originPrimeBlock14_length h15
  have h13 : (wheelPrimeSegment 161 1 16501 9570).length = 954 :=
    wheelPrimeSegment_length_split (a' := 17001) (m := 500) (n := 9070)
      (by norm_num) (by norm_num) originPrimeBlock13_length h14
  have h12 : (wheelPrimeSegment 161 1 16001 10070).length = 1004 :=
    wheelPrimeSegment_length_split (a' := 16501) (m := 500) (n := 9570)
      (by norm_num) (by norm_num) originPrimeBlock12_length h13
  have h11 : (wheelPrimeSegment 161 1 15501 10570).length = 1056 :=
    wheelPrimeSegment_length_split (a' := 16001) (m := 500) (n := 10070)
      (by norm_num) (by norm_num) originPrimeBlock11_length h12
  have h10 : (wheelPrimeSegment 161 1 15001 11070).length = 1112 :=
    wheelPrimeSegment_length_split (a' := 15501) (m := 500) (n := 10570)
      (by norm_num) (by norm_num) originPrimeBlock10_length h11
  have h9 : (wheelPrimeSegment 161 1 14501 11570).length = 1168 :=
    wheelPrimeSegment_length_split (a' := 15001) (m := 500) (n := 11070)
      (by norm_num) (by norm_num) originPrimeBlock9_length h10
  have h8 : (wheelPrimeSegment 161 1 14001 12070).length = 1214 :=
    wheelPrimeSegment_length_split (a' := 14501) (m := 500) (n := 11570)
      (by norm_num) (by norm_num) originPrimeBlock8_length h9
  have h7 : (wheelPrimeSegment 161 1 13501 12570).length = 1266 :=
    wheelPrimeSegment_length_split (a' := 14001) (m := 500) (n := 12070)
      (by norm_num) (by norm_num) originPrimeBlock7_length h8
  have h6 : (wheelPrimeSegment 161 1 13001 13070).length = 1319 :=
    wheelPrimeSegment_length_split (a' := 13501) (m := 500) (n := 12570)
      (by norm_num) (by norm_num) originPrimeBlock6_length h7
  have h5 : (wheelPrimeSegment 161 1 12501 13570).length = 1374 :=
    wheelPrimeSegment_length_split (a' := 13001) (m := 500) (n := 13070)
      (by norm_num) (by norm_num) originPrimeBlock5_length h6
  have h4 : (wheelPrimeSegment 161 1 12001 14070).length = 1428 :=
    wheelPrimeSegment_length_split (a' := 12501) (m := 500) (n := 13570)
      (by norm_num) (by norm_num) originPrimeBlock4_length h5
  have h3 : (wheelPrimeSegment 161 1 11501 14570).length = 1479 :=
    wheelPrimeSegment_length_split (a' := 12001) (m := 500) (n := 14070)
      (by norm_num) (by norm_num) originPrimeBlock3_length h4
  have h2 : (wheelPrimeSegment 161 1 11001 15070).length = 1531 :=
    wheelPrimeSegment_length_split (a' := 11501) (m := 500) (n := 14570)
      (by norm_num) (by norm_num) originPrimeBlock2_length h3
  have h1 : (wheelPrimeSegment 161 1 10501 15570).length = 1582 :=
    wheelPrimeSegment_length_split (a' := 11001) (m := 500) (n := 15070)
      (by norm_num) (by norm_num) originPrimeBlock1_length h2
  have h0 : (wheelPrimeSegment 161 1 10001 16070).length = 1637 :=
    wheelPrimeSegment_length_split (a' := 10501) (m := 500) (n := 15570)
      (by norm_num) (by norm_num) originPrimeBlock0_length h1
  exact primeCounting_le_of_segment (B := 161) (M := 10000)
    (a := 10001) (len := 16070)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbase h0 (by norm_num)

theorem intervalPrimeCount_le_count_at {x y : ℝ} {N : ℕ} (hupper : x + y ≤ N) :
    intervalPrimeCount x y ≤ Nat.primeCounting N := by
  have hfloor : ⌊x + y⌋₊ ≤ N := Nat.floor_le_of_le hupper
  have h := (Nat.sub_le (Nat.primeCounting ⌊x + y⌋₊) (Nat.primeCounting ⌊x⌋₊)).trans
    (Nat.monotone_primeCounting hfloor)
  unfold intervalPrimeCount
  exact_mod_cast h

end BrunTitchmarsh
