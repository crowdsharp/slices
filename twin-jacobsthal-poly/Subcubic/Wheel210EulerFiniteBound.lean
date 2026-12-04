import Subcubic.Wheel210EulerPart15

/-! Checked accumulation of the finite Euler product. -/
namespace Subcubic.Wheel210
open EulerFinite

theorem wheelEuler_small_product_upper :
    eulerFiniteBlock wheelEulerTerm 0 1860 ≤ (10331108718/10000000000 : ℝ) := by
  have h0 := wheelEuler_block_zero 0
  have h1 := wheelEuler_block_join (A := (10317781005/10000000000 : ℝ)) h0 block_01
    (by norm_num) (by norm_num)
  have h2 := wheelEuler_block_join (A := (10325379793/10000000000 : ℝ)) h1 block_02
    (by norm_num) (by norm_num)
  have h3 := wheelEuler_block_join (A := (10327570489/10000000000 : ℝ)) h2 block_03
    (by norm_num) (by norm_num)
  have h4 := wheelEuler_block_join (A := (10328665117/10000000000 : ℝ)) h3 block_04
    (by norm_num) (by norm_num)
  have h5 := wheelEuler_block_join (A := (10329249678/10000000000 : ℝ)) h4 block_05
    (by norm_num) (by norm_num)
  have h6 := wheelEuler_block_join (A := (10329670306/10000000000 : ℝ)) h5 block_06
    (by norm_num) (by norm_num)
  have h7 := wheelEuler_block_join (A := (10329936983/10000000000 : ℝ)) h6 block_07
    (by norm_num) (by norm_num)
  have h8 := wheelEuler_block_join (A := (10330137229/10000000000 : ℝ)) h7 block_08
    (by norm_num) (by norm_num)
  have h9 := wheelEuler_block_join (A := (10330304147/10000000000 : ℝ)) h8 block_09
    (by norm_num) (by norm_num)
  have h10 := wheelEuler_block_join (A := (10330415677/10000000000 : ℝ)) h9 block_10
    (by norm_num) (by norm_num)
  have h11 := wheelEuler_block_join (A := (10330509032/10000000000 : ℝ)) h10 block_11
    (by norm_num) (by norm_num)
  have h12 := wheelEuler_block_join (A := (10330600075/10000000000 : ℝ)) h11 block_12
    (by norm_num) (by norm_num)
  have h13 := wheelEuler_block_join (A := (10330677143/10000000000 : ℝ)) h12 block_13
    (by norm_num) (by norm_num)
  have h14 := wheelEuler_block_join (A := (10330735806/10000000000 : ℝ)) h13 block_14
    (by norm_num) (by norm_num)
  have h15 := wheelEuler_block_join (A := (10330780509/10000000000 : ℝ)) h14 block_15
    (by norm_num) (by norm_num)
  have h16 := wheelEuler_block_join (A := (10330822370/10000000000 : ℝ)) h15 block_16
    (by norm_num) (by norm_num)
  have h17 := wheelEuler_block_join (A := (10330861933/10000000000 : ℝ)) h16 block_17
    (by norm_num) (by norm_num)
  have h18 := wheelEuler_block_join (A := (10330894703/10000000000 : ℝ)) h17 block_18
    (by norm_num) (by norm_num)
  have h19 := wheelEuler_block_join (A := (10330927899/10000000000 : ℝ)) h18 block_19
    (by norm_num) (by norm_num)
  have h20 := wheelEuler_block_join (A := (10330952738/10000000000 : ℝ)) h19 block_20
    (by norm_num) (by norm_num)
  have h21 := wheelEuler_block_join (A := (10330976444/10000000000 : ℝ)) h20 block_21
    (by norm_num) (by norm_num)
  have h22 := wheelEuler_block_join (A := (10331001098/10000000000 : ℝ)) h21 block_22
    (by norm_num) (by norm_num)
  have h23 := wheelEuler_block_join (A := (10331019840/10000000000 : ℝ)) h22 block_23
    (by norm_num) (by norm_num)
  have h24 := wheelEuler_block_join (A := (10331036989/10000000000 : ℝ)) h23 block_24
    (by norm_num) (by norm_num)
  have h25 := wheelEuler_block_join (A := (10331050645/10000000000 : ℝ)) h24 block_25
    (by norm_num) (by norm_num)
  have h26 := wheelEuler_block_join (A := (10331067109/10000000000 : ℝ)) h25 block_26
    (by norm_num) (by norm_num)
  have h27 := wheelEuler_block_join (A := (10331079729/10000000000 : ℝ)) h26 block_27
    (by norm_num) (by norm_num)
  have h28 := wheelEuler_block_join (A := (10331095564/10000000000 : ℝ)) h27 block_28
    (by norm_num) (by norm_num)
  have h29 := wheelEuler_block_join (A := (10331107970/10000000000 : ℝ)) h28 block_29
    (by norm_num) (by norm_num)
  have h30 := wheelEuler_block_join (A := (10331108718/10000000000 : ℝ)) h29 block_30
    (by norm_num) (by norm_num)
  exact h30

end Subcubic.Wheel210
