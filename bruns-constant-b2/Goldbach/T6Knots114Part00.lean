import Goldbach.T6Sums114

namespace Goldbach.CubicJ0Tail
open TwinJacobsthal
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem knot0 : t6RationalSum 0 = (0/1 : ℚ) := by simp [t6RationalSum]
theorem knot1 : t6RationalSum 1 = (0/1 : ℚ) :=
  @certify_sum 0 1 (0/1 : ℚ) (0/1 : ℚ) (0/1 : ℚ) knot0 (by decide +kernel) (by decide +kernel)
theorem knot2 : t6RationalSum 2 = (1/1 : ℚ) :=
  @certify_sum 1 1 (0/1 : ℚ) (1/1 : ℚ) (1/1 : ℚ) knot1 (by decide +kernel) (by decide +kernel)
theorem knot3 : t6RationalSum 3 = (1/1 : ℚ) :=
  @certify_sum 2 1 (1/1 : ℚ) (0/1 : ℚ) (1/1 : ℚ) knot2 (by decide +kernel) (by decide +kernel)
theorem knot4 : t6RationalSum 4 = (1/1 : ℚ) :=
  @certify_sum 3 1 (1/1 : ℚ) (0/1 : ℚ) (1/1 : ℚ) knot3 (by decide +kernel) (by decide +kernel)
theorem knot5 : t6RationalSum 5 = (1/1 : ℚ) :=
  @certify_sum 4 1 (1/1 : ℚ) (0/1 : ℚ) (1/1 : ℚ) knot4 (by decide +kernel) (by decide +kernel)
theorem knot6 : t6RationalSum 6 = (7/5 : ℚ) :=
  @certify_sum 5 1 (1/1 : ℚ) (2/5 : ℚ) (7/5 : ℚ) knot5 (by decide +kernel) (by decide +kernel)
theorem knot7 : t6RationalSum 7 = (7/5 : ℚ) :=
  @certify_sum 6 1 (7/5 : ℚ) (0/1 : ℚ) (7/5 : ℚ) knot6 (by decide +kernel) (by decide +kernel)
theorem knot8 : t6RationalSum 8 = (59/35 : ℚ) :=
  @certify_sum 7 1 (7/5 : ℚ) (2/7 : ℚ) (59/35 : ℚ) knot7 (by decide +kernel) (by decide +kernel)
theorem knot9 : t6RationalSum 9 = (59/35 : ℚ) :=
  @certify_sum 8 1 (59/35 : ℚ) (0/1 : ℚ) (59/35 : ℚ) knot8 (by decide +kernel) (by decide +kernel)
theorem knot10 : t6RationalSum 10 = (59/35 : ℚ) :=
  @certify_sum 9 1 (59/35 : ℚ) (0/1 : ℚ) (59/35 : ℚ) knot9 (by decide +kernel) (by decide +kernel)
theorem knot11 : t6RationalSum 11 = (59/35 : ℚ) :=
  @certify_sum 10 1 (59/35 : ℚ) (0/1 : ℚ) (59/35 : ℚ) knot10 (by decide +kernel) (by decide +kernel)
theorem knot12 : t6RationalSum 12 = (719/385 : ℚ) :=
  @certify_sum 11 1 (59/35 : ℚ) (2/11 : ℚ) (719/385 : ℚ) knot11 (by decide +kernel) (by decide +kernel)
theorem knot13 : t6RationalSum 13 = (719/385 : ℚ) :=
  @certify_sum 12 1 (719/385 : ℚ) (0/1 : ℚ) (719/385 : ℚ) knot12 (by decide +kernel) (by decide +kernel)
theorem knot14 : t6RationalSum 14 = (10117/5005 : ℚ) :=
  @certify_sum 13 1 (719/385 : ℚ) (2/13 : ℚ) (10117/5005 : ℚ) knot13 (by decide +kernel) (by decide +kernel)
theorem knot15 : t6RationalSum 15 = (10117/5005 : ℚ) :=
  @certify_sum 14 1 (10117/5005 : ℚ) (0/1 : ℚ) (10117/5005 : ℚ) knot14 (by decide +kernel) (by decide +kernel)
theorem knot16 : t6RationalSum 16 = (10117/5005 : ℚ) :=
  @certify_sum 15 1 (10117/5005 : ℚ) (0/1 : ℚ) (10117/5005 : ℚ) knot15 (by decide +kernel) (by decide +kernel)
theorem knot20 : t6RationalSum 20 = (3628151/1616615 : ℚ) :=
  @certify_sum 16 4 (10117/5005 : ℚ) (72/323 : ℚ) (3628151/1616615 : ℚ) knot16 (by decide +kernel) (by decide +kernel)
theorem knot24 : t6RationalSum 24 = (86680703/37182145 : ℚ) :=
  @certify_sum 20 4 (3628151/1616615 : ℚ) (2/23 : ℚ) (86680703/37182145 : ℚ) knot20 (by decide +kernel) (by decide +kernel)
theorem knot28 : t6RationalSum 28 = (455712802/185910725 : ℚ) :=
  @certify_sum 24 4 (86680703/37182145 : ℚ) (3/25 : ℚ) (455712802/185910725 : ℚ) knot24 (by decide +kernel) (by decide +kernel)
theorem knot32 : t6RationalSum 32 = (431995095998/167133741775 : ℚ) :=
  @certify_sum 28 4 (455712802/185910725 : ℚ) (120/899 : ℚ) (431995095998/167133741775 : ℚ) knot28 (by decide +kernel) (by decide +kernel)
theorem knot36 : t6RationalSum 36 = (64442299294/23876248825 : ℚ) :=
  @certify_sum 32 4 (431995095998/167133741775 : ℚ) (4/35 : ℚ) (64442299294/23876248825 : ℚ) knot32 (by decide +kernel) (by decide +kernel)
theorem knot40 : t6RationalSum 40 = (2432117571528/883421206525 : ℚ) :=
  @certify_sum 36 4 (64442299294/23876248825 : ℚ) (2/37 : ℚ) (2432117571528/883421206525 : ℚ) knot36 (by decide +kernel) (by decide +kernel)
theorem knot44 : t6RationalSum 44 = (4436238041300064/1557471587103575 : ℚ) :=
  @certify_sum 40 4 (2432117571528/883421206525 : ℚ) (168/1763 : ℚ) (4436238041300064/1557471587103575 : ℚ) knot40 (by decide +kernel) (by decide +kernel)
theorem knot48 : t6RationalSum 48 = (211618131115310158/73201164593868025 : ℚ) :=
  @certify_sum 44 4 (4436238041300064/1557471587103575 : ℚ) (2/47 : ℚ) (211618131115310158/73201164593868025 : ℚ) knot44 (by decide +kernel) (by decide +kernel)
theorem knot52 : t6RationalSum 52 = (10588891918431801817/3586857065099533225 : ℚ) :=
  @certify_sum 48 4 (211618131115310158/73201164593868025 : ℚ) (3/49 : ℚ) (10588891918431801817/3586857065099533225 : ℚ) knot48 (by decide +kernel) (by decide +kernel)
theorem knot56 : t6RationalSum 56 = (582210689403468218091/190103424450275260925 : ℚ) :=
  @certify_sum 52 4 (10588891918431801817/3586857065099533225 : ℚ) (322/2915 : ℚ) (582210689403468218091/190103424450275260925 : ℚ) knot52 (by decide +kernel) (by decide +kernel)
theorem knot60 : t6RationalSum 60 = (34730637523705175389219/11216102042566240394575 : ℚ) :=
  @certify_sum 56 4 (582210689403468218091/190103424450275260925 : ℚ) (2/59 : ℚ) (34730637523705175389219/11216102042566240394575 : ℚ) knot56 (by decide +kernel) (by decide +kernel)
theorem knot64 : t6RationalSum 64 = (2141001093031148179531509/684182224596540664069075 : ℚ) :=
  @certify_sum 60 4 (34730637523705175389219/11216102042566240394575 : ℚ) (2/61 : ℚ) (2141001093031148179531509/684182224596540664069075 : ℚ) knot60 (by decide +kernel) (by decide +kernel)
theorem cell1_2 : T6ErrorCell 1 2 0 1 2 := by
  unfold T6ErrorCell
  rw [knot1, knot2]
  decide +kernel
theorem cell2_3 : T6ErrorCell 2 3 1 2 2 := by
  unfold T6ErrorCell
  rw [knot2, knot3]
  decide +kernel
theorem cell3_4 : T6ErrorCell 3 4 2 2 2 := by
  unfold T6ErrorCell
  rw [knot3, knot4]
  decide +kernel
theorem cell4_5 : T6ErrorCell 4 5 2 3 2 := by
  unfold T6ErrorCell
  rw [knot4, knot5]
  decide +kernel
theorem cell5_6 : T6ErrorCell 5 6 3 3 2 := by
  unfold T6ErrorCell
  rw [knot5, knot6]
  decide +kernel
theorem cell6_7 : T6ErrorCell 6 7 3 3 2 := by
  unfold T6ErrorCell
  rw [knot6, knot7]
  decide +kernel
theorem cell7_8 : T6ErrorCell 7 8 3 3 2 := by
  unfold T6ErrorCell
  rw [knot7, knot8]
  decide +kernel
theorem cell8_9 : T6ErrorCell 8 9 3 4 2 := by
  unfold T6ErrorCell
  rw [knot8, knot9]
  decide +kernel
theorem cell9_10 : T6ErrorCell 9 10 4 4 2 := by
  unfold T6ErrorCell
  rw [knot9, knot10]
  decide +kernel
theorem cell10_11 : T6ErrorCell 10 11 4 4 2 := by
  unfold T6ErrorCell
  rw [knot10, knot11]
  decide +kernel
theorem cell11_12 : T6ErrorCell 11 12 4 4 2 := by
  unfold T6ErrorCell
  rw [knot11, knot12]
  decide +kernel
theorem cell12_13 : T6ErrorCell 12 13 4 4 2 := by
  unfold T6ErrorCell
  rw [knot12, knot13]
  decide +kernel
theorem cell13_14 : T6ErrorCell 13 14 4 4 2 := by
  unfold T6ErrorCell
  rw [knot13, knot14]
  decide +kernel
theorem cell14_15 : T6ErrorCell 14 15 4 4 2 := by
  unfold T6ErrorCell
  rw [knot14, knot15]
  decide +kernel
theorem cell15_16 : T6ErrorCell 15 16 4 4 2 := by
  unfold T6ErrorCell
  rw [knot15, knot16]
  decide +kernel
theorem cell16_20 : T6ErrorCell 16 20 4 5 3 := by
  unfold T6ErrorCell
  rw [knot16, knot20]
  decide +kernel
theorem cell20_24 : T6ErrorCell 20 24 5 5 3 := by
  unfold T6ErrorCell
  rw [knot20, knot24]
  decide +kernel
theorem cell24_28 : T6ErrorCell 24 28 5 5 3 := by
  unfold T6ErrorCell
  rw [knot24, knot28]
  decide +kernel
theorem cell28_32 : T6ErrorCell 28 32 5 5 3 := by
  unfold T6ErrorCell
  rw [knot28, knot32]
  decide +kernel
theorem cell32_36 : T6ErrorCell 32 36 5 6 3 := by
  unfold T6ErrorCell
  rw [knot32, knot36]
  decide +kernel
theorem cell36_40 : T6ErrorCell 36 40 6 6 3 := by
  unfold T6ErrorCell
  rw [knot36, knot40]
  decide +kernel
theorem cell40_44 : T6ErrorCell 40 44 6 6 3 := by
  unfold T6ErrorCell
  rw [knot40, knot44]
  decide +kernel
theorem cell44_48 : T6ErrorCell 44 48 6 6 3 := by
  unfold T6ErrorCell
  rw [knot44, knot48]
  decide +kernel
theorem cell48_52 : T6ErrorCell 48 52 6 6 3 := by
  unfold T6ErrorCell
  rw [knot48, knot52]
  decide +kernel
theorem cell52_56 : T6ErrorCell 52 56 6 6 3 := by
  unfold T6ErrorCell
  rw [knot52, knot56]
  decide +kernel
theorem cell56_60 : T6ErrorCell 56 60 6 6 3 := by
  unfold T6ErrorCell
  rw [knot56, knot60]
  decide +kernel
theorem cell60_64 : T6ErrorCell 60 64 6 6 3 := by
  unfold T6ErrorCell
  rw [knot60, knot64]
  decide +kernel
end Goldbach.CubicJ0Tail
