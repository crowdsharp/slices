import Goldbach.T6Knots114Part15

namespace Goldbach.CubicJ0Tail
open TwinJacobsthal
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def coreCells : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1,2,0,1,2),
   (2,3,1,2,2),
   (3,4,2,2,2),
   (4,5,2,3,2),
   (5,6,3,3,2),
   (6,7,3,3,2),
   (7,8,3,3,2),
   (8,9,3,4,2),
   (9,10,4,4,2),
   (10,11,4,4,2),
   (11,12,4,4,2),
   (12,13,4,4,2),
   (13,14,4,4,2),
   (14,15,4,4,2),
   (15,16,4,4,2),
   (16,20,4,5,3),
   (20,24,5,5,3),
   (24,28,5,5,3),
   (28,32,5,5,3),
   (32,36,5,6,3),
   (36,40,6,6,3),
   (40,44,6,6,3),
   (44,48,6,6,3),
   (48,52,6,6,3),
   (52,56,6,6,3),
   (56,60,6,6,3),
   (60,64,6,6,3),
   (64,80,6,7,3),
   (80,96,7,7,4),
   (96,112,7,7,4),
   (112,128,7,7,4),
   (128,144,7,8,4),
   (144,160,8,8,4),
   (160,176,8,8,4),
   (176,192,8,8,4),
   (192,208,8,8,4),
   (208,224,8,8,4),
   (224,240,8,8,4),
   (240,256,8,8,4),
   (256,320,8,9,5),
   (320,384,9,9,5),
   (384,448,9,9,5),
   (448,512,9,9,5),
   (512,576,9,10,5),
   (576,640,10,10,6),
   (640,704,10,10,6),
   (704,768,10,10,6),
   (768,832,10,10,6),
   (832,896,10,10,6),
   (896,960,10,10,6),
   (960,1024,10,10,6)]

theorem cells_checked : ∀ c ∈ coreCells, T6ErrorCell c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 := by
  intro c hc
  simp only [coreCells,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell1_2
  · exact cell2_3
  · exact cell3_4
  · exact cell4_5
  · exact cell5_6
  · exact cell6_7
  · exact cell7_8
  · exact cell8_9
  · exact cell9_10
  · exact cell10_11
  · exact cell11_12
  · exact cell12_13
  · exact cell13_14
  · exact cell14_15
  · exact cell15_16
  · exact cell16_20
  · exact cell20_24
  · exact cell24_28
  · exact cell28_32
  · exact cell32_36
  · exact cell36_40
  · exact cell40_44
  · exact cell44_48
  · exact cell48_52
  · exact cell52_56
  · exact cell56_60
  · exact cell60_64
  · exact cell64_80
  · exact cell80_96
  · exact cell96_112
  · exact cell112_128
  · exact cell128_144
  · exact cell144_160
  · exact cell160_176
  · exact cell176_192
  · exact cell192_208
  · exact cell208_224
  · exact cell224_240
  · exact cell240_256
  · exact cell256_320
  · exact cell320_384
  · exact cell384_448
  · exact cell448_512
  · exact cell512_576
  · exact cell576_640
  · exact cell640_704
  · exact cell704_768
  · exact cell768_832
  · exact cell832_896
  · exact cell896_960
  · exact cell960_1024
theorem cells_cover : ∀ n ∈ Finset.range 1024, 1≤n → ∃ c ∈ coreCells, c.1≤n ∧ n+1≤c.2.1 := by
  intro n hn h1
  have htop := Finset.mem_range.mp hn
  by_cases h2 : n < 2
  · exact ⟨(1,2,0,1,2), by decide +kernel, h1, Nat.succ_le_of_lt h2⟩
  by_cases h3 : n < 3
  · exact ⟨(2,3,1,2,2), by decide +kernel, Nat.le_of_not_gt h2, Nat.succ_le_of_lt h3⟩
  by_cases h4 : n < 4
  · exact ⟨(3,4,2,2,2), by decide +kernel, Nat.le_of_not_gt h3, Nat.succ_le_of_lt h4⟩
  by_cases h5 : n < 5
  · exact ⟨(4,5,2,3,2), by decide +kernel, Nat.le_of_not_gt h4, Nat.succ_le_of_lt h5⟩
  by_cases h6 : n < 6
  · exact ⟨(5,6,3,3,2), by decide +kernel, Nat.le_of_not_gt h5, Nat.succ_le_of_lt h6⟩
  by_cases h7 : n < 7
  · exact ⟨(6,7,3,3,2), by decide +kernel, Nat.le_of_not_gt h6, Nat.succ_le_of_lt h7⟩
  by_cases h8 : n < 8
  · exact ⟨(7,8,3,3,2), by decide +kernel, Nat.le_of_not_gt h7, Nat.succ_le_of_lt h8⟩
  by_cases h9 : n < 9
  · exact ⟨(8,9,3,4,2), by decide +kernel, Nat.le_of_not_gt h8, Nat.succ_le_of_lt h9⟩
  by_cases h10 : n < 10
  · exact ⟨(9,10,4,4,2), by decide +kernel, Nat.le_of_not_gt h9, Nat.succ_le_of_lt h10⟩
  by_cases h11 : n < 11
  · exact ⟨(10,11,4,4,2), by decide +kernel, Nat.le_of_not_gt h10, Nat.succ_le_of_lt h11⟩
  by_cases h12 : n < 12
  · exact ⟨(11,12,4,4,2), by decide +kernel, Nat.le_of_not_gt h11, Nat.succ_le_of_lt h12⟩
  by_cases h13 : n < 13
  · exact ⟨(12,13,4,4,2), by decide +kernel, Nat.le_of_not_gt h12, Nat.succ_le_of_lt h13⟩
  by_cases h14 : n < 14
  · exact ⟨(13,14,4,4,2), by decide +kernel, Nat.le_of_not_gt h13, Nat.succ_le_of_lt h14⟩
  by_cases h15 : n < 15
  · exact ⟨(14,15,4,4,2), by decide +kernel, Nat.le_of_not_gt h14, Nat.succ_le_of_lt h15⟩
  by_cases h16 : n < 16
  · exact ⟨(15,16,4,4,2), by decide +kernel, Nat.le_of_not_gt h15, Nat.succ_le_of_lt h16⟩
  by_cases h20 : n < 20
  · exact ⟨(16,20,4,5,3), by decide +kernel, Nat.le_of_not_gt h16, Nat.succ_le_of_lt h20⟩
  by_cases h24 : n < 24
  · exact ⟨(20,24,5,5,3), by decide +kernel, Nat.le_of_not_gt h20, Nat.succ_le_of_lt h24⟩
  by_cases h28 : n < 28
  · exact ⟨(24,28,5,5,3), by decide +kernel, Nat.le_of_not_gt h24, Nat.succ_le_of_lt h28⟩
  by_cases h32 : n < 32
  · exact ⟨(28,32,5,5,3), by decide +kernel, Nat.le_of_not_gt h28, Nat.succ_le_of_lt h32⟩
  by_cases h36 : n < 36
  · exact ⟨(32,36,5,6,3), by decide +kernel, Nat.le_of_not_gt h32, Nat.succ_le_of_lt h36⟩
  by_cases h40 : n < 40
  · exact ⟨(36,40,6,6,3), by decide +kernel, Nat.le_of_not_gt h36, Nat.succ_le_of_lt h40⟩
  by_cases h44 : n < 44
  · exact ⟨(40,44,6,6,3), by decide +kernel, Nat.le_of_not_gt h40, Nat.succ_le_of_lt h44⟩
  by_cases h48 : n < 48
  · exact ⟨(44,48,6,6,3), by decide +kernel, Nat.le_of_not_gt h44, Nat.succ_le_of_lt h48⟩
  by_cases h52 : n < 52
  · exact ⟨(48,52,6,6,3), by decide +kernel, Nat.le_of_not_gt h48, Nat.succ_le_of_lt h52⟩
  by_cases h56 : n < 56
  · exact ⟨(52,56,6,6,3), by decide +kernel, Nat.le_of_not_gt h52, Nat.succ_le_of_lt h56⟩
  by_cases h60 : n < 60
  · exact ⟨(56,60,6,6,3), by decide +kernel, Nat.le_of_not_gt h56, Nat.succ_le_of_lt h60⟩
  by_cases h64 : n < 64
  · exact ⟨(60,64,6,6,3), by decide +kernel, Nat.le_of_not_gt h60, Nat.succ_le_of_lt h64⟩
  by_cases h80 : n < 80
  · exact ⟨(64,80,6,7,3), by decide +kernel, Nat.le_of_not_gt h64, Nat.succ_le_of_lt h80⟩
  by_cases h96 : n < 96
  · exact ⟨(80,96,7,7,4), by decide +kernel, Nat.le_of_not_gt h80, Nat.succ_le_of_lt h96⟩
  by_cases h112 : n < 112
  · exact ⟨(96,112,7,7,4), by decide +kernel, Nat.le_of_not_gt h96, Nat.succ_le_of_lt h112⟩
  by_cases h128 : n < 128
  · exact ⟨(112,128,7,7,4), by decide +kernel, Nat.le_of_not_gt h112, Nat.succ_le_of_lt h128⟩
  by_cases h144 : n < 144
  · exact ⟨(128,144,7,8,4), by decide +kernel, Nat.le_of_not_gt h128, Nat.succ_le_of_lt h144⟩
  by_cases h160 : n < 160
  · exact ⟨(144,160,8,8,4), by decide +kernel, Nat.le_of_not_gt h144, Nat.succ_le_of_lt h160⟩
  by_cases h176 : n < 176
  · exact ⟨(160,176,8,8,4), by decide +kernel, Nat.le_of_not_gt h160, Nat.succ_le_of_lt h176⟩
  by_cases h192 : n < 192
  · exact ⟨(176,192,8,8,4), by decide +kernel, Nat.le_of_not_gt h176, Nat.succ_le_of_lt h192⟩
  by_cases h208 : n < 208
  · exact ⟨(192,208,8,8,4), by decide +kernel, Nat.le_of_not_gt h192, Nat.succ_le_of_lt h208⟩
  by_cases h224 : n < 224
  · exact ⟨(208,224,8,8,4), by decide +kernel, Nat.le_of_not_gt h208, Nat.succ_le_of_lt h224⟩
  by_cases h240 : n < 240
  · exact ⟨(224,240,8,8,4), by decide +kernel, Nat.le_of_not_gt h224, Nat.succ_le_of_lt h240⟩
  by_cases h256 : n < 256
  · exact ⟨(240,256,8,8,4), by decide +kernel, Nat.le_of_not_gt h240, Nat.succ_le_of_lt h256⟩
  by_cases h320 : n < 320
  · exact ⟨(256,320,8,9,5), by decide +kernel, Nat.le_of_not_gt h256, Nat.succ_le_of_lt h320⟩
  by_cases h384 : n < 384
  · exact ⟨(320,384,9,9,5), by decide +kernel, Nat.le_of_not_gt h320, Nat.succ_le_of_lt h384⟩
  by_cases h448 : n < 448
  · exact ⟨(384,448,9,9,5), by decide +kernel, Nat.le_of_not_gt h384, Nat.succ_le_of_lt h448⟩
  by_cases h512 : n < 512
  · exact ⟨(448,512,9,9,5), by decide +kernel, Nat.le_of_not_gt h448, Nat.succ_le_of_lt h512⟩
  by_cases h576 : n < 576
  · exact ⟨(512,576,9,10,5), by decide +kernel, Nat.le_of_not_gt h512, Nat.succ_le_of_lt h576⟩
  by_cases h640 : n < 640
  · exact ⟨(576,640,10,10,6), by decide +kernel, Nat.le_of_not_gt h576, Nat.succ_le_of_lt h640⟩
  by_cases h704 : n < 704
  · exact ⟨(640,704,10,10,6), by decide +kernel, Nat.le_of_not_gt h640, Nat.succ_le_of_lt h704⟩
  by_cases h768 : n < 768
  · exact ⟨(704,768,10,10,6), by decide +kernel, Nat.le_of_not_gt h704, Nat.succ_le_of_lt h768⟩
  by_cases h832 : n < 832
  · exact ⟨(768,832,10,10,6), by decide +kernel, Nat.le_of_not_gt h768, Nat.succ_le_of_lt h832⟩
  by_cases h896 : n < 896
  · exact ⟨(832,896,10,10,6), by decide +kernel, Nat.le_of_not_gt h832, Nat.succ_le_of_lt h896⟩
  by_cases h960 : n < 960
  · exact ⟨(896,960,10,10,6), by decide +kernel, Nat.le_of_not_gt h896, Nat.succ_le_of_lt h960⟩
  by_cases h1024 : n < 1024
  · exact ⟨(960,1024,10,10,6), by decide +kernel, Nat.le_of_not_gt h960, Nat.succ_le_of_lt h1024⟩
  exact (h1024 htop).elim
end Goldbach.CubicJ0Tail
