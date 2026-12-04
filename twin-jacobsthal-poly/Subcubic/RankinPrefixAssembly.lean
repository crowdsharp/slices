import Subcubic.RankinPrefixTable01
import Subcubic.RankinPrefixTable02
import Subcubic.RankinPrefixTable03
import Subcubic.RankinPrefixTable04
import Subcubic.RankinPrefixTable05
import Subcubic.RankinPrefixTable06
import Subcubic.RankinPrefixTable07
import Subcubic.RankinPrefixTable08
import Subcubic.RankinPrefixTable09
import Subcubic.RankinPrefixTable10

/-! Exact assembly of all checked odd-integer blocks below 100000. -/
namespace Subcubic.RankinPrefixFinite

theorem prefix_mass_bound : rankinPrefixBlock 3 49999 ≤ (65528347 : ℝ)/10000000 := by
  have h0 : rankinPrefixBlock 3 0 ≤ ((0 : ℕ) : ℝ)/10000000 := by simp [rankinPrefixBlock_zero]
  have h1 : rankinPrefixBlock 3 500 ≤ (33604119 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 0) (l := 500) (u := 0)
      (v := 33604119) h0 block_000
  have h2 : rankinPrefixBlock 3 1000 ≤ (37626972 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 500) (l := 500) (u := 33604119)
      (v := 4022853) h1 block_001
  have h3 : rankinPrefixBlock 3 1500 ≤ (40100637 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 1000) (l := 500) (u := 37626972)
      (v := 2473665) h2 block_002
  have h4 : rankinPrefixBlock 3 2000 ≤ (41860103 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 1500) (l := 500) (u := 40100637)
      (v := 1759466) h3 block_003
  have h5 : rankinPrefixBlock 3 2500 ≤ (43275707 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 2000) (l := 500) (u := 41860103)
      (v := 1415604) h4 block_004
  have h6 : rankinPrefixBlock 3 3000 ≤ (44438993 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 2500) (l := 500) (u := 43275707)
      (v := 1163286) h5 block_005
  have h7 : rankinPrefixBlock 3 3500 ≤ (45490712 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 3000) (l := 500) (u := 44438993)
      (v := 1051719) h6 block_006
  have h8 : rankinPrefixBlock 3 4000 ≤ (46332557 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 3500) (l := 500) (u := 45490712)
      (v := 841845) h7 block_007
  have h9 : rankinPrefixBlock 3 4500 ≤ (47130387 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 4000) (l := 500) (u := 46332557)
      (v := 797830) h8 block_008
  have h10 : rankinPrefixBlock 3 5000 ≤ (47861098 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 4500) (l := 500) (u := 47130387)
      (v := 730711) h9 block_009
  have h11 : rankinPrefixBlock 3 5500 ≤ (48505095 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 5000) (l := 500) (u := 47861098)
      (v := 643997) h10 block_010
  have h12 : rankinPrefixBlock 3 6000 ≤ (49086031 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 5500) (l := 500) (u := 48505095)
      (v := 580936) h11 block_011
  have h13 : rankinPrefixBlock 3 6500 ≤ (49666630 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 6000) (l := 500) (u := 49086031)
      (v := 580599) h12 block_012
  have h14 : rankinPrefixBlock 3 7000 ≤ (50182878 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 6500) (l := 500) (u := 49666630)
      (v := 516248) h13 block_013
  have h15 : rankinPrefixBlock 3 7500 ≤ (50660532 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 7000) (l := 500) (u := 50182878)
      (v := 477654) h14 block_014
  have h16 : rankinPrefixBlock 3 8000 ≤ (51145044 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 7500) (l := 500) (u := 50660532)
      (v := 484512) h15 block_015
  have h17 : rankinPrefixBlock 3 8500 ≤ (51555061 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 8000) (l := 500) (u := 51145044)
      (v := 410017) h16 block_016
  have h18 : rankinPrefixBlock 3 9000 ≤ (51974436 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 8500) (l := 500) (u := 51555061)
      (v := 419375) h17 block_017
  have h19 : rankinPrefixBlock 3 9500 ≤ (52341540 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 9000) (l := 500) (u := 51974436)
      (v := 367104) h18 block_018
  have h20 : rankinPrefixBlock 3 10000 ≤ (52722359 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 9500) (l := 500) (u := 52341540)
      (v := 380819) h19 block_019
  have h21 : rankinPrefixBlock 3 10500 ≤ (53074338 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 10000) (l := 500) (u := 52722359)
      (v := 351979) h20 block_020
  have h22 : rankinPrefixBlock 3 11000 ≤ (53426806 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 10500) (l := 500) (u := 53074338)
      (v := 352468) h21 block_021
  have h23 : rankinPrefixBlock 3 11500 ≤ (53756945 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 11000) (l := 500) (u := 53426806)
      (v := 330139) h22 block_022
  have h24 : rankinPrefixBlock 3 12000 ≤ (54091514 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 11500) (l := 500) (u := 53756945)
      (v := 334569) h23 block_023
  have h25 : rankinPrefixBlock 3 12500 ≤ (54378262 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 12000) (l := 500) (u := 54091514)
      (v := 286748) h24 block_024
  have h26 : rankinPrefixBlock 3 13000 ≤ (54670641 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 12500) (l := 500) (u := 54378262)
      (v := 292379) h25 block_025
  have h27 : rankinPrefixBlock 3 13500 ≤ (54962848 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 13000) (l := 500) (u := 54670641)
      (v := 292207) h26 block_026
  have h28 : rankinPrefixBlock 3 14000 ≤ (55229520 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 13500) (l := 500) (u := 54962848)
      (v := 266672) h27 block_027
  have h29 : rankinPrefixBlock 3 14500 ≤ (55494292 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 14000) (l := 500) (u := 55229520)
      (v := 264772) h28 block_028
  have h30 : rankinPrefixBlock 3 15000 ≤ (55738845 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 14500) (l := 500) (u := 55494292)
      (v := 244553) h29 block_029
  have h31 : rankinPrefixBlock 3 15500 ≤ (55984567 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 15000) (l := 500) (u := 55738845)
      (v := 245722) h30 block_030
  have h32 : rankinPrefixBlock 3 16000 ≤ (56216658 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 15500) (l := 500) (u := 55984567)
      (v := 232091) h31 block_031
  have h33 : rankinPrefixBlock 3 16500 ≤ (56477271 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 16000) (l := 500) (u := 56216658)
      (v := 260613) h32 block_032
  have h34 : rankinPrefixBlock 3 17000 ≤ (56717184 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 16500) (l := 500) (u := 56477271)
      (v := 239913) h33 block_033
  have h35 : rankinPrefixBlock 3 17500 ≤ (56937463 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 17000) (l := 500) (u := 56717184)
      (v := 220279) h34 block_034
  have h36 : rankinPrefixBlock 3 18000 ≤ (57148192 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 17500) (l := 500) (u := 56937463)
      (v := 210729) h35 block_035
  have h37 : rankinPrefixBlock 3 18500 ≤ (57369874 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 18000) (l := 500) (u := 57148192)
      (v := 221682) h36 block_036
  have h38 : rankinPrefixBlock 3 19000 ≤ (57575943 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 18500) (l := 500) (u := 57369874)
      (v := 206069) h37 block_037
  have h39 : rankinPrefixBlock 3 19500 ≤ (57769034 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 19000) (l := 500) (u := 57575943)
      (v := 193091) h38 block_038
  have h40 : rankinPrefixBlock 3 20000 ≤ (57970935 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 19500) (l := 500) (u := 57769034)
      (v := 201901) h39 block_039
  have h41 : rankinPrefixBlock 3 20500 ≤ (58152312 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 20000) (l := 500) (u := 57970935)
      (v := 181377) h40 block_040
  have h42 : rankinPrefixBlock 3 21000 ≤ (58356463 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 20500) (l := 500) (u := 58152312)
      (v := 204151) h41 block_041
  have h43 : rankinPrefixBlock 3 21500 ≤ (58558777 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 21000) (l := 500) (u := 58356463)
      (v := 202314) h42 block_042
  have h44 : rankinPrefixBlock 3 22000 ≤ (58724198 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 21500) (l := 500) (u := 58558777)
      (v := 165421) h43 block_043
  have h45 : rankinPrefixBlock 3 22500 ≤ (58907730 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 22000) (l := 500) (u := 58724198)
      (v := 183532) h44 block_044
  have h46 : rankinPrefixBlock 3 23000 ≤ (59069219 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 22500) (l := 500) (u := 58907730)
      (v := 161489) h45 block_045
  have h47 : rankinPrefixBlock 3 23500 ≤ (59235346 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 23000) (l := 500) (u := 59069219)
      (v := 166127) h46 block_046
  have h48 : rankinPrefixBlock 3 24000 ≤ (59407687 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 23500) (l := 500) (u := 59235346)
      (v := 172341) h47 block_047
  have h49 : rankinPrefixBlock 3 24500 ≤ (59566482 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 24000) (l := 500) (u := 59407687)
      (v := 158795) h48 block_048
  have h50 : rankinPrefixBlock 3 25000 ≤ (59738569 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 24500) (l := 500) (u := 59566482)
      (v := 172087) h49 block_049
  have h51 : rankinPrefixBlock 3 25500 ≤ (59894098 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 25000) (l := 500) (u := 59738569)
      (v := 155529) h50 block_050
  have h52 : rankinPrefixBlock 3 26000 ≤ (60057344 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 25500) (l := 500) (u := 59894098)
      (v := 163246) h51 block_051
  have h53 : rankinPrefixBlock 3 26500 ≤ (60206387 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 26000) (l := 500) (u := 60057344)
      (v := 149043) h52 block_052
  have h54 : rankinPrefixBlock 3 27000 ≤ (60359810 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 26500) (l := 500) (u := 60206387)
      (v := 153423) h53 block_053
  have h55 : rankinPrefixBlock 3 27500 ≤ (60506095 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 27000) (l := 500) (u := 60359810)
      (v := 146285) h54 block_054
  have h56 : rankinPrefixBlock 3 28000 ≤ (60653439 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 27500) (l := 500) (u := 60506095)
      (v := 147344) h55 block_055
  have h57 : rankinPrefixBlock 3 28500 ≤ (60809737 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 28000) (l := 500) (u := 60653439)
      (v := 156298) h56 block_056
  have h58 : rankinPrefixBlock 3 29000 ≤ (60951460 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 28500) (l := 500) (u := 60809737)
      (v := 141723) h57 block_057
  have h59 : rankinPrefixBlock 3 29500 ≤ (61089749 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 29000) (l := 500) (u := 60951460)
      (v := 138289) h58 block_058
  have h60 : rankinPrefixBlock 3 30000 ≤ (61232273 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 29500) (l := 500) (u := 61089749)
      (v := 142524) h59 block_059
  have h61 : rankinPrefixBlock 3 30500 ≤ (61365355 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 30000) (l := 500) (u := 61232273)
      (v := 133082) h60 block_060
  have h62 : rankinPrefixBlock 3 31000 ≤ (61492254 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 30500) (l := 500) (u := 61365355)
      (v := 126899) h61 block_061
  have h63 : rankinPrefixBlock 3 31500 ≤ (61620460 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 31000) (l := 500) (u := 61492254)
      (v := 128206) h62 block_062
  have h64 : rankinPrefixBlock 3 32000 ≤ (61754226 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 31500) (l := 500) (u := 61620460)
      (v := 133766) h63 block_063
  have h65 : rankinPrefixBlock 3 32500 ≤ (61867888 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 32000) (l := 500) (u := 61754226)
      (v := 113662) h64 block_064
  have h66 : rankinPrefixBlock 3 33000 ≤ (62005423 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 32500) (l := 500) (u := 61867888)
      (v := 137535) h65 block_065
  have h67 : rankinPrefixBlock 3 33500 ≤ (62121855 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 33000) (l := 500) (u := 62005423)
      (v := 116432) h66 block_066
  have h68 : rankinPrefixBlock 3 34000 ≤ (62257475 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 33500) (l := 500) (u := 62121855)
      (v := 135620) h67 block_067
  have h69 : rankinPrefixBlock 3 34500 ≤ (62367113 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 34000) (l := 500) (u := 62257475)
      (v := 109638) h68 block_068
  have h70 : rankinPrefixBlock 3 35000 ≤ (62475525 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 34500) (l := 500) (u := 62367113)
      (v := 108412) h69 block_069
  have h71 : rankinPrefixBlock 3 35500 ≤ (62603867 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 35000) (l := 500) (u := 62475525)
      (v := 128342) h70 block_070
  have h72 : rankinPrefixBlock 3 36000 ≤ (62728136 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 35500) (l := 500) (u := 62603867)
      (v := 124269) h71 block_071
  have h73 : rankinPrefixBlock 3 36500 ≤ (62844570 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 36000) (l := 500) (u := 62728136)
      (v := 116434) h72 block_072
  have h74 : rankinPrefixBlock 3 37000 ≤ (62950784 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 36500) (l := 500) (u := 62844570)
      (v := 106214) h73 block_073
  have h75 : rankinPrefixBlock 3 37500 ≤ (63067278 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 37000) (l := 500) (u := 62950784)
      (v := 116494) h74 block_074
  have h76 : rankinPrefixBlock 3 38000 ≤ (63182508 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 37500) (l := 500) (u := 63067278)
      (v := 115230) h75 block_075
  have h77 : rankinPrefixBlock 3 38500 ≤ (63284142 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 38000) (l := 500) (u := 63182508)
      (v := 101634) h76 block_076
  have h78 : rankinPrefixBlock 3 39000 ≤ (63400684 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 38500) (l := 500) (u := 63284142)
      (v := 116542) h77 block_077
  have h79 : rankinPrefixBlock 3 39500 ≤ (63502671 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 39000) (l := 500) (u := 63400684)
      (v := 101987) h78 block_078
  have h80 : rankinPrefixBlock 3 40000 ≤ (63612023 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 39500) (l := 500) (u := 63502671)
      (v := 109352) h79 block_079
  have h81 : rankinPrefixBlock 3 40500 ≤ (63717913 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 40000) (l := 500) (u := 63612023)
      (v := 105890) h80 block_080
  have h82 : rankinPrefixBlock 3 41000 ≤ (63825158 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 40500) (l := 500) (u := 63717913)
      (v := 107245) h81 block_081
  have h83 : rankinPrefixBlock 3 41500 ≤ (63929041 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 41000) (l := 500) (u := 63825158)
      (v := 103883) h82 block_082
  have h84 : rankinPrefixBlock 3 42000 ≤ (64026133 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 41500) (l := 500) (u := 63929041)
      (v := 97092) h83 block_083
  have h85 : rankinPrefixBlock 3 42500 ≤ (64125742 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 42000) (l := 500) (u := 64026133)
      (v := 99609) h84 block_084
  have h86 : rankinPrefixBlock 3 43000 ≤ (64222157 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 42500) (l := 500) (u := 64125742)
      (v := 96415) h85 block_085
  have h87 : rankinPrefixBlock 3 43500 ≤ (64321054 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 43000) (l := 500) (u := 64222157)
      (v := 98897) h86 block_086
  have h88 : rankinPrefixBlock 3 44000 ≤ (64425683 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 43500) (l := 500) (u := 64321054)
      (v := 104629) h87 block_087
  have h89 : rankinPrefixBlock 3 44500 ≤ (64508386 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 44000) (l := 500) (u := 64425683)
      (v := 82703) h88 block_088
  have h90 : rankinPrefixBlock 3 45000 ≤ (64612253 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 44500) (l := 500) (u := 64508386)
      (v := 103867) h89 block_089
  have h91 : rankinPrefixBlock 3 45500 ≤ (64707637 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 45000) (l := 500) (u := 64612253)
      (v := 95384) h90 block_090
  have h92 : rankinPrefixBlock 3 46000 ≤ (64798946 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 45500) (l := 500) (u := 64707637)
      (v := 91309) h91 block_091
  have h93 : rankinPrefixBlock 3 46500 ≤ (64903285 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 46000) (l := 500) (u := 64798946)
      (v := 104339) h92 block_092
  have h94 : rankinPrefixBlock 3 47000 ≤ (64993021 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 46500) (l := 500) (u := 64903285)
      (v := 89736) h93 block_093
  have h95 : rankinPrefixBlock 3 47500 ≤ (65084086 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 47000) (l := 500) (u := 64993021)
      (v := 91065) h94 block_094
  have h96 : rankinPrefixBlock 3 48000 ≤ (65183738 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 47500) (l := 500) (u := 65084086)
      (v := 99652) h95 block_095
  have h97 : rankinPrefixBlock 3 48500 ≤ (65270190 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 48000) (l := 500) (u := 65183738)
      (v := 86452) h96 block_096
  have h98 : rankinPrefixBlock 3 49000 ≤ (65352878 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 48500) (l := 500) (u := 65270190)
      (v := 82688) h97 block_097
  have h99 : rankinPrefixBlock 3 49500 ≤ (65440954 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 49000) (l := 500) (u := 65352878)
      (v := 88076) h98 block_098
  have h100 : rankinPrefixBlock 3 49999 ≤ (65528347 : ℝ)/10000000 :=
    rankinPrefixBlock_bound_add (S := 10000000) (a := 3)
      (k := 49500) (l := 499) (u := 65440954)
      (v := 87393) h99 block_099
  exact h100

end Subcubic.RankinPrefixFinite
