import Subcubic.RankinEndpointCertificate
import Subcubic.RankinEndpointLogs

set_option maxRecDepth 200000
set_option maxHeartbeats 6000000
namespace Subcubic

theorem rankin_endpoint_06_sum : rankinCellSum (575646273/50000000) (166634477/3000000000) 60 ≤ ((35759447719/10000000000) : ℝ) := by
  have h0 : rankinCellSum (575646273/50000000) (166634477/3000000000) 0 ≤ ((0 : ℕ) : ℝ)/10^10 := by simp [rankinCellSum]
  have h1 : rankinCellSum (575646273/50000000) (166634477/3000000000) 1 ≤ ((485503354 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 0) (v := 485503354) h0 (by decide +kernel)
  have h2 : rankinCellSum (575646273/50000000) (166634477/3000000000) 2 ≤ ((974084346 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 485503354) (v := 488580992) h1 (by decide +kernel)
  have h3 : rankinCellSum (575646273/50000000) (166634477/3000000000) 3 ≤ ((1465773711 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 974084346) (v := 491689365) h2 (by decide +kernel)
  have h4 : rankinCellSum (575646273/50000000) (166634477/3000000000) 4 ≤ ((1960602417 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1465773711) (v := 494828706) h3 (by decide +kernel)
  have h5 : rankinCellSum (575646273/50000000) (166634477/3000000000) 5 ≤ ((2458601665 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1960602417) (v := 497999248) h4 (by decide +kernel)
  have h6 : rankinCellSum (575646273/50000000) (166634477/3000000000) 6 ≤ ((2959802892 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2458601665) (v := 501201227) h5 (by decide +kernel)
  have h7 : rankinCellSum (575646273/50000000) (166634477/3000000000) 7 ≤ ((3464237777 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2959802892) (v := 504434885) h6 (by decide +kernel)
  have h8 : rankinCellSum (575646273/50000000) (166634477/3000000000) 8 ≤ ((3971938240 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3464237777) (v := 507700463) h7 (by decide +kernel)
  have h9 : rankinCellSum (575646273/50000000) (166634477/3000000000) 9 ≤ ((4482936448 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3971938240) (v := 510998208) h8 (by decide +kernel)
  have h10 : rankinCellSum (575646273/50000000) (166634477/3000000000) 10 ≤ ((4997264818 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4482936448) (v := 514328370) h9 (by decide +kernel)
  have h11 : rankinCellSum (575646273/50000000) (166634477/3000000000) 11 ≤ ((5514956018 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4997264818) (v := 517691200) h10 (by decide +kernel)
  have h12 : rankinCellSum (575646273/50000000) (166634477/3000000000) 12 ≤ ((6036042974 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5514956018) (v := 521086956) h11 (by decide +kernel)
  have h13 : rankinCellSum (575646273/50000000) (166634477/3000000000) 13 ≤ ((6560558868 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6036042974) (v := 524515894) h12 (by decide +kernel)
  have h14 : rankinCellSum (575646273/50000000) (166634477/3000000000) 14 ≤ ((7088537146 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6560558868) (v := 527978278) h13 (by decide +kernel)
  have h15 : rankinCellSum (575646273/50000000) (166634477/3000000000) 15 ≤ ((7620011518 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7088537146) (v := 531474372) h14 (by decide +kernel)
  have h16 : rankinCellSum (575646273/50000000) (166634477/3000000000) 16 ≤ ((8155015963 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7620011518) (v := 535004445) h15 (by decide +kernel)
  have h17 : rankinCellSum (575646273/50000000) (166634477/3000000000) 17 ≤ ((8693584732 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8155015963) (v := 538568769) h16 (by decide +kernel)
  have h18 : rankinCellSum (575646273/50000000) (166634477/3000000000) 18 ≤ ((9235752350 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8693584732) (v := 542167618) h17 (by decide +kernel)
  have h19 : rankinCellSum (575646273/50000000) (166634477/3000000000) 19 ≤ ((9781553620 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 9235752350) (v := 545801270) h18 (by decide +kernel)
  have h20 : rankinCellSum (575646273/50000000) (166634477/3000000000) 20 ≤ ((10331023628 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 9781553620) (v := 549470008) h19 (by decide +kernel)
  have h21 : rankinCellSum (575646273/50000000) (166634477/3000000000) 21 ≤ ((10884197743 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 10331023628) (v := 553174115) h20 (by decide +kernel)
  have h22 : rankinCellSum (575646273/50000000) (166634477/3000000000) 22 ≤ ((11441111623 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 10884197743) (v := 556913880) h21 (by decide +kernel)
  have h23 : rankinCellSum (575646273/50000000) (166634477/3000000000) 23 ≤ ((12001801218 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 11441111623) (v := 560689595) h22 (by decide +kernel)
  have h24 : rankinCellSum (575646273/50000000) (166634477/3000000000) 24 ≤ ((12566302771 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 12001801218) (v := 564501553) h23 (by decide +kernel)
  have h25 : rankinCellSum (575646273/50000000) (166634477/3000000000) 25 ≤ ((13134652825 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 12566302771) (v := 568350054) h24 (by decide +kernel)
  have h26 : rankinCellSum (575646273/50000000) (166634477/3000000000) 26 ≤ ((13706888224 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 13134652825) (v := 572235399) h25 (by decide +kernel)
  have h27 : rankinCellSum (575646273/50000000) (166634477/3000000000) 27 ≤ ((14283046117 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 13706888224) (v := 576157893) h26 (by decide +kernel)
  have h28 : rankinCellSum (575646273/50000000) (166634477/3000000000) 28 ≤ ((14863163961 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 14283046117) (v := 580117844) h27 (by decide +kernel)
  have h29 : rankinCellSum (575646273/50000000) (166634477/3000000000) 29 ≤ ((15447279525 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 14863163961) (v := 584115564) h28 (by decide +kernel)
  have h30 : rankinCellSum (575646273/50000000) (166634477/3000000000) 30 ≤ ((16035430895 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 15447279525) (v := 588151370) h29 (by decide +kernel)
  have h31 : rankinCellSum (575646273/50000000) (166634477/3000000000) 31 ≤ ((16627656474 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 16035430895) (v := 592225579) h30 (by decide +kernel)
  have h32 : rankinCellSum (575646273/50000000) (166634477/3000000000) 32 ≤ ((17223994988 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 16627656474) (v := 596338514) h31 (by decide +kernel)
  have h33 : rankinCellSum (575646273/50000000) (166634477/3000000000) 33 ≤ ((17824485490 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 17223994988) (v := 600490502) h32 (by decide +kernel)
  have h34 : rankinCellSum (575646273/50000000) (166634477/3000000000) 34 ≤ ((18429167363 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 17824485490) (v := 604681873) h33 (by decide +kernel)
  have h35 : rankinCellSum (575646273/50000000) (166634477/3000000000) 35 ≤ ((19038080322 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 18429167363) (v := 608912959) h34 (by decide +kernel)
  have h36 : rankinCellSum (575646273/50000000) (166634477/3000000000) 36 ≤ ((19651264419 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 19038080322) (v := 613184097) h35 (by decide +kernel)
  have h37 : rankinCellSum (575646273/50000000) (166634477/3000000000) 37 ≤ ((20268760048 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 19651264419) (v := 617495629) h36 (by decide +kernel)
  have h38 : rankinCellSum (575646273/50000000) (166634477/3000000000) 38 ≤ ((20890607946 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 20268760048) (v := 621847898) h37 (by decide +kernel)
  have h39 : rankinCellSum (575646273/50000000) (166634477/3000000000) 39 ≤ ((21516849199 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 20890607946) (v := 626241253) h38 (by decide +kernel)
  have h40 : rankinCellSum (575646273/50000000) (166634477/3000000000) 40 ≤ ((22147525245 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 21516849199) (v := 630676046) h39 (by decide +kernel)
  have h41 : rankinCellSum (575646273/50000000) (166634477/3000000000) 41 ≤ ((22782677877 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 22147525245) (v := 635152632) h40 (by decide +kernel)
  have h42 : rankinCellSum (575646273/50000000) (166634477/3000000000) 42 ≤ ((23422349247 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 22782677877) (v := 639671370) h41 (by decide +kernel)
  have h43 : rankinCellSum (575646273/50000000) (166634477/3000000000) 43 ≤ ((24066581872 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 23422349247) (v := 644232625) h42 (by decide +kernel)
  have h44 : rankinCellSum (575646273/50000000) (166634477/3000000000) 44 ≤ ((24715418635 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 24066581872) (v := 648836763) h43 (by decide +kernel)
  have h45 : rankinCellSum (575646273/50000000) (166634477/3000000000) 45 ≤ ((25368902791 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 24715418635) (v := 653484156) h44 (by decide +kernel)
  have h46 : rankinCellSum (575646273/50000000) (166634477/3000000000) 46 ≤ ((26027077969 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 25368902791) (v := 658175178) h45 (by decide +kernel)
  have h47 : rankinCellSum (575646273/50000000) (166634477/3000000000) 47 ≤ ((26689988178 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 26027077969) (v := 662910209) h46 (by decide +kernel)
  have h48 : rankinCellSum (575646273/50000000) (166634477/3000000000) 48 ≤ ((27357677810 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 26689988178) (v := 667689632) h47 (by decide +kernel)
  have h49 : rankinCellSum (575646273/50000000) (166634477/3000000000) 49 ≤ ((28030191643 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 27357677810) (v := 672513833) h48 (by decide +kernel)
  have h50 : rankinCellSum (575646273/50000000) (166634477/3000000000) 50 ≤ ((28707574848 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 28030191643) (v := 677383205) h49 (by decide +kernel)
  have h51 : rankinCellSum (575646273/50000000) (166634477/3000000000) 51 ≤ ((29389872989 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 28707574848) (v := 682298141) h50 (by decide +kernel)
  have h52 : rankinCellSum (575646273/50000000) (166634477/3000000000) 52 ≤ ((30077132032 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 29389872989) (v := 687259043) h51 (by decide +kernel)
  have h53 : rankinCellSum (575646273/50000000) (166634477/3000000000) 53 ≤ ((30769398344 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 30077132032) (v := 692266312) h52 (by decide +kernel)
  have h54 : rankinCellSum (575646273/50000000) (166634477/3000000000) 54 ≤ ((31466718702 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 30769398344) (v := 697320358) h53 (by decide +kernel)
  have h55 : rankinCellSum (575646273/50000000) (166634477/3000000000) 55 ≤ ((32169140293 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 31466718702) (v := 702421591) h54 (by decide +kernel)
  have h56 : rankinCellSum (575646273/50000000) (166634477/3000000000) 56 ≤ ((32876710722 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 32169140293) (v := 707570429) h55 (by decide +kernel)
  have h57 : rankinCellSum (575646273/50000000) (166634477/3000000000) 57 ≤ ((33589478014 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 32876710722) (v := 712767292) h56 (by decide +kernel)
  have h58 : rankinCellSum (575646273/50000000) (166634477/3000000000) 58 ≤ ((34307490619 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 33589478014) (v := 718012605) h57 (by decide +kernel)
  have h59 : rankinCellSum (575646273/50000000) (166634477/3000000000) 59 ≤ ((35030797416 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 34307490619) (v := 723306797) h58 (by decide +kernel)
  have h60 : rankinCellSum (575646273/50000000) (166634477/3000000000) 60 ≤ ((35759447719 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 35030797416) (v := 728650303) h59 (by decide +kernel)
  norm_num at h60 ⊢
  exact h60

theorem rankin_endpoint_06_bound {u : ℝ}
    (hu0 : Real.log 100000 ≤ u) (hlo : ((7422807/500000) : ℝ) ≤ u) (hhi : u ≤ ((2969123/200000) : ℝ)) :
    rankinExplicitLogBound (65528347/10000000) (39/10) u ≤ ((-1386989/1000000) : ℝ) := by
  have hend : gridPoint (((575646273/50000000) : ℚ) : ℝ) ((166634477/3000000000) : ℚ) 60 = ((2969123/200000) : ℝ) := by norm_num [gridPoint]
  have hE : rankinExpUpper (((2969123/200000) : ℝ)/5) ≤ ((48687081691/2500000000) : ℝ) := by
    have h := rankinExpUpper_le_of_rat (t := ((2969123/200000) : ℚ)/5) (E := (48687081691/2500000000)) (by decide +kernel)
    norm_num at h ⊢
    exact h
  apply rankinLogBound_le_certificate (a := (575646273/50000000)) (δ := (166634477/3000000000)) (n := 60)
    (l := (7422807/500000)) (I := (35759447719/10000000000)) (E := (48687081691/2500000000))
    (by norm_num) (by norm_num) (by norm_num) (by rw [hend]; norm_num)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact rankin_log_cutoff_lower) hu0 hlo (by rwa [hend]) (by norm_num)
    rankin_endpoint_06_sum (by rwa [hend])
  norm_num

end Subcubic
