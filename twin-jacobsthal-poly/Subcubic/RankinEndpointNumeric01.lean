import Subcubic.RankinEndpointCertificate
import Subcubic.RankinEndpointLogs

set_option maxRecDepth 200000
set_option maxHeartbeats 6000000
namespace Subcubic

theorem rankin_endpoint_01_sum : rankinCellSum (575646273/50000000) (7561309/1000000000) 60 ≤ ((2023142699/5000000000) : ℝ) := by
  have h0 : rankinCellSum (575646273/50000000) (7561309/1000000000) 0 ≤ ((0 : ℕ) : ℝ)/10^10 := by simp [rankinCellSum]
  have h1 : rankinCellSum (575646273/50000000) (7561309/1000000000) 1 ≤ ((65732920 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 0) (v := 65732920) h0 (by decide +kernel)
  have h2 : rankinCellSum (575646273/50000000) (7561309/1000000000) 2 ≤ ((131522141 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 65732920) (v := 65789221) h1 (by decide +kernel)
  have h3 : rankinCellSum (575646273/50000000) (7561309/1000000000) 3 ≤ ((197367739 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 131522141) (v := 65845598) h2 (by decide +kernel)
  have h4 : rankinCellSum (575646273/50000000) (7561309/1000000000) 4 ≤ ((263269791 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 197367739) (v := 65902052) h3 (by decide +kernel)
  have h5 : rankinCellSum (575646273/50000000) (7561309/1000000000) 5 ≤ ((329228374 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 263269791) (v := 65958583) h4 (by decide +kernel)
  have h6 : rankinCellSum (575646273/50000000) (7561309/1000000000) 6 ≤ ((395243564 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 329228374) (v := 66015190) h5 (by decide +kernel)
  have h7 : rankinCellSum (575646273/50000000) (7561309/1000000000) 7 ≤ ((461315439 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 395243564) (v := 66071875) h6 (by decide +kernel)
  have h8 : rankinCellSum (575646273/50000000) (7561309/1000000000) 8 ≤ ((527444075 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 461315439) (v := 66128636) h7 (by decide +kernel)
  have h9 : rankinCellSum (575646273/50000000) (7561309/1000000000) 9 ≤ ((593629549 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 527444075) (v := 66185474) h8 (by decide +kernel)
  have h10 : rankinCellSum (575646273/50000000) (7561309/1000000000) 10 ≤ ((659871938 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 593629549) (v := 66242389) h9 (by decide +kernel)
  have h11 : rankinCellSum (575646273/50000000) (7561309/1000000000) 11 ≤ ((726171320 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 659871938) (v := 66299382) h10 (by decide +kernel)
  have h12 : rankinCellSum (575646273/50000000) (7561309/1000000000) 12 ≤ ((792527772 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 726171320) (v := 66356452) h11 (by decide +kernel)
  have h13 : rankinCellSum (575646273/50000000) (7561309/1000000000) 13 ≤ ((858941371 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 792527772) (v := 66413599) h12 (by decide +kernel)
  have h14 : rankinCellSum (575646273/50000000) (7561309/1000000000) 14 ≤ ((925412194 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 858941371) (v := 66470823) h13 (by decide +kernel)
  have h15 : rankinCellSum (575646273/50000000) (7561309/1000000000) 15 ≤ ((991940319 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 925412194) (v := 66528125) h14 (by decide +kernel)
  have h16 : rankinCellSum (575646273/50000000) (7561309/1000000000) 16 ≤ ((1058525824 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 991940319) (v := 66585505) h15 (by decide +kernel)
  have h17 : rankinCellSum (575646273/50000000) (7561309/1000000000) 17 ≤ ((1125168786 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1058525824) (v := 66642962) h16 (by decide +kernel)
  have h18 : rankinCellSum (575646273/50000000) (7561309/1000000000) 18 ≤ ((1191869283 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1125168786) (v := 66700497) h17 (by decide +kernel)
  have h19 : rankinCellSum (575646273/50000000) (7561309/1000000000) 19 ≤ ((1258627392 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1191869283) (v := 66758109) h18 (by decide +kernel)
  have h20 : rankinCellSum (575646273/50000000) (7561309/1000000000) 20 ≤ ((1325443192 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1258627392) (v := 66815800) h19 (by decide +kernel)
  have h21 : rankinCellSum (575646273/50000000) (7561309/1000000000) 21 ≤ ((1392316760 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1325443192) (v := 66873568) h20 (by decide +kernel)
  have h22 : rankinCellSum (575646273/50000000) (7561309/1000000000) 22 ≤ ((1459248175 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1392316760) (v := 66931415) h21 (by decide +kernel)
  have h23 : rankinCellSum (575646273/50000000) (7561309/1000000000) 23 ≤ ((1526237514 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1459248175) (v := 66989339) h22 (by decide +kernel)
  have h24 : rankinCellSum (575646273/50000000) (7561309/1000000000) 24 ≤ ((1593284856 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1526237514) (v := 67047342) h23 (by decide +kernel)
  have h25 : rankinCellSum (575646273/50000000) (7561309/1000000000) 25 ≤ ((1660390279 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1593284856) (v := 67105423) h24 (by decide +kernel)
  have h26 : rankinCellSum (575646273/50000000) (7561309/1000000000) 26 ≤ ((1727553862 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1660390279) (v := 67163583) h25 (by decide +kernel)
  have h27 : rankinCellSum (575646273/50000000) (7561309/1000000000) 27 ≤ ((1794775683 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1727553862) (v := 67221821) h26 (by decide +kernel)
  have h28 : rankinCellSum (575646273/50000000) (7561309/1000000000) 28 ≤ ((1862055820 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1794775683) (v := 67280137) h27 (by decide +kernel)
  have h29 : rankinCellSum (575646273/50000000) (7561309/1000000000) 29 ≤ ((1929394352 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1862055820) (v := 67338532) h28 (by decide +kernel)
  have h30 : rankinCellSum (575646273/50000000) (7561309/1000000000) 30 ≤ ((1996791358 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1929394352) (v := 67397006) h29 (by decide +kernel)
  have h31 : rankinCellSum (575646273/50000000) (7561309/1000000000) 31 ≤ ((2064246916 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1996791358) (v := 67455558) h30 (by decide +kernel)
  have h32 : rankinCellSum (575646273/50000000) (7561309/1000000000) 32 ≤ ((2131761106 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2064246916) (v := 67514190) h31 (by decide +kernel)
  have h33 : rankinCellSum (575646273/50000000) (7561309/1000000000) 33 ≤ ((2199334006 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2131761106) (v := 67572900) h32 (by decide +kernel)
  have h34 : rankinCellSum (575646273/50000000) (7561309/1000000000) 34 ≤ ((2266965695 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2199334006) (v := 67631689) h33 (by decide +kernel)
  have h35 : rankinCellSum (575646273/50000000) (7561309/1000000000) 35 ≤ ((2334656253 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2266965695) (v := 67690558) h34 (by decide +kernel)
  have h36 : rankinCellSum (575646273/50000000) (7561309/1000000000) 36 ≤ ((2402405758 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2334656253) (v := 67749505) h35 (by decide +kernel)
  have h37 : rankinCellSum (575646273/50000000) (7561309/1000000000) 37 ≤ ((2470214290 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2402405758) (v := 67808532) h36 (by decide +kernel)
  have h38 : rankinCellSum (575646273/50000000) (7561309/1000000000) 38 ≤ ((2538081928 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2470214290) (v := 67867638) h37 (by decide +kernel)
  have h39 : rankinCellSum (575646273/50000000) (7561309/1000000000) 39 ≤ ((2606008751 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2538081928) (v := 67926823) h38 (by decide +kernel)
  have h40 : rankinCellSum (575646273/50000000) (7561309/1000000000) 40 ≤ ((2673994839 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2606008751) (v := 67986088) h39 (by decide +kernel)
  have h41 : rankinCellSum (575646273/50000000) (7561309/1000000000) 41 ≤ ((2742040272 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2673994839) (v := 68045433) h40 (by decide +kernel)
  have h42 : rankinCellSum (575646273/50000000) (7561309/1000000000) 42 ≤ ((2810145129 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2742040272) (v := 68104857) h41 (by decide +kernel)
  have h43 : rankinCellSum (575646273/50000000) (7561309/1000000000) 43 ≤ ((2878309490 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2810145129) (v := 68164361) h42 (by decide +kernel)
  have h44 : rankinCellSum (575646273/50000000) (7561309/1000000000) 44 ≤ ((2946533435 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2878309490) (v := 68223945) h43 (by decide +kernel)
  have h45 : rankinCellSum (575646273/50000000) (7561309/1000000000) 45 ≤ ((3014817043 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2946533435) (v := 68283608) h44 (by decide +kernel)
  have h46 : rankinCellSum (575646273/50000000) (7561309/1000000000) 46 ≤ ((3083160395 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3014817043) (v := 68343352) h45 (by decide +kernel)
  have h47 : rankinCellSum (575646273/50000000) (7561309/1000000000) 47 ≤ ((3151563571 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3083160395) (v := 68403176) h46 (by decide +kernel)
  have h48 : rankinCellSum (575646273/50000000) (7561309/1000000000) 48 ≤ ((3220026651 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3151563571) (v := 68463080) h47 (by decide +kernel)
  have h49 : rankinCellSum (575646273/50000000) (7561309/1000000000) 49 ≤ ((3288549715 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3220026651) (v := 68523064) h48 (by decide +kernel)
  have h50 : rankinCellSum (575646273/50000000) (7561309/1000000000) 50 ≤ ((3357132843 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3288549715) (v := 68583128) h49 (by decide +kernel)
  have h51 : rankinCellSum (575646273/50000000) (7561309/1000000000) 51 ≤ ((3425776116 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3357132843) (v := 68643273) h50 (by decide +kernel)
  have h52 : rankinCellSum (575646273/50000000) (7561309/1000000000) 52 ≤ ((3494479614 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3425776116) (v := 68703498) h51 (by decide +kernel)
  have h53 : rankinCellSum (575646273/50000000) (7561309/1000000000) 53 ≤ ((3563243418 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3494479614) (v := 68763804) h52 (by decide +kernel)
  have h54 : rankinCellSum (575646273/50000000) (7561309/1000000000) 54 ≤ ((3632067609 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3563243418) (v := 68824191) h53 (by decide +kernel)
  have h55 : rankinCellSum (575646273/50000000) (7561309/1000000000) 55 ≤ ((3700952267 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3632067609) (v := 68884658) h54 (by decide +kernel)
  have h56 : rankinCellSum (575646273/50000000) (7561309/1000000000) 56 ≤ ((3769897473 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3700952267) (v := 68945206) h55 (by decide +kernel)
  have h57 : rankinCellSum (575646273/50000000) (7561309/1000000000) 57 ≤ ((3838903308 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3769897473) (v := 69005835) h56 (by decide +kernel)
  have h58 : rankinCellSum (575646273/50000000) (7561309/1000000000) 58 ≤ ((3907969853 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3838903308) (v := 69066545) h57 (by decide +kernel)
  have h59 : rankinCellSum (575646273/50000000) (7561309/1000000000) 59 ≤ ((3977097189 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3907969853) (v := 69127336) h58 (by decide +kernel)
  have h60 : rankinCellSum (575646273/50000000) (7561309/1000000000) 60 ≤ ((4046285398 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3977097189) (v := 69188209) h59 (by decide +kernel)
  norm_num at h60 ⊢
  exact h60

theorem rankin_endpoint_01_bound {u : ℝ}
    (hu0 : Real.log 100000 ≤ u) (hlo : ((11966603/1000000) : ℝ) ≤ u) (hhi : u ≤ ((2991651/250000) : ℝ)) :
    rankinExplicitLogBound (65528347/10000000) (77/20) u ≤ ((-2220943/1000000) : ℝ) := by
  have hend : gridPoint (((575646273/50000000) : ℚ) : ℝ) ((7561309/1000000000) : ℚ) 60 = ((2991651/250000) : ℝ) := by norm_num [gridPoint]
  have hE : rankinExpUpper (((2991651/250000) : ℝ)/5) ≤ ((109497957159/10000000000) : ℝ) := by
    have h := rankinExpUpper_le_of_rat (t := ((2991651/250000) : ℚ)/5) (E := (109497957159/10000000000)) (by decide +kernel)
    norm_num at h ⊢
    exact h
  apply rankinLogBound_le_certificate (a := (575646273/50000000)) (δ := (7561309/1000000000)) (n := 60)
    (l := (11966603/1000000)) (I := (2023142699/5000000000)) (E := (109497957159/10000000000))
    (by norm_num) (by norm_num) (by norm_num) (by rw [hend]; norm_num)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact rankin_log_cutoff_lower) hu0 hlo (by rwa [hend]) (by norm_num)
    rankin_endpoint_01_sum (by rwa [hend])
  norm_num

end Subcubic
