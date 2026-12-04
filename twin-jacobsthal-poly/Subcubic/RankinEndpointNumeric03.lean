import Subcubic.RankinEndpointCertificate
import Subcubic.RankinEndpointLogs

set_option maxRecDepth 200000
set_option maxHeartbeats 6000000
namespace Subcubic

theorem rankin_endpoint_03_sum : rankinCellSum (575646273/50000000) (45445777/3000000000) 60 ≤ ((2082706997/2500000000) : ℝ) := by
  have h0 : rankinCellSum (575646273/50000000) (45445777/3000000000) 0 ≤ ((0 : ℕ) : ℝ)/10^10 := by simp [rankinCellSum]
  have h1 : rankinCellSum (575646273/50000000) (45445777/3000000000) 1 ≤ ((131804826 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 0) (v := 131804826) h0 (by decide +kernel)
  have h2 : rankinCellSum (575646273/50000000) (45445777/3000000000) 2 ≤ ((263836092 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 131804826) (v := 132031266) h1 (by decide +kernel)
  have h3 : rankinCellSum (575646273/50000000) (45445777/3000000000) 3 ≤ ((396094415 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 263836092) (v := 132258323) h2 (by decide +kernel)
  have h4 : rankinCellSum (575646273/50000000) (45445777/3000000000) 4 ≤ ((528580412 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 396094415) (v := 132485997) h3 (by decide +kernel)
  have h5 : rankinCellSum (575646273/50000000) (45445777/3000000000) 5 ≤ ((661294703 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 528580412) (v := 132714291) h4 (by decide +kernel)
  have h6 : rankinCellSum (575646273/50000000) (45445777/3000000000) 6 ≤ ((794237909 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 661294703) (v := 132943206) h5 (by decide +kernel)
  have h7 : rankinCellSum (575646273/50000000) (45445777/3000000000) 7 ≤ ((927410652 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 794237909) (v := 133172743) h6 (by decide +kernel)
  have h8 : rankinCellSum (575646273/50000000) (45445777/3000000000) 8 ≤ ((1060813554 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 927410652) (v := 133402902) h7 (by decide +kernel)
  have h9 : rankinCellSum (575646273/50000000) (45445777/3000000000) 9 ≤ ((1194447240 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1060813554) (v := 133633686) h8 (by decide +kernel)
  have h10 : rankinCellSum (575646273/50000000) (45445777/3000000000) 10 ≤ ((1328312335 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1194447240) (v := 133865095) h9 (by decide +kernel)
  have h11 : rankinCellSum (575646273/50000000) (45445777/3000000000) 11 ≤ ((1462409467 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1328312335) (v := 134097132) h10 (by decide +kernel)
  have h12 : rankinCellSum (575646273/50000000) (45445777/3000000000) 12 ≤ ((1596739263 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1462409467) (v := 134329796) h11 (by decide +kernel)
  have h13 : rankinCellSum (575646273/50000000) (45445777/3000000000) 13 ≤ ((1731302353 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1596739263) (v := 134563090) h12 (by decide +kernel)
  have h14 : rankinCellSum (575646273/50000000) (45445777/3000000000) 14 ≤ ((1866099368 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1731302353) (v := 134797015) h13 (by decide +kernel)
  have h15 : rankinCellSum (575646273/50000000) (45445777/3000000000) 15 ≤ ((2001130940 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1866099368) (v := 135031572) h14 (by decide +kernel)
  have h16 : rankinCellSum (575646273/50000000) (45445777/3000000000) 16 ≤ ((2136397702 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2001130940) (v := 135266762) h15 (by decide +kernel)
  have h17 : rankinCellSum (575646273/50000000) (45445777/3000000000) 17 ≤ ((2271900289 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2136397702) (v := 135502587) h16 (by decide +kernel)
  have h18 : rankinCellSum (575646273/50000000) (45445777/3000000000) 18 ≤ ((2407639337 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2271900289) (v := 135739048) h17 (by decide +kernel)
  have h19 : rankinCellSum (575646273/50000000) (45445777/3000000000) 19 ≤ ((2543615483 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2407639337) (v := 135976146) h18 (by decide +kernel)
  have h20 : rankinCellSum (575646273/50000000) (45445777/3000000000) 20 ≤ ((2679829366 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2543615483) (v := 136213883) h19 (by decide +kernel)
  have h21 : rankinCellSum (575646273/50000000) (45445777/3000000000) 21 ≤ ((2816281625 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2679829366) (v := 136452259) h20 (by decide +kernel)
  have h22 : rankinCellSum (575646273/50000000) (45445777/3000000000) 22 ≤ ((2952972902 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2816281625) (v := 136691277) h21 (by decide +kernel)
  have h23 : rankinCellSum (575646273/50000000) (45445777/3000000000) 23 ≤ ((3089903840 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2952972902) (v := 136930938) h22 (by decide +kernel)
  have h24 : rankinCellSum (575646273/50000000) (45445777/3000000000) 24 ≤ ((3227075082 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3089903840) (v := 137171242) h23 (by decide +kernel)
  have h25 : rankinCellSum (575646273/50000000) (45445777/3000000000) 25 ≤ ((3364487274 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3227075082) (v := 137412192) h24 (by decide +kernel)
  have h26 : rankinCellSum (575646273/50000000) (45445777/3000000000) 26 ≤ ((3502141062 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3364487274) (v := 137653788) h25 (by decide +kernel)
  have h27 : rankinCellSum (575646273/50000000) (45445777/3000000000) 27 ≤ ((3640037094 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3502141062) (v := 137896032) h26 (by decide +kernel)
  have h28 : rankinCellSum (575646273/50000000) (45445777/3000000000) 28 ≤ ((3778176020 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3640037094) (v := 138138926) h27 (by decide +kernel)
  have h29 : rankinCellSum (575646273/50000000) (45445777/3000000000) 29 ≤ ((3916558490 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3778176020) (v := 138382470) h28 (by decide +kernel)
  have h30 : rankinCellSum (575646273/50000000) (45445777/3000000000) 30 ≤ ((4055185157 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3916558490) (v := 138626667) h29 (by decide +kernel)
  have h31 : rankinCellSum (575646273/50000000) (45445777/3000000000) 31 ≤ ((4194056674 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4055185157) (v := 138871517) h30 (by decide +kernel)
  have h32 : rankinCellSum (575646273/50000000) (45445777/3000000000) 32 ≤ ((4333173695 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4194056674) (v := 139117021) h31 (by decide +kernel)
  have h33 : rankinCellSum (575646273/50000000) (45445777/3000000000) 33 ≤ ((4472536877 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4333173695) (v := 139363182) h32 (by decide +kernel)
  have h34 : rankinCellSum (575646273/50000000) (45445777/3000000000) 34 ≤ ((4612146878 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4472536877) (v := 139610001) h33 (by decide +kernel)
  have h35 : rankinCellSum (575646273/50000000) (45445777/3000000000) 35 ≤ ((4752004356 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4612146878) (v := 139857478) h34 (by decide +kernel)
  have h36 : rankinCellSum (575646273/50000000) (45445777/3000000000) 36 ≤ ((4892109972 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4752004356) (v := 140105616) h35 (by decide +kernel)
  have h37 : rankinCellSum (575646273/50000000) (45445777/3000000000) 37 ≤ ((5032464387 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4892109972) (v := 140354415) h36 (by decide +kernel)
  have h38 : rankinCellSum (575646273/50000000) (45445777/3000000000) 38 ≤ ((5173068265 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5032464387) (v := 140603878) h37 (by decide +kernel)
  have h39 : rankinCellSum (575646273/50000000) (45445777/3000000000) 39 ≤ ((5313922270 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5173068265) (v := 140854005) h38 (by decide +kernel)
  have h40 : rankinCellSum (575646273/50000000) (45445777/3000000000) 40 ≤ ((5455027069 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5313922270) (v := 141104799) h39 (by decide +kernel)
  have h41 : rankinCellSum (575646273/50000000) (45445777/3000000000) 41 ≤ ((5596383328 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5455027069) (v := 141356259) h40 (by decide +kernel)
  have h42 : rankinCellSum (575646273/50000000) (45445777/3000000000) 42 ≤ ((5737991717 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5596383328) (v := 141608389) h41 (by decide +kernel)
  have h43 : rankinCellSum (575646273/50000000) (45445777/3000000000) 43 ≤ ((5879852906 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5737991717) (v := 141861189) h42 (by decide +kernel)
  have h44 : rankinCellSum (575646273/50000000) (45445777/3000000000) 44 ≤ ((6021967566 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5879852906) (v := 142114660) h43 (by decide +kernel)
  have h45 : rankinCellSum (575646273/50000000) (45445777/3000000000) 45 ≤ ((6164336371 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6021967566) (v := 142368805) h44 (by decide +kernel)
  have h46 : rankinCellSum (575646273/50000000) (45445777/3000000000) 46 ≤ ((6306959995 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6164336371) (v := 142623624) h45 (by decide +kernel)
  have h47 : rankinCellSum (575646273/50000000) (45445777/3000000000) 47 ≤ ((6449839114 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6306959995) (v := 142879119) h46 (by decide +kernel)
  have h48 : rankinCellSum (575646273/50000000) (45445777/3000000000) 48 ≤ ((6592974406 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6449839114) (v := 143135292) h47 (by decide +kernel)
  have h49 : rankinCellSum (575646273/50000000) (45445777/3000000000) 49 ≤ ((6736366550 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6592974406) (v := 143392144) h48 (by decide +kernel)
  have h50 : rankinCellSum (575646273/50000000) (45445777/3000000000) 50 ≤ ((6880016226 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6736366550) (v := 143649676) h49 (by decide +kernel)
  have h51 : rankinCellSum (575646273/50000000) (45445777/3000000000) 51 ≤ ((7023924116 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6880016226) (v := 143907890) h50 (by decide +kernel)
  have h52 : rankinCellSum (575646273/50000000) (45445777/3000000000) 52 ≤ ((7168090903 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7023924116) (v := 144166787) h51 (by decide +kernel)
  have h53 : rankinCellSum (575646273/50000000) (45445777/3000000000) 53 ≤ ((7312517272 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7168090903) (v := 144426369) h52 (by decide +kernel)
  have h54 : rankinCellSum (575646273/50000000) (45445777/3000000000) 54 ≤ ((7457203909 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7312517272) (v := 144686637) h53 (by decide +kernel)
  have h55 : rankinCellSum (575646273/50000000) (45445777/3000000000) 55 ≤ ((7602151502 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7457203909) (v := 144947593) h54 (by decide +kernel)
  have h56 : rankinCellSum (575646273/50000000) (45445777/3000000000) 56 ≤ ((7747360741 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7602151502) (v := 145209239) h55 (by decide +kernel)
  have h57 : rankinCellSum (575646273/50000000) (45445777/3000000000) 57 ≤ ((7892832316 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7747360741) (v := 145471575) h56 (by decide +kernel)
  have h58 : rankinCellSum (575646273/50000000) (45445777/3000000000) 58 ≤ ((8038566919 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7892832316) (v := 145734603) h57 (by decide +kernel)
  have h59 : rankinCellSum (575646273/50000000) (45445777/3000000000) 59 ≤ ((8184565245 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8038566919) (v := 145998326) h58 (by decide +kernel)
  have h60 : rankinCellSum (575646273/50000000) (45445777/3000000000) 60 ≤ ((8330827988 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8184565245) (v := 146262743) h59 (by decide +kernel)
  norm_num at h60 ⊢
  exact h60

theorem rankin_endpoint_03_bound {u : ℝ}
    (hu0 : Real.log 100000 ≤ u) (hlo : ((155273/12500) : ℝ) ≤ u) (hhi : u ≤ ((12421841/1000000) : ℝ)) :
    rankinExplicitLogBound (65528347/10000000) (39/10) u ≤ ((-113191/50000) : ℝ) := by
  have hend : gridPoint (((575646273/50000000) : ℚ) : ℝ) ((45445777/3000000000) : ℚ) 60 = ((12421841/1000000) : ℝ) := by norm_num [gridPoint]
  have hE : rankinExpUpper (((12421841/1000000) : ℝ)/5) ≤ ((119935403419/10000000000) : ℝ) := by
    have h := rankinExpUpper_le_of_rat (t := ((12421841/1000000) : ℚ)/5) (E := (119935403419/10000000000)) (by decide +kernel)
    norm_num at h ⊢
    exact h
  apply rankinLogBound_le_certificate (a := (575646273/50000000)) (δ := (45445777/3000000000)) (n := 60)
    (l := (155273/12500)) (I := (2082706997/2500000000)) (E := (119935403419/10000000000))
    (by norm_num) (by norm_num) (by norm_num) (by rw [hend]; norm_num)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact rankin_log_cutoff_lower) hu0 hlo (by rwa [hend]) (by norm_num)
    rankin_endpoint_03_sum (by rwa [hend])
  norm_num

end Subcubic
