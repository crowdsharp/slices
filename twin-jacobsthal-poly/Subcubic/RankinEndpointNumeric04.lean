import Subcubic.RankinEndpointCertificate
import Subcubic.RankinEndpointLogs

set_option maxRecDepth 200000
set_option maxHeartbeats 6000000
namespace Subcubic

theorem rankin_endpoint_04_sum : rankinCellSum (575646273/50000000) (90891527/3000000000) 60 ≤ ((17633666257/10000000000) : ℝ) := by
  have h0 : rankinCellSum (575646273/50000000) (90891527/3000000000) 0 ≤ ((0 : ℕ) : ℝ)/10^10 := by simp [rankinCellSum]
  have h1 : rankinCellSum (575646273/50000000) (90891527/3000000000) 1 ≤ ((264062453 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 0) (v := 264062453) h0 (by decide +kernel)
  have h2 : rankinCellSum (575646273/50000000) (90891527/3000000000) 2 ≤ ((529034368 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 264062453) (v := 264971915) h1 (by decide +kernel)
  have h3 : rankinCellSum (575646273/50000000) (90891527/3000000000) 3 ≤ ((794920700 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 529034368) (v := 265886332) h2 (by decide +kernel)
  have h4 : rankinCellSum (575646273/50000000) (90891527/3000000000) 4 ≤ ((1061726423 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 794920700) (v := 266805723) h3 (by decide +kernel)
  have h5 : rankinCellSum (575646273/50000000) (90891527/3000000000) 5 ≤ ((1329456532 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1061726423) (v := 267730109) h4 (by decide +kernel)
  have h6 : rankinCellSum (575646273/50000000) (90891527/3000000000) 6 ≤ ((1598116043 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1329456532) (v := 268659511) h5 (by decide +kernel)
  have h7 : rankinCellSum (575646273/50000000) (90891527/3000000000) 7 ≤ ((1867709991 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1598116043) (v := 269593948) h6 (by decide +kernel)
  have h8 : rankinCellSum (575646273/50000000) (90891527/3000000000) 8 ≤ ((2138243432 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1867709991) (v := 270533441) h7 (by decide +kernel)
  have h9 : rankinCellSum (575646273/50000000) (90891527/3000000000) 9 ≤ ((2409721444 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2138243432) (v := 271478012) h8 (by decide +kernel)
  have h10 : rankinCellSum (575646273/50000000) (90891527/3000000000) 10 ≤ ((2682149125 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2409721444) (v := 272427681) h9 (by decide +kernel)
  have h11 : rankinCellSum (575646273/50000000) (90891527/3000000000) 11 ≤ ((2955531594 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2682149125) (v := 273382469) h10 (by decide +kernel)
  have h12 : rankinCellSum (575646273/50000000) (90891527/3000000000) 12 ≤ ((3229873993 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2955531594) (v := 274342399) h11 (by decide +kernel)
  have h13 : rankinCellSum (575646273/50000000) (90891527/3000000000) 13 ≤ ((3505181483 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3229873993) (v := 275307490) h12 (by decide +kernel)
  have h14 : rankinCellSum (575646273/50000000) (90891527/3000000000) 14 ≤ ((3781459249 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3505181483) (v := 276277766) h13 (by decide +kernel)
  have h15 : rankinCellSum (575646273/50000000) (90891527/3000000000) 15 ≤ ((4058712496 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3781459249) (v := 277253247) h14 (by decide +kernel)
  have h16 : rankinCellSum (575646273/50000000) (90891527/3000000000) 16 ≤ ((4336946451 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4058712496) (v := 278233955) h15 (by decide +kernel)
  have h17 : rankinCellSum (575646273/50000000) (90891527/3000000000) 17 ≤ ((4616166364 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4336946451) (v := 279219913) h16 (by decide +kernel)
  have h18 : rankinCellSum (575646273/50000000) (90891527/3000000000) 18 ≤ ((4896377507 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4616166364) (v := 280211143) h17 (by decide +kernel)
  have h19 : rankinCellSum (575646273/50000000) (90891527/3000000000) 19 ≤ ((5177585174 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4896377507) (v := 281207667) h18 (by decide +kernel)
  have h20 : rankinCellSum (575646273/50000000) (90891527/3000000000) 20 ≤ ((5459794681 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5177585174) (v := 282209507) h19 (by decide +kernel)
  have h21 : rankinCellSum (575646273/50000000) (90891527/3000000000) 21 ≤ ((5743011368 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5459794681) (v := 283216687) h20 (by decide +kernel)
  have h22 : rankinCellSum (575646273/50000000) (90891527/3000000000) 22 ≤ ((6027240597 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5743011368) (v := 284229229) h21 (by decide +kernel)
  have h23 : rankinCellSum (575646273/50000000) (90891527/3000000000) 23 ≤ ((6312487753 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6027240597) (v := 285247156) h22 (by decide +kernel)
  have h24 : rankinCellSum (575646273/50000000) (90891527/3000000000) 24 ≤ ((6598758244 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6312487753) (v := 286270491) h23 (by decide +kernel)
  have h25 : rankinCellSum (575646273/50000000) (90891527/3000000000) 25 ≤ ((6886057502 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6598758244) (v := 287299258) h24 (by decide +kernel)
  have h26 : rankinCellSum (575646273/50000000) (90891527/3000000000) 26 ≤ ((7174390981 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6886057502) (v := 288333479) h25 (by decide +kernel)
  have h27 : rankinCellSum (575646273/50000000) (90891527/3000000000) 27 ≤ ((7463764161 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7174390981) (v := 289373180) h26 (by decide +kernel)
  have h28 : rankinCellSum (575646273/50000000) (90891527/3000000000) 28 ≤ ((7754182543 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7463764161) (v := 290418382) h27 (by decide +kernel)
  have h29 : rankinCellSum (575646273/50000000) (90891527/3000000000) 29 ≤ ((8045651654 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7754182543) (v := 291469111) h28 (by decide +kernel)
  have h30 : rankinCellSum (575646273/50000000) (90891527/3000000000) 30 ≤ ((8338177043 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8045651654) (v := 292525389) h29 (by decide +kernel)
  have h31 : rankinCellSum (575646273/50000000) (90891527/3000000000) 31 ≤ ((8631764286 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8338177043) (v := 293587243) h30 (by decide +kernel)
  have h32 : rankinCellSum (575646273/50000000) (90891527/3000000000) 32 ≤ ((8926418981 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8631764286) (v := 294654695) h31 (by decide +kernel)
  have h33 : rankinCellSum (575646273/50000000) (90891527/3000000000) 33 ≤ ((9222146751 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8926418981) (v := 295727770) h32 (by decide +kernel)
  have h34 : rankinCellSum (575646273/50000000) (90891527/3000000000) 34 ≤ ((9518953245 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 9222146751) (v := 296806494) h33 (by decide +kernel)
  have h35 : rankinCellSum (575646273/50000000) (90891527/3000000000) 35 ≤ ((9816844135 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 9518953245) (v := 297890890) h34 (by decide +kernel)
  have h36 : rankinCellSum (575646273/50000000) (90891527/3000000000) 36 ≤ ((10115825119 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 9816844135) (v := 298980984) h35 (by decide +kernel)
  have h37 : rankinCellSum (575646273/50000000) (90891527/3000000000) 37 ≤ ((10415901920 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 10115825119) (v := 300076801) h36 (by decide +kernel)
  have h38 : rankinCellSum (575646273/50000000) (90891527/3000000000) 38 ≤ ((10717080287 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 10415901920) (v := 301178367) h37 (by decide +kernel)
  have h39 : rankinCellSum (575646273/50000000) (90891527/3000000000) 39 ≤ ((11019365993 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 10717080287) (v := 302285706) h38 (by decide +kernel)
  have h40 : rankinCellSum (575646273/50000000) (90891527/3000000000) 40 ≤ ((11322764838 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 11019365993) (v := 303398845) h39 (by decide +kernel)
  have h41 : rankinCellSum (575646273/50000000) (90891527/3000000000) 41 ≤ ((11627282648 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 11322764838) (v := 304517810) h40 (by decide +kernel)
  have h42 : rankinCellSum (575646273/50000000) (90891527/3000000000) 42 ≤ ((11932925273 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 11627282648) (v := 305642625) h41 (by decide +kernel)
  have h43 : rankinCellSum (575646273/50000000) (90891527/3000000000) 43 ≤ ((12239698591 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 11932925273) (v := 306773318) h42 (by decide +kernel)
  have h44 : rankinCellSum (575646273/50000000) (90891527/3000000000) 44 ≤ ((12547608506 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 12239698591) (v := 307909915) h43 (by decide +kernel)
  have h45 : rankinCellSum (575646273/50000000) (90891527/3000000000) 45 ≤ ((12856660948 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 12547608506) (v := 309052442) h44 (by decide +kernel)
  have h46 : rankinCellSum (575646273/50000000) (90891527/3000000000) 46 ≤ ((13166861874 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 12856660948) (v := 310200926) h45 (by decide +kernel)
  have h47 : rankinCellSum (575646273/50000000) (90891527/3000000000) 47 ≤ ((13478217267 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 13166861874) (v := 311355393) h46 (by decide +kernel)
  have h48 : rankinCellSum (575646273/50000000) (90891527/3000000000) 48 ≤ ((13790733138 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 13478217267) (v := 312515871) h47 (by decide +kernel)
  have h49 : rankinCellSum (575646273/50000000) (90891527/3000000000) 49 ≤ ((14104415525 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 13790733138) (v := 313682387) h48 (by decide +kernel)
  have h50 : rankinCellSum (575646273/50000000) (90891527/3000000000) 50 ≤ ((14419270493 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 14104415525) (v := 314854968) h49 (by decide +kernel)
  have h51 : rankinCellSum (575646273/50000000) (90891527/3000000000) 51 ≤ ((14735304134 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 14419270493) (v := 316033641) h50 (by decide +kernel)
  have h52 : rankinCellSum (575646273/50000000) (90891527/3000000000) 52 ≤ ((15052522568 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 14735304134) (v := 317218434) h51 (by decide +kernel)
  have h53 : rankinCellSum (575646273/50000000) (90891527/3000000000) 53 ≤ ((15370931943 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 15052522568) (v := 318409375) h52 (by decide +kernel)
  have h54 : rankinCellSum (575646273/50000000) (90891527/3000000000) 54 ≤ ((15690538435 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 15370931943) (v := 319606492) h53 (by decide +kernel)
  have h55 : rankinCellSum (575646273/50000000) (90891527/3000000000) 55 ≤ ((16011348248 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 15690538435) (v := 320809813) h54 (by decide +kernel)
  have h56 : rankinCellSum (575646273/50000000) (90891527/3000000000) 56 ≤ ((16333367614 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 16011348248) (v := 322019366) h55 (by decide +kernel)
  have h57 : rankinCellSum (575646273/50000000) (90891527/3000000000) 57 ≤ ((16656602794 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 16333367614) (v := 323235180) h56 (by decide +kernel)
  have h58 : rankinCellSum (575646273/50000000) (90891527/3000000000) 58 ≤ ((16981060078 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 16656602794) (v := 324457284) h57 (by decide +kernel)
  have h59 : rankinCellSum (575646273/50000000) (90891527/3000000000) 59 ≤ ((17306745783 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 16981060078) (v := 325685705) h58 (by decide +kernel)
  have h60 : rankinCellSum (575646273/50000000) (90891527/3000000000) 60 ≤ ((17633666257 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 17306745783) (v := 326920474) h59 (by decide +kernel)
  norm_num at h60 ⊢
  exact h60

theorem rankin_endpoint_04_bound {u : ℝ}
    (hu0 : Real.log 100000 ≤ u) (hlo : ((2666151/200000) : ℝ) ≤ u) (hhi : u ≤ ((3332689/250000) : ℝ)) :
    rankinExplicitLogBound (65528347/10000000) (39/10) u ≤ ((-63583/31250) : ℝ) := by
  have hend : gridPoint (((575646273/50000000) : ℚ) : ℝ) ((90891527/3000000000) : ℚ) 60 = ((3332689/250000) : ℝ) := by norm_num [gridPoint]
  have hE : rankinExpUpper (((3332689/250000) : ℝ)/5) ≤ ((143844994539/10000000000) : ℝ) := by
    have h := rankinExpUpper_le_of_rat (t := ((3332689/250000) : ℚ)/5) (E := (143844994539/10000000000)) (by decide +kernel)
    norm_num at h ⊢
    exact h
  apply rankinLogBound_le_certificate (a := (575646273/50000000)) (δ := (90891527/3000000000)) (n := 60)
    (l := (2666151/200000)) (I := (17633666257/10000000000)) (E := (143844994539/10000000000))
    (by norm_num) (by norm_num) (by norm_num) (by rw [hend]; norm_num)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact rankin_log_cutoff_lower) hu0 hlo (by rwa [hend]) (by norm_num)
    rankin_endpoint_04_sum (by rwa [hend])
  norm_num

end Subcubic
