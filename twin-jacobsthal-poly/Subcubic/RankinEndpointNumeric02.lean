import Subcubic.RankinEndpointCertificate
import Subcubic.RankinEndpointLogs

set_option maxRecDepth 200000
set_option maxHeartbeats 6000000
namespace Subcubic

theorem rankin_endpoint_02_sum : rankinCellSum (575646273/50000000) (17909009/1000000000) 60 ≤ ((4974512299/5000000000) : ℝ) := by
  have h0 : rankinCellSum (575646273/50000000) (17909009/1000000000) 0 ≤ ((0 : ℕ) : ℝ)/10^10 := by simp [rankinCellSum]
  have h1 : rankinCellSum (575646273/50000000) (17909009/1000000000) 1 ≤ ((155871378 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 0) (v := 155871378) h0 (by decide +kernel)
  have h2 : rankinCellSum (575646273/50000000) (17909009/1000000000) 2 ≤ ((312059475 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 155871378) (v := 156188097) h1 (by decide +kernel)
  have h3 : rankinCellSum (575646273/50000000) (17909009/1000000000) 3 ≤ ((468565312 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 312059475) (v := 156505837) h2 (by decide +kernel)
  have h4 : rankinCellSum (575646273/50000000) (17909009/1000000000) 4 ≤ ((625389910 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 468565312) (v := 156824598) h3 (by decide +kernel)
  have h5 : rankinCellSum (575646273/50000000) (17909009/1000000000) 5 ≤ ((782534295 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 625389910) (v := 157144385) h4 (by decide +kernel)
  have h6 : rankinCellSum (575646273/50000000) (17909009/1000000000) 6 ≤ ((939999493 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 782534295) (v := 157465198) h5 (by decide +kernel)
  have h7 : rankinCellSum (575646273/50000000) (17909009/1000000000) 7 ≤ ((1097786535 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 939999493) (v := 157787042) h6 (by decide +kernel)
  have h8 : rankinCellSum (575646273/50000000) (17909009/1000000000) 8 ≤ ((1255896452 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1097786535) (v := 158109917) h7 (by decide +kernel)
  have h9 : rankinCellSum (575646273/50000000) (17909009/1000000000) 9 ≤ ((1414330279 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1255896452) (v := 158433827) h8 (by decide +kernel)
  have h10 : rankinCellSum (575646273/50000000) (17909009/1000000000) 10 ≤ ((1573089054 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1414330279) (v := 158758775) h9 (by decide +kernel)
  have h11 : rankinCellSum (575646273/50000000) (17909009/1000000000) 11 ≤ ((1732173816 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1573089054) (v := 159084762) h10 (by decide +kernel)
  have h12 : rankinCellSum (575646273/50000000) (17909009/1000000000) 12 ≤ ((1891585608 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1732173816) (v := 159411792) h11 (by decide +kernel)
  have h13 : rankinCellSum (575646273/50000000) (17909009/1000000000) 13 ≤ ((2051325474 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 1891585608) (v := 159739866) h12 (by decide +kernel)
  have h14 : rankinCellSum (575646273/50000000) (17909009/1000000000) 14 ≤ ((2211394461 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2051325474) (v := 160068987) h13 (by decide +kernel)
  have h15 : rankinCellSum (575646273/50000000) (17909009/1000000000) 15 ≤ ((2371793620 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2211394461) (v := 160399159) h14 (by decide +kernel)
  have h16 : rankinCellSum (575646273/50000000) (17909009/1000000000) 16 ≤ ((2532524002 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2371793620) (v := 160730382) h15 (by decide +kernel)
  have h17 : rankinCellSum (575646273/50000000) (17909009/1000000000) 17 ≤ ((2693586663 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2532524002) (v := 161062661) h16 (by decide +kernel)
  have h18 : rankinCellSum (575646273/50000000) (17909009/1000000000) 18 ≤ ((2854982661 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2693586663) (v := 161395998) h17 (by decide +kernel)
  have h19 : rankinCellSum (575646273/50000000) (17909009/1000000000) 19 ≤ ((3016713055 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 2854982661) (v := 161730394) h18 (by decide +kernel)
  have h20 : rankinCellSum (575646273/50000000) (17909009/1000000000) 20 ≤ ((3178778909 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3016713055) (v := 162065854) h19 (by decide +kernel)
  have h21 : rankinCellSum (575646273/50000000) (17909009/1000000000) 21 ≤ ((3341181287 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3178778909) (v := 162402378) h20 (by decide +kernel)
  have h22 : rankinCellSum (575646273/50000000) (17909009/1000000000) 22 ≤ ((3503921258 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3341181287) (v := 162739971) h21 (by decide +kernel)
  have h23 : rankinCellSum (575646273/50000000) (17909009/1000000000) 23 ≤ ((3666999893 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3503921258) (v := 163078635) h22 (by decide +kernel)
  have h24 : rankinCellSum (575646273/50000000) (17909009/1000000000) 24 ≤ ((3830418265 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3666999893) (v := 163418372) h23 (by decide +kernel)
  have h25 : rankinCellSum (575646273/50000000) (17909009/1000000000) 25 ≤ ((3994177450 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3830418265) (v := 163759185) h24 (by decide +kernel)
  have h26 : rankinCellSum (575646273/50000000) (17909009/1000000000) 26 ≤ ((4158278526 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 3994177450) (v := 164101076) h25 (by decide +kernel)
  have h27 : rankinCellSum (575646273/50000000) (17909009/1000000000) 27 ≤ ((4322722575 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4158278526) (v := 164444049) h26 (by decide +kernel)
  have h28 : rankinCellSum (575646273/50000000) (17909009/1000000000) 28 ≤ ((4487510681 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4322722575) (v := 164788106) h27 (by decide +kernel)
  have h29 : rankinCellSum (575646273/50000000) (17909009/1000000000) 29 ≤ ((4652643931 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4487510681) (v := 165133250) h28 (by decide +kernel)
  have h30 : rankinCellSum (575646273/50000000) (17909009/1000000000) 30 ≤ ((4818123415 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4652643931) (v := 165479484) h29 (by decide +kernel)
  have h31 : rankinCellSum (575646273/50000000) (17909009/1000000000) 31 ≤ ((4983950224 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4818123415) (v := 165826809) h30 (by decide +kernel)
  have h32 : rankinCellSum (575646273/50000000) (17909009/1000000000) 32 ≤ ((5150125454 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 4983950224) (v := 166175230) h31 (by decide +kernel)
  have h33 : rankinCellSum (575646273/50000000) (17909009/1000000000) 33 ≤ ((5316650202 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5150125454) (v := 166524748) h32 (by decide +kernel)
  have h34 : rankinCellSum (575646273/50000000) (17909009/1000000000) 34 ≤ ((5483525569 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5316650202) (v := 166875367) h33 (by decide +kernel)
  have h35 : rankinCellSum (575646273/50000000) (17909009/1000000000) 35 ≤ ((5650752658 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5483525569) (v := 167227089) h34 (by decide +kernel)
  have h36 : rankinCellSum (575646273/50000000) (17909009/1000000000) 36 ≤ ((5818332575 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5650752658) (v := 167579917) h35 (by decide +kernel)
  have h37 : rankinCellSum (575646273/50000000) (17909009/1000000000) 37 ≤ ((5986266428 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5818332575) (v := 167933853) h36 (by decide +kernel)
  have h38 : rankinCellSum (575646273/50000000) (17909009/1000000000) 38 ≤ ((6154555330 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 5986266428) (v := 168288902) h37 (by decide +kernel)
  have h39 : rankinCellSum (575646273/50000000) (17909009/1000000000) 39 ≤ ((6323200395 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6154555330) (v := 168645065) h38 (by decide +kernel)
  have h40 : rankinCellSum (575646273/50000000) (17909009/1000000000) 40 ≤ ((6492202740 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6323200395) (v := 169002345) h39 (by decide +kernel)
  have h41 : rankinCellSum (575646273/50000000) (17909009/1000000000) 41 ≤ ((6661563485 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6492202740) (v := 169360745) h40 (by decide +kernel)
  have h42 : rankinCellSum (575646273/50000000) (17909009/1000000000) 42 ≤ ((6831283753 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6661563485) (v := 169720268) h41 (by decide +kernel)
  have h43 : rankinCellSum (575646273/50000000) (17909009/1000000000) 43 ≤ ((7001364671 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 6831283753) (v := 170080918) h42 (by decide +kernel)
  have h44 : rankinCellSum (575646273/50000000) (17909009/1000000000) 44 ≤ ((7171807366 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7001364671) (v := 170442695) h43 (by decide +kernel)
  have h45 : rankinCellSum (575646273/50000000) (17909009/1000000000) 45 ≤ ((7342612971 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7171807366) (v := 170805605) h44 (by decide +kernel)
  have h46 : rankinCellSum (575646273/50000000) (17909009/1000000000) 46 ≤ ((7513782620 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7342612971) (v := 171169649) h45 (by decide +kernel)
  have h47 : rankinCellSum (575646273/50000000) (17909009/1000000000) 47 ≤ ((7685317450 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7513782620) (v := 171534830) h46 (by decide +kernel)
  have h48 : rankinCellSum (575646273/50000000) (17909009/1000000000) 48 ≤ ((7857218601 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7685317450) (v := 171901151) h47 (by decide +kernel)
  have h49 : rankinCellSum (575646273/50000000) (17909009/1000000000) 49 ≤ ((8029487217 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 7857218601) (v := 172268616) h48 (by decide +kernel)
  have h50 : rankinCellSum (575646273/50000000) (17909009/1000000000) 50 ≤ ((8202124444 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8029487217) (v := 172637227) h49 (by decide +kernel)
  have h51 : rankinCellSum (575646273/50000000) (17909009/1000000000) 51 ≤ ((8375131431 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8202124444) (v := 173006987) h50 (by decide +kernel)
  have h52 : rankinCellSum (575646273/50000000) (17909009/1000000000) 52 ≤ ((8548509330 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8375131431) (v := 173377899) h51 (by decide +kernel)
  have h53 : rankinCellSum (575646273/50000000) (17909009/1000000000) 53 ≤ ((8722259296 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8548509330) (v := 173749966) h52 (by decide +kernel)
  have h54 : rankinCellSum (575646273/50000000) (17909009/1000000000) 54 ≤ ((8896382488 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8722259296) (v := 174123192) h53 (by decide +kernel)
  have h55 : rankinCellSum (575646273/50000000) (17909009/1000000000) 55 ≤ ((9070880066 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 8896382488) (v := 174497578) h54 (by decide +kernel)
  have h56 : rankinCellSum (575646273/50000000) (17909009/1000000000) 56 ≤ ((9245753194 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 9070880066) (v := 174873128) h55 (by decide +kernel)
  have h57 : rankinCellSum (575646273/50000000) (17909009/1000000000) 57 ≤ ((9421003040 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 9245753194) (v := 175249846) h56 (by decide +kernel)
  have h58 : rankinCellSum (575646273/50000000) (17909009/1000000000) 58 ≤ ((9596630773 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 9421003040) (v := 175627733) h57 (by decide +kernel)
  have h59 : rankinCellSum (575646273/50000000) (17909009/1000000000) 59 ≤ ((9772637567 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 9596630773) (v := 176006794) h58 (by decide +kernel)
  have h60 : rankinCellSum (575646273/50000000) (17909009/1000000000) 60 ≤ ((9949024598 : ℕ) : ℝ)/10^10 :=
    rankinCellSum_step (u := 9772637567) (v := 176387031) h59 (by decide +kernel)
  norm_num at h60 ⊢
  exact h60

theorem rankin_endpoint_02_bound {u : ℝ}
    (hu0 : Real.log 100000 ≤ u) (hlo : ((2517493/200000) : ℝ) ≤ u) (hhi : u ≤ ((6293733/500000) : ℝ)) :
    rankinExplicitLogBound (65528347/10000000) (77/20) u ≤ ((-210399/100000) : ℝ) := by
  have hend : gridPoint (((575646273/50000000) : ℚ) : ℝ) ((17909009/1000000000) : ℚ) 60 = ((6293733/500000) : ℝ) := by norm_num [gridPoint]
  have hE : rankinExpUpper (((6293733/500000) : ℝ)/5) ≤ ((61987398379/5000000000) : ℝ) := by
    have h := rankinExpUpper_le_of_rat (t := ((6293733/500000) : ℚ)/5) (E := (61987398379/5000000000)) (by decide +kernel)
    norm_num at h ⊢
    exact h
  apply rankinLogBound_le_certificate (a := (575646273/50000000)) (δ := (17909009/1000000000)) (n := 60)
    (l := (2517493/200000)) (I := (4974512299/5000000000)) (E := (61987398379/5000000000))
    (by norm_num) (by norm_num) (by norm_num) (by rw [hend]; norm_num)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact rankin_log_cutoff_lower) hu0 hlo (by rwa [hend]) (by norm_num)
    rankin_endpoint_02_sum (by rwa [hend])
  norm_num

end Subcubic
