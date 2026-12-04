import TwinJacobsthal.Pass96VRun4_007

namespace TwinJacobsthal.Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem vCell4096to4321 {z : ℝ} (hl : 4096 ≤ z) (hu : z ≤ 4321) : VBand z := by
  apply cell (a:=4096) (b:=4321) (k:=12) (j:=13) (lo:=831776616) (hi:=837124243) (by decide) (by decide) (by decide) (by decide) vBracket4096 vBracket4322 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell4321to4551 {z : ℝ} (hl : 4321 ≤ z) (hu : z ≤ 4551) : VBand z := by
  apply cell (a:=4321) (b:=4551) (k:=13) (j:=13) (lo:=837124186) (hi:=842310235) (by decide) (by decide) (by decide) (by decide) vBracket4321 vBracket4552 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell4551to4791 {z : ℝ} (hl : 4551 ≤ z) (hu : z ≤ 4791) : VBand z := by
  apply cell (a:=4551) (b:=4791) (k:=13) (j:=13) (lo:=842310219) (hi:=847449446) (by decide) (by decide) (by decide) (by decide) vBracket4551 vBracket4792 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell4791to5033 {z : ℝ} (hl : 4791 ≤ z) (hu : z ≤ 5033) : VBand z := by
  apply cell (a:=4791) (b:=5033) (k:=13) (j:=13) (lo:=847449441) (hi:=852377152) (by decide) (by decide) (by decide) (by decide) vBracket4791 vBracket5034 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell5033to5302 {z : ℝ} (hl : 5033 ≤ z) (hu : z ≤ 5302) : VBand z := by
  apply cell (a:=5033) (b:=5302) (k:=13) (j:=13) (lo:=852377150) (hi:=857583940) (by decide) (by decide) (by decide) (by decide) vBracket5033 vBracket5303 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell5302to5555 {z : ℝ} (hl : 5302 ≤ z) (hu : z ≤ 5555) : VBand z := by
  apply cell (a:=5302) (b:=5555) (k:=13) (j:=13) (lo:=857583938) (hi:=862245371) (by decide) (by decide) (by decide) (by decide) vBracket5302 vBracket5556 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell5555to5827 {z : ℝ} (hl : 5555 ≤ z) (hu : z ≤ 5827) : VBand z := by
  apply cell (a:=5555) (b:=5827) (k:=13) (j:=13) (lo:=862245369) (hi:=867025758) (by decide) (by decide) (by decide) (by decide) vBracket5555 vBracket5828 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell5827to6119 {z : ℝ} (hl : 5827 ≤ z) (hu : z ≤ 6119) : VBand z := by
  apply cell (a:=5827) (b:=6119) (k:=13) (j:=13) (lo:=867025756) (hi:=871915397) (by decide) (by decide) (by decide) (by decide) vBracket5827 vBracket6120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell6119to6423 {z : ℝ} (hl : 6119 ≤ z) (hu : z ≤ 6423) : VBand z := by
  apply cell (a:=6119) (b:=6423) (k:=13) (j:=13) (lo:=871915396) (hi:=876764059) (by decide) (by decide) (by decide) (by decide) vBracket6119 vBracket6424 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell6423to6775 {z : ℝ} (hl : 6423 ≤ z) (hu : z ≤ 6775) : VBand z := by
  apply cell (a:=6423) (b:=6775) (k:=13) (j:=13) (lo:=876764057) (hi:=882099465) (by decide) (by decide) (by decide) (by decide) vBracket6423 vBracket6776 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell6775to7109 {z : ℝ} (hl : 6775 ≤ z) (hu : z ≤ 7109) : VBand z := by
  apply cell (a:=6775) (b:=7109) (k:=13) (j:=13) (lo:=882099464) (hi:=886911687) (by decide) (by decide) (by decide) (by decide) vBracket6775 vBracket7110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell7109to7474 {z : ℝ} (hl : 7109 ≤ z) (hu : z ≤ 7474) : VBand z := by
  apply cell (a:=7109) (b:=7474) (k:=13) (j:=13) (lo:=886911686) (hi:=891918562) (by decide) (by decide) (by decide) (by decide) vBracket7109 vBracket7475 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell7474to7803 {z : ℝ} (hl : 7474 ≤ z) (hu : z ≤ 7803) : VBand z := by
  apply cell (a:=7474) (b:=7803) (k:=13) (j:=13) (lo:=891918560) (hi:=896226356) (by decide) (by decide) (by decide) (by decide) vBracket7474 vBracket7804 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell7803to8199 {z : ℝ} (hl : 7803 ≤ z) (hu : z ≤ 8199) : VBand z := by
  apply cell (a:=7803) (b:=8199) (k:=13) (j:=14) (lo:=896226355) (hi:=901176846) (by decide) (by decide) (by decide) (by decide) vBracket7803 vBracket8200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell8199to8588 {z : ℝ} (hl : 8199 ≤ z) (hu : z ≤ 8588) : VBand z := by
  apply cell (a:=8199) (b:=8588) (k:=14) (j:=14) (lo:=901176657) (hi:=905812150) (by decide) (by decide) (by decide) (by decide) vBracket8199 vBracket8589 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell8588to8978 {z : ℝ} (hl : 8588 ≤ z) (hu : z ≤ 8978) : VBand z := by
  apply cell (a:=8588) (b:=8978) (k:=14) (j:=14) (lo:=905812084) (hi:=910253254) (by decide) (by decide) (by decide) (by decide) vBracket8588 vBracket8979 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell8978to9428 {z : ℝ} (hl : 8978 ≤ z) (hu : z ≤ 9428) : VBand z := by
  apply cell (a:=8978) (b:=9428) (k:=14) (j:=14) (lo:=910253231) (hi:=915143930) (by decide) (by decide) (by decide) (by decide) vBracket8978 vBracket9429 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell9428to9910 {z : ℝ} (hl : 9428 ≤ z) (hu : z ≤ 9910) : VBand z := by
  apply cell (a:=9428) (b:=9910) (k:=14) (j:=14) (lo:=915143923) (hi:=920129964) (by decide) (by decide) (by decide) (by decide) vBracket9428 vBracket9911 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell9910to10454 {z : ℝ} (hl : 9910 ≤ z) (hu : z ≤ 10454) : VBand z := by
  apply cell (a:=9910) (b:=10454) (k:=14) (j:=14) (lo:=920129961) (hi:=925473997) (by decide) (by decide) (by decide) (by decide) vBracket9910 vBracket10455 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell10454to11002 {z : ℝ} (hl : 10454 ≤ z) (hu : z ≤ 11002) : VBand z := by
  apply cell (a:=10454) (b:=11002) (k:=14) (j:=14) (lo:=925473995) (hi:=930583236) (by decide) (by decide) (by decide) (by decide) vBracket10454 vBracket11003 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell11002to11561 {z : ℝ} (hl : 11002 ≤ z) (hu : z ≤ 11561) : VBand z := by
  apply cell (a:=11002) (b:=11561) (k:=14) (j:=14) (lo:=930583234) (hi:=935539265) (by decide) (by decide) (by decide) (by decide) vBracket11002 vBracket11562 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell11561to12122 {z : ℝ} (hl : 11561 ≤ z) (hu : z ≤ 12122) : VBand z := by
  apply cell (a:=11561) (b:=12122) (k:=14) (j:=14) (lo:=935539264) (hi:=940277727) (by decide) (by decide) (by decide) (by decide) vBracket11561 vBracket12123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell12122to12714 {z : ℝ} (hl : 12122 ≤ z) (hu : z ≤ 12714) : VBand z := by
  apply cell (a:=12122) (b:=12714) (k:=14) (j:=14) (lo:=940277725) (hi:=945045904) (by decide) (by decide) (by decide) (by decide) vBracket12122 vBracket12715 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell12714to13370 {z : ℝ} (hl : 12714 ≤ z) (hu : z ≤ 13370) : VBand z := by
  apply cell (a:=12714) (b:=13370) (k:=14) (j:=14) (lo:=945045902) (hi:=950076868) (by decide) (by decide) (by decide) (by decide) vBracket12714 vBracket13371 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell13370to14051 {z : ℝ} (hl : 13370 ≤ z) (hu : z ≤ 14051) : VBand z := by
  apply cell (a:=13370) (b:=14051) (k:=14) (j:=14) (lo:=950076866) (hi:=955044885) (by decide) (by decide) (by decide) (by decide) vBracket13370 vBracket14052 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell14051to14756 {z : ℝ} (hl : 14051 ≤ z) (hu : z ≤ 14756) : VBand z := by
  apply cell (a:=14051) (b:=14756) (k:=14) (j:=14) (lo:=955044884) (hi:=959940507) (by decide) (by decide) (by decide) (by decide) vBracket14051 vBracket14757 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell14756to15482 {z : ℝ} (hl : 14756 ≤ z) (hu : z ≤ 15482) : VBand z := by
  apply cell (a:=14756) (b:=15482) (k:=14) (j:=14) (lo:=959940505) (hi:=964743335) (by decide) (by decide) (by decide) (by decide) vBracket14756 vBracket15483 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell15482to16295 {z : ℝ} (hl : 15482 ≤ z) (hu : z ≤ 16295) : VBand z := by
  apply cell (a:=15482) (b:=16295) (k:=14) (j:=14) (lo:=964743333) (hi:=969861360) (by decide) (by decide) (by decide) (by decide) vBracket15482 vBracket16296 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vCell16295to16384 {z : ℝ} (hl : 16295 ≤ z) (hu : z ≤ 16384) : VBand z := by
  apply cell (a:=16295) (b:=16384) (k:=14) (j:=14) (lo:=969861358) (hi:=970406054) (by decide) (by decide) (by decide) (by decide) vBracket16295 vBracket16385 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hu

theorem vBand19to16384 {z : ℝ} (hl : 19 ≤ z) (hu : z ≤ 16384) : VBand z := by
  by_cases h : z ≤ 4096
  · exact vBand19to4096 hl h
  have hz4096 : 4096 ≤ z := le_of_not_ge h
  by_cases hc4321 : z ≤ 4321
  · exact vCell4096to4321 hz4096 hc4321
  have hz4321 : 4321 ≤ z := le_of_not_ge hc4321
  by_cases hc4551 : z ≤ 4551
  · exact vCell4321to4551 hz4321 hc4551
  have hz4551 : 4551 ≤ z := le_of_not_ge hc4551
  by_cases hc4791 : z ≤ 4791
  · exact vCell4551to4791 hz4551 hc4791
  have hz4791 : 4791 ≤ z := le_of_not_ge hc4791
  by_cases hc5033 : z ≤ 5033
  · exact vCell4791to5033 hz4791 hc5033
  have hz5033 : 5033 ≤ z := le_of_not_ge hc5033
  by_cases hc5302 : z ≤ 5302
  · exact vCell5033to5302 hz5033 hc5302
  have hz5302 : 5302 ≤ z := le_of_not_ge hc5302
  by_cases hc5555 : z ≤ 5555
  · exact vCell5302to5555 hz5302 hc5555
  have hz5555 : 5555 ≤ z := le_of_not_ge hc5555
  by_cases hc5827 : z ≤ 5827
  · exact vCell5555to5827 hz5555 hc5827
  have hz5827 : 5827 ≤ z := le_of_not_ge hc5827
  by_cases hc6119 : z ≤ 6119
  · exact vCell5827to6119 hz5827 hc6119
  have hz6119 : 6119 ≤ z := le_of_not_ge hc6119
  by_cases hc6423 : z ≤ 6423
  · exact vCell6119to6423 hz6119 hc6423
  have hz6423 : 6423 ≤ z := le_of_not_ge hc6423
  by_cases hc6775 : z ≤ 6775
  · exact vCell6423to6775 hz6423 hc6775
  have hz6775 : 6775 ≤ z := le_of_not_ge hc6775
  by_cases hc7109 : z ≤ 7109
  · exact vCell6775to7109 hz6775 hc7109
  have hz7109 : 7109 ≤ z := le_of_not_ge hc7109
  by_cases hc7474 : z ≤ 7474
  · exact vCell7109to7474 hz7109 hc7474
  have hz7474 : 7474 ≤ z := le_of_not_ge hc7474
  by_cases hc7803 : z ≤ 7803
  · exact vCell7474to7803 hz7474 hc7803
  have hz7803 : 7803 ≤ z := le_of_not_ge hc7803
  by_cases hc8199 : z ≤ 8199
  · exact vCell7803to8199 hz7803 hc8199
  have hz8199 : 8199 ≤ z := le_of_not_ge hc8199
  by_cases hc8588 : z ≤ 8588
  · exact vCell8199to8588 hz8199 hc8588
  have hz8588 : 8588 ≤ z := le_of_not_ge hc8588
  by_cases hc8978 : z ≤ 8978
  · exact vCell8588to8978 hz8588 hc8978
  have hz8978 : 8978 ≤ z := le_of_not_ge hc8978
  by_cases hc9428 : z ≤ 9428
  · exact vCell8978to9428 hz8978 hc9428
  have hz9428 : 9428 ≤ z := le_of_not_ge hc9428
  by_cases hc9910 : z ≤ 9910
  · exact vCell9428to9910 hz9428 hc9910
  have hz9910 : 9910 ≤ z := le_of_not_ge hc9910
  by_cases hc10454 : z ≤ 10454
  · exact vCell9910to10454 hz9910 hc10454
  have hz10454 : 10454 ≤ z := le_of_not_ge hc10454
  by_cases hc11002 : z ≤ 11002
  · exact vCell10454to11002 hz10454 hc11002
  have hz11002 : 11002 ≤ z := le_of_not_ge hc11002
  by_cases hc11561 : z ≤ 11561
  · exact vCell11002to11561 hz11002 hc11561
  have hz11561 : 11561 ≤ z := le_of_not_ge hc11561
  by_cases hc12122 : z ≤ 12122
  · exact vCell11561to12122 hz11561 hc12122
  have hz12122 : 12122 ≤ z := le_of_not_ge hc12122
  by_cases hc12714 : z ≤ 12714
  · exact vCell12122to12714 hz12122 hc12714
  have hz12714 : 12714 ≤ z := le_of_not_ge hc12714
  by_cases hc13370 : z ≤ 13370
  · exact vCell12714to13370 hz12714 hc13370
  have hz13370 : 13370 ≤ z := le_of_not_ge hc13370
  by_cases hc14051 : z ≤ 14051
  · exact vCell13370to14051 hz13370 hc14051
  have hz14051 : 14051 ≤ z := le_of_not_ge hc14051
  by_cases hc14756 : z ≤ 14756
  · exact vCell14051to14756 hz14051 hc14756
  have hz14756 : 14756 ≤ z := le_of_not_ge hc14756
  by_cases hc15482 : z ≤ 15482
  · exact vCell14756to15482 hz14756 hc15482
  have hz15482 : 15482 ≤ z := le_of_not_ge hc15482
  by_cases hc16295 : z ≤ 16295
  · exact vCell15482to16295 hz15482 hc16295
  have hz16295 : 16295 ≤ z := le_of_not_ge hc16295
  exact vCell16295to16384 hz16295 hu

end TwinJacobsthal.Pass96
