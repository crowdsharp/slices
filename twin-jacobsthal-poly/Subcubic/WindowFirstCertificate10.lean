import Subcubic.WindowMainQuadrature

/-! Generated certificate; every upward-rounded term is checked by Lean. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic

theorem window_first_certificate_10 :
    windowFirstSum (tableWindow 9) 180 ≤ (203117544/10^8 : ℝ) := by
  have h0 : windowFirstSum (tableWindow 9) 0 ≤ ((0 : ℕ) : ℝ)/10^12 := by simp [windowFirstSum]
  have h1 : windowFirstSum (tableWindow 9) 1 ≤ ((16143491888 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16143491888) h0 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h2 : windowFirstSum (tableWindow 9) 2 ≤ ((32203883127 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16060391239) h1 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h3 : windowFirstSum (tableWindow 9) 3 ≤ ((48181918663 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15978035536) h2 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h4 : windowFirstSum (tableWindow 9) 4 ≤ ((64078333958 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15896415295) h3 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h5 : windowFirstSum (tableWindow 9) 5 ≤ ((79893855156 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15815521198) h4 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h6 : windowFirstSum (tableWindow 9) 6 ≤ ((95629199245 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15735344089) h5 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h7 : windowFirstSum (tableWindow 9) 7 ≤ ((111285074217 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15655874972) h6 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h8 : windowFirstSum (tableWindow 9) 8 ≤ ((126862179223 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15577105006) h7 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h9 : windowFirstSum (tableWindow 9) 9 ≤ ((142361204726 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15499025503) h8 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h10 : windowFirstSum (tableWindow 9) 10 ≤ ((157782832650 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15421627924) h9 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h11 : windowFirstSum (tableWindow 9) 11 ≤ ((173127736527 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15344903877) h10 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h12 : windowFirstSum (tableWindow 9) 12 ≤ ((188396581641 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15268845114) h11 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h13 : windowFirstSum (tableWindow 9) 13 ≤ ((203590025166 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15193443525) h12 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h14 : windowFirstSum (tableWindow 9) 14 ≤ ((218708716306 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15118691140) h13 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h15 : windowFirstSum (tableWindow 9) 15 ≤ ((233753296427 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15044580121) h14 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h16 : windowFirstSum (tableWindow 9) 16 ≤ ((248724399192 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14971102765) h15 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h17 : windowFirstSum (tableWindow 9) 17 ≤ ((263622650688 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14898251496) h16 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h18 : windowFirstSum (tableWindow 9) 18 ≤ ((278448669552 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14826018864) h17 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h19 : windowFirstSum (tableWindow 9) 19 ≤ ((293203067097 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14754397545) h18 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h20 : windowFirstSum (tableWindow 9) 20 ≤ ((307886447434 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14683380337) h19 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h21 : windowFirstSum (tableWindow 9) 21 ≤ ((322499407589 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14612960155) h20 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h22 : windowFirstSum (tableWindow 9) 22 ≤ ((337042537620 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14543130031) h21 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h23 : windowFirstSum (tableWindow 9) 23 ≤ ((351516420733 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14473883113) h22 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h24 : windowFirstSum (tableWindow 9) 24 ≤ ((365921633394 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14405212661) h23 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h25 : windowFirstSum (tableWindow 9) 25 ≤ ((380258745437 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14337112043) h24 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h26 : windowFirstSum (tableWindow 9) 26 ≤ ((394528320175 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14269574738) h25 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h27 : windowFirstSum (tableWindow 9) 27 ≤ ((408730914502 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14202594327) h26 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h28 : windowFirstSum (tableWindow 9) 28 ≤ ((422867079000 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14136164498) h27 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h29 : windowFirstSum (tableWindow 9) 29 ≤ ((436937358039 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14070279039) h28 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h30 : windowFirstSum (tableWindow 9) 30 ≤ ((450942289876 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14004931837) h29 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h31 : windowFirstSum (tableWindow 9) 31 ≤ ((464882406755 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13940116879) h30 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h32 : windowFirstSum (tableWindow 9) 32 ≤ ((478758235001 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13875828246) h31 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h33 : windowFirstSum (tableWindow 9) 33 ≤ ((492570295115 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13812060114) h32 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h34 : windowFirstSum (tableWindow 9) 34 ≤ ((506319101866 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13748806751) h33 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h35 : windowFirstSum (tableWindow 9) 35 ≤ ((520005164381 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13686062515) h34 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h36 : windowFirstSum (tableWindow 9) 36 ≤ ((533628986234 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13623821853) h35 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h37 : windowFirstSum (tableWindow 9) 37 ≤ ((547191065534 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13562079300) h36 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h38 : windowFirstSum (tableWindow 9) 38 ≤ ((560691895009 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13500829475) h37 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h39 : windowFirstSum (tableWindow 9) 39 ≤ ((574131962092 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13440067083) h38 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h40 : windowFirstSum (tableWindow 9) 40 ≤ ((587511749001 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13379786909) h39 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h41 : windowFirstSum (tableWindow 9) 41 ≤ ((600831732822 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13319983821) h40 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h42 : windowFirstSum (tableWindow 9) 42 ≤ ((614092385586 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13260652764) h41 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h43 : windowFirstSum (tableWindow 9) 43 ≤ ((627294174349 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13201788763) h42 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h44 : windowFirstSum (tableWindow 9) 44 ≤ ((640437561266 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13143386917) h43 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h45 : windowFirstSum (tableWindow 9) 45 ≤ ((653523003669 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13085442403) h44 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h46 : windowFirstSum (tableWindow 9) 46 ≤ ((666550954137 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13027950468) h45 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h47 : windowFirstSum (tableWindow 9) 47 ≤ ((679521860573 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12970906436) h46 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h48 : windowFirstSum (tableWindow 9) 48 ≤ ((692436166270 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12914305697) h47 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h49 : windowFirstSum (tableWindow 9) 49 ≤ ((705294309985 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12858143715) h48 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h50 : windowFirstSum (tableWindow 9) 50 ≤ ((718096726004 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12802416019) h49 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h51 : windowFirstSum (tableWindow 9) 51 ≤ ((730843844211 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12747118207) h50 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h52 : windowFirstSum (tableWindow 9) 52 ≤ ((743536090154 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12692245943) h51 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h53 : windowFirstSum (tableWindow 9) 53 ≤ ((756173885109 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12637794955) h52 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h54 : windowFirstSum (tableWindow 9) 54 ≤ ((768757646145 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12583761036) h53 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h55 : windowFirstSum (tableWindow 9) 55 ≤ ((781287786185 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12530140040) h54 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h56 : windowFirstSum (tableWindow 9) 56 ≤ ((793764714069 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12476927884) h55 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h57 : windowFirstSum (tableWindow 9) 57 ≤ ((806188834613 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12424120544) h56 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h58 : windowFirstSum (tableWindow 9) 58 ≤ ((818560548670 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12371714057) h57 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h59 : windowFirstSum (tableWindow 9) 59 ≤ ((830880253186 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12319704516) h58 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h60 : windowFirstSum (tableWindow 9) 60 ≤ ((843148341260 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12268088074) h59 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h61 : windowFirstSum (tableWindow 9) 61 ≤ ((855365202197 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12216860937) h60 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h62 : windowFirstSum (tableWindow 9) 62 ≤ ((867531221566 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12166019369) h61 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h63 : windowFirstSum (tableWindow 9) 63 ≤ ((879646781255 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12115559689) h62 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h64 : windowFirstSum (tableWindow 9) 64 ≤ ((891712259520 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12065478265) h63 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h65 : windowFirstSum (tableWindow 9) 65 ≤ ((903728031043 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12015771523) h64 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h66 : windowFirstSum (tableWindow 9) 66 ≤ ((915694466980 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11966435937) h65 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h67 : windowFirstSum (tableWindow 9) 67 ≤ ((927611935013 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11917468033) h66 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h68 : windowFirstSum (tableWindow 9) 68 ≤ ((939480799399 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11868864386) h67 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h69 : windowFirstSum (tableWindow 9) 69 ≤ ((951301421022 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11820621623) h68 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h70 : windowFirstSum (tableWindow 9) 70 ≤ ((963074157437 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11772736415) h69 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h71 : windowFirstSum (tableWindow 9) 71 ≤ ((974799362920 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11725205483) h70 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h72 : windowFirstSum (tableWindow 9) 72 ≤ ((986477388514 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11678025594) h71 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h73 : windowFirstSum (tableWindow 9) 73 ≤ ((998108582075 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11631193561) h72 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h74 : windowFirstSum (tableWindow 9) 74 ≤ ((1009693288318 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11584706243) h73 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h75 : windowFirstSum (tableWindow 9) 75 ≤ ((1021231848860 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11538560542) h74 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h76 : windowFirstSum (tableWindow 9) 76 ≤ ((1032724602264 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11492753404) h75 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h77 : windowFirstSum (tableWindow 9) 77 ≤ ((1044171884081 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11447281817) h76 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h78 : windowFirstSum (tableWindow 9) 78 ≤ ((1055574026895 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11402142814) h77 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h79 : windowFirstSum (tableWindow 9) 79 ≤ ((1066931360362 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11357333467) h78 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h80 : windowFirstSum (tableWindow 9) 80 ≤ ((1078244211252 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11312850890) h79 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h81 : windowFirstSum (tableWindow 9) 81 ≤ ((1089512903489 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11268692237) h80 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h82 : windowFirstSum (tableWindow 9) 82 ≤ ((1100737758190 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11224854701) h81 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h83 : windowFirstSum (tableWindow 9) 83 ≤ ((1111919093705 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11181335515) h82 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h84 : windowFirstSum (tableWindow 9) 84 ≤ ((1123057225654 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11138131949) h83 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h85 : windowFirstSum (tableWindow 9) 85 ≤ ((1134152466967 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11095241313) h84 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h86 : windowFirstSum (tableWindow 9) 86 ≤ ((1145205127918 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11052660951) h85 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h87 : windowFirstSum (tableWindow 9) 87 ≤ ((1156215516164 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11010388246) h86 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h88 : windowFirstSum (tableWindow 9) 88 ≤ ((1167183936779 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10968420615) h87 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h89 : windowFirstSum (tableWindow 9) 89 ≤ ((1178110692293 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10926755514) h88 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h90 : windowFirstSum (tableWindow 9) 90 ≤ ((1188996082722 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10885390429) h89 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h91 : windowFirstSum (tableWindow 9) 91 ≤ ((1199840405606 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10844322884) h90 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h92 : windowFirstSum (tableWindow 9) 92 ≤ ((1210643956042 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10803550436) h91 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h93 : windowFirstSum (tableWindow 9) 93 ≤ ((1221407026715 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10763070673) h92 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h94 : windowFirstSum (tableWindow 9) 94 ≤ ((1232129907935 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10722881220) h93 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h95 : windowFirstSum (tableWindow 9) 95 ≤ ((1242812887665 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10682979730) h94 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h96 : windowFirstSum (tableWindow 9) 96 ≤ ((1253456251555 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10643363890) h95 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h97 : windowFirstSum (tableWindow 9) 97 ≤ ((1264060282973 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10604031418) h96 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h98 : windowFirstSum (tableWindow 9) 98 ≤ ((1274625263037 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10564980064) h97 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h99 : windowFirstSum (tableWindow 9) 99 ≤ ((1285151470643 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10526207606) h98 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h100 : windowFirstSum (tableWindow 9) 100 ≤ ((1295639182496 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10487711853) h99 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h101 : windowFirstSum (tableWindow 9) 101 ≤ ((1306088673140 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10449490644) h100 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h102 : windowFirstSum (tableWindow 9) 102 ≤ ((1316500214987 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10411541847) h101 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h103 : windowFirstSum (tableWindow 9) 103 ≤ ((1326874078346 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10373863359) h102 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h104 : windowFirstSum (tableWindow 9) 104 ≤ ((1337210531449 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10336453103) h103 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h105 : windowFirstSum (tableWindow 9) 105 ≤ ((1347509840481 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10299309032) h104 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h106 : windowFirstSum (tableWindow 9) 106 ≤ ((1357772269606 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10262429125) h105 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h107 : windowFirstSum (tableWindow 9) 107 ≤ ((1367998080997 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10225811391) h106 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h108 : windowFirstSum (tableWindow 9) 108 ≤ ((1378187534858 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10189453861) h107 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h109 : windowFirstSum (tableWindow 9) 109 ≤ ((1388340889454 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10153354596) h108 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h110 : windowFirstSum (tableWindow 9) 110 ≤ ((1398458401135 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10117511681) h109 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h111 : windowFirstSum (tableWindow 9) 111 ≤ ((1408540324362 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10081923227) h110 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h112 : windowFirstSum (tableWindow 9) 112 ≤ ((1418586911733 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10046587371) h111 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h113 : windowFirstSum (tableWindow 9) 113 ≤ ((1428598414006 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10011502273) h112 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h114 : windowFirstSum (tableWindow 9) 114 ≤ ((1438575080126 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9976666120) h113 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h115 : windowFirstSum (tableWindow 9) 115 ≤ ((1448517157246 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9942077120) h114 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h116 : windowFirstSum (tableWindow 9) 116 ≤ ((1458424890753 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9907733507) h115 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h117 : windowFirstSum (tableWindow 9) 117 ≤ ((1468298524291 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9873633538) h116 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h118 : windowFirstSum (tableWindow 9) 118 ≤ ((1478138299785 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9839775494) h117 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h119 : windowFirstSum (tableWindow 9) 119 ≤ ((1487944457462 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9806157677) h118 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h120 : windowFirstSum (tableWindow 9) 120 ≤ ((1497717235874 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9772778412) h119 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h121 : windowFirstSum (tableWindow 9) 121 ≤ ((1507456871922 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9739636048) h120 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h122 : windowFirstSum (tableWindow 9) 122 ≤ ((1517163600876 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9706728954) h121 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h123 : windowFirstSum (tableWindow 9) 123 ≤ ((1526837656398 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9674055522) h122 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h124 : windowFirstSum (tableWindow 9) 124 ≤ ((1536479270562 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9641614164) h123 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h125 : windowFirstSum (tableWindow 9) 125 ≤ ((1546088673877 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9609403315) h124 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h126 : windowFirstSum (tableWindow 9) 126 ≤ ((1555666095306 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9577421429) h125 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h127 : windowFirstSum (tableWindow 9) 127 ≤ ((1565211762288 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9545666982) h126 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h128 : windowFirstSum (tableWindow 9) 128 ≤ ((1574725900756 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9514138468) h127 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h129 : windowFirstSum (tableWindow 9) 129 ≤ ((1584208735161 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9482834405) h128 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h130 : windowFirstSum (tableWindow 9) 130 ≤ ((1593660488488 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9451753327) h129 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h131 : windowFirstSum (tableWindow 9) 131 ≤ ((1603081382278 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9420893790) h130 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h132 : windowFirstSum (tableWindow 9) 132 ≤ ((1612471636646 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9390254368) h131 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h133 : windowFirstSum (tableWindow 9) 133 ≤ ((1621831470301 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9359833655) h132 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h134 : windowFirstSum (tableWindow 9) 134 ≤ ((1631161100565 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9329630264) h133 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h135 : windowFirstSum (tableWindow 9) 135 ≤ ((1640460743389 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9299642824) h134 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h136 : windowFirstSum (tableWindow 9) 136 ≤ ((1649730613376 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9269869987) h135 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h137 : windowFirstSum (tableWindow 9) 137 ≤ ((1658970923795 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9240310419) h136 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h138 : windowFirstSum (tableWindow 9) 138 ≤ ((1668181886602 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9210962807) h137 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h139 : windowFirstSum (tableWindow 9) 139 ≤ ((1677363712456 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9181825854) h138 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h140 : windowFirstSum (tableWindow 9) 140 ≤ ((1686516610737 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9152898281) h139 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h141 : windowFirstSum (tableWindow 9) 141 ≤ ((1695640789563 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9124178826) h140 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h142 : windowFirstSum (tableWindow 9) 142 ≤ ((1704736455809 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9095666246) h141 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h143 : windowFirstSum (tableWindow 9) 143 ≤ ((1713803815121 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9067359312) h142 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h144 : windowFirstSum (tableWindow 9) 144 ≤ ((1722843071936 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9039256815) h143 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h145 : windowFirstSum (tableWindow 9) 145 ≤ ((1731854429496 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9011357560) h144 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h146 : windowFirstSum (tableWindow 9) 146 ≤ ((1740838089867 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8983660371) h145 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h147 : windowFirstSum (tableWindow 9) 147 ≤ ((1749794253952 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8956164085) h146 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h148 : windowFirstSum (tableWindow 9) 148 ≤ ((1758723121511 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8928867559) h147 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h149 : windowFirstSum (tableWindow 9) 149 ≤ ((1767624891173 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8901769662) h148 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h150 : windowFirstSum (tableWindow 9) 150 ≤ ((1776499760454 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8874869281) h149 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h151 : windowFirstSum (tableWindow 9) 151 ≤ ((1785347925774 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8848165320) h150 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h152 : windowFirstSum (tableWindow 9) 152 ≤ ((1794169582468 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8821656694) h151 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h153 : windowFirstSum (tableWindow 9) 153 ≤ ((1802964924806 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8795342338) h152 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h154 : windowFirstSum (tableWindow 9) 154 ≤ ((1811734146006 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8769221200) h153 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h155 : windowFirstSum (tableWindow 9) 155 ≤ ((1820477438248 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8743292242) h154 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h156 : windowFirstSum (tableWindow 9) 156 ≤ ((1829194992690 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8717554442) h155 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h157 : windowFirstSum (tableWindow 9) 157 ≤ ((1837886999484 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8692006794) h156 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h158 : windowFirstSum (tableWindow 9) 158 ≤ ((1846553647789 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8666648305) h157 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h159 : windowFirstSum (tableWindow 9) 159 ≤ ((1855195125784 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8641477995) h158 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h160 : windowFirstSum (tableWindow 9) 160 ≤ ((1863811620686 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8616494902) h159 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h161 : windowFirstSum (tableWindow 9) 161 ≤ ((1872403318761 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8591698075) h160 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h162 : windowFirstSum (tableWindow 9) 162 ≤ ((1880970405340 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8567086579) h161 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h163 : windowFirstSum (tableWindow 9) 163 ≤ ((1889513064832 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8542659492) h162 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h164 : windowFirstSum (tableWindow 9) 164 ≤ ((1898031480738 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8518415906) h163 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h165 : windowFirstSum (tableWindow 9) 165 ≤ ((1906525835664 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8494354926) h164 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h166 : windowFirstSum (tableWindow 9) 166 ≤ ((1914996311335 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8470475671) h165 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h167 : windowFirstSum (tableWindow 9) 167 ≤ ((1923443088611 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8446777276) h166 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h168 : windowFirstSum (tableWindow 9) 168 ≤ ((1931866347495 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8423258884) h167 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h169 : windowFirstSum (tableWindow 9) 169 ≤ ((1940266267151 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8399919656) h168 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h170 : windowFirstSum (tableWindow 9) 170 ≤ ((1948643025916 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8376758765) h169 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h171 : windowFirstSum (tableWindow 9) 171 ≤ ((1956996801311 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8353775395) h170 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h172 : windowFirstSum (tableWindow 9) 172 ≤ ((1965327770057 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8330968746) h171 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h173 : windowFirstSum (tableWindow 9) 173 ≤ ((1973636108085 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8308338028) h172 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h174 : windowFirstSum (tableWindow 9) 174 ≤ ((1981921990551 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8285882466) h173 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h175 : windowFirstSum (tableWindow 9) 175 ≤ ((1990185591847 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8263601296) h174 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h176 : windowFirstSum (tableWindow 9) 176 ≤ ((1998427085615 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8241493768) h175 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h177 : windowFirstSum (tableWindow 9) 177 ≤ ((2006646644759 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8219559144) h176 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h178 : windowFirstSum (tableWindow 9) 178 ≤ ((2014844441457 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8197796698) h177 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h179 : windowFirstSum (tableWindow 9) 179 ≤ ((2023020647173 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8176205716) h178 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h180 : windowFirstSum (tableWindow 9) 180 ≤ ((2031175432671 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8154785498) h179 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  norm_num at h180 ⊢
  linarith only [h180]

end Subcubic
