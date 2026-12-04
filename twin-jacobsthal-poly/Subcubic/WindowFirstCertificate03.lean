import Subcubic.WindowMainQuadrature

/-! Generated certificate; every upward-rounded term is checked by Lean. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic

theorem window_first_certificate_03 :
    windowFirstSum (tableWindow 2) 180 ≤ (211394716/10^8 : ℝ) := by
  have h0 : windowFirstSum (tableWindow 2) 0 ≤ ((0 : ℕ) : ℝ)/10^12 := by simp [windowFirstSum]
  have h1 : windowFirstSum (tableWindow 2) 1 ≤ ((16892598939 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16892598939) h0 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h2 : windowFirstSum (tableWindow 2) 2 ≤ ((33696792887 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16804193948) h1 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h3 : windowFirstSum (tableWindow 2) 3 ≤ ((50413384705 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16716591818) h2 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h4 : windowFirstSum (tableWindow 2) 4 ≤ ((67043166877 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16629782172) h3 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h5 : windowFirstSum (tableWindow 2) 5 ≤ ((83586921691 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16543754814) h4 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h6 : windowFirstSum (tableWindow 2) 6 ≤ ((100045421422 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16458499731) h5 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h7 : windowFirstSum (tableWindow 2) 7 ≤ ((116419428508 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16374007086) h6 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h8 : windowFirstSum (tableWindow 2) 8 ≤ ((132709695722 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16290267214) h7 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h9 : windowFirstSum (tableWindow 2) 9 ≤ ((148916966341 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16207270619) h8 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h10 : windowFirstSum (tableWindow 2) 10 ≤ ((165041974312 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16125007971) h9 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h11 : windowFirstSum (tableWindow 2) 11 ≤ ((181085444414 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16043470102) h10 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h12 : windowFirstSum (tableWindow 2) 12 ≤ ((197048092416 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15962648002) h11 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h13 : windowFirstSum (tableWindow 2) 13 ≤ ((212930625234 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15882532818) h12 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h14 : windowFirstSum (tableWindow 2) 14 ≤ ((228733741081 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15803115847) h13 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h15 : windowFirstSum (tableWindow 2) 15 ≤ ((244458129618 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15724388537) h14 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h16 : windowFirstSum (tableWindow 2) 16 ≤ ((260104472097 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15646342479) h15 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h17 : windowFirstSum (tableWindow 2) 17 ≤ ((275673441506 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15568969409) h16 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h18 : windowFirstSum (tableWindow 2) 18 ≤ ((291165702710 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15492261204) h17 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h19 : windowFirstSum (tableWindow 2) 19 ≤ ((306581912585 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15416209875) h18 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h20 : windowFirstSum (tableWindow 2) 20 ≤ ((321922720154 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15340807569) h19 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h21 : windowFirstSum (tableWindow 2) 21 ≤ ((337188766719 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15266046565) h20 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h22 : windowFirstSum (tableWindow 2) 22 ≤ ((352380685989 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15191919270) h21 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h23 : windowFirstSum (tableWindow 2) 23 ≤ ((367499104207 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15118418218) h22 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h24 : windowFirstSum (tableWindow 2) 24 ≤ ((382544640273 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15045536066) h23 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h25 : windowFirstSum (tableWindow 2) 25 ≤ ((397517905867 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14973265594) h24 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h26 : windowFirstSum (tableWindow 2) 26 ≤ ((412419505566 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14901599699) h25 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h27 : windowFirstSum (tableWindow 2) 27 ≤ ((427250036961 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14830531395) h26 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h28 : windowFirstSum (tableWindow 2) 28 ≤ ((442010090772 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14760053811) h27 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h29 : windowFirstSum (tableWindow 2) 29 ≤ ((456700250959 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14690160187) h28 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h30 : windowFirstSum (tableWindow 2) 30 ≤ ((471321094834 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14620843875) h29 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h31 : windowFirstSum (tableWindow 2) 31 ≤ ((485873193166 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14552098332) h30 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h32 : windowFirstSum (tableWindow 2) 32 ≤ ((500357110288 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14483917122) h31 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h33 : windowFirstSum (tableWindow 2) 33 ≤ ((514773404200 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14416293912) h32 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h34 : windowFirstSum (tableWindow 2) 34 ≤ ((529122626671 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14349222471) h33 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h35 : windowFirstSum (tableWindow 2) 35 ≤ ((543405323340 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14282696669) h34 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h36 : windowFirstSum (tableWindow 2) 36 ≤ ((557622033810 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14216710470) h35 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h37 : windowFirstSum (tableWindow 2) 37 ≤ ((571773291746 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14151257936) h36 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h38 : windowFirstSum (tableWindow 2) 38 ≤ ((585859624971 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14086333225) h37 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h39 : windowFirstSum (tableWindow 2) 39 ≤ ((599881555554 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14021930583) h38 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h40 : windowFirstSum (tableWindow 2) 40 ≤ ((613839599904 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13958044350) h39 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h41 : windowFirstSum (tableWindow 2) 41 ≤ ((627734268858 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13894668954) h40 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h42 : windowFirstSum (tableWindow 2) 42 ≤ ((641566067766 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13831798908) h41 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h43 : windowFirstSum (tableWindow 2) 43 ≤ ((655335496579 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13769428813) h42 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h44 : windowFirstSum (tableWindow 2) 44 ≤ ((669043049932 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13707553353) h43 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h45 : windowFirstSum (tableWindow 2) 45 ≤ ((682689217226 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13646167294) h44 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h46 : windowFirstSum (tableWindow 2) 46 ≤ ((696274482709 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13585265483) h45 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h47 : windowFirstSum (tableWindow 2) 47 ≤ ((709799325556 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13524842847) h46 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h48 : windowFirstSum (tableWindow 2) 48 ≤ ((723264219946 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13464894390) h47 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h49 : windowFirstSum (tableWindow 2) 49 ≤ ((736669635139 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13405415193) h48 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h50 : windowFirstSum (tableWindow 2) 50 ≤ ((750016035550 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13346400411) h49 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h51 : windowFirstSum (tableWindow 2) 51 ≤ ((763303880825 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13287845275) h50 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h52 : windowFirstSum (tableWindow 2) 52 ≤ ((776533625911 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13229745086) h51 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h53 : windowFirstSum (tableWindow 2) 53 ≤ ((789705721128 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13172095217) h52 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h54 : windowFirstSum (tableWindow 2) 54 ≤ ((802820612239 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13114891111) h53 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h55 : windowFirstSum (tableWindow 2) 55 ≤ ((815878740517 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13058128278) h54 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h56 : windowFirstSum (tableWindow 2) 56 ≤ ((828880542816 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13001802299) h55 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h57 : windowFirstSum (tableWindow 2) 57 ≤ ((841826451632 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12945908816) h56 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h58 : windowFirstSum (tableWindow 2) 58 ≤ ((854716895173 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12890443541) h57 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h59 : windowFirstSum (tableWindow 2) 59 ≤ ((867552297419 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12835402246) h58 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h60 : windowFirstSum (tableWindow 2) 60 ≤ ((880333078186 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12780780767) h59 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h61 : windowFirstSum (tableWindow 2) 61 ≤ ((893059653188 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12726575002) h60 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h62 : windowFirstSum (tableWindow 2) 62 ≤ ((905732434097 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12672780909) h61 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h63 : windowFirstSum (tableWindow 2) 63 ≤ ((918351828604 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12619394507) h62 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h64 : windowFirstSum (tableWindow 2) 64 ≤ ((930918240473 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12566411869) h63 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h65 : windowFirstSum (tableWindow 2) 65 ≤ ((943432069604 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12513829131) h64 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h66 : windowFirstSum (tableWindow 2) 66 ≤ ((955893712086 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12461642482) h65 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h67 : windowFirstSum (tableWindow 2) 67 ≤ ((968303560254 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12409848168) h66 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h68 : windowFirstSum (tableWindow 2) 68 ≤ ((980662002741 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12358442487) h67 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h69 : windowFirstSum (tableWindow 2) 69 ≤ ((992969424535 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12307421794) h68 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h70 : windowFirstSum (tableWindow 2) 70 ≤ ((1005226207029 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12256782494) h69 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h71 : windowFirstSum (tableWindow 2) 71 ≤ ((1017432728075 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12206521046) h70 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h72 : windowFirstSum (tableWindow 2) 72 ≤ ((1029589362032 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12156633957) h71 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h73 : windowFirstSum (tableWindow 2) 73 ≤ ((1041696479819 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12107117787) h72 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h74 : windowFirstSum (tableWindow 2) 74 ≤ ((1053754448963 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12057969144) h73 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h75 : windowFirstSum (tableWindow 2) 75 ≤ ((1065763633647 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12009184684) h74 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h76 : windowFirstSum (tableWindow 2) 76 ≤ ((1077724394758 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11960761111) h75 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h77 : windowFirstSum (tableWindow 2) 77 ≤ ((1089637089934 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11912695176) h76 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h78 : windowFirstSum (tableWindow 2) 78 ≤ ((1101502073609 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11864983675) h77 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h79 : windowFirstSum (tableWindow 2) 79 ≤ ((1113319697060 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11817623451) h78 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h80 : windowFirstSum (tableWindow 2) 80 ≤ ((1125090308450 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11770611390) h79 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h81 : windowFirstSum (tableWindow 2) 81 ≤ ((1136814252873 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11723944423) h80 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h82 : windowFirstSum (tableWindow 2) 82 ≤ ((1148491872396 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11677619523) h81 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h83 : windowFirstSum (tableWindow 2) 83 ≤ ((1160123506102 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11631633706) h82 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h84 : windowFirstSum (tableWindow 2) 84 ≤ ((1171709490132 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11585984030) h83 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h85 : windowFirstSum (tableWindow 2) 85 ≤ ((1183250157726 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11540667594) h84 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h86 : windowFirstSum (tableWindow 2) 86 ≤ ((1194745839263 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11495681537) h85 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h87 : windowFirstSum (tableWindow 2) 87 ≤ ((1206196862300 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11451023037) h86 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h88 : windowFirstSum (tableWindow 2) 88 ≤ ((1217603551613 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11406689313) h87 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h89 : windowFirstSum (tableWindow 2) 89 ≤ ((1228966229234 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11362677621) h88 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h90 : windowFirstSum (tableWindow 2) 90 ≤ ((1240285214490 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11318985256) h89 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h91 : windowFirstSum (tableWindow 2) 91 ≤ ((1251560824040 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11275609550) h90 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h92 : windowFirstSum (tableWindow 2) 92 ≤ ((1262793371911 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11232547871) h91 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h93 : windowFirstSum (tableWindow 2) 93 ≤ ((1273983169535 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11189797624) h92 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h94 : windowFirstSum (tableWindow 2) 94 ≤ ((1285130525783 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11147356248) h93 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h95 : windowFirstSum (tableWindow 2) 95 ≤ ((1296235747004 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11105221221) h94 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h96 : windowFirstSum (tableWindow 2) 96 ≤ ((1307299137055 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11063390051) h95 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h97 : windowFirstSum (tableWindow 2) 97 ≤ ((1318320997337 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11021860282) h96 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h98 : windowFirstSum (tableWindow 2) 98 ≤ ((1329301626829 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10980629492) h97 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h99 : windowFirstSum (tableWindow 2) 99 ≤ ((1340241322120 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10939695291) h98 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h100 : windowFirstSum (tableWindow 2) 100 ≤ ((1351140377443 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10899055323) h99 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h101 : windowFirstSum (tableWindow 2) 101 ≤ ((1361999084704 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10858707261) h100 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h102 : windowFirstSum (tableWindow 2) 102 ≤ ((1372817733517 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10818648813) h101 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h103 : windowFirstSum (tableWindow 2) 103 ≤ ((1383596611233 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10778877716) h102 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h104 : windowFirstSum (tableWindow 2) 104 ≤ ((1394336002971 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10739391738) h103 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h105 : windowFirstSum (tableWindow 2) 105 ≤ ((1405036191649 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10700188678) h104 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h106 : windowFirstSum (tableWindow 2) 106 ≤ ((1415697458011 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10661266362) h105 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h107 : windowFirstSum (tableWindow 2) 107 ≤ ((1426320080660 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10622622649) h106 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h108 : windowFirstSum (tableWindow 2) 108 ≤ ((1436904336085 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10584255425) h107 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h109 : windowFirstSum (tableWindow 2) 109 ≤ ((1447450498689 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10546162604) h108 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h110 : windowFirstSum (tableWindow 2) 110 ≤ ((1457958840818 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10508342129) h109 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h111 : windowFirstSum (tableWindow 2) 111 ≤ ((1468429632788 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10470791970) h110 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h112 : windowFirstSum (tableWindow 2) 112 ≤ ((1478863142912 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10433510124) h111 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h113 : windowFirstSum (tableWindow 2) 113 ≤ ((1489259637529 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10396494617) h112 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h114 : windowFirstSum (tableWindow 2) 114 ≤ ((1499619381027 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10359743498) h113 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h115 : windowFirstSum (tableWindow 2) 115 ≤ ((1509942635873 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10323254846) h114 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h116 : windowFirstSum (tableWindow 2) 116 ≤ ((1520229662635 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10287026762) h115 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h117 : windowFirstSum (tableWindow 2) 117 ≤ ((1530480720010 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10251057375) h116 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h118 : windowFirstSum (tableWindow 2) 118 ≤ ((1540696064848 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10215344838) h117 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h119 : windowFirstSum (tableWindow 2) 119 ≤ ((1550875952177 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10179887329) h118 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h120 : windowFirstSum (tableWindow 2) 120 ≤ ((1561020635227 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10144683050) h119 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h121 : windowFirstSum (tableWindow 2) 121 ≤ ((1571130365456 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10109730229) h120 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h122 : windowFirstSum (tableWindow 2) 122 ≤ ((1581205392570 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10075027114) h121 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h123 : windowFirstSum (tableWindow 2) 123 ≤ ((1591245964550 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10040571980) h122 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h124 : windowFirstSum (tableWindow 2) 124 ≤ ((1601252327674 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10006363124) h123 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h125 : windowFirstSum (tableWindow 2) 125 ≤ ((1611224726539 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9972398865) h124 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h126 : windowFirstSum (tableWindow 2) 126 ≤ ((1621163404084 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9938677545) h125 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h127 : windowFirstSum (tableWindow 2) 127 ≤ ((1631068601612 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9905197528) h126 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h128 : windowFirstSum (tableWindow 2) 128 ≤ ((1640940558814 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9871957202) h127 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h129 : windowFirstSum (tableWindow 2) 129 ≤ ((1650779513787 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9838954973) h128 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h130 : windowFirstSum (tableWindow 2) 130 ≤ ((1660585703058 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9806189271) h129 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h131 : windowFirstSum (tableWindow 2) 131 ≤ ((1670359361604 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9773658546) h130 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h132 : windowFirstSum (tableWindow 2) 132 ≤ ((1680100722875 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9741361271) h131 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h133 : windowFirstSum (tableWindow 2) 133 ≤ ((1689810018812 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9709295937) h132 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h134 : windowFirstSum (tableWindow 2) 134 ≤ ((1699487479868 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9677461056) h133 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h135 : windowFirstSum (tableWindow 2) 135 ≤ ((1709133335029 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9645855161) h134 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h136 : windowFirstSum (tableWindow 2) 136 ≤ ((1718747811834 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9614476805) h135 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h137 : windowFirstSum (tableWindow 2) 137 ≤ ((1728331136392 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9583324558) h136 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h138 : windowFirstSum (tableWindow 2) 138 ≤ ((1737883533405 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9552397013) h137 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h139 : windowFirstSum (tableWindow 2) 139 ≤ ((1747405226186 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9521692781) h138 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h140 : windowFirstSum (tableWindow 2) 140 ≤ ((1756896436676 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9491210490) h139 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h141 : windowFirstSum (tableWindow 2) 141 ≤ ((1766357385466 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9460948790) h140 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h142 : windowFirstSum (tableWindow 2) 142 ≤ ((1775788291812 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9430906346) h141 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h143 : windowFirstSum (tableWindow 2) 143 ≤ ((1785189373657 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9401081845) h142 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h144 : windowFirstSum (tableWindow 2) 144 ≤ ((1794560847645 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9371473988) h143 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h145 : windowFirstSum (tableWindow 2) 145 ≤ ((1803902929144 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9342081499) h144 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h146 : windowFirstSum (tableWindow 2) 146 ≤ ((1813215832259 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9312903115) h145 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h147 : windowFirstSum (tableWindow 2) 147 ≤ ((1822499769852 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9283937593) h146 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h148 : windowFirstSum (tableWindow 2) 148 ≤ ((1831754953559 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9255183707) h147 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h149 : windowFirstSum (tableWindow 2) 149 ≤ ((1840981593806 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9226640247) h148 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h150 : windowFirstSum (tableWindow 2) 150 ≤ ((1850179899828 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9198306022) h149 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h151 : windowFirstSum (tableWindow 2) 151 ≤ ((1859350079684 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9170179856) h150 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h152 : windowFirstSum (tableWindow 2) 152 ≤ ((1868492340275 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9142260591) h151 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h153 : windowFirstSum (tableWindow 2) 153 ≤ ((1877606887360 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9114547085) h152 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h154 : windowFirstSum (tableWindow 2) 154 ≤ ((1886693925571 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9087038211) h153 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h155 : windowFirstSum (tableWindow 2) 155 ≤ ((1895753658431 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9059732860) h154 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h156 : windowFirstSum (tableWindow 2) 156 ≤ ((1904786288369 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9032629938) h155 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h157 : windowFirstSum (tableWindow 2) 157 ≤ ((1913792016736 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9005728367) h156 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h158 : windowFirstSum (tableWindow 2) 158 ≤ ((1922771043822 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8979027086) h157 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h159 : windowFirstSum (tableWindow 2) 159 ≤ ((1931723568868 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8952525046) h158 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h160 : windowFirstSum (tableWindow 2) 160 ≤ ((1940649790086 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8926221218) h159 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h161 : windowFirstSum (tableWindow 2) 161 ≤ ((1949549904670 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8900114584) h160 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h162 : windowFirstSum (tableWindow 2) 162 ≤ ((1958424108814 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8874204144) h161 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h163 : windowFirstSum (tableWindow 2) 163 ≤ ((1967272597726 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8848488912) h162 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h164 : windowFirstSum (tableWindow 2) 164 ≤ ((1976095565643 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8822967917) h163 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h165 : windowFirstSum (tableWindow 2) 165 ≤ ((1984893205846 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8797640203) h164 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h166 : windowFirstSum (tableWindow 2) 166 ≤ ((1993665710673 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8772504827) h165 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h167 : windowFirstSum (tableWindow 2) 167 ≤ ((2002413271535 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8747560862) h166 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h168 : windowFirstSum (tableWindow 2) 168 ≤ ((2011136078930 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8722807395) h167 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h169 : windowFirstSum (tableWindow 2) 169 ≤ ((2019834322458 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8698243528) h168 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h170 : windowFirstSum (tableWindow 2) 170 ≤ ((2028508190833 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8673868375) h169 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h171 : windowFirstSum (tableWindow 2) 171 ≤ ((2037157871901 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8649681068) h170 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h172 : windowFirstSum (tableWindow 2) 172 ≤ ((2045783552649 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8625680748) h171 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h173 : windowFirstSum (tableWindow 2) 173 ≤ ((2054385419221 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8601866572) h172 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h174 : windowFirstSum (tableWindow 2) 174 ≤ ((2062963656934 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8578237713) h173 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h175 : windowFirstSum (tableWindow 2) 175 ≤ ((2071518450288 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8554793354) h174 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h176 : windowFirstSum (tableWindow 2) 176 ≤ ((2080049982981 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8531532693) h175 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h177 : windowFirstSum (tableWindow 2) 177 ≤ ((2088558437923 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8508454942) h176 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h178 : windowFirstSum (tableWindow 2) 178 ≤ ((2097043997249 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8485559326) h177 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h179 : windowFirstSum (tableWindow 2) 179 ≤ ((2105506842332 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8462845083) h178 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h180 : windowFirstSum (tableWindow 2) 180 ≤ ((2113947153795 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8440311463) h179 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  norm_num at h180 ⊢
  linarith only [h180]

end Subcubic
