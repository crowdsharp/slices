import Subcubic.WindowMainQuadrature

/-! Generated certificate; every upward-rounded term is checked by Lean. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic

theorem window_first_certificate_08 :
    windowFirstSum (tableWindow 7) 180 ≤ (217206512/10^8 : ℝ) := by
  have h0 : windowFirstSum (tableWindow 7) 0 ≤ ((0 : ℕ) : ℝ)/10^12 := by simp [windowFirstSum]
  have h1 : windowFirstSum (tableWindow 7) 1 ≤ ((17567811799 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 17567811799) h0 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h2 : windowFirstSum (tableWindow 7) 2 ≤ ((35039927126 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 17472115327) h1 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h3 : windowFirstSum (tableWindow 7) 3 ≤ ((52417250074 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 17377322948) h2 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h4 : windowFirstSum (tableWindow 7) 4 ≤ ((69700672522 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 17283422448) h3 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h5 : windowFirstSum (tableWindow 7) 5 ≤ ((86891074358 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 17190401836) h4 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h6 : windowFirstSum (tableWindow 7) 6 ≤ ((103989323705 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 17098249347) h5 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h7 : windowFirstSum (tableWindow 7) 7 ≤ ((120996277132 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 17006953427) h6 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h8 : windowFirstSum (tableWindow 7) 8 ≤ ((137912779868 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16916502736) h7 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h9 : windowFirstSum (tableWindow 7) 9 ≤ ((154739666007 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16826886139) h8 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h10 : windowFirstSum (tableWindow 7) 10 ≤ ((171477758712 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16738092705) h9 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h11 : windowFirstSum (tableWindow 7) 11 ≤ ((188127870410 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16650111698) h10 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h12 : windowFirstSum (tableWindow 7) 12 ≤ ((204690802986 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16562932576) h11 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h13 : windowFirstSum (tableWindow 7) 13 ≤ ((221167347974 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16476544988) h12 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h14 : windowFirstSum (tableWindow 7) 14 ≤ ((237558286739 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16390938765) h13 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h15 : windowFirstSum (tableWindow 7) 15 ≤ ((253864390659 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16306103920) h14 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h16 : windowFirstSum (tableWindow 7) 16 ≤ ((270086421304 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16222030645) h15 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h17 : windowFirstSum (tableWindow 7) 17 ≤ ((286225130606 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16138709302) h16 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h18 : windowFirstSum (tableWindow 7) 18 ≤ ((302281261031 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 16056130425) h17 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h19 : windowFirstSum (tableWindow 7) 19 ≤ ((318255545744 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15974284713) h18 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h20 : windowFirstSum (tableWindow 7) 20 ≤ ((334148708773 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15893163029) h19 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h21 : windowFirstSum (tableWindow 7) 21 ≤ ((349961465166 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15812756393) h20 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h22 : windowFirstSum (tableWindow 7) 22 ≤ ((365694521148 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15733055982) h21 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h23 : windowFirstSum (tableWindow 7) 23 ≤ ((381348574274 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15654053126) h22 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h24 : windowFirstSum (tableWindow 7) 24 ≤ ((396924313577 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15575739303) h23 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h25 : windowFirstSum (tableWindow 7) 25 ≤ ((412422419715 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15498106138) h24 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h26 : windowFirstSum (tableWindow 7) 26 ≤ ((427843565114 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15421145399) h25 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h27 : windowFirstSum (tableWindow 7) 27 ≤ ((443188414109 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15344848995) h26 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h28 : windowFirstSum (tableWindow 7) 28 ≤ ((458457623081 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15269208972) h27 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h29 : windowFirstSum (tableWindow 7) 29 ≤ ((473651840592 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15194217511) h28 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h30 : windowFirstSum (tableWindow 7) 30 ≤ ((488771707515 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15119866923) h29 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h31 : windowFirstSum (tableWindow 7) 31 ≤ ((503817857167 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 15046149652) h30 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h32 : windowFirstSum (tableWindow 7) 32 ≤ ((518790915433 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14973058266) h31 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h33 : windowFirstSum (tableWindow 7) 33 ≤ ((533691500889 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14900585456) h32 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h34 : windowFirstSum (tableWindow 7) 34 ≤ ((548520224927 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14828724038) h33 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h35 : windowFirstSum (tableWindow 7) 35 ≤ ((563277691871 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14757466944) h34 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h36 : windowFirstSum (tableWindow 7) 36 ≤ ((577964499096 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14686807225) h35 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h37 : windowFirstSum (tableWindow 7) 37 ≤ ((592581237142 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14616738046) h36 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h38 : windowFirstSum (tableWindow 7) 38 ≤ ((607128489825 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14547252683) h37 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h39 : windowFirstSum (tableWindow 7) 39 ≤ ((621606834349 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14478344524) h38 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h40 : windowFirstSum (tableWindow 7) 40 ≤ ((636016841412 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14410007063) h39 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h41 : windowFirstSum (tableWindow 7) 41 ≤ ((650359075314 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14342233902) h40 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h42 : windowFirstSum (tableWindow 7) 42 ≤ ((664634094058 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14275018744) h41 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h43 : windowFirstSum (tableWindow 7) 43 ≤ ((678842449454 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14208355396) h42 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h44 : windowFirstSum (tableWindow 7) 44 ≤ ((692984687218 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14142237764) h43 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h45 : windowFirstSum (tableWindow 7) 45 ≤ ((707061347069 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14076659851) h44 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h46 : windowFirstSum (tableWindow 7) 46 ≤ ((721072962827 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 14011615758) h45 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h47 : windowFirstSum (tableWindow 7) 47 ≤ ((735020062506 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13947099679) h46 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h48 : windowFirstSum (tableWindow 7) 48 ≤ ((748903168405 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13883105899) h47 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h49 : windowFirstSum (tableWindow 7) 49 ≤ ((762722797201 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13819628796) h48 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h50 : windowFirstSum (tableWindow 7) 50 ≤ ((776479460037 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13756662836) h49 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h51 : windowFirstSum (tableWindow 7) 51 ≤ ((790173662608 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13694202571) h50 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h52 : windowFirstSum (tableWindow 7) 52 ≤ ((803805905248 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13632242640) h51 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h53 : windowFirstSum (tableWindow 7) 53 ≤ ((817376683015 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13570777767) h52 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h54 : windowFirstSum (tableWindow 7) 54 ≤ ((830886485770 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13509802755) h53 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h55 : windowFirstSum (tableWindow 7) 55 ≤ ((844335798262 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13449312492) h54 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h56 : windowFirstSum (tableWindow 7) 56 ≤ ((857725100204 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13389301942) h55 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h57 : windowFirstSum (tableWindow 7) 57 ≤ ((871054866353 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13329766149) h56 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h58 : windowFirstSum (tableWindow 7) 58 ≤ ((884325566586 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13270700233) h57 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h59 : windowFirstSum (tableWindow 7) 59 ≤ ((897537665974 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13212099388) h58 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h60 : windowFirstSum (tableWindow 7) 60 ≤ ((910691624859 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13153958885) h59 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h61 : windowFirstSum (tableWindow 7) 61 ≤ ((923787898922 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13096274063) h60 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h62 : windowFirstSum (tableWindow 7) 62 ≤ ((936826939258 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 13039040336) h61 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h63 : windowFirstSum (tableWindow 7) 63 ≤ ((949809192443 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12982253185) h62 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h64 : windowFirstSum (tableWindow 7) 64 ≤ ((962735100604 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12925908161) h63 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h65 : windowFirstSum (tableWindow 7) 65 ≤ ((975605101486 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12870000882) h64 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h66 : windowFirstSum (tableWindow 7) 66 ≤ ((988419628519 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12814527033) h65 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h67 : windowFirstSum (tableWindow 7) 67 ≤ ((1001179110882 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12759482363) h66 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h68 : windowFirstSum (tableWindow 7) 68 ≤ ((1013883973567 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12704862685) h67 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h69 : windowFirstSum (tableWindow 7) 69 ≤ ((1026534637442 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12650663875) h68 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h70 : windowFirstSum (tableWindow 7) 70 ≤ ((1039131519312 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12596881870) h69 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h71 : windowFirstSum (tableWindow 7) 71 ≤ ((1051675031981 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12543512669) h70 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h72 : windowFirstSum (tableWindow 7) 72 ≤ ((1064165584309 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12490552328) h71 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h73 : windowFirstSum (tableWindow 7) 73 ≤ ((1076603581272 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12437996963) h72 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h74 : windowFirstSum (tableWindow 7) 74 ≤ ((1088989424021 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12385842749) h73 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h75 : windowFirstSum (tableWindow 7) 75 ≤ ((1101323509935 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12334085914) h74 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h76 : windowFirstSum (tableWindow 7) 76 ≤ ((1113606232679 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12282722744) h75 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h77 : windowFirstSum (tableWindow 7) 77 ≤ ((1125837982258 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12231749579) h76 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h78 : windowFirstSum (tableWindow 7) 78 ≤ ((1138019145070 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12181162812) h77 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h79 : windowFirstSum (tableWindow 7) 79 ≤ ((1150150103960 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12130958890) h78 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h80 : windowFirstSum (tableWindow 7) 80 ≤ ((1162231238270 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12081134310) h79 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h81 : windowFirstSum (tableWindow 7) 81 ≤ ((1174262923891 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12031685621) h80 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h82 : windowFirstSum (tableWindow 7) 82 ≤ ((1186245533313 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11982609422) h81 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h83 : windowFirstSum (tableWindow 7) 83 ≤ ((1198179435675 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11933902362) h82 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h84 : windowFirstSum (tableWindow 7) 84 ≤ ((1210064996812 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11885561137) h83 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h85 : windowFirstSum (tableWindow 7) 85 ≤ ((1221902579303 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11837582491) h84 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h86 : windowFirstSum (tableWindow 7) 86 ≤ ((1233692542518 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11789963215) h85 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h87 : windowFirstSum (tableWindow 7) 87 ≤ ((1245435242665 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11742700147) h86 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h88 : windowFirstSum (tableWindow 7) 88 ≤ ((1257131032833 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11695790168) h87 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h89 : windowFirstSum (tableWindow 7) 89 ≤ ((1268780263040 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11649230207) h88 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h90 : windowFirstSum (tableWindow 7) 90 ≤ ((1280383280275 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11603017235) h89 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h91 : windowFirstSum (tableWindow 7) 91 ≤ ((1291940428539 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11557148264) h90 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h92 : windowFirstSum (tableWindow 7) 92 ≤ ((1303452048891 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11511620352) h91 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h93 : windowFirstSum (tableWindow 7) 93 ≤ ((1314918479489 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11466430598) h92 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h94 : windowFirstSum (tableWindow 7) 94 ≤ ((1326340055629 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11421576140) h93 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h95 : windowFirstSum (tableWindow 7) 95 ≤ ((1337717109788 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11377054159) h94 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h96 : windowFirstSum (tableWindow 7) 96 ≤ ((1349049971662 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11332861874) h95 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h97 : windowFirstSum (tableWindow 7) 97 ≤ ((1360338968206 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11288996544) h96 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h98 : windowFirstSum (tableWindow 7) 98 ≤ ((1371584423674 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11245455468) h97 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h99 : windowFirstSum (tableWindow 7) 99 ≤ ((1382786659654 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11202235980) h98 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h100 : windowFirstSum (tableWindow 7) 100 ≤ ((1393945995107 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11159335453) h99 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h101 : windowFirstSum (tableWindow 7) 101 ≤ ((1405062746404 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11116751297) h100 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h102 : windowFirstSum (tableWindow 7) 102 ≤ ((1416137227363 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11074480959) h101 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h103 : windowFirstSum (tableWindow 7) 103 ≤ ((1427169749282 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11032521919) h102 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h104 : windowFirstSum (tableWindow 7) 104 ≤ ((1438160620978 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10990871696) h103 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h105 : windowFirstSum (tableWindow 7) 105 ≤ ((1449110148817 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10949527839) h104 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h106 : windowFirstSum (tableWindow 7) 106 ≤ ((1460018636753 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10908487936) h105 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h107 : windowFirstSum (tableWindow 7) 107 ≤ ((1470886386357 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10867749604) h106 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h108 : windowFirstSum (tableWindow 7) 108 ≤ ((1481713696854 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10827310497) h107 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h109 : windowFirstSum (tableWindow 7) 109 ≤ ((1492500865154 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10787168300) h108 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h110 : windowFirstSum (tableWindow 7) 110 ≤ ((1503248185883 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10747320729) h109 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h111 : windowFirstSum (tableWindow 7) 111 ≤ ((1513955951416 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10707765533) h110 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h112 : windowFirstSum (tableWindow 7) 112 ≤ ((1524624451908 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10668500492) h111 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h113 : windowFirstSum (tableWindow 7) 113 ≤ ((1535253975325 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10629523417) h112 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h114 : windowFirstSum (tableWindow 7) 114 ≤ ((1545844807473 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10590832148) h113 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h115 : windowFirstSum (tableWindow 7) 115 ≤ ((1556397232030 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10552424557) h114 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h116 : windowFirstSum (tableWindow 7) 116 ≤ ((1566911530574 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10514298544) h115 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h117 : windowFirstSum (tableWindow 7) 117 ≤ ((1577387982611 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10476452037) h116 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h118 : windowFirstSum (tableWindow 7) 118 ≤ ((1587826865607 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10438882996) h117 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h119 : windowFirstSum (tableWindow 7) 119 ≤ ((1598228455013 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10401589406) h118 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h120 : windowFirstSum (tableWindow 7) 120 ≤ ((1608593024294 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10364569281) h119 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h121 : windowFirstSum (tableWindow 7) 121 ≤ ((1618920844956 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10327820662) h120 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h122 : windowFirstSum (tableWindow 7) 122 ≤ ((1629212186575 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10291341619) h121 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h123 : windowFirstSum (tableWindow 7) 123 ≤ ((1639467316820 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10255130245) h122 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h124 : windowFirstSum (tableWindow 7) 124 ≤ ((1649686501484 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10219184664) h123 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h125 : windowFirstSum (tableWindow 7) 125 ≤ ((1659870004505 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10183503021) h124 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h126 : windowFirstSum (tableWindow 7) 126 ≤ ((1670018087996 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10148083491) h125 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h127 : windowFirstSum (tableWindow 7) 127 ≤ ((1680131012268 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10112924272) h126 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h128 : windowFirstSum (tableWindow 7) 128 ≤ ((1690209035856 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10078023588) h127 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h129 : windowFirstSum (tableWindow 7) 129 ≤ ((1700252415542 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10043379686) h128 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h130 : windowFirstSum (tableWindow 7) 130 ≤ ((1710261406381 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10008990839) h129 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h131 : windowFirstSum (tableWindow 7) 131 ≤ ((1720236261724 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9974855343) h130 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h132 : windowFirstSum (tableWindow 7) 132 ≤ ((1730177233243 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9940971519) h131 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h133 : windowFirstSum (tableWindow 7) 133 ≤ ((1740084570953 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9907337710) h132 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h134 : windowFirstSum (tableWindow 7) 134 ≤ ((1749958523236 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9873952283) h133 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h135 : windowFirstSum (tableWindow 7) 135 ≤ ((1759799336863 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9840813627) h134 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h136 : windowFirstSum (tableWindow 7) 136 ≤ ((1769607257018 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9807920155) h135 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h137 : windowFirstSum (tableWindow 7) 137 ≤ ((1779382527319 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9775270301) h136 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h138 : windowFirstSum (tableWindow 7) 138 ≤ ((1789125389839 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9742862520) h137 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h139 : windowFirstSum (tableWindow 7) 139 ≤ ((1798836085132 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9710695293) h138 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h140 : windowFirstSum (tableWindow 7) 140 ≤ ((1808514852249 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9678767117) h139 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h141 : windowFirstSum (tableWindow 7) 141 ≤ ((1818161928764 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9647076515) h140 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h142 : windowFirstSum (tableWindow 7) 142 ≤ ((1827777550791 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9615622027) h141 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h143 : windowFirstSum (tableWindow 7) 143 ≤ ((1837361953008 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9584402217) h142 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h144 : windowFirstSum (tableWindow 7) 144 ≤ ((1846915368676 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9553415668) h143 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h145 : windowFirstSum (tableWindow 7) 145 ≤ ((1856438029658 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9522660982) h144 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h146 : windowFirstSum (tableWindow 7) 146 ≤ ((1865930166442 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9492136784) h145 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h147 : windowFirstSum (tableWindow 7) 147 ≤ ((1875392008160 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9461841718) h146 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h148 : windowFirstSum (tableWindow 7) 148 ≤ ((1884823782605 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9431774445) h147 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h149 : windowFirstSum (tableWindow 7) 149 ≤ ((1894225716253 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9401933648) h148 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h150 : windowFirstSum (tableWindow 7) 150 ≤ ((1903598034283 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9372318030) h149 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h151 : windowFirstSum (tableWindow 7) 151 ≤ ((1912940960593 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9342926310) h150 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h152 : windowFirstSum (tableWindow 7) 152 ≤ ((1922254717821 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9313757228) h151 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h153 : windowFirstSum (tableWindow 7) 153 ≤ ((1931539527363 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9284809542) h152 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h154 : windowFirstSum (tableWindow 7) 154 ≤ ((1940795609392 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9256082029) h153 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h155 : windowFirstSum (tableWindow 7) 155 ≤ ((1950023182874 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9227573482) h154 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h156 : windowFirstSum (tableWindow 7) 156 ≤ ((1959222465591 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9199282717) h155 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h157 : windowFirstSum (tableWindow 7) 157 ≤ ((1968393674152 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9171208561) h156 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h158 : windowFirstSum (tableWindow 7) 158 ≤ ((1977537024018 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9143349866) h157 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h159 : windowFirstSum (tableWindow 7) 159 ≤ ((1986652729513 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9115705495) h158 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h160 : windowFirstSum (tableWindow 7) 160 ≤ ((1995741003846 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9088274333) h159 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h161 : windowFirstSum (tableWindow 7) 161 ≤ ((2004802059126 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9061055280) h160 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h162 : windowFirstSum (tableWindow 7) 162 ≤ ((2013836106381 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9034047255) h161 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h163 : windowFirstSum (tableWindow 7) 163 ≤ ((2022843355572 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9007249191) h162 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h164 : windowFirstSum (tableWindow 7) 164 ≤ ((2031824015612 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8980660040) h163 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h165 : windowFirstSum (tableWindow 7) 165 ≤ ((2040778294382 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8954278770) h164 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h166 : windowFirstSum (tableWindow 7) 166 ≤ ((2049706398748 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8928104366) h165 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h167 : windowFirstSum (tableWindow 7) 167 ≤ ((2058608534577 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8902135829) h166 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h168 : windowFirstSum (tableWindow 7) 168 ≤ ((2067484906753 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8876372176) h167 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h169 : windowFirstSum (tableWindow 7) 169 ≤ ((2076335719194 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8850812441) h168 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h170 : windowFirstSum (tableWindow 7) 170 ≤ ((2085161174866 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8825455672) h169 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h171 : windowFirstSum (tableWindow 7) 171 ≤ ((2093961475801 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8800300935) h170 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h172 : windowFirstSum (tableWindow 7) 172 ≤ ((2102736823112 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8775347311) h171 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h173 : windowFirstSum (tableWindow 7) 173 ≤ ((2111487417008 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8750593896) h172 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h174 : windowFirstSum (tableWindow 7) 174 ≤ ((2120213456811 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8726039803) h173 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h175 : windowFirstSum (tableWindow 7) 175 ≤ ((2128915140969 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8701684158) h174 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h176 : windowFirstSum (tableWindow 7) 176 ≤ ((2137592667075 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8677526106) h175 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h177 : windowFirstSum (tableWindow 7) 177 ≤ ((2146246231879 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8653564804) h176 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h178 : windowFirstSum (tableWindow 7) 178 ≤ ((2154876031304 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8629799425) h177 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h179 : windowFirstSum (tableWindow 7) 179 ≤ ((2163482260461 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8606229157) h178 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h180 : windowFirstSum (tableWindow 7) 180 ≤ ((2172065113664 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8582853203) h179 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  norm_num at h180 ⊢
  linarith only [h180]

end Subcubic
