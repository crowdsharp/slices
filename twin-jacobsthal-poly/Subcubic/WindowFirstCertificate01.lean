import Subcubic.WindowMainQuadrature

/-! Generated certificate; every upward-rounded term is checked by Lean. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic

theorem window_first_certificate_01 :
    windowFirstSum (tableWindow 0) 180 ≤ (164534920/10^8 : ℝ) := by
  have h0 : windowFirstSum (tableWindow 0) 0 ≤ ((0 : ℕ) : ℝ)/10^12 := by simp [windowFirstSum]
  have h1 : windowFirstSum (tableWindow 0) 1 ≤ ((12056756467 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12056756467) h0 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h2 : windowFirstSum (tableWindow 0) 2 ≤ ((24067714976 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 12010958509) h1 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h3 : windowFirstSum (tableWindow 0) 3 ≤ ((36033185203 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11965470227) h2 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h4 : windowFirstSum (tableWindow 0) 4 ≤ ((47953473960 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11920288757) h3 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h5 : windowFirstSum (tableWindow 0) 5 ≤ ((59828885230 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11875411270) h4 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h6 : windowFirstSum (tableWindow 0) 6 ≤ ((71659720207 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11830834977) h5 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h7 : windowFirstSum (tableWindow 0) 7 ≤ ((83446277330 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11786557123) h6 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h8 : windowFirstSum (tableWindow 0) 8 ≤ ((95188852319 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11742574989) h7 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h9 : windowFirstSum (tableWindow 0) 9 ≤ ((106887738209 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11698885890) h8 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h10 : windowFirstSum (tableWindow 0) 10 ≤ ((118543225387 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11655487178) h9 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h11 : windowFirstSum (tableWindow 0) 11 ≤ ((130155601624 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11612376237) h10 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h12 : windowFirstSum (tableWindow 0) 12 ≤ ((141725152107 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11569550483) h11 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h13 : windowFirstSum (tableWindow 0) 13 ≤ ((153252159476 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11527007369) h12 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h14 : windowFirstSum (tableWindow 0) 14 ≤ ((164736903853 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11484744377) h13 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h15 : windowFirstSum (tableWindow 0) 15 ≤ ((176179662874 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11442759021) h14 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h16 : windowFirstSum (tableWindow 0) 16 ≤ ((187580711722 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11401048848) h15 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h17 : windowFirstSum (tableWindow 0) 17 ≤ ((198940323158 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11359611436) h16 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h18 : windowFirstSum (tableWindow 0) 18 ≤ ((210258767549 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11318444391) h17 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h19 : windowFirstSum (tableWindow 0) 19 ≤ ((221536312900 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11277545351) h18 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h20 : windowFirstSum (tableWindow 0) 20 ≤ ((232773224882 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11236911982) h19 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h21 : windowFirstSum (tableWindow 0) 21 ≤ ((243969766864 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11196541982) h20 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h22 : windowFirstSum (tableWindow 0) 22 ≤ ((255126199939 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11156433075) h21 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h23 : windowFirstSum (tableWindow 0) 23 ≤ ((266242782953 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11116583014) h22 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h24 : windowFirstSum (tableWindow 0) 24 ≤ ((277319772532 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11076989579) h23 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h25 : windowFirstSum (tableWindow 0) 25 ≤ ((288357423110 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11037650578) h24 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h26 : windowFirstSum (tableWindow 0) 26 ≤ ((299355986956 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10998563846) h25 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h27 : windowFirstSum (tableWindow 0) 27 ≤ ((310315714202 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10959727246) h26 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h28 : windowFirstSum (tableWindow 0) 28 ≤ ((321236852866 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10921138664) h27 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h29 : windowFirstSum (tableWindow 0) 29 ≤ ((332119648880 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10882796014) h28 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h30 : windowFirstSum (tableWindow 0) 30 ≤ ((342964346115 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10844697235) h29 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h31 : windowFirstSum (tableWindow 0) 31 ≤ ((353771186406 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10806840291) h30 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h32 : windowFirstSum (tableWindow 0) 32 ≤ ((364540409576 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10769223170) h31 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h33 : windowFirstSum (tableWindow 0) 33 ≤ ((375272253462 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10731843886) h32 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h34 : windowFirstSum (tableWindow 0) 34 ≤ ((385966953937 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10694700475) h33 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h35 : windowFirstSum (tableWindow 0) 35 ≤ ((396624744935 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10657790998) h34 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h36 : windowFirstSum (tableWindow 0) 36 ≤ ((407245858473 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10621113538) h35 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h37 : windowFirstSum (tableWindow 0) 37 ≤ ((417830524676 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10584666203) h36 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h38 : windowFirstSum (tableWindow 0) 38 ≤ ((428378971796 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10548447120) h37 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h39 : windowFirstSum (tableWindow 0) 39 ≤ ((438891426238 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10512454442) h38 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h40 : windowFirstSum (tableWindow 0) 40 ≤ ((449368112581 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10476686343) h39 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h41 : windowFirstSum (tableWindow 0) 41 ≤ ((459809253598 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10441141017) h40 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h42 : windowFirstSum (tableWindow 0) 42 ≤ ((470215070278 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10405816680) h41 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h43 : windowFirstSum (tableWindow 0) 43 ≤ ((480585781850 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10370711572) h42 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h44 : windowFirstSum (tableWindow 0) 44 ≤ ((490921605798 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10335823948) h43 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h45 : windowFirstSum (tableWindow 0) 45 ≤ ((501222757888 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10301152090) h44 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h46 : windowFirstSum (tableWindow 0) 46 ≤ ((511489452182 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10266694294) h45 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h47 : windowFirstSum (tableWindow 0) 47 ≤ ((521721901063 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10232448881) h46 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h48 : windowFirstSum (tableWindow 0) 48 ≤ ((531920315251 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10198414188) h47 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h49 : windowFirstSum (tableWindow 0) 49 ≤ ((542084903824 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10164588573) h48 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h50 : windowFirstSum (tableWindow 0) 50 ≤ ((552215874237 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10130970413) h49 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h51 : windowFirstSum (tableWindow 0) 51 ≤ ((562313432341 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10097558104) h50 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h52 : windowFirstSum (tableWindow 0) 52 ≤ ((572377782400 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10064350059) h51 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h53 : windowFirstSum (tableWindow 0) 53 ≤ ((582409127112 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10031344712) h52 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h54 : windowFirstSum (tableWindow 0) 54 ≤ ((592407667624 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9998540512) h53 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h55 : windowFirstSum (tableWindow 0) 55 ≤ ((602373603552 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9965935928) h54 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h56 : windowFirstSum (tableWindow 0) 56 ≤ ((612307132998 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9933529446) h55 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h57 : windowFirstSum (tableWindow 0) 57 ≤ ((622208452567 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9901319569) h56 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h58 : windowFirstSum (tableWindow 0) 58 ≤ ((632077757384 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9869304817) h57 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h59 : windowFirstSum (tableWindow 0) 59 ≤ ((641915241111 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9837483727) h58 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h60 : windowFirstSum (tableWindow 0) 60 ≤ ((651721095965 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9805854854) h59 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h61 : windowFirstSum (tableWindow 0) 61 ≤ ((661495512731 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9774416766) h60 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h62 : windowFirstSum (tableWindow 0) 62 ≤ ((671238680783 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9743168052) h61 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h63 : windowFirstSum (tableWindow 0) 63 ≤ ((680950788095 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9712107312) h62 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h64 : windowFirstSum (tableWindow 0) 64 ≤ ((690632021260 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9681233165) h63 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h65 : windowFirstSum (tableWindow 0) 65 ≤ ((700282565504 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9650544244) h64 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h66 : windowFirstSum (tableWindow 0) 66 ≤ ((709902604703 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9620039199) h65 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h67 : windowFirstSum (tableWindow 0) 67 ≤ ((719492321397 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9589716694) h66 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h68 : windowFirstSum (tableWindow 0) 68 ≤ ((729051896805 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9559575408) h67 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h69 : windowFirstSum (tableWindow 0) 69 ≤ ((738581510839 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9529614034) h68 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h70 : windowFirstSum (tableWindow 0) 70 ≤ ((748081342120 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9499831281) h69 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h71 : windowFirstSum (tableWindow 0) 71 ≤ ((757551567992 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9470225872) h70 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h72 : windowFirstSum (tableWindow 0) 72 ≤ ((766992364536 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9440796544) h71 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h73 : windowFirstSum (tableWindow 0) 73 ≤ ((776403906584 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9411542048) h72 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h74 : windowFirstSum (tableWindow 0) 74 ≤ ((785786367732 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9382461148) h73 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h75 : windowFirstSum (tableWindow 0) 75 ≤ ((795139920355 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9353552623) h74 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h76 : windowFirstSum (tableWindow 0) 76 ≤ ((804464735621 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9324815266) h75 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h77 : windowFirstSum (tableWindow 0) 77 ≤ ((813760983501 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9296247880) h76 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h78 : windowFirstSum (tableWindow 0) 78 ≤ ((823028832786 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9267849285) h77 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h79 : windowFirstSum (tableWindow 0) 79 ≤ ((832268451098 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9239618312) h78 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h80 : windowFirstSum (tableWindow 0) 80 ≤ ((841480004904 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9211553806) h79 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h81 : windowFirstSum (tableWindow 0) 81 ≤ ((850663659526 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9183654622) h80 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h82 : windowFirstSum (tableWindow 0) 82 ≤ ((859819579156 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9155919630) h81 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h83 : windowFirstSum (tableWindow 0) 83 ≤ ((868947926868 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9128347712) h82 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h84 : windowFirstSum (tableWindow 0) 84 ≤ ((878048864631 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9100937763) h83 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h85 : windowFirstSum (tableWindow 0) 85 ≤ ((887122553317 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9073688686) h84 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h86 : windowFirstSum (tableWindow 0) 86 ≤ ((896169152718 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9046599401) h85 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h87 : windowFirstSum (tableWindow 0) 87 ≤ ((905188821555 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9019668837) h86 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h88 : windowFirstSum (tableWindow 0) 88 ≤ ((914181717489 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8992895934) h87 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h89 : windowFirstSum (tableWindow 0) 89 ≤ ((923147997135 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8966279646) h88 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h90 : windowFirstSum (tableWindow 0) 90 ≤ ((932087816072 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8939818937) h89 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h91 : windowFirstSum (tableWindow 0) 91 ≤ ((941001328852 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8913512780) h90 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h92 : windowFirstSum (tableWindow 0) 92 ≤ ((949888689015 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8887360163) h91 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h93 : windowFirstSum (tableWindow 0) 93 ≤ ((958750049097 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8861360082) h92 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h94 : windowFirstSum (tableWindow 0) 94 ≤ ((967585560642 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8835511545) h93 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h95 : windowFirstSum (tableWindow 0) 95 ≤ ((976395374212 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8809813570) h94 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h96 : windowFirstSum (tableWindow 0) 96 ≤ ((985179639399 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8784265187) h95 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h97 : windowFirstSum (tableWindow 0) 97 ≤ ((993938504833 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8758865434) h96 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h98 : windowFirstSum (tableWindow 0) 98 ≤ ((1002672118195 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8733613362) h97 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h99 : windowFirstSum (tableWindow 0) 99 ≤ ((1011380626225 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8708508030) h98 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h100 : windowFirstSum (tableWindow 0) 100 ≤ ((1020064174732 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8683548507) h99 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h101 : windowFirstSum (tableWindow 0) 101 ≤ ((1028722908606 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8658733874) h100 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h102 : windowFirstSum (tableWindow 0) 102 ≤ ((1037356971826 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8634063220) h101 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h103 : windowFirstSum (tableWindow 0) 103 ≤ ((1045966507470 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8609535644) h102 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h104 : windowFirstSum (tableWindow 0) 104 ≤ ((1054551657725 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8585150255) h103 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h105 : windowFirstSum (tableWindow 0) 105 ≤ ((1063112563896 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8560906171) h104 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h106 : windowFirstSum (tableWindow 0) 106 ≤ ((1071649366417 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8536802521) h105 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h107 : windowFirstSum (tableWindow 0) 107 ≤ ((1080162204857 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8512838440) h106 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h108 : windowFirstSum (tableWindow 0) 108 ≤ ((1088651217932 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8489013075) h107 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h109 : windowFirstSum (tableWindow 0) 109 ≤ ((1097116543512 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8465325580) h108 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h110 : windowFirstSum (tableWindow 0) 110 ≤ ((1105558318633 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8441775121) h109 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h111 : windowFirstSum (tableWindow 0) 111 ≤ ((1113976679502 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8418360869) h110 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h112 : windowFirstSum (tableWindow 0) 112 ≤ ((1122371761509 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8395082007) h111 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h113 : windowFirstSum (tableWindow 0) 113 ≤ ((1130743699233 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8371937724) h112 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h114 : windowFirstSum (tableWindow 0) 114 ≤ ((1139092626453 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8348927220) h113 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h115 : windowFirstSum (tableWindow 0) 115 ≤ ((1147418676155 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8326049702) h114 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h116 : windowFirstSum (tableWindow 0) 116 ≤ ((1155721980540 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8303304385) h115 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h117 : windowFirstSum (tableWindow 0) 117 ≤ ((1164002671033 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8280690493) h116 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h118 : windowFirstSum (tableWindow 0) 118 ≤ ((1172260878292 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8258207259) h117 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h119 : windowFirstSum (tableWindow 0) 119 ≤ ((1180496732214 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8235853922) h118 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h120 : windowFirstSum (tableWindow 0) 120 ≤ ((1188710361945 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8213629731) h119 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h121 : windowFirstSum (tableWindow 0) 121 ≤ ((1196901895887 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8191533942) h120 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h122 : windowFirstSum (tableWindow 0) 122 ≤ ((1205071461706 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8169565819) h121 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h123 : windowFirstSum (tableWindow 0) 123 ≤ ((1213219186340 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8147724634) h122 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h124 : windowFirstSum (tableWindow 0) 124 ≤ ((1221345196006 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8126009666) h123 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h125 : windowFirstSum (tableWindow 0) 125 ≤ ((1229449616208 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8104420202) h124 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h126 : windowFirstSum (tableWindow 0) 126 ≤ ((1237532571745 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8082955537) h125 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h127 : windowFirstSum (tableWindow 0) 127 ≤ ((1245594186718 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8061614973) h126 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h128 : windowFirstSum (tableWindow 0) 128 ≤ ((1253634584536 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8040397818) h127 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h129 : windowFirstSum (tableWindow 0) 129 ≤ ((1261653887927 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8019303391) h128 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h130 : windowFirstSum (tableWindow 0) 130 ≤ ((1269652218940 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7998331013) h129 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h131 : windowFirstSum (tableWindow 0) 131 ≤ ((1277629698958 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7977480018) h130 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h132 : windowFirstSum (tableWindow 0) 132 ≤ ((1285586448699 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7956749741) h131 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h133 : windowFirstSum (tableWindow 0) 133 ≤ ((1293522588228 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7936139529) h132 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h134 : windowFirstSum (tableWindow 0) 134 ≤ ((1301438236962 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7915648734) h133 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h135 : windowFirstSum (tableWindow 0) 135 ≤ ((1309333513676 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7895276714) h134 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h136 : windowFirstSum (tableWindow 0) 136 ≤ ((1317208536511 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7875022835) h135 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h137 : windowFirstSum (tableWindow 0) 137 ≤ ((1325063422980 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7854886469) h136 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h138 : windowFirstSum (tableWindow 0) 138 ≤ ((1332898289975 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7834866995) h137 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h139 : windowFirstSum (tableWindow 0) 139 ≤ ((1340713253774 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7814963799) h138 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h140 : windowFirstSum (tableWindow 0) 140 ≤ ((1348508430047 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7795176273) h139 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h141 : windowFirstSum (tableWindow 0) 141 ≤ ((1356283933862 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7775503815) h140 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h142 : windowFirstSum (tableWindow 0) 142 ≤ ((1364039879693 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7755945831) h141 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h143 : windowFirstSum (tableWindow 0) 143 ≤ ((1371776381424 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7736501731) h142 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h144 : windowFirstSum (tableWindow 0) 144 ≤ ((1379493552358 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7717170934) h143 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h145 : windowFirstSum (tableWindow 0) 145 ≤ ((1387191505220 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7697952862) h144 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h146 : windowFirstSum (tableWindow 0) 146 ≤ ((1394870352167 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7678846947) h145 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h147 : windowFirstSum (tableWindow 0) 147 ≤ ((1402530204791 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7659852624) h146 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h148 : windowFirstSum (tableWindow 0) 148 ≤ ((1410171174126 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7640969335) h147 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h149 : windowFirstSum (tableWindow 0) 149 ≤ ((1417793370655 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7622196529) h148 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h150 : windowFirstSum (tableWindow 0) 150 ≤ ((1425396904314 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7603533659) h149 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h151 : windowFirstSum (tableWindow 0) 151 ≤ ((1432981884499 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7584980185) h150 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h152 : windowFirstSum (tableWindow 0) 152 ≤ ((1440548420073 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7566535574) h151 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h153 : windowFirstSum (tableWindow 0) 153 ≤ ((1448096619369 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7548199296) h152 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h154 : windowFirstSum (tableWindow 0) 154 ≤ ((1455626590198 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7529970829) h153 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h155 : windowFirstSum (tableWindow 0) 155 ≤ ((1463138439855 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7511849657) h154 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h156 : windowFirstSum (tableWindow 0) 156 ≤ ((1470632275122 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7493835267) h155 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h157 : windowFirstSum (tableWindow 0) 157 ≤ ((1478108202276 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7475927154) h156 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h158 : windowFirstSum (tableWindow 0) 158 ≤ ((1485566327094 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7458124818) h157 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h159 : windowFirstSum (tableWindow 0) 159 ≤ ((1493006754858 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7440427764) h158 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h160 : windowFirstSum (tableWindow 0) 160 ≤ ((1500429590360 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7422835502) h159 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h161 : windowFirstSum (tableWindow 0) 161 ≤ ((1507834937909 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7405347549) h160 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h162 : windowFirstSum (tableWindow 0) 162 ≤ ((1515222901336 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7387963427) h161 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h163 : windowFirstSum (tableWindow 0) 163 ≤ ((1522593583996 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7370682660) h162 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h164 : windowFirstSum (tableWindow 0) 164 ≤ ((1529947088779 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7353504783) h163 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h165 : windowFirstSum (tableWindow 0) 165 ≤ ((1537283518111 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7336429332) h164 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h166 : windowFirstSum (tableWindow 0) 166 ≤ ((1544602973960 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7319455849) h165 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h167 : windowFirstSum (tableWindow 0) 167 ≤ ((1551905557843 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7302583883) h166 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h168 : windowFirstSum (tableWindow 0) 168 ≤ ((1559191370828 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7285812985) h167 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h169 : windowFirstSum (tableWindow 0) 169 ≤ ((1566460513541 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7269142713) h168 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h170 : windowFirstSum (tableWindow 0) 170 ≤ ((1573713086171 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7252572630) h169 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h171 : windowFirstSum (tableWindow 0) 171 ≤ ((1580949188476 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7236102305) h170 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h172 : windowFirstSum (tableWindow 0) 172 ≤ ((1588168919784 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7219731308) h171 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h173 : windowFirstSum (tableWindow 0) 173 ≤ ((1595372379003 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7203459219) h172 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h174 : windowFirstSum (tableWindow 0) 174 ≤ ((1602559664622 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7187285619) h173 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h175 : windowFirstSum (tableWindow 0) 175 ≤ ((1609730874718 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7171210096) h174 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h176 : windowFirstSum (tableWindow 0) 176 ≤ ((1616886106960 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7155232242) h175 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h177 : windowFirstSum (tableWindow 0) 177 ≤ ((1624025458613 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7139351653) h176 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h178 : windowFirstSum (tableWindow 0) 178 ≤ ((1631149026545 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7123567932) h177 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h179 : windowFirstSum (tableWindow 0) 179 ≤ ((1638256907228 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7107880683) h178 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h180 : windowFirstSum (tableWindow 0) 180 ≤ ((1645349196748 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7092289520) h179 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  norm_num at h180 ⊢
  linarith only [h180]

end Subcubic
