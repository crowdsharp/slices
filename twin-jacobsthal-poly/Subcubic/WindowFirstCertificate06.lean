import Subcubic.WindowMainQuadrature

/-! Generated certificate; every upward-rounded term is checked by Lean. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic

theorem window_first_certificate_06 :
    windowFirstSum (tableWindow 5) 180 ≤ (163135136/10^8 : ℝ) := by
  have h0 : windowFirstSum (tableWindow 5) 0 ≤ ((0 : ℕ) : ℝ)/10^12 := by simp [windowFirstSum]
  have h1 : windowFirstSum (tableWindow 5) 1 ≤ ((11962856495 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11962856495) h0 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h2 : windowFirstSum (tableWindow 5) 2 ≤ ((23880177955 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11917321460) h1 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h3 : windowFirstSum (tableWindow 5) 3 ≤ ((35752272168 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11872094213) h2 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h4 : windowFirstSum (tableWindow 5) 4 ≤ ((47579444072 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11827171904) h3 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h5 : windowFirstSum (tableWindow 5) 5 ≤ ((59361995795 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11782551723) h4 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h6 : windowFirstSum (tableWindow 5) 6 ≤ ((71100226692 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11738230897) h5 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h7 : windowFirstSum (tableWindow 5) 7 ≤ ((82794433377 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11694206685) h6 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h8 : windowFirstSum (tableWindow 5) 8 ≤ ((94444909763 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11650476386) h7 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h9 : windowFirstSum (tableWindow 5) 9 ≤ ((106051947093 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11607037330) h8 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h10 : windowFirstSum (tableWindow 5) 10 ≤ ((117615833976 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11563886883) h9 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h11 : windowFirstSum (tableWindow 5) 11 ≤ ((129136856422 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11521022446) h10 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h12 : windowFirstSum (tableWindow 5) 12 ≤ ((140615297872 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11478441450) h11 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h13 : windowFirstSum (tableWindow 5) 13 ≤ ((152051439233 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11436141361) h12 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h14 : windowFirstSum (tableWindow 5) 14 ≤ ((163445558910 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11394119677) h13 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h15 : windowFirstSum (tableWindow 5) 15 ≤ ((174797932836 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11352373926) h14 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h16 : windowFirstSum (tableWindow 5) 16 ≤ ((186108834506 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11310901670) h15 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h17 : windowFirstSum (tableWindow 5) 17 ≤ ((197378535005 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11269700499) h16 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h18 : windowFirstSum (tableWindow 5) 18 ≤ ((208607303040 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11228768035) h17 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h19 : windowFirstSum (tableWindow 5) 19 ≤ ((219795404969 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11188101929) h18 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h20 : windowFirstSum (tableWindow 5) 20 ≤ ((230943104830 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11147699861) h19 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h21 : windowFirstSum (tableWindow 5) 21 ≤ ((242050664371 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11107559541) h20 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h22 : windowFirstSum (tableWindow 5) 22 ≤ ((253118343077 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11067678706) h21 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h23 : windowFirstSum (tableWindow 5) 23 ≤ ((264146398200 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 11028055123) h22 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h24 : windowFirstSum (tableWindow 5) 24 ≤ ((275135084784 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10988686584) h23 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h25 : windowFirstSum (tableWindow 5) 25 ≤ ((286084655695 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10949570911) h24 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h26 : windowFirstSum (tableWindow 5) 26 ≤ ((296995361646 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10910705951) h25 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h27 : windowFirstSum (tableWindow 5) 27 ≤ ((307867451223 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10872089577) h26 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h28 : windowFirstSum (tableWindow 5) 28 ≤ ((318701170914 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10833719691) h27 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h29 : windowFirstSum (tableWindow 5) 29 ≤ ((329496765130 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10795594216) h28 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h30 : windowFirstSum (tableWindow 5) 30 ≤ ((340254476234 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10757711104) h29 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h31 : windowFirstSum (tableWindow 5) 31 ≤ ((350974544564 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10720068330) h30 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h32 : windowFirstSum (tableWindow 5) 32 ≤ ((361657208459 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10682663895) h31 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h33 : windowFirstSum (tableWindow 5) 33 ≤ ((372302704282 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10645495823) h32 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h34 : windowFirstSum (tableWindow 5) 34 ≤ ((382911266444 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10608562162) h33 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h35 : windowFirstSum (tableWindow 5) 35 ≤ ((393483127427 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10571860983) h34 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h36 : windowFirstSum (tableWindow 5) 36 ≤ ((404018517808 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10535390381) h35 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h37 : windowFirstSum (tableWindow 5) 37 ≤ ((414517666281 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10499148473) h36 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h38 : windowFirstSum (tableWindow 5) 38 ≤ ((424980799681 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10463133400) h37 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h39 : windowFirstSum (tableWindow 5) 39 ≤ ((435408143004 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10427343323) h38 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h40 : windowFirstSum (tableWindow 5) 40 ≤ ((445799919431 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10391776427) h39 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h41 : windowFirstSum (tableWindow 5) 41 ≤ ((456156350348 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10356430917) h40 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h42 : windowFirstSum (tableWindow 5) 42 ≤ ((466477655367 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10321305019) h41 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h43 : windowFirstSum (tableWindow 5) 43 ≤ ((476764052347 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10286396980) h42 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h44 : windowFirstSum (tableWindow 5) 44 ≤ ((487015757417 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10251705070) h43 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h45 : windowFirstSum (tableWindow 5) 45 ≤ ((497232984994 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10217227577) h44 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h46 : windowFirstSum (tableWindow 5) 46 ≤ ((507415947802 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10182962808) h45 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h47 : windowFirstSum (tableWindow 5) 47 ≤ ((517564856895 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10148909093) h46 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h48 : windowFirstSum (tableWindow 5) 48 ≤ ((527679921674 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10115064779) h47 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h49 : windowFirstSum (tableWindow 5) 49 ≤ ((537761349907 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10081428233) h48 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h50 : windowFirstSum (tableWindow 5) 50 ≤ ((547809347748 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10047997841) h49 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h51 : windowFirstSum (tableWindow 5) 51 ≤ ((557824119756 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 10014772008) h50 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h52 : windowFirstSum (tableWindow 5) 52 ≤ ((567805868913 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9981749157) h51 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h53 : windowFirstSum (tableWindow 5) 53 ≤ ((577754796641 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9948927728) h52 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h54 : windowFirstSum (tableWindow 5) 54 ≤ ((587671102823 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9916306182) h53 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h55 : windowFirstSum (tableWindow 5) 55 ≤ ((597554985818 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9883882995) h54 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h56 : windowFirstSum (tableWindow 5) 56 ≤ ((607406642479 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9851656661) h55 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h57 : windowFirstSum (tableWindow 5) 57 ≤ ((617226268172 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9819625693) h56 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h58 : windowFirstSum (tableWindow 5) 58 ≤ ((627014056790 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9787788618) h57 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h59 : windowFirstSum (tableWindow 5) 59 ≤ ((636770200772 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9756143982) h58 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h60 : windowFirstSum (tableWindow 5) 60 ≤ ((646494891118 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9724690346) h59 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h61 : windowFirstSum (tableWindow 5) 61 ≤ ((656188317407 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9693426289) h60 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h62 : windowFirstSum (tableWindow 5) 62 ≤ ((665850667812 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9662350405) h61 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h63 : windowFirstSum (tableWindow 5) 63 ≤ ((675482129116 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9631461304) h62 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h64 : windowFirstSum (tableWindow 5) 64 ≤ ((685082886728 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9600757612) h63 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h65 : windowFirstSum (tableWindow 5) 65 ≤ ((694653124697 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9570237969) h64 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h66 : windowFirstSum (tableWindow 5) 66 ≤ ((704193025730 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9539901033) h65 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h67 : windowFirstSum (tableWindow 5) 67 ≤ ((713702771205 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9509745475) h66 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h68 : windowFirstSum (tableWindow 5) 68 ≤ ((723182541187 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9479769982) h67 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h69 : windowFirstSum (tableWindow 5) 69 ≤ ((732632514440 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9449973253) h68 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h70 : windowFirstSum (tableWindow 5) 70 ≤ ((742052868446 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9420354006) h69 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h71 : windowFirstSum (tableWindow 5) 71 ≤ ((751443779415 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9390910969) h70 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h72 : windowFirstSum (tableWindow 5) 72 ≤ ((760805422302 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9361642887) h71 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h73 : windowFirstSum (tableWindow 5) 73 ≤ ((770137970819 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9332548517) h72 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h74 : windowFirstSum (tableWindow 5) 74 ≤ ((779441597450 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9303626631) h73 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h75 : windowFirstSum (tableWindow 5) 75 ≤ ((788716473464 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9274876014) h74 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h76 : windowFirstSum (tableWindow 5) 76 ≤ ((797962768929 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9246295465) h75 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h77 : windowFirstSum (tableWindow 5) 77 ≤ ((807180652724 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9217883795) h76 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h78 : windowFirstSum (tableWindow 5) 78 ≤ ((816370292553 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9189639829) h77 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h79 : windowFirstSum (tableWindow 5) 79 ≤ ((825531854957 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9161562404) h78 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h80 : windowFirstSum (tableWindow 5) 80 ≤ ((834665505330 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9133650373) h79 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h81 : windowFirstSum (tableWindow 5) 81 ≤ ((843771407926 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9105902596) h80 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h82 : windowFirstSum (tableWindow 5) 82 ≤ ((852849725876 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9078317950) h81 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h83 : windowFirstSum (tableWindow 5) 83 ≤ ((861900621198 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9050895322) h82 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h84 : windowFirstSum (tableWindow 5) 84 ≤ ((870924254810 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 9023633612) h83 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h85 : windowFirstSum (tableWindow 5) 85 ≤ ((879920786542 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8996531732) h84 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h86 : windowFirstSum (tableWindow 5) 86 ≤ ((888890375147 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8969588605) h85 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h87 : windowFirstSum (tableWindow 5) 87 ≤ ((897833178314 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8942803167) h86 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h88 : windowFirstSum (tableWindow 5) 88 ≤ ((906749352677 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8916174363) h87 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h89 : windowFirstSum (tableWindow 5) 89 ≤ ((915639053830 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8889701153) h88 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h90 : windowFirstSum (tableWindow 5) 90 ≤ ((924502436336 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8863382506) h89 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h91 : windowFirstSum (tableWindow 5) 91 ≤ ((933339653738 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8837217402) h90 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h92 : windowFirstSum (tableWindow 5) 92 ≤ ((942150858570 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8811204832) h91 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h93 : windowFirstSum (tableWindow 5) 93 ≤ ((950936202368 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8785343798) h92 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h94 : windowFirstSum (tableWindow 5) 94 ≤ ((959695835682 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8759633314) h93 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h95 : windowFirstSum (tableWindow 5) 95 ≤ ((968429908086 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8734072404) h94 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h96 : windowFirstSum (tableWindow 5) 96 ≤ ((977138568186 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8708660100) h95 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h97 : windowFirstSum (tableWindow 5) 97 ≤ ((985821963635 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8683395449) h96 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h98 : windowFirstSum (tableWindow 5) 98 ≤ ((994480241138 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8658277503) h97 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h99 : windowFirstSum (tableWindow 5) 99 ≤ ((1003113546465 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8633305327) h98 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h100 : windowFirstSum (tableWindow 5) 100 ≤ ((1011722024462 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8608477997) h99 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h101 : windowFirstSum (tableWindow 5) 101 ≤ ((1020305819059 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8583794597) h100 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h102 : windowFirstSum (tableWindow 5) 102 ≤ ((1028865073279 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8559254220) h101 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h103 : windowFirstSum (tableWindow 5) 103 ≤ ((1037399929251 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8534855972) h102 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h104 : windowFirstSum (tableWindow 5) 104 ≤ ((1045910528215 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8510598964) h103 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h105 : windowFirstSum (tableWindow 5) 105 ≤ ((1054397010535 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8486482320) h104 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h106 : windowFirstSum (tableWindow 5) 106 ≤ ((1062859515707 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8462505172) h105 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h107 : windowFirstSum (tableWindow 5) 107 ≤ ((1071298182368 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8438666661) h106 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h108 : windowFirstSum (tableWindow 5) 108 ≤ ((1079713148306 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8414965938) h107 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h109 : windowFirstSum (tableWindow 5) 109 ≤ ((1088104550467 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8391402161) h108 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h110 : windowFirstSum (tableWindow 5) 110 ≤ ((1096472524966 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8367974499) h109 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h111 : windowFirstSum (tableWindow 5) 111 ≤ ((1104817207096 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8344682130) h110 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h112 : windowFirstSum (tableWindow 5) 112 ≤ ((1113138731334 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8321524238) h111 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h113 : windowFirstSum (tableWindow 5) 113 ≤ ((1121437231352 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8298500018) h112 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h114 : windowFirstSum (tableWindow 5) 114 ≤ ((1129712840025 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8275608673) h113 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h115 : windowFirstSum (tableWindow 5) 115 ≤ ((1137965689438 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8252849413) h114 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h116 : windowFirstSum (tableWindow 5) 116 ≤ ((1146195910897 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8230221459) h115 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h117 : windowFirstSum (tableWindow 5) 117 ≤ ((1154403634936 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8207724039) h116 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h118 : windowFirstSum (tableWindow 5) 118 ≤ ((1162588991323 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8185356387) h117 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h119 : windowFirstSum (tableWindow 5) 119 ≤ ((1170752109071 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8163117748) h118 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h120 : windowFirstSum (tableWindow 5) 120 ≤ ((1178893116445 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8141007374) h119 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h121 : windowFirstSum (tableWindow 5) 121 ≤ ((1187012140970 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8119024525) h120 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h122 : windowFirstSum (tableWindow 5) 122 ≤ ((1195109309437 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8097168467) h121 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h123 : windowFirstSum (tableWindow 5) 123 ≤ ((1203184747913 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8075438476) h122 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h124 : windowFirstSum (tableWindow 5) 124 ≤ ((1211238581749 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8053833836) h123 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h125 : windowFirstSum (tableWindow 5) 125 ≤ ((1219270935585 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8032353836) h124 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h126 : windowFirstSum (tableWindow 5) 126 ≤ ((1227281933359 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 8010997774) h125 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h127 : windowFirstSum (tableWindow 5) 127 ≤ ((1235271698315 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7989764956) h126 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h128 : windowFirstSum (tableWindow 5) 128 ≤ ((1243240353009 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7968654694) h127 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h129 : windowFirstSum (tableWindow 5) 129 ≤ ((1251188019317 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7947666308) h128 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h130 : windowFirstSum (tableWindow 5) 130 ≤ ((1259114818441 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7926799124) h129 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h131 : windowFirstSum (tableWindow 5) 131 ≤ ((1267020870919 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7906052478) h130 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h132 : windowFirstSum (tableWindow 5) 132 ≤ ((1274906296628 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7885425709) h131 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h133 : windowFirstSum (tableWindow 5) 133 ≤ ((1282771214794 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7864918166) h132 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h134 : windowFirstSum (tableWindow 5) 134 ≤ ((1290615743998 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7844529204) h133 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h135 : windowFirstSum (tableWindow 5) 135 ≤ ((1298440002182 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7824258184) h134 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h136 : windowFirstSum (tableWindow 5) 136 ≤ ((1306244106657 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7804104475) h135 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h137 : windowFirstSum (tableWindow 5) 137 ≤ ((1314028174110 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7784067453) h136 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h138 : windowFirstSum (tableWindow 5) 138 ≤ ((1321792320607 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7764146497) h137 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h139 : windowFirstSum (tableWindow 5) 139 ≤ ((1329536661605 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7744340998) h138 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h140 : windowFirstSum (tableWindow 5) 140 ≤ ((1337261311954 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7724650349) h139 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h141 : windowFirstSum (tableWindow 5) 141 ≤ ((1344966385906 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7705073952) h140 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h142 : windowFirstSum (tableWindow 5) 142 ≤ ((1352651997121 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7685611215) h141 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h143 : windowFirstSum (tableWindow 5) 143 ≤ ((1360318258671 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7666261550) h142 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h144 : windowFirstSum (tableWindow 5) 144 ≤ ((1367965283050 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7647024379) h143 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h145 : windowFirstSum (tableWindow 5) 145 ≤ ((1375593182176 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7627899126) h144 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h146 : windowFirstSum (tableWindow 5) 146 ≤ ((1383202067402 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7608885226) h145 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h147 : windowFirstSum (tableWindow 5) 147 ≤ ((1390792049517 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7589982115) h146 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h148 : windowFirstSum (tableWindow 5) 148 ≤ ((1398363238756 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7571189239) h147 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h149 : windowFirstSum (tableWindow 5) 149 ≤ ((1405915744804 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7552506048) h148 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h150 : windowFirstSum (tableWindow 5) 150 ≤ ((1413449676802 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7533931998) h149 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h151 : windowFirstSum (tableWindow 5) 151 ≤ ((1420965143353 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7515466551) h150 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h152 : windowFirstSum (tableWindow 5) 152 ≤ ((1428462252528 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7497109175) h151 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h153 : windowFirstSum (tableWindow 5) 153 ≤ ((1435941111872 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7478859344) h152 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h154 : windowFirstSum (tableWindow 5) 154 ≤ ((1443401828408 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7460716536) h153 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h155 : windowFirstSum (tableWindow 5) 155 ≤ ((1450844508646 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7442680238) h154 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h156 : windowFirstSum (tableWindow 5) 156 ≤ ((1458269258585 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7424749939) h155 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h157 : windowFirstSum (tableWindow 5) 157 ≤ ((1465676183720 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7406925135) h156 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h158 : windowFirstSum (tableWindow 5) 158 ≤ ((1473065389049 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7389205329) h157 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h159 : windowFirstSum (tableWindow 5) 159 ≤ ((1480436979076 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7371590027) h158 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h160 : windowFirstSum (tableWindow 5) 160 ≤ ((1487791057818 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7354078742) h159 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h161 : windowFirstSum (tableWindow 5) 161 ≤ ((1495127728809 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7336670991) h160 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h162 : windowFirstSum (tableWindow 5) 162 ≤ ((1502447095106 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7319366297) h161 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h163 : windowFirstSum (tableWindow 5) 163 ≤ ((1509749259296 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7302164190) h162 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h164 : windowFirstSum (tableWindow 5) 164 ≤ ((1517034323497 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7285064201) h163 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h165 : windowFirstSum (tableWindow 5) 165 ≤ ((1524302389368 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7268065871) h164 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h166 : windowFirstSum (tableWindow 5) 166 ≤ ((1531553558112 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7251168744) h165 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h167 : windowFirstSum (tableWindow 5) 167 ≤ ((1538787930479 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7234372367) h166 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h168 : windowFirstSum (tableWindow 5) 168 ≤ ((1546005606775 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7217676296) h167 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h169 : windowFirstSum (tableWindow 5) 169 ≤ ((1553206686864 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7201080089) h168 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h170 : windowFirstSum (tableWindow 5) 170 ≤ ((1560391270174 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7184583310) h169 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h171 : windowFirstSum (tableWindow 5) 171 ≤ ((1567559455703 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7168185529) h170 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h172 : windowFirstSum (tableWindow 5) 172 ≤ ((1574711342022 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7151886319) h171 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h173 : windowFirstSum (tableWindow 5) 173 ≤ ((1581847027282 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7135685260) h172 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h174 : windowFirstSum (tableWindow 5) 174 ≤ ((1588966609216 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7119581934) h173 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h175 : windowFirstSum (tableWindow 5) 175 ≤ ((1596070185146 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7103575930) h174 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h176 : windowFirstSum (tableWindow 5) 176 ≤ ((1603157851987 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7087666841) h175 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h177 : windowFirstSum (tableWindow 5) 177 ≤ ((1610229706253 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7071854266) h176 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h178 : windowFirstSum (tableWindow 5) 178 ≤ ((1617285844059 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7056137806) h177 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h179 : windowFirstSum (tableWindow 5) 179 ≤ ((1624326361129 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7040517070) h178 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  have h180 : windowFirstSum (tableWindow 5) 180 ≤ ((1631351352797 : ℕ) : ℝ)/10^12 :=
    windowFirstSum_step (b := 7024991668) h179 (by
      norm_num [windowFirstTerm,windowFirstStep,windowFirstArgument,tableWindow,
        SieveWindow.τ,SieveWindow.b₀,SieveWindow.b₃,gridPoint,sievePrimitiveUpper,Oppermann.betaKernel])
  norm_num at h180 ⊢
  linarith only [h180]

end Subcubic
