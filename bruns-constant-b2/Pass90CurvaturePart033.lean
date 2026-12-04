import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2342687 2344735 43549967 43550107 :=
  .leaf 2342687 2048 43549967 43550107 (by decide +kernel)
private theorem cell1 : Ranges 2344735 2346783 37537313 37537433 :=
  .leaf 2344735 2048 37537313 37537433 (by decide +kernel)
private theorem cell2 : Ranges 2346783 2348831 45283458 45283604 :=
  .leaf 2346783 2048 45283458 45283604 (by decide +kernel)
private theorem cell3 : Ranges 2348831 2350879 44895446 44895592 :=
  .leaf 2348831 2048 44895446 44895592 (by decide +kernel)
private theorem cell4 : Ranges 2350879 2352927 40776425 40776558 :=
  .leaf 2350879 2048 40776425 40776558 (by decide +kernel)
private theorem cell5 : Ranges 2352927 2354975 43196930 43197069 :=
  .leaf 2352927 2048 43196930 43197069 (by decide +kernel)
private theorem cell6 : Ranges 2354975 2357023 41577129 41577263 :=
  .leaf 2354975 2048 41577129 41577263 (by decide +kernel)
private theorem cell7 : Ranges 2357023 2359071 45536288 45536436 :=
  .leaf 2357023 2048 45536288 45536436 (by decide +kernel)
private theorem cell8 : Ranges 2359071 2361119 43608352 43608494 :=
  .leaf 2359071 2048 43608352 43608494 (by decide +kernel)
private theorem cell9 : Ranges 2361119 2363167 43535421 43535563 :=
  .leaf 2361119 2048 43535421 43535563 (by decide +kernel)
private theorem cell10 : Ranges 2363167 2365215 45008903 45009049 :=
  .leaf 2363167 2048 45008903 45009049 (by decide +kernel)
private theorem cell11 : Ranges 2365215 2367263 43089893 43090034 :=
  .leaf 2365215 2048 43089893 43090034 (by decide +kernel)
private theorem cell12 : Ranges 2367263 2369311 43941088 43941232 :=
  .leaf 2367263 2048 43941088 43941232 (by decide +kernel)
private theorem cell13 : Ranges 2369311 2371359 42336609 42336747 :=
  .leaf 2369311 2048 42336609 42336747 (by decide +kernel)
private theorem cell14 : Ranges 2371359 2373407 45327152 45327300 :=
  .leaf 2371359 2048 45327152 45327300 (by decide +kernel)
private theorem cell15 : Ranges 2373407 2375455 35471389 35471506 :=
  .leaf 2373407 2048 35471389 35471506 (by decide +kernel)
private theorem cell16 : Ranges 2375455 2377503 44574707 44574853 :=
  .leaf 2375455 2048 44574707 44574853 (by decide +kernel)
private theorem cell17 : Ranges 2377503 2379551 39930356 39930489 :=
  .leaf 2377503 2048 39930356 39930489 (by decide +kernel)
private theorem cell18 : Ranges 2379551 2381599 45648259 45648409 :=
  .leaf 2379551 2048 45648259 45648409 (by decide +kernel)
private theorem cell19 : Ranges 2381599 2383647 42842491 42842632 :=
  .leaf 2381599 2048 42842491 42842632 (by decide +kernel)
private theorem cell20 : Ranges 2383647 2385695 38224079 38224205 :=
  .leaf 2383647 2048 38224079 38224205 (by decide +kernel)
private theorem cell21 : Ranges 2385695 2387743 46644065 46644220 :=
  .leaf 2385695 2048 46644065 46644220 (by decide +kernel)
private theorem cell22 : Ranges 2387743 2389791 43846373 43846522 :=
  .leaf 2387743 2048 43846373 43846522 (by decide +kernel)
private theorem cell23 : Ranges 2389791 2391839 43174527 43174671 :=
  .leaf 2389791 2048 43174527 43174671 (by decide +kernel)
private theorem cell24 : Ranges 2391839 2393887 38884892 38885022 :=
  .leaf 2391839 2048 38884892 38885022 (by decide +kernel)
private theorem cell25 : Ranges 2393887 2395935 39725899 39726031 :=
  .leaf 2393887 2048 39725899 39726031 (by decide +kernel)
private theorem cell26 : Ranges 2395935 2397983 43867743 43867890 :=
  .leaf 2395935 2048 43867743 43867890 (by decide +kernel)
private theorem cell27 : Ranges 2397983 2400031 45899896 45900050 :=
  .leaf 2397983 2048 45899896 45900050 (by decide +kernel)
private theorem cell28 : Ranges 2400031 2402079 36841252 36841376 :=
  .leaf 2400031 2048 36841252 36841376 (by decide +kernel)
private theorem cell29 : Ranges 2402079 2404127 44855585 44855736 :=
  .leaf 2402079 2048 44855585 44855736 (by decide +kernel)
private theorem cell30 : Ranges 2404127 2406175 40902230 40902368 :=
  .leaf 2404127 2048 40902230 40902368 (by decide +kernel)
private theorem cell31 : Ranges 2406175 2408223 39943587 39943723 :=
  .leaf 2406175 2048 39943587 39943723 (by decide +kernel)
theorem curvGroup33 : Ranges 2342687 2408223 1360477704 1360482184 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
