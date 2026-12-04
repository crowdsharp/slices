import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3653407 3655455 17508781 17508909 :=
  .leaf 3653407 2048 17508781 17508909 (by decide +kernel)
private theorem cell1 : Ranges 3655455 3657503 20497467 20497617 :=
  .leaf 3655455 2048 20497467 20497617 (by decide +kernel)
private theorem cell2 : Ranges 3657503 3659551 18701382 18701520 :=
  .leaf 3657503 2048 18701382 18701520 (by decide +kernel)
private theorem cell3 : Ranges 3659551 3661599 16908776 16908900 :=
  .leaf 3659551 2048 16908776 16908900 (by decide +kernel)
private theorem cell4 : Ranges 3661599 3663647 19206707 19206848 :=
  .leaf 3661599 2048 19206707 19206848 (by decide +kernel)
private theorem cell5 : Ranges 3663647 3665695 18778582 18778721 :=
  .leaf 3663647 2048 18778582 18778721 (by decide +kernel)
private theorem cell6 : Ranges 3665695 3667743 17536209 17536338 :=
  .leaf 3665695 2048 17536209 17536338 (by decide +kernel)
private theorem cell7 : Ranges 3667743 3669791 19011080 19011220 :=
  .leaf 3667743 2048 19011080 19011220 (by decide +kernel)
private theorem cell8 : Ranges 3669791 3671839 18042168 18042301 :=
  .leaf 3669791 2048 18042168 18042301 (by decide +kernel)
private theorem cell9 : Ranges 3671839 3673887 19920949 19921096 :=
  .leaf 3671839 2048 19920949 19921096 (by decide +kernel)
private theorem cell10 : Ranges 3673887 3675935 18274778 18274914 :=
  .leaf 3673887 2048 18274778 18274914 (by decide +kernel)
private theorem cell11 : Ranges 3675935 3677983 20419837 20419989 :=
  .leaf 3675935 2048 20419837 20419989 (by decide +kernel)
private theorem cell12 : Ranges 3677983 3680031 20533942 20534094 :=
  .leaf 3677983 2048 20533942 20534094 (by decide +kernel)
private theorem cell13 : Ranges 3680031 3682079 16058982 16059102 :=
  .leaf 3680031 2048 16058982 16059102 (by decide +kernel)
private theorem cell14 : Ranges 3682079 3684127 17525460 17525590 :=
  .leaf 3682079 2048 17525460 17525590 (by decide +kernel)
private theorem cell15 : Ranges 3684127 3686175 18315230 18315366 :=
  .leaf 3684127 2048 18315230 18315366 (by decide +kernel)
private theorem cell16 : Ranges 3686175 3688223 18161615 18161751 :=
  .leaf 3686175 2048 18161615 18161751 (by decide +kernel)
private theorem cell17 : Ranges 3688223 3690271 18008629 18008764 :=
  .leaf 3688223 2048 18008629 18008764 (by decide +kernel)
private theorem cell18 : Ranges 3690271 3692319 19064110 19064252 :=
  .leaf 3690271 2048 19064110 19064252 (by decide +kernel)
private theorem cell19 : Ranges 3692319 3694367 17568586 17568717 :=
  .leaf 3692319 2048 17568586 17568717 (by decide +kernel)
private theorem cell20 : Ranges 3694367 3696415 20230017 20230168 :=
  .leaf 3694367 2048 20230017 20230168 (by decide +kernel)
private theorem cell21 : Ranges 3696415 3698463 17800184 17800317 :=
  .leaf 3696415 2048 17800184 17800317 (by decide +kernel)
private theorem cell22 : Ranges 3698463 3700511 18717802 18717942 :=
  .leaf 3698463 2048 18717802 18717942 (by decide +kernel)
private theorem cell23 : Ranges 3700511 3702559 18698034 18698175 :=
  .leaf 3700511 2048 18698034 18698175 (by decide +kernel)
private theorem cell24 : Ranges 3702559 3704607 17744851 17744984 :=
  .leaf 3702559 2048 17744851 17744984 (by decide +kernel)
private theorem cell25 : Ranges 3704607 3706655 17194048 17194178 :=
  .leaf 3704607 2048 17194048 17194178 (by decide +kernel)
private theorem cell26 : Ranges 3706655 3708703 18373692 18373830 :=
  .leaf 3706655 2048 18373692 18373830 (by decide +kernel)
private theorem cell27 : Ranges 3708703 3710751 16227321 16227443 :=
  .leaf 3708703 2048 16227321 16227443 (by decide +kernel)
private theorem cell28 : Ranges 3710751 3712799 19265980 19266125 :=
  .leaf 3710751 2048 19265980 19266125 (by decide +kernel)
private theorem cell29 : Ranges 3712799 3714847 18184573 18184711 :=
  .leaf 3712799 2048 18184573 18184711 (by decide +kernel)
private theorem cell30 : Ranges 3714847 3716895 17502583 17502715 :=
  .leaf 3714847 2048 17502583 17502715 (by decide +kernel)
private theorem cell31 : Ranges 3716895 3718943 18412235 18412375 :=
  .leaf 3716895 2048 18412235 18412375 (by decide +kernel)
theorem curvGroup53 : Ranges 3653407 3718943 588394590 588398972 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
