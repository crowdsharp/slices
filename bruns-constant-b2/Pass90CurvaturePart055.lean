import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3784479 3786527 18058834 18058975 :=
  .leaf 3784479 2048 18058834 18058975 (by decide +kernel)
private theorem cell1 : Ranges 3786527 3788575 17017319 17017452 :=
  .leaf 3786527 2048 17017319 17017452 (by decide +kernel)
private theorem cell2 : Ranges 3788575 3790623 15721681 15721804 :=
  .leaf 3788575 2048 15721681 15721804 (by decide +kernel)
private theorem cell3 : Ranges 3790623 3792671 17366121 17366257 :=
  .leaf 3790623 2048 17366121 17366257 (by decide +kernel)
private theorem cell4 : Ranges 3792671 3794719 15691023 15691147 :=
  .leaf 3792671 2048 15691023 15691147 (by decide +kernel)
private theorem cell5 : Ranges 3794719 3796767 17585805 17585943 :=
  .leaf 3794719 2048 17585805 17585943 (by decide +kernel)
private theorem cell6 : Ranges 3796767 3798815 18331875 18332019 :=
  .leaf 3796767 2048 18331875 18332019 (by decide +kernel)
private theorem cell7 : Ranges 3798815 3800863 17423639 17423776 :=
  .leaf 3798815 2048 17423639 17423776 (by decide +kernel)
private theorem cell8 : Ranges 3800863 3802911 16516753 16516883 :=
  .leaf 3800863 2048 16516753 16516883 (by decide +kernel)
private theorem cell9 : Ranges 3802911 3804959 19291481 19291636 :=
  .leaf 3802911 2048 19291481 19291636 (by decide +kernel)
private theorem cell10 : Ranges 3804959 3807007 16229660 16229788 :=
  .leaf 3804959 2048 16229660 16229788 (by decide +kernel)
private theorem cell11 : Ranges 3807007 3809055 14820300 14820417 :=
  .leaf 3807007 2048 14820300 14820417 (by decide +kernel)
private theorem cell12 : Ranges 3809055 3811103 19613867 19614022 :=
  .leaf 3809055 2048 19613867 19614022 (by decide +kernel)
private theorem cell13 : Ranges 3811103 3813151 16812926 16813059 :=
  .leaf 3811103 2048 16812926 16813059 (by decide +kernel)
private theorem cell14 : Ranges 3813151 3815199 17805943 17806085 :=
  .leaf 3813151 2048 17805943 17806085 (by decide +kernel)
private theorem cell15 : Ranges 3815199 3817247 17788792 17788934 :=
  .leaf 3815199 2048 17788792 17788934 (by decide +kernel)
private theorem cell16 : Ranges 3817247 3819295 17897099 17897243 :=
  .leaf 3817247 2048 17897099 17897243 (by decide +kernel)
private theorem cell17 : Ranges 3819295 3821343 17500761 17500900 :=
  .leaf 3819295 2048 17500761 17500900 (by decide +kernel)
private theorem cell18 : Ranges 3821343 3823391 18112488 18112632 :=
  .leaf 3821343 2048 18112488 18112632 (by decide +kernel)
private theorem cell19 : Ranges 3823391 3825439 17088675 17088811 :=
  .leaf 3823391 2048 17088675 17088811 (by decide +kernel)
private theorem cell20 : Ranges 3825439 3827487 14561593 14561709 :=
  .leaf 3825439 2048 14561593 14561709 (by decide +kernel)
private theorem cell21 : Ranges 3827487 3829535 18309039 18309185 :=
  .leaf 3827487 2048 18309039 18309185 (by decide +kernel)
private theorem cell22 : Ranges 3829535 3831583 17414355 17414494 :=
  .leaf 3829535 2048 17414355 17414494 (by decide +kernel)
private theorem cell23 : Ranges 3831583 3833631 16270230 16270360 :=
  .leaf 3831583 2048 16270230 16270360 (by decide +kernel)
private theorem cell24 : Ranges 3833631 3835679 16128424 16128554 :=
  .leaf 3833631 2048 16128424 16128554 (by decide +kernel)
private theorem cell25 : Ranges 3835679 3837727 17111661 17111799 :=
  .leaf 3835679 2048 17111661 17111799 (by decide +kernel)
private theorem cell26 : Ranges 3837727 3839775 16470811 16470943 :=
  .leaf 3837727 2048 16470811 16470943 (by decide +kernel)
private theorem cell27 : Ranges 3839775 3841823 18199544 18199690 :=
  .leaf 3839775 2048 18199544 18199690 (by decide +kernel)
private theorem cell28 : Ranges 3841823 3843871 16562997 16563130 :=
  .leaf 3841823 2048 16562997 16563130 (by decide +kernel)
private theorem cell29 : Ranges 3843871 3845919 16795123 16795260 :=
  .leaf 3843871 2048 16795123 16795260 (by decide +kernel)
private theorem cell30 : Ranges 3845919 3847967 17027318 17027456 :=
  .leaf 3845919 2048 17027318 17027456 (by decide +kernel)
private theorem cell31 : Ranges 3847967 3850015 17879113 17879258 :=
  .leaf 3847967 2048 17879113 17879258 (by decide +kernel)
theorem curvGroup55 : Ranges 3784479 3850015 549405250 549409621 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
