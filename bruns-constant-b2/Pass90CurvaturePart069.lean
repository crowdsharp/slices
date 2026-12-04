import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4701983 4704031 11183938 11184069 :=
  .leaf 4701983 2048 11183938 11184069 (by decide +kernel)
private theorem cell1 : Ranges 4704031 4706079 11089850 11089980 :=
  .leaf 4704031 2048 11089850 11089980 (by decide +kernel)
private theorem cell2 : Ranges 4706079 4708127 10654264 10654390 :=
  .leaf 4706079 2048 10654264 10654390 (by decide +kernel)
private theorem cell3 : Ranges 4708127 4710175 11242111 11242243 :=
  .leaf 4708127 2048 11242111 11242243 (by decide +kernel)
private theorem cell4 : Ranges 4710175 4712223 11062699 11062829 :=
  .leaf 4710175 2048 11062699 11062829 (by decide +kernel)
private theorem cell5 : Ranges 4712223 4714271 10628850 10628975 :=
  .leaf 4712223 2048 10628850 10628975 (by decide +kernel)
private theorem cell6 : Ranges 4714271 4716319 12319157 12319304 :=
  .leaf 4714271 2048 12319157 12319304 (by decide +kernel)
private theorem cell7 : Ranges 4716319 4718367 11714929 11715067 :=
  .leaf 4716319 2048 11714929 11715067 (by decide +kernel)
private theorem cell8 : Ranges 4718367 4720415 11959693 11959835 :=
  .leaf 4718367 2048 11959693 11959835 (by decide +kernel)
private theorem cell9 : Ranges 4720415 4722463 11356609 11356743 :=
  .leaf 4720415 2048 11356609 11356743 (by decide +kernel)
private theorem cell10 : Ranges 4722463 4724511 9738633 9738748 :=
  .leaf 4722463 2048 9738633 9738748 (by decide +kernel)
private theorem cell11 : Ranges 4724511 4726559 12015550 12015693 :=
  .leaf 4724511 2048 12015550 12015693 (by decide +kernel)
private theorem cell12 : Ranges 4726559 4728607 11329180 11329314 :=
  .leaf 4726559 2048 11329180 11329314 (by decide +kernel)
private theorem cell13 : Ranges 4728607 4730655 10559664 10559789 :=
  .leaf 4728607 2048 10559664 10559789 (by decide +kernel)
private theorem cell14 : Ranges 4730655 4732703 12745866 12746017 :=
  .leaf 4730655 2048 12745866 12746017 (by decide +kernel)
private theorem cell15 : Ranges 4732703 4734751 11639071 11639209 :=
  .leaf 4732703 2048 11639071 11639209 (by decide +kernel)
private theorem cell16 : Ranges 4734751 4736799 11208376 11208511 :=
  .leaf 4734751 2048 11208376 11208511 (by decide +kernel)
private theorem cell17 : Ranges 4736799 4738847 11704757 11704896 :=
  .leaf 4736799 2048 11704757 11704896 (by decide +kernel)
private theorem cell18 : Ranges 4738847 4740895 10264619 10264741 :=
  .leaf 4738847 2048 10264619 10264741 (by decide +kernel)
private theorem cell19 : Ranges 4740895 4742943 11517365 11517502 :=
  .leaf 4740895 2048 11517365 11517502 (by decide +kernel)
private theorem cell20 : Ranges 4742943 4744991 10668445 10668572 :=
  .leaf 4742943 2048 10668445 10668572 (by decide +kernel)
private theorem cell21 : Ranges 4744991 4747039 11079318 11079450 :=
  .leaf 4744991 2048 11079318 11079450 (by decide +kernel)
private theorem cell22 : Ranges 4747039 4749087 11070324 11070456 :=
  .leaf 4747039 2048 11070324 11070456 (by decide +kernel)
private theorem cell23 : Ranges 4749087 4751135 10977514 10977645 :=
  .leaf 4749087 2048 10977514 10977645 (by decide +kernel)
private theorem cell24 : Ranges 4751135 4753183 10298820 10298943 :=
  .leaf 4751135 2048 10298820 10298943 (by decide +kernel)
private theorem cell25 : Ranges 4753183 4755231 10959622 10959753 :=
  .leaf 4753183 2048 10959622 10959753 (by decide +kernel)
private theorem cell26 : Ranges 4755231 4757279 10867679 10867809 :=
  .leaf 4755231 2048 10867679 10867809 (by decide +kernel)
private theorem cell27 : Ranges 4757279 4759327 11443464 11443601 :=
  .leaf 4757279 2048 11443464 11443601 (by decide +kernel)
private theorem cell28 : Ranges 4759327 4761375 11684715 11684855 :=
  .leaf 4759327 2048 11684715 11684855 (by decide +kernel)
private theorem cell29 : Ranges 4761375 4763423 11091343 11091478 :=
  .leaf 4761375 2048 11091343 11091478 (by decide +kernel)
private theorem cell30 : Ranges 4763423 4765471 10748886 10749015 :=
  .leaf 4763423 2048 10748886 10749015 (by decide +kernel)
private theorem cell31 : Ranges 4765471 4767519 11739757 11739898 :=
  .leaf 4765471 2048 11739757 11739898 (by decide +kernel)
theorem curvGroup69 : Ranges 4701983 4767519 358565068 358569330 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
