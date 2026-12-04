import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3915551 3917599 15865088 15865222 :=
  .leaf 3915551 2048 15865088 15865222 (by decide +kernel)
private theorem cell1 : Ranges 3917599 3919647 16689090 16689230 :=
  .leaf 3917599 2048 16689090 16689230 (by decide +kernel)
private theorem cell2 : Ranges 3919647 3921695 15354376 15354505 :=
  .leaf 3919647 2048 15354376 15354505 (by decide +kernel)
private theorem cell3 : Ranges 3921695 3923743 16178105 16178242 :=
  .leaf 3921695 2048 16178105 16178242 (by decide +kernel)
private theorem cell4 : Ranges 3923743 3925791 17359764 17359911 :=
  .leaf 3923743 2048 17359764 17359911 (by decide +kernel)
private theorem cell5 : Ranges 3925791 3927839 16385430 16385568 :=
  .leaf 3925791 2048 16385430 16385568 (by decide +kernel)
private theorem cell6 : Ranges 3927839 3929887 17564353 17564500 :=
  .leaf 3927839 2048 17564353 17564500 (by decide +kernel)
private theorem cell7 : Ranges 3929887 3931935 15995523 15995658 :=
  .leaf 3929887 2048 15995523 15995658 (by decide +kernel)
private theorem cell8 : Ranges 3931935 3933983 15502983 15503115 :=
  .leaf 3931935 2048 15502983 15503115 (by decide +kernel)
private theorem cell9 : Ranges 3933983 3936031 15487723 15487854 :=
  .leaf 3933983 2048 15487723 15487854 (by decide +kernel)
private theorem cell10 : Ranges 3936031 3938079 16424733 16424871 :=
  .leaf 3936031 2048 16424733 16424871 (by decide +kernel)
private theorem cell11 : Ranges 3938079 3940127 15695677 15695810 :=
  .leaf 3938079 2048 15695677 15695810 (by decide +kernel)
private theorem cell12 : Ranges 3940127 3942175 15918975 15919109 :=
  .leaf 3940127 2048 15918975 15919109 (by decide +kernel)
private theorem cell13 : Ranges 3942175 3944223 17208228 17208373 :=
  .leaf 3942175 2048 17208228 17208373 (by decide +kernel)
private theorem cell14 : Ranges 3944223 3946271 15531866 15531997 :=
  .leaf 3944223 2048 15531866 15531997 (by decide +kernel)
private theorem cell15 : Ranges 3946271 3948319 17293109 17293255 :=
  .leaf 3946271 2048 17293109 17293255 (by decide +kernel)
private theorem cell16 : Ranges 3948319 3950367 16803108 16803251 :=
  .leaf 3948319 2048 16803108 16803251 (by decide +kernel)
private theorem cell17 : Ranges 3950367 3952415 15722819 15722954 :=
  .leaf 3950367 2048 15722819 15722954 (by decide +kernel)
private theorem cell18 : Ranges 3952415 3954463 13817879 13817996 :=
  .leaf 3952415 2048 13817879 13817996 (by decide +kernel)
private theorem cell19 : Ranges 3954463 3956511 16400521 16400661 :=
  .leaf 3954463 2048 16400521 16400661 (by decide +kernel)
private theorem cell20 : Ranges 3956511 3958559 15559410 15559542 :=
  .leaf 3956511 2048 15559410 15559542 (by decide +kernel)
private theorem cell21 : Ranges 3958559 3960607 15073392 15073523 :=
  .leaf 3958559 2048 15073392 15073523 (by decide +kernel)
private theorem cell22 : Ranges 3960607 3962655 15411763 15411896 :=
  .leaf 3960607 2048 15411763 15411896 (by decide +kernel)
private theorem cell23 : Ranges 3962655 3964703 15514040 15514172 :=
  .leaf 3962655 2048 15514040 15514172 (by decide +kernel)
private theorem cell24 : Ranges 3964703 3966751 14090668 14090789 :=
  .leaf 3964703 2048 14090668 14090789 (by decide +kernel)
private theorem cell25 : Ranges 3966751 3968799 15602139 15602273 :=
  .leaf 3966751 2048 15602139 15602273 (by decide +kernel)
private theorem cell26 : Ranges 3968799 3970847 17227475 17227622 :=
  .leaf 3968799 2048 17227475 17227622 (by decide +kernel)
private theorem cell27 : Ranges 3970847 3972895 14752173 14752299 :=
  .leaf 3970847 2048 14752173 14752299 (by decide +kernel)
private theorem cell28 : Ranges 3972895 3974943 17311341 17311489 :=
  .leaf 3972895 2048 17311341 17311489 (by decide +kernel)
private theorem cell29 : Ranges 3974943 3976991 16008937 16009076 :=
  .leaf 3974943 2048 16008937 16009076 (by decide +kernel)
private theorem cell30 : Ranges 3976991 3979039 16461069 16461211 :=
  .leaf 3976991 2048 16461069 16461211 (by decide +kernel)
private theorem cell31 : Ranges 3979039 3981087 14578888 14579014 :=
  .leaf 3979039 2048 14578888 14579014 (by decide +kernel)
theorem curvGroup57 : Ranges 3915551 3981087 510790645 510794988 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
