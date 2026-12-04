import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4833055 4835103 10623475 10623606 :=
  .leaf 4833055 2048 10623475 10623606 (by decide +kernel)
private theorem cell1 : Ranges 4835103 4837151 12155205 12155355 :=
  .leaf 4835103 2048 12155205 12155355 (by decide +kernel)
private theorem cell2 : Ranges 4837151 4839199 12226443 12226594 :=
  .leaf 4837151 2048 12226443 12226594 (by decide +kernel)
private theorem cell3 : Ranges 4839199 4841247 9546680 9546798 :=
  .leaf 4839199 2048 9546680 9546798 (by decide +kernel)
private theorem cell4 : Ranges 4841247 4843295 10751868 10752001 :=
  .leaf 4841247 2048 10751868 10752001 (by decide +kernel)
private theorem cell5 : Ranges 4843295 4845343 9935483 9935606 :=
  .leaf 4843295 2048 9935483 9935606 (by decide +kernel)
private theorem cell6 : Ranges 4845343 4847391 10492710 10492840 :=
  .leaf 4845343 2048 10492710 10492840 (by decide +kernel)
private theorem cell7 : Ranges 4847391 4849439 11452252 11452395 :=
  .leaf 4847391 2048 11452252 11452395 (by decide +kernel)
private theorem cell8 : Ranges 4849439 4851487 10637356 10637488 :=
  .leaf 4849439 2048 10637356 10637488 (by decide +kernel)
private theorem cell9 : Ranges 4851487 4853535 11514721 11514864 :=
  .leaf 4851487 2048 11514721 11514864 (by decide +kernel)
private theorem cell10 : Ranges 4853535 4855583 10057159 10057284 :=
  .leaf 4853535 2048 10057159 10057284 (by decide +kernel)
private theorem cell11 : Ranges 4855583 4857631 10049281 10049406 :=
  .leaf 4855583 2048 10049281 10049406 (by decide +kernel)
private theorem cell12 : Ranges 4857631 4859679 10925009 10925145 :=
  .leaf 4857631 2048 10925009 10925145 (by decide +kernel)
private theorem cell13 : Ranges 4859679 4861727 10675787 10675920 :=
  .leaf 4859679 2048 10675787 10675920 (by decide +kernel)
private theorem cell14 : Ranges 4861727 4863775 10426647 10426777 :=
  .leaf 4861727 2048 10426647 10426777 (by decide +kernel)
private theorem cell15 : Ranges 4863775 4865823 10979619 10979757 :=
  .leaf 4863775 2048 10979619 10979757 (by decide +kernel)
private theorem cell16 : Ranges 4865823 4867871 11691618 11691764 :=
  .leaf 4865823 2048 11691618 11691764 (by decide +kernel)
private theorem cell17 : Ranges 4867871 4869919 10882186 10882322 :=
  .leaf 4867871 2048 10882186 10882322 (by decide +kernel)
private theorem cell18 : Ranges 4869919 4871967 10793404 10793539 :=
  .leaf 4869919 2048 10793404 10793539 (by decide +kernel)
private theorem cell19 : Ranges 4871967 4874015 10146221 10146348 :=
  .leaf 4871967 2048 10146221 10146348 (by decide +kernel)
private theorem cell20 : Ranges 4874015 4876063 10217910 10218038 :=
  .leaf 4874015 2048 10217910 10218038 (by decide +kernel)
private theorem cell21 : Ranges 4876063 4878111 10209795 10209924 :=
  .leaf 4876063 2048 10209795 10209924 (by decide +kernel)
private theorem cell22 : Ranges 4878111 4880159 10759597 10759732 :=
  .leaf 4878111 2048 10759597 10759732 (by decide +kernel)
private theorem cell23 : Ranges 4880159 4882207 11229173 11229314 :=
  .leaf 4880159 2048 11229173 11229314 (by decide +kernel)
private theorem cell24 : Ranges 4882207 4884255 10185935 10186064 :=
  .leaf 4882207 2048 10185935 10186064 (by decide +kernel)
private theorem cell25 : Ranges 4884255 4886303 11291108 11291250 :=
  .leaf 4884255 2048 11291108 11291250 (by decide +kernel)
private theorem cell26 : Ranges 4886303 4888351 10567057 10567191 :=
  .leaf 4886303 2048 10567057 10567191 (by decide +kernel)
private theorem cell27 : Ranges 4888351 4890399 11432142 11432286 :=
  .leaf 4888351 2048 11432142 11432286 (by decide +kernel)
private theorem cell28 : Ranges 4890399 4892447 10788879 10789015 :=
  .leaf 4890399 2048 10788879 10789015 (by decide +kernel)
private theorem cell29 : Ranges 4892447 4894495 11255722 11255864 :=
  .leaf 4892447 2048 11255722 11255864 (by decide +kernel)
private theorem cell30 : Ranges 4894495 4896543 11009213 11009352 :=
  .leaf 4894495 2048 11009213 11009352 (by decide +kernel)
private theorem cell31 : Ranges 4896543 4898591 10684161 10684297 :=
  .leaf 4896543 2048 10684161 10684297 (by decide +kernel)
theorem curvGroup71 : Ranges 4833055 4898591 345593816 345598136 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
