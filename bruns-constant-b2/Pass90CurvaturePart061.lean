import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4177695 4179743 16185510 16185662 :=
  .leaf 4177695 2048 16185510 16185662 (by decide +kernel)
private theorem cell1 : Ranges 4179743 4181791 13298001 13298129 :=
  .leaf 4179743 2048 13298001 13298129 (by decide +kernel)
private theorem cell2 : Ranges 4181791 4183839 14880967 14881108 :=
  .leaf 4181791 2048 14880967 14881108 (by decide +kernel)
private theorem cell3 : Ranges 4183839 4185887 15079419 15079563 :=
  .leaf 4183839 2048 15079419 15079563 (by decide +kernel)
private theorem cell4 : Ranges 4185887 4187935 14535254 14535394 :=
  .leaf 4185887 2048 14535254 14535394 (by decide +kernel)
private theorem cell5 : Ranges 4187935 4189983 14945795 14945940 :=
  .leaf 4187935 2048 14945795 14945940 (by decide +kernel)
private theorem cell6 : Ranges 4189983 4192031 14402822 14402964 :=
  .leaf 4189983 2048 14402822 14402964 (by decide +kernel)
private theorem cell7 : Ranges 4192031 4194079 13543567 13543696 :=
  .leaf 4192031 2048 13543567 13543696 (by decide +kernel)
private theorem cell8 : Ranges 4194079 4196127 14693674 14693814 :=
  .leaf 4194079 2048 14693674 14693814 (by decide +kernel)
private theorem cell9 : Ranges 4196127 4198175 13624125 13624256 :=
  .leaf 4196127 2048 13624125 13624256 (by decide +kernel)
private theorem cell10 : Ranges 4198175 4200223 14138798 14138935 :=
  .leaf 4198175 2048 14138798 14138935 (by decide +kernel)
private theorem cell11 : Ranges 4200223 4202271 14547967 14548105 :=
  .leaf 4200223 2048 14547967 14548105 (by decide +kernel)
private theorem cell12 : Ranges 4202271 4204319 14008107 14008241 :=
  .leaf 4202271 2048 14008107 14008241 (by decide +kernel)
private theorem cell13 : Ranges 4204319 4206367 14942227 14942372 :=
  .leaf 4204319 2048 14942227 14942372 (by decide +kernel)
private theorem cell14 : Ranges 4206367 4208415 14193195 14193331 :=
  .leaf 4206367 2048 14193195 14193331 (by decide +kernel)
private theorem cell15 : Ranges 4208415 4210463 14179853 14179989 :=
  .leaf 4208415 2048 14179853 14179989 (by decide +kernel)
private theorem cell16 : Ranges 4210463 4212511 14481863 14482002 :=
  .leaf 4210463 2048 14481863 14482002 (by decide +kernel)
private theorem cell17 : Ranges 4212511 4214559 13001049 13001175 :=
  .leaf 4212511 2048 13001049 13001175 (by decide +kernel)
private theorem cell18 : Ranges 4214559 4216607 14036769 14036903 :=
  .leaf 4214559 2048 14036769 14036903 (by decide +kernel)
private theorem cell19 : Ranges 4216607 4218655 14128375 14128511 :=
  .leaf 4216607 2048 14128375 14128511 (by decide +kernel)
private theorem cell20 : Ranges 4218655 4220703 13488113 13488245 :=
  .leaf 4218655 2048 13488113 13488245 (by decide +kernel)
private theorem cell21 : Ranges 4220703 4222751 15147778 15147926 :=
  .leaf 4220703 2048 15147778 15147926 (by decide +kernel)
private theorem cell22 : Ranges 4222751 4224799 14298726 14298866 :=
  .leaf 4222751 2048 14298726 14298866 (by decide +kernel)
private theorem cell23 : Ranges 4224799 4226847 13764649 13764782 :=
  .leaf 4224799 2048 13764649 13764782 (by decide +kernel)
private theorem cell24 : Ranges 4226847 4228895 13543508 13543639 :=
  .leaf 4226847 2048 13543508 13543639 (by decide +kernel)
private theorem cell25 : Ranges 4228895 4230943 13011107 13011235 :=
  .leaf 4228895 2048 13011107 13011235 (by decide +kernel)
private theorem cell26 : Ranges 4230943 4232991 13519498 13519629 :=
  .leaf 4230943 2048 13519498 13519629 (by decide +kernel)
private theorem cell27 : Ranges 4232991 4235039 15273556 15273707 :=
  .leaf 4232991 2048 15273556 15273707 (by decide +kernel)
private theorem cell28 : Ranges 4235039 4237087 11937764 11937881 :=
  .leaf 4235039 2048 11937764 11937881 (by decide +kernel)
private theorem cell29 : Ranges 4237087 4239135 12860537 12860661 :=
  .leaf 4237087 2048 12860537 12860661 (by decide +kernel)
private theorem cell30 : Ranges 4239135 4241183 15024599 15024748 :=
  .leaf 4239135 2048 15024599 15024748 (by decide +kernel)
private theorem cell31 : Ranges 4241183 4243231 14389936 14390076 :=
  .leaf 4241183 2048 14389936 14390076 (by decide +kernel)
theorem curvGroup61 : Ranges 4177695 4243231 453107108 453111485 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
