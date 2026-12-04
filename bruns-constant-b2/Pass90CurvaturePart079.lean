import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5357343 5359391 8495067 8495194 :=
  .leaf 5357343 2048 8495067 8495194 (by decide +kernel)
private theorem cell1 : Ranges 5359391 5361439 9692064 9692209 :=
  .leaf 5359391 2048 9692064 9692209 (by decide +kernel)
private theorem cell2 : Ranges 5361439 5363487 8416142 8416268 :=
  .leaf 5361439 2048 8416142 8416268 (by decide +kernel)
private theorem cell3 : Ranges 5363487 5365535 8543502 8543630 :=
  .leaf 5363487 2048 8543502 8543630 (by decide +kernel)
private theorem cell4 : Ranges 5365535 5367583 8270653 8270777 :=
  .leaf 5365535 2048 8270653 8270777 (by decide +kernel)
private theorem cell5 : Ranges 5367583 5369631 9397841 9397982 :=
  .leaf 5367583 2048 9397841 9397982 (by decide +kernel)
private theorem cell6 : Ranges 5369631 5371679 7526250 7526363 :=
  .leaf 5369631 2048 7526250 7526363 (by decide +kernel)
private theorem cell7 : Ranges 5371679 5373727 9317870 9318010 :=
  .leaf 5371679 2048 9317870 9318010 (by decide +kernel)
private theorem cell8 : Ranges 5373727 5375775 9577172 9577316 :=
  .leaf 5373727 2048 9577172 9577316 (by decide +kernel)
private theorem cell9 : Ranges 5375775 5377823 9038858 9038994 :=
  .leaf 5375775 2048 9038858 9038994 (by decide +kernel)
private theorem cell10 : Ranges 5377823 5379871 8899594 8899728 :=
  .leaf 5377823 2048 8899594 8899728 (by decide +kernel)
private theorem cell11 : Ranges 5379871 5381919 8892935 8893069 :=
  .leaf 5379871 2048 8892935 8893069 (by decide +kernel)
private theorem cell12 : Ranges 5381919 5383967 9483811 9483954 :=
  .leaf 5381919 2048 9483811 9483954 (by decide +kernel)
private theorem cell13 : Ranges 5383967 5386015 8880681 8880815 :=
  .leaf 5383967 2048 8880681 8880815 (by decide +kernel)
private theorem cell14 : Ranges 5386015 5388063 9072518 9072655 :=
  .leaf 5386015 2048 9072518 9072655 (by decide +kernel)
private theorem cell15 : Ranges 5388063 5390111 7941293 7941413 :=
  .leaf 5388063 2048 7941293 7941413 (by decide +kernel)
private theorem cell16 : Ranges 5390111 5392159 8927688 8927823 :=
  .leaf 5390111 2048 8927688 8927823 (by decide +kernel)
private theorem cell17 : Ranges 5392159 5394207 8128415 8128538 :=
  .leaf 5392159 2048 8128415 8128538 (by decide +kernel)
private theorem cell18 : Ranges 5394207 5396255 8518822 8518951 :=
  .leaf 5394207 2048 8518822 8518951 (by decide +kernel)
private theorem cell19 : Ranges 5396255 5398303 8776641 8776774 :=
  .leaf 5396255 2048 8776641 8776774 (by decide +kernel)
private theorem cell20 : Ranges 5398303 5400351 9034271 9034408 :=
  .leaf 5398303 2048 9034271 9034408 (by decide +kernel)
private theorem cell21 : Ranges 5400351 5402399 8434662 8434790 :=
  .leaf 5400351 2048 8434662 8434790 (by decide +kernel)
private theorem cell22 : Ranges 5402399 5404447 8296878 8297004 :=
  .leaf 5402399 2048 8296878 8297004 (by decide +kernel)
private theorem cell23 : Ranges 5404447 5406495 8027918 8028040 :=
  .leaf 5404447 2048 8027918 8028040 (by decide +kernel)
private theorem cell24 : Ranges 5406495 5408543 8877288 8877423 :=
  .leaf 5406495 2048 8877288 8877423 (by decide +kernel)
private theorem cell25 : Ranges 5408543 5410591 8805247 8805381 :=
  .leaf 5408543 2048 8805247 8805381 (by decide +kernel)
private theorem cell26 : Ranges 5410591 5412639 8799102 8799236 :=
  .leaf 5410591 2048 8799102 8799236 (by decide +kernel)
private theorem cell27 : Ranges 5412639 5414687 8727022 8727155 :=
  .leaf 5412639 2048 8727022 8727155 (by decide +kernel)
private theorem cell28 : Ranges 5414687 5416735 9048708 9048846 :=
  .leaf 5414687 2048 9048708 9048846 (by decide +kernel)
private theorem cell29 : Ranges 5416735 5418783 8125013 8125137 :=
  .leaf 5416735 2048 8125013 8125137 (by decide +kernel)
private theorem cell30 : Ranges 5418783 5420831 8511946 8512076 :=
  .leaf 5418783 2048 8511946 8512076 (by decide +kernel)
private theorem cell31 : Ranges 5420831 5422879 8833276 8833411 :=
  .leaf 5420831 2048 8833276 8833411 (by decide +kernel)
theorem curvGroup79 : Ranges 5357343 5422879 279319148 279323370 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
