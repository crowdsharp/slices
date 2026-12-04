import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 507679 509727 821919136 821919382 :=
  .leaf 507679 2048 821919136 821919382 (by decide +kernel)
private theorem cell1 : Ranges 509727 511775 831790044 831790297 :=
  .leaf 509727 2048 831790044 831790297 (by decide +kernel)
private theorem cell2 : Ranges 511775 513823 804521406 804521656 :=
  .leaf 511775 2048 804521406 804521656 (by decide +kernel)
private theorem cell3 : Ranges 513823 515871 783117400 783117651 :=
  .leaf 513823 2048 783117400 783117651 (by decide +kernel)
private theorem cell4 : Ranges 515871 517919 880961414 880961708 :=
  .leaf 515871 2048 880961414 880961708 (by decide +kernel)
private theorem cell5 : Ranges 517919 519967 812828061 812828348 :=
  .leaf 517919 2048 812828061 812828348 (by decide +kernel)
private theorem cell6 : Ranges 519967 522015 811964720 811965005 :=
  .leaf 519967 2048 811964720 811965005 (by decide +kernel)
private theorem cell7 : Ranges 522015 524063 770741318 770741588 :=
  .leaf 522015 2048 770741318 770741588 (by decide +kernel)
private theorem cell8 : Ranges 524063 526111 810375609 810375910 :=
  .leaf 524063 2048 810375609 810375910 (by decide +kernel)
private theorem cell9 : Ranges 526111 528159 789729829 789730119 :=
  .leaf 526111 2048 789729829 789730119 (by decide +kernel)
private theorem cell10 : Ranges 528159 530207 754171510 754171773 :=
  .leaf 528159 2048 754171510 754171773 (by decide +kernel)
private theorem cell11 : Ranges 530207 532255 744033130 744033387 :=
  .leaf 530207 2048 744033130 744033387 (by decide +kernel)
private theorem cell12 : Ranges 532255 534303 777856728 777856984 :=
  .leaf 532255 2048 777856728 777856984 (by decide +kernel)
private theorem cell13 : Ranges 534303 536351 718778566 718778800 :=
  .leaf 534303 2048 718778566 718778800 (by decide +kernel)
private theorem cell14 : Ranges 536351 538399 762157165 762157412 :=
  .leaf 536351 2048 762157165 762157412 (by decide +kernel)
private theorem cell15 : Ranges 538399 540447 718415339 718415567 :=
  .leaf 538399 2048 718415339 718415567 (by decide +kernel)
private theorem cell16 : Ranges 540447 542495 737119507 737119753 :=
  .leaf 540447 2048 737119507 737119753 (by decide +kernel)
private theorem cell17 : Ranges 542495 544543 732106137 732106354 :=
  .leaf 542495 2048 732106137 732106354 (by decide +kernel)
private theorem cell18 : Ranges 544543 546591 684723254 684723470 :=
  .leaf 544543 2048 684723254 684723470 (by decide +kernel)
private theorem cell19 : Ranges 546591 548639 712591601 712591803 :=
  .leaf 546591 2048 712591601 712591803 (by decide +kernel)
private theorem cell20 : Ranges 548639 550687 740135969 740136190 :=
  .leaf 548639 2048 740135969 740136190 (by decide +kernel)
private theorem cell21 : Ranges 550687 552735 698357529 698357725 :=
  .leaf 550687 2048 698357529 698357725 (by decide +kernel)
private theorem cell22 : Ranges 552735 554783 716358600 716358817 :=
  .leaf 552735 2048 716358600 716358817 (by decide +kernel)
private theorem cell23 : Ranges 554783 556831 697743832 697744028 :=
  .leaf 554783 2048 697743832 697744028 (by decide +kernel)
private theorem cell24 : Ranges 556831 558879 666123822 666124016 :=
  .leaf 556831 2048 666123822 666124016 (by decide +kernel)
private theorem cell25 : Ranges 558879 560927 746490334 746490547 :=
  .leaf 558879 2048 746490334 746490547 (by decide +kernel)
private theorem cell26 : Ranges 560927 562975 648121972 648122156 :=
  .leaf 560927 2048 648121972 648122156 (by decide +kernel)
private theorem cell27 : Ranges 562975 565023 652760210 652760402 :=
  .leaf 562975 2048 652760210 652760402 (by decide +kernel)
private theorem cell28 : Ranges 565023 567071 679116213 679116404 :=
  .leaf 565023 2048 679116213 679116404 (by decide +kernel)
private theorem cell29 : Ranges 567071 569119 648355734 648355912 :=
  .leaf 567071 2048 648355734 648355912 (by decide +kernel)
private theorem cell30 : Ranges 569119 571167 717595075 717595281 :=
  .leaf 569119 2048 717595075 717595281 (by decide +kernel)
private theorem cell31 : Ranges 571167 573215 669899141 669899325 :=
  .leaf 571167 2048 669899141 669899325 (by decide +kernel)
theorem curvGroup5 : Ranges 507679 573215 23740960305 23740967770 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
