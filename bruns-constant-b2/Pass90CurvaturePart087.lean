import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5881631 5883679 8649988 8650142 :=
  .leaf 5881631 2048 8649988 8650142 (by decide +kernel)
private theorem cell1 : Ranges 5883679 5885727 7353295 7353426 :=
  .leaf 5883679 2048 7353295 7353426 (by decide +kernel)
private theorem cell2 : Ranges 5885727 5887775 8021626 8021769 :=
  .leaf 5885727 2048 8021626 8021769 (by decide +kernel)
private theorem cell3 : Ranges 5887775 5889823 6839143 6839265 :=
  .leaf 5887775 2048 6839143 6839265 (by decide +kernel)
private theorem cell4 : Ranges 5889823 5891871 7450875 7451008 :=
  .leaf 5889823 2048 7450875 7451008 (by decide +kernel)
private theorem cell5 : Ranges 5891871 5893919 7446077 7446210 :=
  .leaf 5891871 2048 7446077 7446210 (by decide +kernel)
private theorem cell6 : Ranges 5893919 5895967 8112596 8112741 :=
  .leaf 5893919 2048 8112596 8112741 (by decide +kernel)
private theorem cell7 : Ranges 5895967 5898015 6877223 6877346 :=
  .leaf 5895967 2048 6877223 6877346 (by decide +kernel)
private theorem cell8 : Ranges 5898015 5900063 7040475 7040601 :=
  .leaf 5898015 2048 7040475 7040601 (by decide +kernel)
private theorem cell9 : Ranges 5900063 5902111 7650176 7650313 :=
  .leaf 5900063 2048 7650176 7650313 (by decide +kernel)
private theorem cell10 : Ranges 5902111 5904159 7087265 7087393 :=
  .leaf 5902111 2048 7087265 7087393 (by decide +kernel)
private theorem cell11 : Ranges 5904159 5906207 7640348 7640485 :=
  .leaf 5904159 2048 7640348 7640485 (by decide +kernel)
private theorem cell12 : Ranges 5906207 5908255 7523722 7523857 :=
  .leaf 5906207 2048 7523722 7523857 (by decide +kernel)
private theorem cell13 : Ranges 5908255 5910303 7017731 7017857 :=
  .leaf 5908255 2048 7017731 7017857 (by decide +kernel)
private theorem cell14 : Ranges 5910303 5912351 7848159 7848300 :=
  .leaf 5910303 2048 7848159 7848300 (by decide +kernel)
private theorem cell15 : Ranges 5912351 5914399 8065415 8065560 :=
  .leaf 5912351 2048 8065415 8065560 (by decide +kernel)
private theorem cell16 : Ranges 5914399 5916447 7393055 7393188 :=
  .leaf 5914399 2048 7393055 7393188 (by decide +kernel)
private theorem cell17 : Ranges 5916447 5918495 7943789 7943932 :=
  .leaf 5916447 2048 7943789 7943932 (by decide +kernel)
private theorem cell18 : Ranges 5918495 5920543 7383368 7383501 :=
  .leaf 5918495 2048 7383368 7383501 (by decide +kernel)
private theorem cell19 : Ranges 5920543 5922591 7101261 7101389 :=
  .leaf 5920543 2048 7101261 7101389 (by decide +kernel)
private theorem cell20 : Ranges 5922591 5924639 7263221 7263352 :=
  .leaf 5922591 2048 7263221 7263352 (by decide +kernel)
private theorem cell21 : Ranges 5924639 5926687 7646387 7646525 :=
  .leaf 5924639 2048 7646387 7646525 (by decide +kernel)
private theorem cell22 : Ranges 5926687 5928735 6866220 6866344 :=
  .leaf 5926687 2048 6866220 6866344 (by decide +kernel)
private theorem cell23 : Ranges 5928735 5930783 7636395 7636533 :=
  .leaf 5928735 2048 7636395 7636533 (by decide +kernel)
private theorem cell24 : Ranges 5930783 5932831 7354808 7354941 :=
  .leaf 5930783 2048 7354808 7354941 (by decide +kernel)
private theorem cell25 : Ranges 5932831 5934879 7184486 7184616 :=
  .leaf 5932831 2048 7184486 7184616 (by decide +kernel)
private theorem cell26 : Ranges 5934879 5936927 7069505 7069633 :=
  .leaf 5934879 2048 7069505 7069633 (by decide +kernel)
private theorem cell27 : Ranges 5936927 5938975 7616741 7616879 :=
  .leaf 5936927 2048 7616741 7616879 (by decide +kernel)
private theorem cell28 : Ranges 5938975 5941023 7115350 7115479 :=
  .leaf 5938975 2048 7115350 7115479 (by decide +kernel)
private theorem cell29 : Ranges 5941023 5943071 7386446 7386580 :=
  .leaf 5941023 2048 7386446 7386580 (by decide +kernel)
private theorem cell30 : Ranges 5943071 5945119 7161407 7161537 :=
  .leaf 5943071 2048 7161407 7161537 (by decide +kernel)
private theorem cell31 : Ranges 5945119 5947167 6881426 6881551 :=
  .leaf 5945119 2048 6881426 6881551 (by decide +kernel)
theorem curvGroup87 : Ranges 5881631 5947167 237627979 237632253 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
