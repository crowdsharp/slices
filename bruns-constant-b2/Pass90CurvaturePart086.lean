import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5816095 5818143 6883099 6883219 :=
  .leaf 5816095 2048 6883099 6883219 (by decide +kernel)
private theorem cell1 : Ranges 5818143 5820191 7509110 7509241 :=
  .leaf 5818143 2048 7509110 7509241 (by decide +kernel)
private theorem cell2 : Ranges 5820191 5822239 7847948 7848085 :=
  .leaf 5820191 2048 7847948 7848085 (by decide +kernel)
private theorem cell3 : Ranges 5822239 5824287 7270234 7270361 :=
  .leaf 5822239 2048 7270234 7270361 (by decide +kernel)
private theorem cell4 : Ranges 5824287 5826335 7036574 7036697 :=
  .leaf 5824287 2048 7036574 7036697 (by decide +kernel)
private theorem cell5 : Ranges 5826335 5828383 7432023 7432153 :=
  .leaf 5826335 2048 7432023 7432153 (by decide +kernel)
private theorem cell6 : Ranges 5828383 5830431 7541461 7541593 :=
  .leaf 5828383 2048 7541461 7541593 (by decide +kernel)
private theorem cell7 : Ranges 5830431 5832479 7993214 7993354 :=
  .leaf 5830431 2048 7993214 7993354 (by decide +kernel)
private theorem cell8 : Ranges 5832479 5834527 7303164 7303292 :=
  .leaf 5832479 2048 7303164 7303292 (by decide +kernel)
private theorem cell9 : Ranges 5834527 5836575 7184568 7184694 :=
  .leaf 5834527 2048 7184568 7184694 (by decide +kernel)
private theorem cell10 : Ranges 5836575 5838623 7122739 7122864 :=
  .leaf 5836575 2048 7122739 7122864 (by decide +kernel)
private theorem cell11 : Ranges 5838623 5840671 7516769 7516901 :=
  .leaf 5838623 2048 7516769 7516901 (by decide +kernel)
private theorem cell12 : Ranges 5840671 5842719 7341263 7341392 :=
  .leaf 5840671 2048 7341263 7341392 (by decide +kernel)
private theorem cell13 : Ranges 5842719 5844767 8075736 8075878 :=
  .leaf 5842719 2048 8075736 8075878 (by decide +kernel)
private theorem cell14 : Ranges 5844767 5846815 7388114 7388244 :=
  .leaf 5844767 2048 7388114 7388244 (by decide +kernel)
private theorem cell15 : Ranges 5846815 5848863 8121937 8122080 :=
  .leaf 5846815 2048 8121937 8122080 (by decide +kernel)
private theorem cell16 : Ranges 5848863 5850911 7094857 7094982 :=
  .leaf 5848863 2048 7094857 7094982 (by decide +kernel)
private theorem cell17 : Ranges 5850911 5852959 8394771 8394919 :=
  .leaf 5850911 2048 8394771 8394919 (by decide +kernel)
private theorem cell18 : Ranges 5852959 5855007 6858750 6858871 :=
  .leaf 5852959 2048 6858750 6858871 (by decide +kernel)
private theorem cell19 : Ranges 5855007 5857055 7307598 7307727 :=
  .leaf 5855007 2048 7307598 7307727 (by decide +kernel)
private theorem cell20 : Ranges 5857055 5859103 7132938 7133064 :=
  .leaf 5857055 2048 7132938 7133064 (by decide +kernel)
private theorem cell21 : Ranges 5859103 5861151 7297838 7297967 :=
  .leaf 5859103 2048 7297838 7297967 (by decide +kernel)
private theorem cell22 : Ranges 5861151 5863199 6558361 6558477 :=
  .leaf 5861151 2048 6558361 6558477 (by decide +kernel)
private theorem cell23 : Ranges 5863199 5865247 7909991 7910131 :=
  .leaf 5863199 2048 7909991 7910131 (by decide +kernel)
private theorem cell24 : Ranges 5865247 5867295 7170708 7170835 :=
  .leaf 5865247 2048 7170708 7170835 (by decide +kernel)
private theorem cell25 : Ranges 5867295 5869343 7335443 7335573 :=
  .leaf 5867295 2048 7335443 7335573 (by decide +kernel)
private theorem cell26 : Ranges 5869343 5871391 7387029 7387160 :=
  .leaf 5869343 2048 7387029 7387160 (by decide +kernel)
private theorem cell27 : Ranges 5871391 5873439 8340128 8340276 :=
  .leaf 5871391 2048 8340128 8340276 (by decide +kernel)
private theorem cell28 : Ranges 5873439 5875487 6532465 6532581 :=
  .leaf 5873439 2048 6532465 6532581 (by decide +kernel)
private theorem cell29 : Ranges 5875487 5877535 7822757 7822897 :=
  .leaf 5875487 2048 7822757 7822897 (by decide +kernel)
private theorem cell30 : Ranges 5877535 5879583 7086514 7086640 :=
  .leaf 5877535 2048 7086514 7086640 (by decide +kernel)
private theorem cell31 : Ranges 5879583 5881631 7643886 7644022 :=
  .leaf 5879583 2048 7643886 7644022 (by decide +kernel)
theorem curvGroup86 : Ranges 5816095 5881631 237441987 237446170 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
