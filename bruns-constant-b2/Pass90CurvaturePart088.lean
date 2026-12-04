import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5947167 5949215 7427223 7427358 :=
  .leaf 5947167 2048 7427223 7427358 (by decide +kernel)
private theorem cell1 : Ranges 5949215 5951263 6927574 6927700 :=
  .leaf 5949215 2048 6927574 6927700 (by decide +kernel)
private theorem cell2 : Ranges 5951263 5953311 7527391 7527528 :=
  .leaf 5951263 2048 7527391 7527528 (by decide +kernel)
private theorem cell3 : Ranges 5953311 5955359 7302792 7302925 :=
  .leaf 5953311 2048 7302792 7302925 (by decide +kernel)
private theorem cell4 : Ranges 5955359 5957407 6859200 6859325 :=
  .leaf 5955359 2048 6859200 6859325 (by decide +kernel)
private theorem cell5 : Ranges 5957407 5959455 6964417 6964544 :=
  .leaf 5957407 2048 6964417 6964544 (by decide +kernel)
private theorem cell6 : Ranges 5959455 5961503 7453152 7453288 :=
  .leaf 5959455 2048 7453152 7453288 (by decide +kernel)
private theorem cell7 : Ranges 5961503 5963551 6846141 6846266 :=
  .leaf 5961503 2048 6846141 6846266 (by decide +kernel)
private theorem cell8 : Ranges 5963551 5965599 7279596 7279729 :=
  .leaf 5963551 2048 7279596 7279729 (by decide +kernel)
private theorem cell9 : Ranges 5965599 5967647 7056183 7056312 :=
  .leaf 5965599 2048 7056183 7056312 (by decide +kernel)
private theorem cell10 : Ranges 5967647 5969695 6942191 6942318 :=
  .leaf 5967647 2048 6942191 6942318 (by decide +kernel)
private theorem cell11 : Ranges 5969695 5971743 7101613 7101743 :=
  .leaf 5969695 2048 7101613 7101743 (by decide +kernel)
private theorem cell12 : Ranges 5971743 5973791 6769394 6769518 :=
  .leaf 5971743 2048 6769394 6769518 (by decide +kernel)
private theorem cell13 : Ranges 5973791 5975839 6819820 6819945 :=
  .leaf 5973791 2048 6819820 6819945 (by decide +kernel)
private theorem cell14 : Ranges 5975839 5977887 7142339 7142470 :=
  .leaf 5975839 2048 7142339 7142470 (by decide +kernel)
private theorem cell15 : Ranges 5977887 5979935 7464978 7465115 :=
  .leaf 5977887 2048 7464978 7465115 (by decide +kernel)
private theorem cell16 : Ranges 5979935 5981983 6861096 6861222 :=
  .leaf 5979935 2048 6861096 6861222 (by decide +kernel)
private theorem cell17 : Ranges 5981983 5984031 6802186 6802311 :=
  .leaf 5981983 2048 6802186 6802311 (by decide +kernel)
private theorem cell18 : Ranges 5984031 5986079 7667994 7668135 :=
  .leaf 5984031 2048 7667994 7668135 (by decide +kernel)
private theorem cell19 : Ranges 5986079 5988127 7771756 7771899 :=
  .leaf 5986079 2048 7771756 7771899 (by decide +kernel)
private theorem cell20 : Ranges 5988127 5990175 6517659 6517779 :=
  .leaf 5988127 2048 6517659 6517779 (by decide +kernel)
private theorem cell21 : Ranges 5990175 5992223 7599153 7599293 :=
  .leaf 5990175 2048 7599153 7599293 (by decide +kernel)
private theorem cell22 : Ranges 5992223 5994271 6617696 6617818 :=
  .leaf 5992223 2048 6617696 6617818 (by decide +kernel)
private theorem cell23 : Ranges 5994271 5996319 6722002 6722126 :=
  .leaf 5994271 2048 6722002 6722126 (by decide +kernel)
private theorem cell24 : Ranges 5996319 5998367 6555107 6555228 :=
  .leaf 5996319 2048 6555107 6555228 (by decide +kernel)
private theorem cell25 : Ranges 5998367 6000415 7850325 7850470 :=
  .leaf 5998367 2048 7850325 7850470 (by decide +kernel)
private theorem cell26 : Ranges 6000415 6002463 6817262 6817388 :=
  .leaf 6000415 2048 6817262 6817388 (by decide +kernel)
private theorem cell27 : Ranges 6002463 6004511 7245392 7245526 :=
  .leaf 6002463 2048 7245392 7245526 (by decide +kernel)
private theorem cell28 : Ranges 6004511 6006559 7294950 7295085 :=
  .leaf 6004511 2048 7294950 7295085 (by decide +kernel)
private theorem cell29 : Ranges 6006559 6008607 7560316 7560456 :=
  .leaf 6006559 2048 7560316 7560456 (by decide +kernel)
private theorem cell30 : Ranges 6008607 6010655 7393524 7393661 :=
  .leaf 6008607 2048 7393524 7393661 (by decide +kernel)
private theorem cell31 : Ranges 6010655 6012703 7119280 7119412 :=
  .leaf 6010655 2048 7119280 7119412 (by decide +kernel)
theorem curvGroup88 : Ranges 5947167 6012703 228279702 228283893 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
