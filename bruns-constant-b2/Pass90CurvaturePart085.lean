import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5750559 5752607 7850847 7850981 :=
  .leaf 5750559 2048 7850847 7850981 (by decide +kernel)
private theorem cell1 : Ranges 5752607 5754655 8138194 8138333 :=
  .leaf 5752607 2048 8138194 8138333 (by decide +kernel)
private theorem cell2 : Ranges 5754655 5756703 7196809 7196932 :=
  .leaf 5754655 2048 7196809 7196932 (by decide +kernel)
private theorem cell3 : Ranges 5756703 5758751 7601318 7601448 :=
  .leaf 5756703 2048 7601318 7601448 (by decide +kernel)
private theorem cell4 : Ranges 5758751 5760799 7245629 7245753 :=
  .leaf 5758751 2048 7245629 7245753 (by decide +kernel)
private theorem cell5 : Ranges 5760799 5762847 7883248 7883383 :=
  .leaf 5760799 2048 7883248 7883383 (by decide +kernel)
private theorem cell6 : Ranges 5762847 5764895 7352614 7352740 :=
  .leaf 5762847 2048 7352614 7352740 (by decide +kernel)
private theorem cell7 : Ranges 5764895 5766943 7289580 7289705 :=
  .leaf 5764895 2048 7289580 7289705 (by decide +kernel)
private theorem cell8 : Ranges 5766943 5768991 7576023 7576153 :=
  .leaf 5766943 2048 7576023 7576153 (by decide +kernel)
private theorem cell9 : Ranges 5768991 5771039 7337923 7338049 :=
  .leaf 5768991 2048 7337923 7338049 (by decide +kernel)
private theorem cell10 : Ranges 5771039 5773087 8380727 8380871 :=
  .leaf 5771039 2048 8380727 8380871 (by decide +kernel)
private theorem cell11 : Ranges 5773087 5775135 7270140 7270265 :=
  .leaf 5773087 2048 7270140 7270265 (by decide +kernel)
private theorem cell12 : Ranges 5775135 5777183 7265264 7265389 :=
  .leaf 5775135 2048 7265264 7265389 (by decide +kernel)
private theorem cell13 : Ranges 5777183 5779231 7434678 7434806 :=
  .leaf 5777183 2048 7434678 7434806 (by decide +kernel)
private theorem cell14 : Ranges 5779231 5781279 7371648 7371775 :=
  .leaf 5779231 2048 7371648 7371775 (by decide +kernel)
private theorem cell15 : Ranges 5781279 5783327 7830929 7831064 :=
  .leaf 5781279 2048 7830929 7831064 (by decide +kernel)
private theorem cell16 : Ranges 5783327 5785375 7072160 7072282 :=
  .leaf 5783327 2048 7072160 7072282 (by decide +kernel)
private theorem cell17 : Ranges 5785375 5787423 7762615 7762749 :=
  .leaf 5785375 2048 7762615 7762749 (by decide +kernel)
private theorem cell18 : Ranges 5787423 5789471 7352202 7352329 :=
  .leaf 5787423 2048 7352202 7352329 (by decide +kernel)
private theorem cell19 : Ranges 5789471 5791519 7520994 7521124 :=
  .leaf 5789471 2048 7520994 7521124 (by decide +kernel)
private theorem cell20 : Ranges 5791519 5793567 8094098 8094238 :=
  .leaf 5791519 2048 8094098 8094238 (by decide +kernel)
private theorem cell21 : Ranges 5793567 5795615 7048853 7048975 :=
  .leaf 5793567 2048 7048853 7048975 (by decide +kernel)
private theorem cell22 : Ranges 5795615 5797663 8025534 8025673 :=
  .leaf 5795615 2048 8025534 8025673 (by decide +kernel)
private theorem cell23 : Ranges 5797663 5799711 7500992 7501122 :=
  .leaf 5797663 2048 7500992 7501122 (by decide +kernel)
private theorem cell24 : Ranges 5799711 5801759 7322902 7323029 :=
  .leaf 5799711 2048 7322902 7323029 (by decide +kernel)
private theorem cell25 : Ranges 5801759 5803807 7318272 7318399 :=
  .leaf 5801759 2048 7318272 7318399 (by decide +kernel)
private theorem cell26 : Ranges 5803807 5805855 8119810 8119951 :=
  .leaf 5803807 2048 8119810 8119951 (by decide +kernel)
private theorem cell27 : Ranges 5805855 5807903 7826612 7826748 :=
  .leaf 5805855 2048 7826612 7826748 (by decide +kernel)
private theorem cell28 : Ranges 5807903 5809951 7993935 7994074 :=
  .leaf 5807903 2048 7993935 7994074 (by decide +kernel)
private theorem cell29 : Ranges 5809951 5811999 7471411 7471541 :=
  .leaf 5809951 2048 7471411 7471541 (by decide +kernel)
private theorem cell30 : Ranges 5811999 5814047 6777356 6777474 :=
  .leaf 5811999 2048 6777356 6777474 (by decide +kernel)
private theorem cell31 : Ranges 5814047 5816095 8207820 8207963 :=
  .leaf 5814047 2048 8207820 8207963 (by decide +kernel)
theorem curvGroup85 : Ranges 5750559 5816095 242441137 242445318 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
