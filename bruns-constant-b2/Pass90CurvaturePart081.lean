import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5488415 5490463 8055525 8055651 :=
  .leaf 5488415 2048 8055525 8055651 (by decide +kernel)
private theorem cell1 : Ranges 5490463 5492511 8177546 8177674 :=
  .leaf 5490463 2048 8177546 8177674 (by decide +kernel)
private theorem cell2 : Ranges 5492511 5494559 8874093 8874232 :=
  .leaf 5492511 2048 8874093 8874232 (by decide +kernel)
private theorem cell3 : Ranges 5494559 5496607 8357707 8357838 :=
  .leaf 5494559 2048 8357707 8357838 (by decide +kernel)
private theorem cell4 : Ranges 5496607 5498655 8606689 8606824 :=
  .leaf 5496607 2048 8606689 8606824 (by decide +kernel)
private theorem cell5 : Ranges 5498655 5500703 8537149 8537283 :=
  .leaf 5498655 2048 8537149 8537283 (by decide +kernel)
private theorem cell6 : Ranges 5500703 5502751 8403833 8403965 :=
  .leaf 5500703 2048 8403833 8403965 (by decide +kernel)
private theorem cell7 : Ranges 5502751 5504799 8334484 8334615 :=
  .leaf 5502751 2048 8334484 8334615 (by decide +kernel)
private theorem cell8 : Ranges 5504799 5506847 8964293 8964434 :=
  .leaf 5504799 2048 8964293 8964434 (by decide +kernel)
private theorem cell9 : Ranges 5506847 5508895 8132262 8132390 :=
  .leaf 5506847 2048 8132262 8132390 (by decide +kernel)
private theorem cell10 : Ranges 5508895 5510943 7872661 7872785 :=
  .leaf 5508895 2048 7872661 7872785 (by decide +kernel)
private theorem cell11 : Ranges 5510943 5512991 7930700 7930825 :=
  .leaf 5510943 2048 7930700 7930825 (by decide +kernel)
private theorem cell12 : Ranges 5512991 5515039 8622344 8622480 :=
  .leaf 5512991 2048 8622344 8622480 (by decide +kernel)
private theorem cell13 : Ranges 5515039 5517087 8236425 8236555 :=
  .leaf 5515039 2048 8236425 8236555 (by decide +kernel)
private theorem cell14 : Ranges 5517087 5519135 7977589 7977715 :=
  .leaf 5517087 2048 7977589 7977715 (by decide +kernel)
private theorem cell15 : Ranges 5519135 5521183 8034935 8035062 :=
  .leaf 5519135 2048 8034935 8035062 (by decide +kernel)
private theorem cell16 : Ranges 5521183 5523231 8029584 8029711 :=
  .leaf 5521183 2048 8029584 8029711 (by decide +kernel)
private theorem cell17 : Ranges 5523231 5525279 8782036 8782175 :=
  .leaf 5523231 2048 8782036 8782175 (by decide +kernel)
private theorem cell18 : Ranges 5525279 5527327 7323818 7323934 :=
  .leaf 5525279 2048 7323818 7323934 (by decide +kernel)
private theorem cell19 : Ranges 5527327 5529375 8265280 8265411 :=
  .leaf 5527327 2048 8265280 8265411 (by decide +kernel)
private theorem cell20 : Ranges 5529375 5531423 7818130 7818254 :=
  .leaf 5529375 2048 7818130 7818254 (by decide +kernel)
private theorem cell21 : Ranges 5531423 5533471 8568743 8568879 :=
  .leaf 5531423 2048 8568743 8568879 (by decide +kernel)
private theorem cell22 : Ranges 5533471 5535519 9696026 9696180 :=
  .leaf 5533471 2048 9696026 9696180 (by decide +kernel)
private theorem cell23 : Ranges 5535519 5537567 8431101 8431235 :=
  .leaf 5535519 2048 8431101 8431235 (by decide +kernel)
private theorem cell24 : Ranges 5537567 5539615 8299612 8299744 :=
  .leaf 5537567 2048 8299612 8299744 (by decide +kernel)
private theorem cell25 : Ranges 5539615 5541663 8356700 8356833 :=
  .leaf 5539615 2048 8356700 8356833 (by decide +kernel)
private theorem cell26 : Ranges 5541663 5543711 7283414 7283530 :=
  .leaf 5541663 2048 7283414 7283530 (by decide +kernel)
private theorem cell27 : Ranges 5543711 5545759 8094031 8094160 :=
  .leaf 5543711 2048 8094031 8094160 (by decide +kernel)
private theorem cell28 : Ranges 5545759 5547807 7649522 7649644 :=
  .leaf 5545759 2048 7649522 7649644 (by decide +kernel)
private theorem cell29 : Ranges 5547807 5549855 8521537 8521673 :=
  .leaf 5547807 2048 8521537 8521673 (by decide +kernel)
private theorem cell30 : Ranges 5549855 5551903 8014708 8014836 :=
  .leaf 5549855 2048 8014708 8014836 (by decide +kernel)
private theorem cell31 : Ranges 5551903 5553951 8572234 8572371 :=
  .leaf 5551903 2048 8572234 8572371 (by decide +kernel)
theorem curvGroup81 : Ranges 5488415 5553951 264824711 264828898 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
