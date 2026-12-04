import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 6340383 6342431 6393085 6393216 :=
  .leaf 6340383 2048 6393085 6393216 (by decide +kernel)
private theorem cell1 : Ranges 6342431 6344479 6584367 6584502 :=
  .leaf 6342431 2048 6584367 6584502 (by decide +kernel)
private theorem cell2 : Ranges 6344479 6346527 6190386 6190513 :=
  .leaf 6344479 2048 6190386 6190513 (by decide +kernel)
private theorem cell3 : Ranges 6346527 6348575 5796857 5796976 :=
  .leaf 6346527 2048 5796857 5796976 (by decide +kernel)
private theorem cell4 : Ranges 6348575 6350623 6815901 6816041 :=
  .leaf 6348575 2048 6815901 6816041 (by decide +kernel)
private theorem cell5 : Ranges 6350623 6352671 6033293 6033417 :=
  .leaf 6350623 2048 6033293 6033417 (by decide +kernel)
private theorem cell6 : Ranges 6352671 6354719 6564463 6564598 :=
  .leaf 6352671 2048 6564463 6564598 (by decide +kernel)
private theorem cell7 : Ranges 6354719 6356767 6220327 6220455 :=
  .leaf 6354719 2048 6220327 6220455 (by decide +kernel)
private theorem cell8 : Ranges 6356767 6358815 6605202 6605338 :=
  .leaf 6356767 2048 6605202 6605338 (by decide +kernel)
private theorem cell9 : Ranges 6358815 6360863 6164326 6164453 :=
  .leaf 6358815 2048 6164326 6164453 (by decide +kernel)
private theorem cell10 : Ranges 6360863 6362911 5626960 5627076 :=
  .leaf 6360863 2048 5626960 5627076 (by decide +kernel)
private theorem cell11 : Ranges 6362911 6364959 6593199 6593335 :=
  .leaf 6362911 2048 6593199 6593335 (by decide +kernel)
private theorem cell12 : Ranges 6364959 6367007 6734561 6734700 :=
  .leaf 6364959 2048 6734561 6734700 (by decide +kernel)
private theorem cell13 : Ranges 6367007 6369055 5955884 5956008 :=
  .leaf 6367007 2048 5955884 5956008 (by decide +kernel)
private theorem cell14 : Ranges 6369055 6371103 6097325 6097451 :=
  .leaf 6369055 2048 6097325 6097451 (by decide +kernel)
private theorem cell15 : Ranges 6371103 6373151 5513321 5513435 :=
  .leaf 6371103 2048 5513321 5513435 (by decide +kernel)
private theorem cell16 : Ranges 6373151 6375199 6621713 6621850 :=
  .leaf 6373151 2048 6621713 6621850 (by decide +kernel)
private theorem cell17 : Ranges 6375199 6377247 5844906 5845027 :=
  .leaf 6375199 2048 5844906 5845027 (by decide +kernel)
private theorem cell18 : Ranges 6377247 6379295 5937887 5938010 :=
  .leaf 6377247 2048 5937887 5938010 (by decide +kernel)
private theorem cell19 : Ranges 6379295 6381343 6223826 6223955 :=
  .leaf 6379295 2048 6223826 6223955 (by decide +kernel)
private theorem cell20 : Ranges 6381343 6383391 6557712 6557848 :=
  .leaf 6381343 2048 6557712 6557848 (by decide +kernel)
private theorem cell21 : Ranges 6383391 6385439 6264510 6264640 :=
  .leaf 6383391 2048 6264510 6264640 (by decide +kernel)
private theorem cell22 : Ranges 6385439 6387487 5442134 5442247 :=
  .leaf 6385439 2048 5442134 5442247 (by decide +kernel)
private theorem cell23 : Ranges 6387487 6389535 6305088 6305219 :=
  .leaf 6387487 2048 6305088 6305219 (by decide +kernel)
private theorem cell24 : Ranges 6389535 6391583 6253281 6253411 :=
  .leaf 6389535 2048 6253281 6253411 (by decide +kernel)
private theorem cell25 : Ranges 6391583 6393631 6105277 6105404 :=
  .leaf 6391583 2048 6105277 6105404 (by decide +kernel)
private theorem cell26 : Ranges 6393631 6395679 6582103 6582240 :=
  .leaf 6393631 2048 6582103 6582240 (by decide +kernel)
private theorem cell27 : Ranges 6395679 6397727 6241959 6242089 :=
  .leaf 6395679 2048 6241959 6242089 (by decide +kernel)
private theorem cell28 : Ranges 6397727 6399775 6718172 6718312 :=
  .leaf 6397727 2048 6718172 6718312 (by decide +kernel)
private theorem cell29 : Ranges 6399775 6400001 671594 671608 :=
  .leaf 6399775 226 671594 671608 (by decide +kernel)
theorem curvGroup94 : Ranges 6340383 6400001 181659619 181663374 :=
  (.join (.join (.join (.join cell0 (.join cell1 cell2)) (.join (.join cell3 cell4) (.join cell5 cell6))) (.join (.join (.join cell7 cell8) (.join cell9 cell10)) (.join (.join cell11 cell12) (.join cell13 cell14)))) (.join (.join (.join cell15 (.join cell16 cell17)) (.join (.join cell18 cell19) (.join cell20 cell21))) (.join (.join (.join cell22 cell23) (.join cell24 cell25)) (.join (.join cell26 cell27) (.join cell28 cell29)))))
end TwinBrunSieve.Certificate90Curve
