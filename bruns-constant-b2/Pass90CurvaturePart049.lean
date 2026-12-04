import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3391263 3393311 18863261 18863382 :=
  .leaf 3391263 2048 18863261 18863382 (by decide +kernel)
private theorem cell1 : Ranges 3393311 3395359 22767331 22767476 :=
  .leaf 3393311 2048 22767331 22767476 (by decide +kernel)
private theorem cell2 : Ranges 3395359 3397407 22584341 22584485 :=
  .leaf 3395359 2048 22584341 22584485 (by decide +kernel)
private theorem cell3 : Ranges 3397407 3399455 20366361 20366491 :=
  .leaf 3397407 2048 20366361 20366491 (by decide +kernel)
private theorem cell4 : Ranges 3399455 3401503 21125223 21125358 :=
  .leaf 3399455 2048 21125223 21125358 (by decide +kernel)
private theorem cell5 : Ranges 3401503 3403551 23133726 23133875 :=
  .leaf 3401503 2048 23133726 23133875 (by decide +kernel)
private theorem cell6 : Ranges 3403551 3405599 21079270 21079405 :=
  .leaf 3403551 2048 21079270 21079405 (by decide +kernel)
private theorem cell7 : Ranges 3405599 3407647 21210547 21210683 :=
  .leaf 3405599 2048 21210547 21210683 (by decide +kernel)
private theorem cell8 : Ranges 3407647 3409695 22120582 22120724 :=
  .leaf 3407647 2048 22120582 22120724 (by decide +kernel)
private theorem cell9 : Ranges 3409695 3411743 22406947 22407091 :=
  .leaf 3409695 2048 22406947 22407091 (by decide +kernel)
private theorem cell10 : Ranges 3411743 3413791 21450254 21450392 :=
  .leaf 3411743 2048 21450254 21450392 (by decide +kernel)
private theorem cell11 : Ranges 3413791 3415839 20029476 20029605 :=
  .leaf 3413791 2048 20029476 20029605 (by decide +kernel)
private theorem cell12 : Ranges 3415839 3417887 21556931 21557070 :=
  .leaf 3415839 2048 21556931 21557070 (by decide +kernel)
private theorem cell13 : Ranges 3417887 3419935 19984217 19984346 :=
  .leaf 3417887 2048 19984217 19984346 (by decide +kernel)
private theorem cell14 : Ranges 3419935 3421983 21199992 21200129 :=
  .leaf 3419935 2048 21199992 21200129 (by decide +kernel)
private theorem cell15 : Ranges 3421983 3424031 20403299 20403432 :=
  .leaf 3421983 2048 20403299 20403432 (by decide +kernel)
private theorem cell16 : Ranges 3424031 3426079 22079023 22079166 :=
  .leaf 3424031 2048 22079023 22079166 (by decide +kernel)
private theorem cell17 : Ranges 3426079 3428127 22208164 22208308 :=
  .leaf 3426079 2048 22208164 22208308 (by decide +kernel)
private theorem cell18 : Ranges 3428127 3430175 19718648 19718776 :=
  .leaf 3428127 2048 19718648 19718776 (by decide +kernel)
private theorem cell19 : Ranges 3430175 3432223 21542565 21542705 :=
  .leaf 3430175 2048 21542565 21542705 (by decide +kernel)
private theorem cell20 : Ranges 3432223 3434271 21365391 21365530 :=
  .leaf 3432223 2048 21365391 21365530 (by decide +kernel)
private theorem cell21 : Ranges 3434271 3436319 21034049 21034187 :=
  .leaf 3434271 2048 21034049 21034187 (by decide +kernel)
private theorem cell22 : Ranges 3436319 3438367 23158482 23158633 :=
  .leaf 3436319 2048 23158482 23158633 (by decide +kernel)
private theorem cell23 : Ranges 3438367 3440415 20987523 20987660 :=
  .leaf 3438367 2048 20987523 20987660 (by decide +kernel)
private theorem cell24 : Ranges 3440415 3442463 20811209 20811345 :=
  .leaf 3440415 2048 20811209 20811345 (by decide +kernel)
private theorem cell25 : Ranges 3442463 3444511 21705284 21705426 :=
  .leaf 3442463 2048 21705284 21705426 (by decide +kernel)
private theorem cell26 : Ranges 3444511 3446559 21071388 21071526 :=
  .leaf 3444511 2048 21071388 21071526 (by decide +kernel)
private theorem cell27 : Ranges 3446559 3448607 19064247 19064372 :=
  .leaf 3446559 2048 19064247 19064372 (by decide +kernel)
private theorem cell28 : Ranges 3448607 3450655 23004542 23004693 :=
  .leaf 3448607 2048 23004542 23004693 (by decide +kernel)
private theorem cell29 : Ranges 3450655 3452703 18414363 18414484 :=
  .leaf 3450655 2048 18414363 18414484 (by decide +kernel)
private theorem cell30 : Ranges 3452703 3454751 20369368 20369502 :=
  .leaf 3452703 2048 20369368 20369502 (by decide +kernel)
private theorem cell31 : Ranges 3454751 3456799 21258467 21258607 :=
  .leaf 3454751 2048 21258467 21258607 (by decide +kernel)
theorem curvGroup49 : Ranges 3391263 3456799 678074471 678078864 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
