import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4636447 4638495 11832099 11832235 :=
  .leaf 4636447 2048 11832099 11832235 (by decide +kernel)
private theorem cell1 : Ranges 4638495 4640543 12259935 12260076 :=
  .leaf 4638495 2048 12259935 12260076 (by decide +kernel)
private theorem cell2 : Ranges 4640543 4642591 10675152 10675274 :=
  .leaf 4640543 2048 10675152 10675274 (by decide +kernel)
private theorem cell3 : Ranges 4642591 4644639 11278281 11278410 :=
  .leaf 4642591 2048 11278281 11278410 (by decide +kernel)
private theorem cell4 : Ranges 4644639 4646687 11967473 11967612 :=
  .leaf 4644639 2048 11967473 11967612 (by decide +kernel)
private theorem cell5 : Ranges 4646687 4648735 11870894 11871031 :=
  .leaf 4646687 2048 11870894 11871031 (by decide +kernel)
private theorem cell6 : Ranges 4648735 4650783 11686582 11686716 :=
  .leaf 4648735 2048 11686582 11686716 (by decide +kernel)
private theorem cell7 : Ranges 4650783 4652831 10892802 10892927 :=
  .leaf 4650783 2048 10892802 10892927 (by decide +kernel)
private theorem cell8 : Ranges 4652831 4654879 11841242 11841378 :=
  .leaf 4652831 2048 11841242 11841378 (by decide +kernel)
private theorem cell9 : Ranges 4654879 4656927 9656638 9656749 :=
  .leaf 4654879 2048 9656638 9656749 (by decide +kernel)
private theorem cell10 : Ranges 4656927 4658975 12082597 12082738 :=
  .leaf 4656927 2048 12082597 12082738 (by decide +kernel)
private theorem cell11 : Ranges 4658975 4661023 11464440 11464572 :=
  .leaf 4658975 2048 11464440 11464572 (by decide +kernel)
private theorem cell12 : Ranges 4661023 4663071 11368658 11368789 :=
  .leaf 4661023 2048 11368658 11368789 (by decide +kernel)
private theorem cell13 : Ranges 4663071 4665119 12139753 12139893 :=
  .leaf 4663071 2048 12139753 12139893 (by decide +kernel)
private theorem cell14 : Ranges 4665119 4667167 10829975 10830100 :=
  .leaf 4665119 2048 10829975 10830100 (by decide +kernel)
private theorem cell15 : Ranges 4667167 4669215 12725542 12725689 :=
  .leaf 4667167 2048 12725542 12725689 (by decide +kernel)
private theorem cell16 : Ranges 4669215 4671263 11417644 11417776 :=
  .leaf 4669215 2048 11417644 11417776 (by decide +kernel)
private theorem cell17 : Ranges 4671263 4673311 11149280 11149409 :=
  .leaf 4671263 2048 11149280 11149409 (by decide +kernel)
private theorem cell18 : Ranges 4673311 4675359 12089956 12090096 :=
  .leaf 4673311 2048 12089956 12090096 (by decide +kernel)
private theorem cell19 : Ranges 4675359 4677407 11735201 11735337 :=
  .leaf 4675359 2048 11735201 11735337 (by decide +kernel)
private theorem cell20 : Ranges 4677407 4679455 11811302 11811439 :=
  .leaf 4677407 2048 11811302 11811439 (by decide +kernel)
private theorem cell21 : Ranges 4679455 4681503 11801904 11802041 :=
  .leaf 4679455 2048 11801904 11802041 (by decide +kernel)
private theorem cell22 : Ranges 4681503 4683551 12394792 12394936 :=
  .leaf 4681503 2048 12394792 12394936 (by decide +kernel)
private theorem cell23 : Ranges 4683551 4685599 11180470 11180600 :=
  .leaf 4683551 2048 11180470 11180600 (by decide +kernel)
private theorem cell24 : Ranges 4685599 4687647 12718442 12718590 :=
  .leaf 4685599 2048 12718442 12718590 (by decide +kernel)
private theorem cell25 : Ranges 4687647 4689695 11248383 11248514 :=
  .leaf 4687647 2048 11248383 11248514 (by decide +kernel)
private theorem cell26 : Ranges 4689695 4691743 10037901 10038018 :=
  .leaf 4689695 2048 10037901 10038018 (by decide +kernel)
private theorem cell27 : Ranges 4691743 4693791 11658448 11658585 :=
  .leaf 4691743 2048 11658448 11658585 (by decide +kernel)
private theorem cell28 : Ranges 4693791 4695839 11648750 11648887 :=
  .leaf 4693791 2048 11648750 11648887 (by decide +kernel)
private theorem cell29 : Ranges 4695839 4697887 12666559 12666707 :=
  .leaf 4695839 2048 12666559 12666707 (by decide +kernel)
private theorem cell30 : Ranges 4697887 4699935 10176513 10176633 :=
  .leaf 4697887 2048 10176513 10176633 (by decide +kernel)
private theorem cell31 : Ranges 4699935 4701983 12645983 12646131 :=
  .leaf 4699935 2048 12645983 12646131 (by decide +kernel)
theorem curvGroup68 : Ranges 4636447 4701983 370953591 370957888 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
