import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 6209311 6211359 6800432 6800566 :=
  .leaf 6209311 2048 6800432 6800566 (by decide +kernel)
private theorem cell1 : Ranges 6211359 6213407 6339559 6339684 :=
  .leaf 6211359 2048 6339559 6339684 (by decide +kernel)
private theorem cell2 : Ranges 6213407 6215455 6487745 6487873 :=
  .leaf 6213407 2048 6487745 6487873 (by decide +kernel)
private theorem cell3 : Ranges 6215455 6217503 6179955 6180077 :=
  .leaf 6215455 2048 6179955 6180077 (by decide +kernel)
private theorem cell4 : Ranges 6217503 6219551 6024224 6024343 :=
  .leaf 6217503 2048 6024224 6024343 (by decide +kernel)
private theorem cell5 : Ranges 6219551 6221599 6880523 6880659 :=
  .leaf 6219551 2048 6880523 6880659 (by decide +kernel)
private theorem cell6 : Ranges 6221599 6223647 6370783 6370909 :=
  .leaf 6221599 2048 6370783 6370909 (by decide +kernel)
private theorem cell7 : Ranges 6223647 6225695 6417496 6417623 :=
  .leaf 6223647 2048 6417496 6417623 (by decide +kernel)
private theorem cell8 : Ranges 6225695 6227743 7170779 7170921 :=
  .leaf 6225695 2048 7170779 7170921 (by decide +kernel)
private theorem cell9 : Ranges 6227743 6229791 6661822 6661954 :=
  .leaf 6227743 2048 6661822 6661954 (by decide +kernel)
private theorem cell10 : Ranges 6229791 6231839 6506327 6506456 :=
  .leaf 6229791 2048 6506327 6506456 (by decide +kernel)
private theorem cell11 : Ranges 6231839 6233887 6703847 6703980 :=
  .leaf 6231839 2048 6703847 6703980 (by decide +kernel)
private theorem cell12 : Ranges 6233887 6235935 6850989 6851125 :=
  .leaf 6233887 2048 6850989 6851125 (by decide +kernel)
private theorem cell13 : Ranges 6235935 6237983 6091688 6091809 :=
  .leaf 6235935 2048 6091688 6091809 (by decide +kernel)
private theorem cell14 : Ranges 6237983 6240031 6641351 6641483 :=
  .leaf 6237983 2048 6641351 6641483 (by decide +kernel)
private theorem cell15 : Ranges 6240031 6242079 7039467 7039607 :=
  .leaf 6240031 2048 7039467 7039607 (by decide +kernel)
private theorem cell16 : Ranges 6242079 6244127 6231046 6231170 :=
  .leaf 6242079 2048 6231046 6231170 (by decide +kernel)
private theorem cell17 : Ranges 6244127 6246175 6478344 6478473 :=
  .leaf 6244127 2048 6478344 6478473 (by decide +kernel)
private theorem cell18 : Ranges 6246175 6248223 6323897 6324023 :=
  .leaf 6246175 2048 6323897 6324023 (by decide +kernel)
private theorem cell19 : Ranges 6248223 6250271 6570667 6570798 :=
  .leaf 6248223 2048 6570667 6570798 (by decide +kernel)
private theorem cell20 : Ranges 6250271 6252319 6917723 6917861 :=
  .leaf 6250271 2048 6917723 6917861 (by decide +kernel)
private theorem cell21 : Ranges 6252319 6254367 6462362 6462491 :=
  .leaf 6252319 2048 6462362 6462491 (by decide +kernel)
private theorem cell22 : Ranges 6254367 6256415 6508661 6508791 :=
  .leaf 6254367 2048 6508661 6508791 (by decide +kernel)
private theorem cell23 : Ranges 6256415 6258463 7155101 7155244 :=
  .leaf 6256415 2048 7155101 7155244 (by decide +kernel)
private theorem cell24 : Ranges 6258463 6260511 6450604 6450733 :=
  .leaf 6258463 2048 6450604 6450733 (by decide +kernel)
private theorem cell25 : Ranges 6260511 6262559 6496553 6496683 :=
  .leaf 6260511 2048 6496553 6496683 (by decide +kernel)
private theorem cell26 : Ranges 6262559 6264607 7141920 7142063 :=
  .leaf 6262559 2048 7141920 7142063 (by decide +kernel)
private theorem cell27 : Ranges 6264607 6266655 6289057 6289183 :=
  .leaf 6264607 2048 6289057 6289183 (by decide +kernel)
private theorem cell28 : Ranges 6266655 6268703 6235272 6235397 :=
  .leaf 6266655 2048 6235272 6235397 (by decide +kernel)
private theorem cell29 : Ranges 6268703 6270751 6779946 6780082 :=
  .leaf 6268703 2048 6779946 6780082 (by decide +kernel)
private theorem cell30 : Ranges 6270751 6272799 6725955 6726090 :=
  .leaf 6270751 2048 6725955 6726090 (by decide +kernel)
private theorem cell31 : Ranges 6272799 6274847 6373359 6373487 :=
  .leaf 6272799 2048 6373359 6373487 (by decide +kernel)
theorem curvGroup92 : Ranges 6209311 6274847 210307454 210311638 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
