import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 5422879 5424927 8892446 8892582 :=
  .leaf 5422879 2048 8892446 8892582 (by decide +kernel)
private theorem cell1 : Ranges 5424927 5426975 9147383 9147523 :=
  .leaf 5424927 2048 9147383 9147523 (by decide +kernel)
private theorem cell2 : Ranges 5426975 5429023 8357283 8357411 :=
  .leaf 5426975 2048 8357283 8357411 (by decide +kernel)
private theorem cell3 : Ranges 5429023 5431071 9003988 9004126 :=
  .leaf 5429023 2048 9003988 9004126 (by decide +kernel)
private theorem cell4 : Ranges 5431071 5433119 8150020 8150145 :=
  .leaf 5431071 2048 8150020 8150145 (by decide +kernel)
private theorem cell5 : Ranges 5433119 5435167 8274808 8274935 :=
  .leaf 5433119 2048 8274808 8274935 (by decide +kernel)
private theorem cell6 : Ranges 5435167 5437215 8854592 8854728 :=
  .leaf 5435167 2048 8854592 8854728 (by decide +kernel)
private theorem cell7 : Ranges 5437215 5439263 8523388 8523519 :=
  .leaf 5437215 2048 8523388 8523519 (by decide +kernel)
private theorem cell8 : Ranges 5439263 5441311 8842533 8842669 :=
  .leaf 5439263 2048 8842533 8842669 (by decide +kernel)
private theorem cell9 : Ranges 5441311 5443359 7666832 7666950 :=
  .leaf 5441311 2048 7666832 7666950 (by decide +kernel)
private theorem cell10 : Ranges 5443359 5445407 9154491 9154632 :=
  .leaf 5443359 2048 9154491 9154632 (by decide +kernel)
private theorem cell11 : Ranges 5445407 5447455 8110004 8110129 :=
  .leaf 5445407 2048 8110004 8110129 (by decide +kernel)
private theorem cell12 : Ranges 5447455 5449503 8882504 8882641 :=
  .leaf 5447455 2048 8882504 8882641 (by decide +kernel)
private theorem cell13 : Ranges 5449503 5451551 9264954 9265097 :=
  .leaf 5449503 2048 9264954 9265097 (by decide +kernel)
private theorem cell14 : Ranges 5451551 5453599 8287181 8287309 :=
  .leaf 5451551 2048 8287181 8287309 (by decide +kernel)
private theorem cell15 : Ranges 5453599 5455647 8540075 8540207 :=
  .leaf 5453599 2048 8540075 8540207 (by decide +kernel)
private theorem cell16 : Ranges 5455647 5457695 8598666 8598799 :=
  .leaf 5455647 2048 8598666 8598799 (by decide +kernel)
private theorem cell17 : Ranges 5457695 5459743 8463702 8463833 :=
  .leaf 5457695 2048 8463702 8463833 (by decide +kernel)
private theorem cell18 : Ranges 5459743 5461791 8909767 8909905 :=
  .leaf 5459743 2048 8909767 8909905 (by decide +kernel)
private theorem cell19 : Ranges 5461791 5463839 9096945 9097086 :=
  .leaf 5461791 2048 9096945 9097086 (by decide +kernel)
private theorem cell20 : Ranges 5463839 5465887 8639056 8639190 :=
  .leaf 5463839 2048 8639056 8639190 (by decide +kernel)
private theorem cell21 : Ranges 5465887 5467935 7859898 7860020 :=
  .leaf 5465887 2048 7859898 7860020 (by decide +kernel)
private theorem cell22 : Ranges 5467935 5469983 8305106 8305235 :=
  .leaf 5467935 2048 8305106 8305235 (by decide +kernel)
private theorem cell23 : Ranges 5469983 5472031 8106115 8106241 :=
  .leaf 5469983 2048 8106115 8106241 (by decide +kernel)
private theorem cell24 : Ranges 5472031 5474079 8615019 8615153 :=
  .leaf 5472031 2048 8615019 8615153 (by decide +kernel)
private theorem cell25 : Ranges 5474079 5476127 8287685 8287814 :=
  .leaf 5474079 2048 8287685 8287814 (by decide +kernel)
private theorem cell26 : Ranges 5476127 5478175 8281964 8282093 :=
  .leaf 5476127 2048 8281964 8282093 (by decide +kernel)
private theorem cell27 : Ranges 5478175 5480223 7955171 7955295 :=
  .leaf 5478175 2048 7955171 7955295 (by decide +kernel)
private theorem cell28 : Ranges 5480223 5482271 9103889 9104031 :=
  .leaf 5480223 2048 9103889 9104031 (by decide +kernel)
private theorem cell29 : Ranges 5482271 5484319 8264522 8264651 :=
  .leaf 5482271 2048 8264522 8264651 (by decide +kernel)
private theorem cell30 : Ranges 5484319 5486367 8450828 8450960 :=
  .leaf 5484319 2048 8450828 8450960 (by decide +kernel)
private theorem cell31 : Ranges 5486367 5488415 8252978 8253107 :=
  .leaf 5486367 2048 8252978 8253107 (by decide +kernel)
theorem curvGroup80 : Ranges 5422879 5488415 273143793 273148016 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
