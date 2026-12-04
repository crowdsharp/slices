import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1163039 1165087 176228089 176228246 :=
  .leaf 1163039 2048 176228089 176228246 (by decide +kernel)
private theorem cell1 : Ranges 1165087 1167135 161875560 161875703 :=
  .leaf 1165087 2048 161875560 161875703 (by decide +kernel)
private theorem cell2 : Ranges 1167135 1169183 171646225 171646380 :=
  .leaf 1167135 2048 171646225 171646380 (by decide +kernel)
private theorem cell3 : Ranges 1169183 1171231 167663645 167663799 :=
  .leaf 1169183 2048 167663645 167663799 (by decide +kernel)
private theorem cell4 : Ranges 1171231 1173279 159163664 159163810 :=
  .leaf 1171231 2048 159163664 159163810 (by decide +kernel)
private theorem cell5 : Ranges 1173279 1175327 160914118 160914265 :=
  .leaf 1173279 2048 160914118 160914265 (by decide +kernel)
private theorem cell6 : Ranges 1175327 1177375 168311071 168311225 :=
  .leaf 1175327 2048 168311071 168311225 (by decide +kernel)
private theorem cell7 : Ranges 1177375 1179423 182392139 182392308 :=
  .leaf 1177375 2048 182392139 182392308 (by decide +kernel)
private theorem cell8 : Ranges 1179423 1181471 173947576 173947738 :=
  .leaf 1179423 2048 173947576 173947738 (by decide +kernel)
private theorem cell9 : Ranges 1181471 1183519 163321412 163321563 :=
  .leaf 1181471 2048 163321412 163321563 (by decide +kernel)
private theorem cell10 : Ranges 1183519 1185567 166155193 166155344 :=
  .leaf 1183519 2048 166155193 166155344 (by decide +kernel)
private theorem cell11 : Ranges 1185567 1187615 162287068 162287216 :=
  .leaf 1185567 2048 162287068 162287216 (by decide +kernel)
private theorem cell12 : Ranges 1187615 1189663 171740569 171740727 :=
  .leaf 1187615 2048 171740569 171740727 (by decide +kernel)
private theorem cell13 : Ranges 1189663 1191711 160135371 160135519 :=
  .leaf 1189663 2048 160135371 160135519 (by decide +kernel)
private theorem cell14 : Ranges 1191711 1193759 165134512 165134664 :=
  .leaf 1191711 2048 165134512 165134664 (by decide +kernel)
private theorem cell15 : Ranges 1193759 1195807 159124600 159124748 :=
  .leaf 1193759 2048 159124600 159124748 (by decide +kernel)
private theorem cell16 : Ranges 1195807 1197855 154240211 154240357 :=
  .leaf 1195807 2048 154240211 154240357 (by decide +kernel)
private theorem cell17 : Ranges 1197855 1199903 162471523 162471676 :=
  .leaf 1197855 2048 162471523 162471676 (by decide +kernel)
private theorem cell18 : Ranges 1199903 1201951 147830424 147830562 :=
  .leaf 1199903 2048 147830424 147830562 (by decide +kernel)
private theorem cell19 : Ranges 1201951 1203999 161447769 161447920 :=
  .leaf 1201951 2048 161447769 161447920 (by decide +kernel)
private theorem cell20 : Ranges 1203999 1206047 140411202 140411333 :=
  .leaf 1203999 2048 140411202 140411333 (by decide +kernel)
private theorem cell21 : Ranges 1206047 1208095 150755085 150755228 :=
  .leaf 1206047 2048 150755085 150755228 (by decide +kernel)
private theorem cell22 : Ranges 1208095 1210143 150262499 150262641 :=
  .leaf 1208095 2048 150262499 150262641 (by decide +kernel)
private theorem cell23 : Ranges 1210143 1212191 162634317 162634471 :=
  .leaf 1210143 2048 162634317 162634471 (by decide +kernel)
private theorem cell24 : Ranges 1212191 1214239 167459732 167459893 :=
  .leaf 1212191 2048 167459732 167459893 (by decide +kernel)
private theorem cell25 : Ranges 1214239 1216287 149935968 149936110 :=
  .leaf 1214239 2048 149935968 149936110 (by decide +kernel)
private theorem cell26 : Ranges 1216287 1218335 165363911 165364068 :=
  .leaf 1216287 2048 165363911 165364068 (by decide +kernel)
private theorem cell27 : Ranges 1218335 1220383 154267684 154267833 :=
  .leaf 1218335 2048 154267684 154267833 (by decide +kernel)
private theorem cell28 : Ranges 1220383 1222431 141155457 141155591 :=
  .leaf 1220383 2048 141155457 141155591 (by decide +kernel)
private theorem cell29 : Ranges 1222431 1224479 156468663 156468813 :=
  .leaf 1222431 2048 156468663 156468813 (by decide +kernel)
private theorem cell30 : Ranges 1224479 1226527 151786885 151787030 :=
  .leaf 1224479 2048 151786885 151787030 (by decide +kernel)
private theorem cell31 : Ranges 1226527 1228575 150279456 150279604 :=
  .leaf 1226527 2048 150279456 150279604 (by decide +kernel)
theorem curvGroup15 : Ranges 1163039 1228575 5136811598 5136816385 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
