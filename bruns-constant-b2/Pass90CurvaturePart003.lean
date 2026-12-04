import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 376607 378655 1443463700 1443463859 :=
  .leaf 376607 2048 1443463700 1443463859 (by decide +kernel)
private theorem cell1 : Ranges 378655 380703 1465758661 1465758823 :=
  .leaf 378655 2048 1465758661 1465758823 (by decide +kernel)
private theorem cell2 : Ranges 380703 382751 1396665163 1396665320 :=
  .leaf 380703 2048 1396665163 1396665320 (by decide +kernel)
private theorem cell3 : Ranges 382751 384799 1481643663 1481643831 :=
  .leaf 382751 2048 1481643663 1481643831 (by decide +kernel)
private theorem cell4 : Ranges 384799 386847 1431648043 1431648205 :=
  .leaf 384799 2048 1431648043 1431648205 (by decide +kernel)
private theorem cell5 : Ranges 386847 388895 1276781694 1276781839 :=
  .leaf 386847 2048 1276781694 1276781839 (by decide +kernel)
private theorem cell6 : Ranges 388895 390943 1465190594 1465190764 :=
  .leaf 388895 2048 1465190594 1465190764 (by decide +kernel)
private theorem cell7 : Ranges 390943 392991 1476830932 1476831105 :=
  .leaf 390943 2048 1476830932 1476831105 (by decide +kernel)
private theorem cell8 : Ranges 392991 395039 1411617797 1411617964 :=
  .leaf 392991 2048 1411617797 1411617964 (by decide +kernel)
private theorem cell9 : Ranges 395039 397087 1279465299 1279465451 :=
  .leaf 395039 2048 1279465299 1279465451 (by decide +kernel)
private theorem cell10 : Ranges 397087 399135 1351164164 1351164327 :=
  .leaf 397087 2048 1351164164 1351164327 (by decide +kernel)
private theorem cell11 : Ranges 399135 401183 1280513867 1280514022 :=
  .leaf 399135 2048 1280513867 1280514022 (by decide +kernel)
private theorem cell12 : Ranges 401183 403231 1235256086 1235256237 :=
  .leaf 401183 2048 1235256086 1235256237 (by decide +kernel)
private theorem cell13 : Ranges 403231 405279 1232053998 1232054151 :=
  .leaf 403231 2048 1232053998 1232054151 (by decide +kernel)
private theorem cell14 : Ranges 405279 407327 1236782884 1236783041 :=
  .leaf 405279 2048 1236782884 1236783041 (by decide +kernel)
private theorem cell15 : Ranges 407327 409375 1297407790 1297407957 :=
  .leaf 407327 2048 1297407790 1297407957 (by decide +kernel)
private theorem cell16 : Ranges 409375 411423 1277635476 1277635638 :=
  .leaf 409375 2048 1277635476 1277635638 (by decide +kernel)
private theorem cell17 : Ranges 411423 413471 1219019948 1219020106 :=
  .leaf 411423 2048 1219019948 1219020106 (by decide +kernel)
private theorem cell18 : Ranges 413471 415519 1262040192 1262040355 :=
  .leaf 413471 2048 1262040192 1262040355 (by decide +kernel)
private theorem cell19 : Ranges 415519 417567 1204471281 1204471441 :=
  .leaf 415519 2048 1204471281 1204471441 (by decide +kernel)
private theorem cell20 : Ranges 417567 419615 1308143411 1308143588 :=
  .leaf 417567 2048 1308143411 1308143588 (by decide +kernel)
private theorem cell21 : Ranges 419615 421663 1144738791 1144738945 :=
  .leaf 419615 2048 1144738791 1144738945 (by decide +kernel)
private theorem cell22 : Ranges 421663 423711 1194658212 1194658379 :=
  .leaf 421663 2048 1194658212 1194658379 (by decide +kernel)
private theorem cell23 : Ranges 423711 425759 1169527106 1169527268 :=
  .leaf 423711 2048 1169527106 1169527268 (by decide +kernel)
private theorem cell24 : Ranges 425759 427807 1129395999 1129396159 :=
  .leaf 425759 2048 1129395999 1129396159 (by decide +kernel)
private theorem cell25 : Ranges 427807 429855 1177869471 1177869636 :=
  .leaf 427807 2048 1177869471 1177869636 (by decide +kernel)
private theorem cell26 : Ranges 429855 431903 1196597236 1196597403 :=
  .leaf 429855 2048 1196597236 1196597403 (by decide +kernel)
private theorem cell27 : Ranges 431903 433951 1200766965 1200767139 :=
  .leaf 431903 2048 1200766965 1200767139 (by decide +kernel)
private theorem cell28 : Ranges 433951 435999 1211529850 1211530030 :=
  .leaf 433951 2048 1211529850 1211530030 (by decide +kernel)
private theorem cell29 : Ranges 435999 438047 1038673420 1038673574 :=
  .leaf 435999 2048 1038673420 1038673574 (by decide +kernel)
private theorem cell30 : Ranges 438047 440095 1064586196 1064586353 :=
  .leaf 438047 2048 1064586196 1064586353 (by decide +kernel)
private theorem cell31 : Ranges 440095 442143 1097425111 1097425282 :=
  .leaf 440095 2048 1097425111 1097425282 (by decide +kernel)
theorem curvGroup3 : Ranges 376607 442143 40659323000 40659328192 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
