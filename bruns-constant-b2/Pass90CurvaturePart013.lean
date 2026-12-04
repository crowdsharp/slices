import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1031967 1034015 217089724 217089907 :=
  .leaf 1031967 2048 217089724 217089907 (by decide +kernel)
private theorem cell1 : Ranges 1034015 1036063 209150324 209150498 :=
  .leaf 1034015 2048 209150324 209150498 (by decide +kernel)
private theorem cell2 : Ranges 1036063 1038111 211238533 211238719 :=
  .leaf 1036063 2048 211238533 211238719 (by decide +kernel)
private theorem cell3 : Ranges 1038111 1040159 199081150 199081312 :=
  .leaf 1038111 2048 199081150 199081312 (by decide +kernel)
private theorem cell4 : Ranges 1040159 1042207 216759143 216759334 :=
  .leaf 1040159 2048 216759143 216759334 (by decide +kernel)
private theorem cell5 : Ranges 1042207 1044255 206084425 206084600 :=
  .leaf 1042207 2048 206084425 206084600 (by decide +kernel)
private theorem cell6 : Ranges 1044255 1046303 208183331 208183503 :=
  .leaf 1044255 2048 208183331 208183503 (by decide +kernel)
private theorem cell7 : Ranges 1046303 1048351 204602671 204602858 :=
  .leaf 1046303 2048 204602671 204602858 (by decide +kernel)
private theorem cell8 : Ranges 1048351 1050399 209447551 209447737 :=
  .leaf 1048351 2048 209447551 209447737 (by decide +kernel)
private theorem cell9 : Ranges 1050399 1052447 191983561 191983730 :=
  .leaf 1050399 2048 191983561 191983730 (by decide +kernel)
private theorem cell10 : Ranges 1052447 1054495 200996183 200996359 :=
  .leaf 1052447 2048 200996183 200996359 (by decide +kernel)
private theorem cell11 : Ranges 1054495 1056543 200268921 200269093 :=
  .leaf 1054495 2048 200268921 200269093 (by decide +kernel)
private theorem cell12 : Ranges 1056543 1058591 192679271 192679439 :=
  .leaf 1056543 2048 192679271 192679439 (by decide +kernel)
private theorem cell13 : Ranges 1058591 1060639 212569951 212570132 :=
  .leaf 1058591 2048 212569951 212570132 (by decide +kernel)
private theorem cell14 : Ranges 1060639 1062687 172176110 172176256 :=
  .leaf 1060639 2048 172176110 172176256 (by decide +kernel)
private theorem cell15 : Ranges 1062687 1064735 213776528 213776717 :=
  .leaf 1062687 2048 213776528 213776717 (by decide +kernel)
private theorem cell16 : Ranges 1064735 1066783 194019967 194020130 :=
  .leaf 1064735 2048 194019967 194020130 (by decide +kernel)
private theorem cell17 : Ranges 1066783 1068831 205485212 205485393 :=
  .leaf 1066783 2048 205485212 205485393 (by decide +kernel)
private theorem cell18 : Ranges 1068831 1070879 206107683 206107853 :=
  .leaf 1068831 2048 206107683 206107853 (by decide +kernel)
private theorem cell19 : Ranges 1070879 1072927 182573410 182573565 :=
  .leaf 1070879 2048 182573410 182573565 (by decide +kernel)
private theorem cell20 : Ranges 1072927 1074975 201982214 201982392 :=
  .leaf 1072927 2048 201982214 201982392 (by decide +kernel)
private theorem cell21 : Ranges 1074975 1077023 210617186 210617364 :=
  .leaf 1074975 2048 210617186 210617364 (by decide +kernel)
private theorem cell22 : Ranges 1077023 1079071 180620953 180621114 :=
  .leaf 1077023 2048 180620953 180621114 (by decide +kernel)
private theorem cell23 : Ranges 1079071 1081119 215735647 215735832 :=
  .leaf 1079071 2048 215735647 215735832 (by decide +kernel)
private theorem cell24 : Ranges 1081119 1083167 191246275 191246438 :=
  .leaf 1081119 2048 191246275 191246438 (by decide +kernel)
private theorem cell25 : Ranges 1083167 1085215 194507102 194507263 :=
  .leaf 1083167 2048 194507102 194507263 (by decide +kernel)
private theorem cell26 : Ranges 1085215 1087263 180730252 180730409 :=
  .leaf 1085215 2048 180730252 180730409 (by decide +kernel)
private theorem cell27 : Ranges 1087263 1089311 191856924 191857086 :=
  .leaf 1087263 2048 191856924 191857086 (by decide +kernel)
private theorem cell28 : Ranges 1089311 1091359 189845840 189846003 :=
  .leaf 1089311 2048 189845840 189846003 (by decide +kernel)
private theorem cell29 : Ranges 1091359 1093407 199585922 199586095 :=
  .leaf 1091359 2048 199585922 199586095 (by decide +kernel)
private theorem cell30 : Ranges 1093407 1095455 205357260 205357434 :=
  .leaf 1093407 2048 205357260 205357434 (by decide +kernel)
private theorem cell31 : Ranges 1095455 1097503 186621889 186622050 :=
  .leaf 1095455 2048 186621889 186622050 (by decide +kernel)
theorem curvGroup13 : Ranges 1031967 1097503 6402981113 6402986615 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
