import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 2080543 2082591 49241983 49242117 :=
  .leaf 2080543 2048 49241983 49242117 (by decide +kernel)
private theorem cell1 : Ranges 2082591 2084639 57344930 57345086 :=
  .leaf 2082591 2048 57344930 57345086 (by decide +kernel)
private theorem cell2 : Ranges 2084639 2086687 54509849 54510001 :=
  .leaf 2084639 2048 54509849 54510001 (by decide +kernel)
private theorem cell3 : Ranges 2086687 2088735 60240395 60240561 :=
  .leaf 2086687 2048 60240395 60240561 (by decide +kernel)
private theorem cell4 : Ranges 2088735 2090783 51597580 51597723 :=
  .leaf 2088735 2048 51597580 51597723 (by decide +kernel)
private theorem cell5 : Ranges 2090783 2092831 55373386 55373535 :=
  .leaf 2090783 2048 55373386 55373535 (by decide +kernel)
private theorem cell6 : Ranges 2092831 2094879 51797355 51797501 :=
  .leaf 2092831 2048 51797355 51797501 (by decide +kernel)
private theorem cell7 : Ranges 2094879 2096927 51315665 51315804 :=
  .leaf 2094879 2048 51315665 51315804 (by decide +kernel)
private theorem cell8 : Ranges 2096927 2098975 55073775 55073930 :=
  .leaf 2096927 2048 55073775 55073930 (by decide +kernel)
private theorem cell9 : Ranges 2098975 2101023 54588429 54588579 :=
  .leaf 2098975 2048 54588429 54588579 (by decide +kernel)
private theorem cell10 : Ranges 2101023 2103071 56026083 56026239 :=
  .leaf 2101023 2048 56026083 56026239 (by decide +kernel)
private theorem cell11 : Ranges 2103071 2105119 54390933 54391087 :=
  .leaf 2103071 2048 54390933 54391087 (by decide +kernel)
private theorem cell12 : Ranges 2105119 2107167 56968068 56968220 :=
  .leaf 2105119 2048 56968068 56968220 (by decide +kernel)
private theorem cell13 : Ranges 2107167 2109215 53429095 53429240 :=
  .leaf 2107167 2048 53429095 53429240 (by decide +kernel)
private theorem cell14 : Ranges 2109215 2111263 51429687 51429832 :=
  .leaf 2109215 2048 51429687 51429832 (by decide +kernel)
private theorem cell15 : Ranges 2111263 2113311 50578143 50578281 :=
  .leaf 2111263 2048 50578143 50578281 (by decide +kernel)
private theorem cell16 : Ranges 2113311 2115359 55799564 55799716 :=
  .leaf 2113311 2048 55799564 55799716 (by decide +kernel)
private theorem cell17 : Ranges 2115359 2117407 53805229 53805395 :=
  .leaf 2115359 2048 53805229 53805395 (by decide +kernel)
private theorem cell18 : Ranges 2117407 2119455 51065092 51065228 :=
  .leaf 2117407 2048 51065092 51065228 (by decide +kernel)
private theorem cell19 : Ranges 2119455 2121503 53235630 53235780 :=
  .leaf 2119455 2048 53235630 53235780 (by decide +kernel)
private theorem cell20 : Ranges 2121503 2123551 51254910 51255054 :=
  .leaf 2121503 2048 51254910 51255054 (by decide +kernel)
private theorem cell21 : Ranges 2123551 2125599 50787242 50787385 :=
  .leaf 2123551 2048 50787242 50787385 (by decide +kernel)
private theorem cell22 : Ranges 2125599 2127647 55579530 55579682 :=
  .leaf 2125599 2048 55579530 55579682 (by decide +kernel)
private theorem cell23 : Ranges 2127647 2129695 56601711 56601871 :=
  .leaf 2127647 2048 56601711 56601871 (by decide +kernel)
private theorem cell24 : Ranges 2129695 2131743 51261795 51261942 :=
  .leaf 2129695 2048 51261795 51261942 (by decide +kernel)
private theorem cell25 : Ranges 2131743 2133791 52664342 52664490 :=
  .leaf 2131743 2048 52664342 52664490 (by decide +kernel)
private theorem cell26 : Ranges 2133791 2135839 49212607 49212750 :=
  .leaf 2133791 2048 49212607 49212750 (by decide +kernel)
private theorem cell27 : Ranges 2135839 2137887 55083369 55083527 :=
  .leaf 2135839 2048 55083369 55083527 (by decide +kernel)
private theorem cell28 : Ranges 2137887 2139935 49783192 49783330 :=
  .leaf 2137887 2048 49783192 49783330 (by decide +kernel)
private theorem cell29 : Ranges 2139935 2141983 54514987 54515137 :=
  .leaf 2139935 2048 54514987 54515137 (by decide +kernel)
private theorem cell30 : Ranges 2141983 2144031 52197272 52197416 :=
  .leaf 2141983 2048 52197272 52197416 (by decide +kernel)
private theorem cell31 : Ranges 2144031 2146079 55064342 55064498 :=
  .leaf 2144031 2048 55064342 55064498 (by decide +kernel)
theorem curvGroup29 : Ranges 2080543 2146079 1711816170 1711820937 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
