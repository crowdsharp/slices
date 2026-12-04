import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 1883935 1885983 68632935 68633081 :=
  .leaf 1883935 2048 68632935 68633081 (by decide +kernel)
private theorem cell1 : Ranges 1885983 1888031 64744387 64744526 :=
  .leaf 1885983 2048 64744387 64744526 (by decide +kernel)
private theorem cell2 : Ranges 1888031 1890079 68358362 68358509 :=
  .leaf 1888031 2048 68358362 68358509 (by decide +kernel)
private theorem cell3 : Ranges 1890079 1892127 68688540 68688688 :=
  .leaf 1890079 2048 68688540 68688688 (by decide +kernel)
private theorem cell4 : Ranges 1892127 1894175 69946562 69946714 :=
  .leaf 1892127 2048 69946562 69946714 (by decide +kernel)
private theorem cell5 : Ranges 1894175 1896223 63287349 63287489 :=
  .leaf 1894175 2048 63287349 63287489 (by decide +kernel)
private theorem cell6 : Ranges 1896223 1898271 65022053 65022196 :=
  .leaf 1896223 2048 65022053 65022196 (by decide +kernel)
private theorem cell7 : Ranges 1898271 1900319 62575052 62575190 :=
  .leaf 1898271 2048 62575052 62575190 (by decide +kernel)
private theorem cell8 : Ranges 1900319 1902367 62910292 62910434 :=
  .leaf 1900319 2048 62910292 62910434 (by decide +kernel)
private theorem cell9 : Ranges 1902367 1904415 61863021 61863157 :=
  .leaf 1902367 2048 61863021 61863157 (by decide +kernel)
private theorem cell10 : Ranges 1904415 1906463 64044279 64044421 :=
  .leaf 1904415 2048 64044279 64044421 (by decide +kernel)
private theorem cell11 : Ranges 1906463 1908511 68970963 68971117 :=
  .leaf 1906463 2048 68970963 68971117 (by decide +kernel)
private theorem cell12 : Ranges 1908511 1910559 66541354 66541502 :=
  .leaf 1908511 2048 66541354 66541502 (by decide +kernel)
private theorem cell13 : Ranges 1910559 1912607 66865255 66865403 :=
  .leaf 1910559 2048 66865255 66865403 (by decide +kernel)
private theorem cell14 : Ranges 1912607 1914655 66275047 66275195 :=
  .leaf 1912607 2048 66275047 66275195 (by decide +kernel)
private theorem cell15 : Ranges 1914655 1916703 66599436 66599584 :=
  .leaf 1914655 2048 66599436 66599584 (by decide +kernel)
private theorem cell16 : Ranges 1916703 1918751 66469486 66469635 :=
  .leaf 1916703 2048 66469486 66469635 (by decide +kernel)
private theorem cell17 : Ranges 1918751 1920799 60425513 60425649 :=
  .leaf 1918751 2048 60425513 60425649 (by decide +kernel)
private theorem cell18 : Ranges 1920799 1922847 61217389 61217529 :=
  .leaf 1920799 2048 61217389 61217529 (by decide +kernel)
private theorem cell19 : Ranges 1922847 1924895 63811927 63812069 :=
  .leaf 1922847 2048 63811927 63812069 (by decide +kernel)
private theorem cell20 : Ranges 1924895 1926943 70003860 70004017 :=
  .leaf 1924895 2048 70003860 70004017 (by decide +kernel)
private theorem cell21 : Ranges 1926943 1928991 67164257 67164407 :=
  .leaf 1926943 2048 67164257 67164407 (by decide +kernel)
private theorem cell22 : Ranges 1928991 1931039 62983659 62983800 :=
  .leaf 1928991 2048 62983659 62983800 (by decide +kernel)
private theorem cell23 : Ranges 1931039 1933087 62860627 62860769 :=
  .leaf 1931039 2048 62860627 62860769 (by decide +kernel)
private theorem cell24 : Ranges 1933087 1935135 61836845 61836984 :=
  .leaf 1933087 2048 61836845 61836984 (by decide +kernel)
private theorem cell25 : Ranges 1935135 1937183 61715973 61716115 :=
  .leaf 1935135 2048 61715973 61716115 (by decide +kernel)
private theorem cell26 : Ranges 1937183 1939231 62039512 62039652 :=
  .leaf 1937183 2048 62039512 62039652 (by decide +kernel)
private theorem cell27 : Ranges 1939231 1941279 67267208 67267363 :=
  .leaf 1939231 2048 67267208 67267363 (by decide +kernel)
private theorem cell28 : Ranges 1941279 1943327 64020478 64020624 :=
  .leaf 1941279 2048 64020478 64020624 (by decide +kernel)
private theorem cell29 : Ranges 1943327 1945375 62564590 62564734 :=
  .leaf 1943327 2048 62564590 62564734 (by decide +kernel)
private theorem cell30 : Ranges 1945375 1947423 67314219 67314374 :=
  .leaf 1945375 2048 67314219 67314374 (by decide +kernel)
private theorem cell31 : Ranges 1947423 1949471 59228110 59228247 :=
  .leaf 1947423 2048 59228110 59228247 (by decide +kernel)
theorem curvGroup26 : Ranges 1883935 1949471 2076248540 2076253174 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
