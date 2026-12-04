import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 6012703 6014751 7060565 7060696 :=
  .leaf 6012703 2048 7060565 7060696 (by decide +kernel)
private theorem cell1 : Ranges 6014751 6016799 6679245 6679369 :=
  .leaf 6014751 2048 6679245 6679369 (by decide +kernel)
private theorem cell2 : Ranges 6016799 6018847 7428599 7428737 :=
  .leaf 6016799 2048 7428599 7428737 (by decide +kernel)
private theorem cell3 : Ranges 6018847 6020895 6724474 6724599 :=
  .leaf 6018847 2048 6724474 6724599 (by decide +kernel)
private theorem cell4 : Ranges 6020895 6022943 7472791 7472930 :=
  .leaf 6020895 2048 7472791 7472930 (by decide +kernel)
private theorem cell5 : Ranges 6022943 6024991 7306932 7307068 :=
  .leaf 6022943 2048 7306932 7307068 (by decide +kernel)
private theorem cell6 : Ranges 6024991 6027039 7678183 7678326 :=
  .leaf 6024991 2048 7678183 7678326 (by decide +kernel)
private theorem cell7 : Ranges 6027039 6029087 7512243 7512383 :=
  .leaf 6027039 2048 7512243 7512383 (by decide +kernel)
private theorem cell8 : Ranges 6029087 6031135 6703082 6703207 :=
  .leaf 6029087 2048 6703082 6703207 (by decide +kernel)
private theorem cell9 : Ranges 6031135 6033183 6431021 6431141 :=
  .leaf 6031135 2048 6431021 6431141 (by decide +kernel)
private theorem cell10 : Ranges 6033183 6035231 6051997 6052110 :=
  .leaf 6033183 2048 6051997 6052110 (by decide +kernel)
private theorem cell11 : Ranges 6035231 6037279 6369167 6369286 :=
  .leaf 6035231 2048 6369167 6369286 (by decide +kernel)
private theorem cell12 : Ranges 6037279 6039327 7007152 7007283 :=
  .leaf 6037279 2048 7007152 7007283 (by decide +kernel)
private theorem cell13 : Ranges 6039327 6041375 7056099 7056231 :=
  .leaf 6039327 2048 7056099 7056231 (by decide +kernel)
private theorem cell14 : Ranges 6041375 6043423 7425577 7425716 :=
  .leaf 6041375 2048 7425577 7425716 (by decide +kernel)
private theorem cell15 : Ranges 6043423 6045471 6780199 6780326 :=
  .leaf 6043423 2048 6780199 6780326 (by decide +kernel)
private theorem cell16 : Ranges 6045471 6047519 6295795 6295914 :=
  .leaf 6045471 2048 6295795 6295914 (by decide +kernel)
private theorem cell17 : Ranges 6047519 6049567 6718311 6718437 :=
  .leaf 6047519 2048 6718311 6718437 (by decide +kernel)
private theorem cell18 : Ranges 6049567 6051615 7939482 7939631 :=
  .leaf 6049567 2048 7939482 7939631 (by decide +kernel)
private theorem cell19 : Ranges 6051615 6053663 6976003 6976134 :=
  .leaf 6051615 2048 6976003 6976134 (by decide +kernel)
private theorem cell20 : Ranges 6053663 6055711 7024841 7024973 :=
  .leaf 6053663 2048 7024841 7024973 (by decide +kernel)
private theorem cell21 : Ranges 6055711 6057759 7552264 7552406 :=
  .leaf 6055711 2048 7552264 7552406 (by decide +kernel)
private theorem cell22 : Ranges 6057759 6059807 6909491 6909621 :=
  .leaf 6057759 2048 6909491 6909621 (by decide +kernel)
private theorem cell23 : Ranges 6059807 6061855 6480243 6480365 :=
  .leaf 6059807 2048 6480243 6480365 (by decide +kernel)
private theorem cell24 : Ranges 6061855 6063903 6369955 6370075 :=
  .leaf 6061855 2048 6369955 6370075 (by decide +kernel)
private theorem cell25 : Ranges 6063903 6065951 6843564 6843693 :=
  .leaf 6063903 2048 6843564 6843693 (by decide +kernel)
private theorem cell26 : Ranges 6065951 6067999 6945217 6945348 :=
  .leaf 6065951 2048 6945217 6945348 (by decide +kernel)
private theorem cell27 : Ranges 6067999 6070047 6781700 6781828 :=
  .leaf 6067999 2048 6781700 6781828 (by decide +kernel)
private theorem cell28 : Ranges 6070047 6072095 7518792 7518934 :=
  .leaf 6070047 2048 7518792 7518934 (by decide +kernel)
private theorem cell29 : Ranges 6072095 6074143 6667555 6667681 :=
  .leaf 6072095 2048 6667555 6667681 (by decide +kernel)
private theorem cell30 : Ranges 6074143 6076191 7245008 7245145 :=
  .leaf 6074143 2048 7245008 7245145 (by decide +kernel)
private theorem cell31 : Ranges 6076191 6078239 6606332 6606457 :=
  .leaf 6076191 2048 6606332 6606457 (by decide +kernel)
theorem curvGroup89 : Ranges 6012703 6078239 222561879 222566050 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
