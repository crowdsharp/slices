import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 966431 968479 235389942 235390096 :=
  .leaf 966431 2048 235389942 235390096 (by decide +kernel)
private theorem cell1 : Ranges 968479 970527 232877724 232877879 :=
  .leaf 968479 2048 232877724 232877879 (by decide +kernel)
private theorem cell2 : Ranges 970527 972575 260978797 260978974 :=
  .leaf 970527 2048 260978797 260978974 (by decide +kernel)
private theorem cell3 : Ranges 972575 974623 231056497 231056654 :=
  .leaf 972575 2048 231056497 231056654 (by decide +kernel)
private theorem cell4 : Ranges 974623 976671 242963398 242963568 :=
  .leaf 974623 2048 242963398 242963568 (by decide +kernel)
private theorem cell5 : Ranges 976671 978719 219693357 219693508 :=
  .leaf 976671 2048 219693357 219693508 (by decide +kernel)
private theorem cell6 : Ranges 978719 980767 214122799 214122944 :=
  .leaf 978719 2048 214122799 214122944 (by decide +kernel)
private theorem cell7 : Ranges 980767 982815 232257731 232257893 :=
  .leaf 980767 2048 232257731 232257893 (by decide +kernel)
private theorem cell8 : Ranges 982815 984863 228206991 228207145 :=
  .leaf 982815 2048 228206991 228207145 (by decide +kernel)
private theorem cell9 : Ranges 984863 986911 238290390 238290553 :=
  .leaf 984863 2048 238290390 238290553 (by decide +kernel)
private theorem cell10 : Ranges 986911 988959 220205675 220205833 :=
  .leaf 986911 2048 220205675 220205833 (by decide +kernel)
private theorem cell11 : Ranges 988959 991007 225571127 225571287 :=
  .leaf 988959 2048 225571127 225571287 (by decide +kernel)
private theorem cell12 : Ranges 991007 993055 230929854 230930014 :=
  .leaf 991007 2048 230929854 230930014 (by decide +kernel)
private theorem cell13 : Ranges 993055 995103 225392754 225392917 :=
  .leaf 993055 2048 225392754 225392917 (by decide +kernel)
private theorem cell14 : Ranges 995103 997151 235290053 235290222 :=
  .leaf 995103 2048 235290053 235290222 (by decide +kernel)
private theorem cell15 : Ranges 997151 999199 231350632 231350804 :=
  .leaf 997151 2048 231350632 231350804 (by decide +kernel)
private theorem cell16 : Ranges 999199 1001247 222825223 222825386 :=
  .leaf 999199 2048 222825223 222825386 (by decide +kernel)
private theorem cell17 : Ranges 1001247 1003295 241765033 241765210 :=
  .leaf 1001247 2048 241765033 241765210 (by decide +kernel)
private theorem cell18 : Ranges 1003295 1005343 216614233 216614396 :=
  .leaf 1003295 2048 216614233 216614396 (by decide +kernel)
private theorem cell19 : Ranges 1005343 1007391 230891643 230891817 :=
  .leaf 1005343 2048 230891643 230891817 (by decide +kernel)
private theorem cell20 : Ranges 1007391 1009439 246547998 246548185 :=
  .leaf 1007391 2048 246547998 246548185 (by decide +kernel)
private theorem cell21 : Ranges 1009439 1011487 209675092 209675253 :=
  .leaf 1009439 2048 209675092 209675253 (by decide +kernel)
private theorem cell22 : Ranges 1011487 1013535 223832352 223832529 :=
  .leaf 1011487 2048 223832352 223832529 (by decide +kernel)
private theorem cell23 : Ranges 1013535 1015583 225951503 225951677 :=
  .leaf 1013535 2048 225951503 225951677 (by decide +kernel)
private theorem cell24 : Ranges 1015583 1017631 219181581 219181750 :=
  .leaf 1015583 2048 219181581 219181750 (by decide +kernel)
private theorem cell25 : Ranges 1017631 1019679 210974490 210974651 :=
  .leaf 1017631 2048 210974490 210974651 (by decide +kernel)
private theorem cell26 : Ranges 1019679 1021727 235203871 235204051 :=
  .leaf 1019679 2048 235203871 235204051 (by decide +kernel)
private theorem cell27 : Ranges 1021727 1023775 215285600 215285775 :=
  .leaf 1021727 2048 215285600 215285775 (by decide +kernel)
private theorem cell28 : Ranges 1023775 1025823 218840476 218840658 :=
  .leaf 1023775 2048 218840476 218840658 (by decide +kernel)
private theorem cell29 : Ranges 1025823 1027871 212239368 212239542 :=
  .leaf 1025823 2048 212239368 212239542 (by decide +kernel)
private theorem cell30 : Ranges 1027871 1029919 212904160 212904341 :=
  .leaf 1027871 2048 212904160 212904341 (by decide +kernel)
private theorem cell31 : Ranges 1029919 1031967 199152405 199152568 :=
  .leaf 1029919 2048 199152405 199152568 (by decide +kernel)
theorem curvGroup12 : Ranges 966431 1031967 7246462749 7246468080 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
