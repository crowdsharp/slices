import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4898591 4900639 11861760 11861912 :=
  .leaf 4898591 2048 11861760 11861912 (by decide +kernel)
private theorem cell1 : Ranges 4900639 4902687 10035518 10035645 :=
  .leaf 4900639 2048 10035518 10035645 (by decide +kernel)
private theorem cell2 : Ranges 4902687 4904735 9948674 9948800 :=
  .leaf 4902687 2048 9948674 9948800 (by decide +kernel)
private theorem cell3 : Ranges 4904735 4906783 10414002 10414134 :=
  .leaf 4904735 2048 10414002 10414134 (by decide +kernel)
private theorem cell4 : Ranges 4906783 4908831 11588482 11588629 :=
  .leaf 4906783 2048 11588482 11588629 (by decide +kernel)
private theorem cell5 : Ranges 4908831 4910879 9058869 9058985 :=
  .leaf 4908831 2048 9058869 9058985 (by decide +kernel)
private theorem cell6 : Ranges 4910879 4912927 10468643 10468776 :=
  .leaf 4910879 2048 10468643 10468776 (by decide +kernel)
private theorem cell7 : Ranges 4912927 4914975 10617450 10617585 :=
  .leaf 4912927 2048 10617450 10617585 (by decide +kernel)
private theorem cell8 : Ranges 4914975 4917023 10059308 10059436 :=
  .leaf 4914975 2048 10059308 10059436 (by decide +kernel)
private theorem cell9 : Ranges 4917023 4919071 9972481 9972608 :=
  .leaf 4917023 2048 9972481 9972608 (by decide +kernel)
private theorem cell10 : Ranges 4919071 4921119 10749689 10749826 :=
  .leaf 4919071 2048 10749689 10749826 (by decide +kernel)
private theorem cell11 : Ranges 4921119 4923167 10663205 10663341 :=
  .leaf 4921119 2048 10663205 10663341 (by decide +kernel)
private theorem cell12 : Ranges 4923167 4925215 10576442 10576577 :=
  .leaf 4923167 2048 10576442 10576577 (by decide +kernel)
private theorem cell13 : Ranges 4925215 4927263 10646218 10646354 :=
  .leaf 4925215 2048 10646218 10646354 (by decide +kernel)
private theorem cell14 : Ranges 4927263 4929311 10168719 10168849 :=
  .leaf 4927263 2048 10168719 10168849 (by decide +kernel)
private theorem cell15 : Ranges 4929311 4931359 10082792 10082921 :=
  .leaf 4929311 2048 10082792 10082921 (by decide +kernel)
private theorem cell16 : Ranges 4931359 4933407 10699733 10699870 :=
  .leaf 4931359 2048 10699733 10699870 (by decide +kernel)
private theorem cell17 : Ranges 4933407 4935455 10379134 10379267 :=
  .leaf 4933407 2048 10379134 10379267 (by decide +kernel)
private theorem cell18 : Ranges 4935455 4937503 10137349 10137479 :=
  .leaf 4935455 2048 10137349 10137479 (by decide +kernel)
private theorem cell19 : Ranges 4937503 4939551 10363214 10363347 :=
  .leaf 4937503 2048 10363214 10363347 (by decide +kernel)
private theorem cell20 : Ranges 4939551 4941599 10277412 10277544 :=
  .leaf 4939551 2048 10277412 10277544 (by decide +kernel)
private theorem cell21 : Ranges 4941599 4943647 10269247 10269379 :=
  .leaf 4941599 2048 10269247 10269379 (by decide +kernel)
private theorem cell22 : Ranges 4943647 4945695 11116499 11116642 :=
  .leaf 4943647 2048 11116499 11116642 (by decide +kernel)
private theorem cell23 : Ranges 4945695 4947743 10408951 10409085 :=
  .leaf 4945695 2048 10408951 10409085 (by decide +kernel)
private theorem cell24 : Ranges 4947743 4949791 10012377 10012506 :=
  .leaf 4947743 2048 10012377 10012506 (by decide +kernel)
private theorem cell25 : Ranges 4949791 4951839 10237466 10237598 :=
  .leaf 4949791 2048 10237466 10237598 (by decide +kernel)
private theorem cell26 : Ranges 4951839 4953887 10462165 10462300 :=
  .leaf 4951839 2048 10462165 10462300 (by decide +kernel)
private theorem cell27 : Ranges 4953887 4955935 10531535 10531671 :=
  .leaf 4953887 2048 10531535 10531671 (by decide +kernel)
private theorem cell28 : Ranges 4955935 4957983 11064954 11065097 :=
  .leaf 4955935 2048 11064954 11065097 (by decide +kernel)
private theorem cell29 : Ranges 4957983 4960031 8427609 8427718 :=
  .leaf 4957983 2048 8427609 8427718 (by decide +kernel)
private theorem cell30 : Ranges 4960031 4962079 11434227 11434375 :=
  .leaf 4960031 2048 11434227 11434375 (by decide +kernel)
private theorem cell31 : Ranges 4962079 4964127 10422047 10422182 :=
  .leaf 4962079 2048 10422047 10422182 (by decide +kernel)
theorem curvGroup72 : Ranges 4898591 4964127 333156171 333160438 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
