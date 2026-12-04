import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4964127 4966175 11570842 11570992 :=
  .leaf 4964127 2048 11570842 11570992 (by decide +kernel)
private theorem cell1 : Ranges 4966175 4968223 10251348 10251481 :=
  .leaf 4966175 2048 10251348 10251481 (by decide +kernel)
private theorem cell2 : Ranges 4968223 4970271 9781714 9781841 :=
  .leaf 4968223 2048 9781714 9781841 (by decide +kernel)
private theorem cell3 : Ranges 4970271 4972319 9696959 9697086 :=
  .leaf 4970271 2048 9696959 9697086 (by decide +kernel)
private theorem cell4 : Ranges 4972319 4974367 9613011 9613136 :=
  .leaf 4972319 2048 9613011 9613136 (by decide +kernel)
private theorem cell5 : Ranges 4974367 4976415 10988501 10988644 :=
  .leaf 4974367 2048 10988501 10988644 (by decide +kernel)
private theorem cell6 : Ranges 4976415 4978463 11440763 11440912 :=
  .leaf 4976415 2048 11440763 11440912 (by decide +kernel)
private theorem cell7 : Ranges 4978463 4980511 10127634 10127766 :=
  .leaf 4978463 2048 10127634 10127766 (by decide +kernel)
private theorem cell8 : Ranges 4980511 4982559 9583065 9583190 :=
  .leaf 4980511 2048 9583065 9583190 (by decide +kernel)
private theorem cell9 : Ranges 4982559 4984607 10265043 10265177 :=
  .leaf 4982559 2048 10265043 10265177 (by decide +kernel)
private theorem cell10 : Ranges 4984607 4986655 11022776 11022920 :=
  .leaf 4984607 2048 11022776 11022920 (by decide +kernel)
private theorem cell11 : Ranges 4986655 4988703 10402458 10402594 :=
  .leaf 4986655 2048 10402458 10402594 (by decide +kernel)
private theorem cell12 : Ranges 4988703 4990751 10700126 10700266 :=
  .leaf 4988703 2048 10700126 10700266 (by decide +kernel)
private theorem cell13 : Ranges 4990751 4992799 10615639 10615778 :=
  .leaf 4990751 2048 10615639 10615778 (by decide +kernel)
private theorem cell14 : Ranges 4992799 4994847 9386552 9386675 :=
  .leaf 4992799 2048 9386552 9386675 (by decide +kernel)
private theorem cell15 : Ranges 4994847 4996895 9531897 9532022 :=
  .leaf 4994847 2048 9531897 9532022 (by decide +kernel)
private theorem cell16 : Ranges 4996895 4998943 9524322 9524447 :=
  .leaf 4996895 2048 9524322 9524447 (by decide +kernel)
private theorem cell17 : Ranges 4998943 5000991 10507042 10507180 :=
  .leaf 4998943 2048 10507042 10507180 (by decide +kernel)
private theorem cell18 : Ranges 5000991 5003039 9586242 9586368 :=
  .leaf 5000991 2048 9586242 9586368 (by decide +kernel)
private theorem cell19 : Ranges 5003039 5005087 10110939 10111072 :=
  .leaf 5003039 2048 10110939 10111072 (by decide +kernel)
private theorem cell20 : Ranges 5005087 5007135 9950980 9951111 :=
  .leaf 5005087 2048 9950980 9951111 (by decide +kernel)
private theorem cell21 : Ranges 5007135 5009183 10095577 10095710 :=
  .leaf 5007135 2048 10095577 10095710 (by decide +kernel)
private theorem cell22 : Ranges 5009183 5011231 9935929 9936060 :=
  .leaf 5009183 2048 9935929 9936060 (by decide +kernel)
private theorem cell23 : Ranges 5011231 5013279 9928280 9928412 :=
  .leaf 5011231 2048 9928280 9928412 (by decide +kernel)
private theorem cell24 : Ranges 5013279 5015327 9693284 9693412 :=
  .leaf 5013279 2048 9693284 9693412 (by decide +kernel)
private theorem cell25 : Ranges 5015327 5017375 10064667 10064800 :=
  .leaf 5015327 2048 10064667 10064800 (by decide +kernel)
private theorem cell26 : Ranges 5017375 5019423 10056766 10056899 :=
  .leaf 5017375 2048 10056766 10056899 (by decide +kernel)
private theorem cell27 : Ranges 5019423 5021471 10124886 10125020 :=
  .leaf 5019423 2048 10124886 10125020 (by decide +kernel)
private theorem cell28 : Ranges 5021471 5023519 9362066 9362190 :=
  .leaf 5021471 2048 9362066 9362190 (by decide +kernel)
private theorem cell29 : Ranges 5023519 5025567 10637405 10637546 :=
  .leaf 5023519 2048 10637405 10637546 (by decide +kernel)
private theorem cell30 : Ranges 5025567 5027615 10403296 10403434 :=
  .leaf 5025567 2048 10403296 10403434 (by decide +kernel)
private theorem cell31 : Ranges 5027615 5029663 10696449 10696591 :=
  .leaf 5027615 2048 10696449 10696591 (by decide +kernel)
theorem curvGroup73 : Ranges 4964127 5029663 325656458 325660732 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
