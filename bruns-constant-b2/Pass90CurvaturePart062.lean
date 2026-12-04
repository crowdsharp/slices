import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4243231 4245279 13860019 13860156 :=
  .leaf 4243231 2048 13860019 13860156 (by decide +kernel)
private theorem cell1 : Ranges 4245279 4247327 12297413 12297532 :=
  .leaf 4245279 2048 12297413 12297532 (by decide +kernel)
private theorem cell2 : Ranges 4247327 4249375 14041627 14041765 :=
  .leaf 4247327 2048 14041627 14041765 (by decide +kernel)
private theorem cell3 : Ranges 4249375 4251423 15266995 15267145 :=
  .leaf 4249375 2048 15266995 15267145 (by decide +kernel)
private theorem cell4 : Ranges 4251423 4253471 15046483 15046630 :=
  .leaf 4251423 2048 15046483 15046630 (by decide +kernel)
private theorem cell5 : Ranges 4253471 4255519 12974114 12974242 :=
  .leaf 4253471 2048 12974114 12974242 (by decide +kernel)
private theorem cell6 : Ranges 4255519 4257567 13888177 13888316 :=
  .leaf 4255519 2048 13888177 13888316 (by decide +kernel)
private theorem cell7 : Ranges 4257567 4259615 13361643 13361776 :=
  .leaf 4257567 2048 13361643 13361776 (by decide +kernel)
private theorem cell8 : Ranges 4259615 4261663 14068663 14068802 :=
  .leaf 4259615 2048 14068663 14068802 (by decide +kernel)
private theorem cell9 : Ranges 4261663 4263711 13747991 13748126 :=
  .leaf 4261663 2048 13747991 13748126 (by decide +kernel)
private theorem cell10 : Ranges 4263711 4265759 14350789 14350931 :=
  .leaf 4263711 2048 14350789 14350931 (by decide +kernel)
private theorem cell11 : Ranges 4265759 4267807 12187194 12187313 :=
  .leaf 4265759 2048 12187194 12187313 (by decide +kernel)
private theorem cell12 : Ranges 4267807 4269855 13199608 13199739 :=
  .leaf 4267807 2048 13199608 13199739 (by decide +kernel)
private theorem cell13 : Ranges 4269855 4271903 14721046 14721191 :=
  .leaf 4269855 2048 14721046 14721191 (by decide +kernel)
private theorem cell14 : Ranges 4271903 4273951 13379984 13380116 :=
  .leaf 4271903 2048 13379984 13380116 (by decide +kernel)
private theorem cell15 : Ranges 4273951 4275999 13980776 13980914 :=
  .leaf 4273951 2048 13980776 13980914 (by decide +kernel)
private theorem cell16 : Ranges 4275999 4278047 12234481 12234601 :=
  .leaf 4275999 2048 12234481 12234601 (by decide +kernel)
private theorem cell17 : Ranges 4278047 4280095 14566412 14566555 :=
  .leaf 4278047 2048 14566412 14566555 (by decide +kernel)
private theorem cell18 : Ranges 4280095 4282143 13637325 13637459 :=
  .leaf 4280095 2048 13637325 13637459 (by decide +kernel)
private theorem cell19 : Ranges 4282143 4284191 12202103 12202225 :=
  .leaf 4282143 2048 12202103 12202225 (by decide +kernel)
private theorem cell20 : Ranges 4284191 4286239 13613234 13613369 :=
  .leaf 4284191 2048 13613234 13613369 (by decide +kernel)
private theorem cell21 : Ranges 4286239 4288287 13499442 13499577 :=
  .leaf 4286239 2048 13499442 13499577 (by decide +kernel)
private theorem cell22 : Ranges 4288287 4290335 12675901 12676028 :=
  .leaf 4288287 2048 12675901 12676028 (by decide +kernel)
private theorem cell23 : Ranges 4290335 4292383 13373999 13374133 :=
  .leaf 4290335 2048 13373999 13374133 (by decide +kernel)
private theorem cell24 : Ranges 4292383 4294431 13059075 13059205 :=
  .leaf 4292383 2048 13059075 13059205 (by decide +kernel)
private theorem cell25 : Ranges 4294431 4296479 13249511 13249642 :=
  .leaf 4294431 2048 13249511 13249642 (by decide +kernel)
private theorem cell26 : Ranges 4296479 4298527 13641671 13641810 :=
  .leaf 4296479 2048 13641671 13641810 (by decide +kernel)
private theorem cell27 : Ranges 4298527 4300575 14437085 14437230 :=
  .leaf 4298527 2048 14437085 14437230 (by decide +kernel)
private theorem cell28 : Ranges 4300575 4302623 13213942 13214077 :=
  .leaf 4300575 2048 13213942 13214077 (by decide +kernel)
private theorem cell29 : Ranges 4302623 4304671 14915724 14915873 :=
  .leaf 4302623 2048 14915724 14915873 (by decide +kernel)
private theorem cell30 : Ranges 4304671 4306719 11680040 11680156 :=
  .leaf 4304671 2048 11680040 11680156 (by decide +kernel)
private theorem cell31 : Ranges 4306719 4308767 14285663 14285806 :=
  .leaf 4306719 2048 14285663 14285806 (by decide +kernel)
theorem curvGroup62 : Ranges 4243231 4308767 434658130 434662440 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
