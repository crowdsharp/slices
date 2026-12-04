import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4046623 4048671 15144543 15144678 :=
  .leaf 4046623 2048 15144543 15144678 (by decide +kernel)
private theorem cell1 : Ranges 4048671 4050719 15243255 15243392 :=
  .leaf 4048671 2048 15243255 15243392 (by decide +kernel)
private theorem cell2 : Ranges 4050719 4052767 14213617 14213743 :=
  .leaf 4050719 2048 14213617 14213743 (by decide +kernel)
private theorem cell3 : Ranges 4052767 4054815 15102018 15102152 :=
  .leaf 4052767 2048 15102018 15102152 (by decide +kernel)
private theorem cell4 : Ranges 4054815 4056863 14073923 14074049 :=
  .leaf 4054815 2048 14073923 14074049 (by decide +kernel)
private theorem cell5 : Ranges 4056863 4058911 16422809 16422957 :=
  .leaf 4056863 2048 16422809 16422957 (by decide +kernel)
private theorem cell6 : Ranges 4058911 4060959 14384627 14384756 :=
  .leaf 4058911 2048 14384627 14384756 (by decide +kernel)
private theorem cell7 : Ranges 4060959 4063007 15044774 15044910 :=
  .leaf 4060959 2048 15044774 15044910 (by decide +kernel)
private theorem cell8 : Ranges 4063007 4065055 14470005 14470137 :=
  .leaf 4063007 2048 14470005 14470137 (by decide +kernel)
private theorem cell9 : Ranges 4065055 4067103 14904483 14904619 :=
  .leaf 4065055 2048 14904483 14904619 (by decide +kernel)
private theorem cell10 : Ranges 4067103 4069151 15786035 15786177 :=
  .leaf 4067103 2048 15786035 15786177 (by decide +kernel)
private theorem cell11 : Ranges 4069151 4071199 14317103 14317231 :=
  .leaf 4069151 2048 14317103 14317231 (by decide +kernel)
private theorem cell12 : Ranges 4071199 4073247 15644340 15644483 :=
  .leaf 4071199 2048 15644340 15644483 (by decide +kernel)
private theorem cell13 : Ranges 4073247 4075295 15964958 15965104 :=
  .leaf 4073247 2048 15964958 15965104 (by decide +kernel)
private theorem cell14 : Ranges 4075295 4077343 14499741 14499872 :=
  .leaf 4075295 2048 14499741 14499872 (by decide +kernel)
private theorem cell15 : Ranges 4077343 4079391 15823802 15823947 :=
  .leaf 4077343 2048 15823802 15823947 (by decide +kernel)
private theorem cell16 : Ranges 4079391 4081439 15252116 15252254 :=
  .leaf 4079391 2048 15252116 15252254 (by decide +kernel)
private theorem cell17 : Ranges 4081439 4083487 13458034 13458155 :=
  .leaf 4081439 2048 13458034 13458155 (by decide +kernel)
private theorem cell18 : Ranges 4083487 4085535 14556863 14556995 :=
  .leaf 4083487 2048 14556863 14556995 (by decide +kernel)
private theorem cell19 : Ranges 4085535 4087583 15986825 15986971 :=
  .leaf 4085535 2048 15986825 15986971 (by decide +kernel)
private theorem cell20 : Ranges 4087583 4089631 15639069 15639210 :=
  .leaf 4087583 2048 15639069 15639210 (by decide +kernel)
private theorem cell21 : Ranges 4089631 4091679 14183422 14183551 :=
  .leaf 4089631 2048 14183422 14183551 (by decide +kernel)
private theorem cell22 : Ranges 4091679 4093727 15388157 15388298 :=
  .leaf 4091679 2048 15388157 15388298 (by decide +kernel)
private theorem cell23 : Ranges 4093727 4095775 15705407 15705552 :=
  .leaf 4093727 2048 15705407 15705552 (by decide +kernel)
private theorem cell24 : Ranges 4095775 4097823 14585657 14585791 :=
  .leaf 4095775 2048 14585657 14585791 (by decide +kernel)
private theorem cell25 : Ranges 4097823 4099871 15013896 15014033 :=
  .leaf 4097823 2048 15013896 15014033 (by decide +kernel)
private theorem cell26 : Ranges 4099871 4101919 13565944 13566069 :=
  .leaf 4099871 2048 13565944 13566069 (by decide +kernel)
private theorem cell27 : Ranges 4101919 4103967 14434742 14434874 :=
  .leaf 4101919 2048 14434742 14434874 (by decide +kernel)
private theorem cell28 : Ranges 4103967 4106015 15301907 15302047 :=
  .leaf 4103967 2048 15301907 15302047 (by decide +kernel)
private theorem cell29 : Ranges 4106015 4108063 15727944 15728091 :=
  .leaf 4106015 2048 15727944 15728091 (by decide +kernel)
private theorem cell30 : Ranges 4108063 4110111 15383082 15383225 :=
  .leaf 4108063 2048 15383082 15383225 (by decide +kernel)
private theorem cell31 : Ranges 4110111 4112159 14600725 14600859 :=
  .leaf 4110111 2048 14600725 14600859 (by decide +kernel)
theorem curvGroup59 : Ranges 4046623 4112159 479823823 479828182 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
