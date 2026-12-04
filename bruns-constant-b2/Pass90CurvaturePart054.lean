import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 3718943 3720991 18657893 18658034 :=
  .leaf 3718943 2048 18657893 18658034 (by decide +kernel)
private theorem cell1 : Ranges 3720991 3723039 17713565 17713699 :=
  .leaf 3720991 2048 17713565 17713699 (by decide +kernel)
private theorem cell2 : Ranges 3723039 3725087 18619212 18619353 :=
  .leaf 3723039 2048 18619212 18619353 (by decide +kernel)
private theorem cell3 : Ranges 3725087 3727135 19655299 19655448 :=
  .leaf 3725087 2048 19655299 19655448 (by decide +kernel)
private theorem cell4 : Ranges 3727135 3729183 18053783 18053920 :=
  .leaf 3727135 2048 18053783 18053920 (by decide +kernel)
private theorem cell5 : Ranges 3729183 3731231 19220772 19220918 :=
  .leaf 3729183 2048 19220772 19220918 (by decide +kernel)
private theorem cell6 : Ranges 3731231 3733279 18148816 18148954 :=
  .leaf 3731231 2048 18148816 18148954 (by decide +kernel)
private theorem cell7 : Ranges 3733279 3735327 16422010 16422135 :=
  .leaf 3733279 2048 16422010 16422135 (by decide +kernel)
private theorem cell8 : Ranges 3735327 3737375 19030443 19030588 :=
  .leaf 3735327 2048 19030443 19030588 (by decide +kernel)
private theorem cell9 : Ranges 3737375 3739423 17044237 17044368 :=
  .leaf 3737375 2048 17044237 17044368 (by decide +kernel)
private theorem cell10 : Ranges 3739423 3741471 16371833 16371958 :=
  .leaf 3739423 2048 16371833 16371958 (by decide +kernel)
private theorem cell11 : Ranges 3741471 3743519 17794383 17794519 :=
  .leaf 3741471 2048 17794383 17794519 (by decide +kernel)
private theorem cell12 : Ranges 3743519 3745567 16338362 16338488 :=
  .leaf 3743519 2048 16338362 16338488 (by decide +kernel)
private theorem cell13 : Ranges 3745567 3747615 16975129 16975259 :=
  .leaf 3745567 2048 16975129 16975259 (by decide +kernel)
private theorem cell14 : Ranges 3747615 3749663 19305182 19305330 :=
  .leaf 3747615 2048 19305182 19305330 (by decide +kernel)
private theorem cell15 : Ranges 3749663 3751711 18373304 18373446 :=
  .leaf 3749663 2048 18373304 18373446 (by decide +kernel)
private theorem cell16 : Ranges 3751711 3753759 18224512 18224652 :=
  .leaf 3751711 2048 18224512 18224652 (by decide +kernel)
private theorem cell17 : Ranges 3753759 3755807 17295996 17296131 :=
  .leaf 3753759 2048 17295996 17296131 (by decide +kernel)
private theorem cell18 : Ranges 3755807 3757855 17798018 17798155 :=
  .leaf 3755807 2048 17798018 17798155 (by decide +kernel)
private theorem cell19 : Ranges 3757855 3759903 17130689 17130822 :=
  .leaf 3757855 2048 17130689 17130822 (by decide +kernel)
private theorem cell20 : Ranges 3759903 3761951 14650278 14650392 :=
  .leaf 3759903 2048 14650278 14650392 (by decide +kernel)
private theorem cell21 : Ranges 3761951 3763999 16836638 16836769 :=
  .leaf 3761951 2048 16836638 16836769 (by decide +kernel)
private theorem cell22 : Ranges 3763999 3766047 16949073 16949205 :=
  .leaf 3763999 2048 16949073 16949205 (by decide +kernel)
private theorem cell23 : Ranges 3766047 3768095 17966043 17966182 :=
  .leaf 3766047 2048 17966043 17966182 (by decide +kernel)
private theorem cell24 : Ranges 3768095 3770143 17560112 17560249 :=
  .leaf 3768095 2048 17560112 17560249 (by decide +kernel)
private theorem cell25 : Ranges 3770143 3772191 15736518 15736641 :=
  .leaf 3770143 2048 15736518 15736641 (by decide +kernel)
private theorem cell26 : Ranges 3772191 3774239 17266688 17266823 :=
  .leaf 3772191 2048 17266688 17266823 (by decide +kernel)
private theorem cell27 : Ranges 3774239 3776287 17893420 17893559 :=
  .leaf 3774239 2048 17893420 17893559 (by decide +kernel)
private theorem cell28 : Ranges 3776287 3778335 17874974 17875114 :=
  .leaf 3776287 2048 17874974 17875114 (by decide +kernel)
private theorem cell29 : Ranges 3778335 3780383 17343265 17343400 :=
  .leaf 3778335 2048 17343265 17343400 (by decide +kernel)
private theorem cell30 : Ranges 3780383 3782431 17197188 17197322 :=
  .leaf 3780383 2048 17197188 17197322 (by decide +kernel)
private theorem cell31 : Ranges 3782431 3784479 17564277 17564414 :=
  .leaf 3782431 2048 17564277 17564414 (by decide +kernel)
theorem curvGroup54 : Ranges 3718943 3784479 563011912 563016247 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
