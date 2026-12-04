import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4767519 4769567 10815163 10815294 :=
  .leaf 4767519 2048 10815163 10815294 (by decide +kernel)
private theorem cell1 : Ranges 4769567 4771615 10640425 10640553 :=
  .leaf 4769567 2048 10640425 10640553 (by decide +kernel)
private theorem cell2 : Ranges 4771615 4773663 9551899 9552015 :=
  .leaf 4771615 2048 9551899 9552015 (by decide +kernel)
private theorem cell3 : Ranges 4773663 4775711 12282931 12283079 :=
  .leaf 4773663 2048 12282931 12283079 (by decide +kernel)
private theorem cell4 : Ranges 4775711 4777759 10283039 10283163 :=
  .leaf 4775711 2048 10283039 10283163 (by decide +kernel)
private theorem cell5 : Ranges 4777759 4779807 10523592 10523719 :=
  .leaf 4777759 2048 10523592 10523719 (by decide +kernel)
private theorem cell6 : Ranges 4779807 4781855 11591287 11591427 :=
  .leaf 4779807 2048 11591287 11591427 (by decide +kernel)
private theorem cell7 : Ranges 4781855 4783903 11747452 11747594 :=
  .leaf 4781855 2048 11747452 11747594 (by decide +kernel)
private theorem cell8 : Ranges 4783903 4785951 10167100 10167223 :=
  .leaf 4783903 2048 10167100 10167223 (by decide +kernel)
private theorem cell9 : Ranges 4785951 4787999 11150303 11150438 :=
  .leaf 4785951 2048 11150303 11150438 (by decide +kernel)
private theorem cell10 : Ranges 4787999 4790047 11058898 11059033 :=
  .leaf 4787999 2048 11058898 11059033 (by decide +kernel)
private theorem cell11 : Ranges 4790047 4792095 10060307 10060429 :=
  .leaf 4790047 2048 10060307 10060429 (by decide +kernel)
private theorem cell12 : Ranges 4792095 4794143 10052559 10052681 :=
  .leaf 4792095 2048 10052559 10052681 (by decide +kernel)
private theorem cell13 : Ranges 4794143 4796191 11691122 11691264 :=
  .leaf 4794143 2048 11691122 11691264 (by decide +kernel)
private theorem cell14 : Ranges 4796191 4798239 10776967 10777098 :=
  .leaf 4796191 2048 10776967 10777098 (by decide +kernel)
private theorem cell15 : Ranges 4798239 4800287 11425798 11425937 :=
  .leaf 4798239 2048 11425798 11425937 (by decide +kernel)
private theorem cell16 : Ranges 4800287 4802335 11005929 11006063 :=
  .leaf 4800287 2048 11005929 11006063 (by decide +kernel)
private theorem cell17 : Ranges 4802335 4804383 12146165 12146313 :=
  .leaf 4802335 2048 12146165 12146313 (by decide +kernel)
private theorem cell18 : Ranges 4804383 4806431 10496486 10496614 :=
  .leaf 4804383 2048 10496486 10496614 (by decide +kernel)
private theorem cell19 : Ranges 4806431 4808479 11061931 11062066 :=
  .leaf 4806431 2048 11061931 11062066 (by decide +kernel)
private theorem cell20 : Ranges 4808479 4810527 10152346 10152471 :=
  .leaf 4808479 2048 10152346 10152471 (by decide +kernel)
private theorem cell21 : Ranges 4810527 4812575 10962186 10962320 :=
  .leaf 4810527 2048 10962186 10962320 (by decide +kernel)
private theorem cell22 : Ranges 4812575 4814623 10626705 10626835 :=
  .leaf 4812575 2048 10626705 10626835 (by decide +kernel)
private theorem cell23 : Ranges 4814623 4816671 10618159 10618289 :=
  .leaf 4814623 2048 10618159 10618289 (by decide +kernel)
private theorem cell24 : Ranges 4816671 4818719 11589173 11589315 :=
  .leaf 4816671 2048 11589173 11589315 (by decide +kernel)
private theorem cell25 : Ranges 4818719 4820767 10846043 10846176 :=
  .leaf 4818719 2048 10846043 10846176 (by decide +kernel)
private theorem cell26 : Ranges 4820767 4822815 11326169 11326308 :=
  .leaf 4820767 2048 11326169 11326308 (by decide +kernel)
private theorem cell27 : Ranges 4822815 4824863 10503144 10503273 :=
  .leaf 4822815 2048 10503144 10503273 (by decide +kernel)
private theorem cell28 : Ranges 4824863 4826911 9437126 9437242 :=
  .leaf 4824863 2048 9437126 9437242 (by decide +kernel)
private theorem cell29 : Ranges 4826911 4828959 10649068 10649199 :=
  .leaf 4826911 2048 10649068 10649199 (by decide +kernel)
private theorem cell30 : Ranges 4828959 4831007 10640773 10640904 :=
  .leaf 4828959 2048 10640773 10640904 (by decide +kernel)
private theorem cell31 : Ranges 4831007 4833055 11281163 11281302 :=
  .leaf 4831007 2048 11281163 11281302 (by decide +kernel)
theorem curvGroup70 : Ranges 4767519 4833055 347161408 347165637 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
