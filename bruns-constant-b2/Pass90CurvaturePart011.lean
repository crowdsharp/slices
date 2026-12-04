import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 900895 902943 268145288 268145440 :=
  .leaf 900895 2048 268145288 268145440 (by decide +kernel)
private theorem cell1 : Ranges 902943 904991 272500020 272500170 :=
  .leaf 902943 2048 272500020 272500170 (by decide +kernel)
private theorem cell2 : Ranges 904991 907039 284210917 284211076 :=
  .leaf 904991 2048 284210917 284211076 (by decide +kernel)
private theorem cell3 : Ranges 907039 909087 299459029 299459196 :=
  .leaf 907039 2048 299459029 299459196 (by decide +kernel)
private theorem cell4 : Ranges 909087 911135 269160104 269160259 :=
  .leaf 909087 2048 269160104 269160259 (by decide +kernel)
private theorem cell5 : Ranges 911135 913183 273462398 273462556 :=
  .leaf 911135 2048 273462398 273462556 (by decide +kernel)
private theorem cell6 : Ranges 913183 915231 243397646 243397784 :=
  .leaf 913183 2048 243397646 243397784 (by decide +kernel)
private theorem cell7 : Ranges 915231 917279 263976152 263976300 :=
  .leaf 915231 2048 263976152 263976300 (by decide +kernel)
private theorem cell8 : Ranges 917279 919327 277211098 277211257 :=
  .leaf 917279 2048 277211098 277211257 (by decide +kernel)
private theorem cell9 : Ranges 919327 921375 260025075 260025228 :=
  .leaf 919327 2048 260025075 260025228 (by decide +kernel)
private theorem cell10 : Ranges 921375 923423 264291938 264292095 :=
  .leaf 921375 2048 264291938 264292095 (by decide +kernel)
private theorem cell11 : Ranges 923423 925471 291467871 291468045 :=
  .leaf 923423 2048 291467871 291468045 (by decide +kernel)
private theorem cell12 : Ranges 925471 927519 253352378 253352528 :=
  .leaf 925471 2048 253352378 253352528 (by decide +kernel)
private theorem cell13 : Ranges 927519 929567 261042927 261043086 :=
  .leaf 927519 2048 261042927 261043086 (by decide +kernel)
private theorem cell14 : Ranges 929567 931615 244312367 244312512 :=
  .leaf 929567 2048 244312367 244312512 (by decide +kernel)
private theorem cell15 : Ranges 931615 933663 258954331 258954488 :=
  .leaf 931615 2048 258954331 258954488 (by decide +kernel)
private theorem cell16 : Ranges 933663 935711 275192249 275192414 :=
  .leaf 933663 2048 275192249 275192414 (by decide +kernel)
private theorem cell17 : Ranges 935711 937759 239585436 239585579 :=
  .leaf 935711 2048 239585436 239585579 (by decide +kernel)
private theorem cell18 : Ranges 937759 939807 250664377 250664531 :=
  .leaf 937759 2048 250664377 250664531 (by decide +kernel)
private theorem cell19 : Ranges 939807 941855 265013021 265013180 :=
  .leaf 939807 2048 265013021 265013180 (by decide +kernel)
private theorem cell20 : Ranges 941855 943903 262253506 262253666 :=
  .leaf 941855 2048 262253506 262253666 (by decide +kernel)
private theorem cell21 : Ranges 943903 945951 240838227 240838376 :=
  .leaf 943903 2048 240838227 240838376 (by decide +kernel)
private theorem cell22 : Ranges 945951 947999 236496707 236496858 :=
  .leaf 945951 2048 236496707 236496858 (by decide +kernel)
private theorem cell23 : Ranges 947999 950047 247318644 247318799 :=
  .leaf 947999 2048 247318644 247318799 (by decide +kernel)
private theorem cell24 : Ranges 950047 952095 246366807 246366963 :=
  .leaf 950047 2048 246366807 246366963 (by decide +kernel)
private theorem cell25 : Ranges 952095 954143 245389943 245390103 :=
  .leaf 952095 2048 245389943 245390103 (by decide +kernel)
private theorem cell26 : Ranges 954143 956191 247725696 247725854 :=
  .leaf 954143 2048 247725696 247725854 (by decide +kernel)
private theorem cell27 : Ranges 956191 958239 220231831 220231972 :=
  .leaf 956191 2048 220231831 220231972 (by decide +kernel)
private theorem cell28 : Ranges 958239 960287 247427419 247427579 :=
  .leaf 958239 2048 247427419 247427579 (by decide +kernel)
private theorem cell29 : Ranges 960287 962335 256288721 256288891 :=
  .leaf 960287 2048 256288721 256288891 (by decide +kernel)
private theorem cell30 : Ranges 962335 964383 253641734 253641901 :=
  .leaf 962335 2048 253641734 253641901 (by decide +kernel)
private theorem cell31 : Ranges 964383 966431 242857681 242857838 :=
  .leaf 964383 2048 242857681 242857838 (by decide +kernel)
theorem curvGroup11 : Ranges 900895 966431 8262261538 8262266524 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
