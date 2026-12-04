import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 6274847 6276895 6468975 6469105 :=
  .leaf 6274847 2048 6468975 6469105 (by decide +kernel)
private theorem cell1 : Ranges 6276895 6278943 6266038 6266164 :=
  .leaf 6276895 2048 6266038 6266164 (by decide +kernel)
private theorem cell2 : Ranges 6278943 6280991 6858564 6858702 :=
  .leaf 6278943 2048 6858564 6858702 (by decide +kernel)
private theorem cell3 : Ranges 6280991 6283039 7053232 7053374 :=
  .leaf 6280991 2048 7053232 7053374 (by decide +kernel)
private theorem cell4 : Ranges 6283039 6285087 6751068 6751204 :=
  .leaf 6283039 2048 6751068 6751204 (by decide +kernel)
private theorem cell5 : Ranges 6285087 6287135 6350029 6350157 :=
  .leaf 6285087 2048 6350029 6350157 (by decide +kernel)
private theorem cell6 : Ranges 6287135 6289183 6792420 6792557 :=
  .leaf 6287135 2048 6792420 6792557 (by decide +kernel)
private theorem cell7 : Ranges 6289183 6291231 6193565 6193690 :=
  .leaf 6289183 2048 6193565 6193690 (by decide +kernel)
private theorem cell8 : Ranges 6291231 6293279 6388015 6388144 :=
  .leaf 6291231 2048 6388015 6388144 (by decide +kernel)
private theorem cell9 : Ranges 6293279 6295327 7027270 7027412 :=
  .leaf 6293279 2048 7027270 7027412 (by decide +kernel)
private theorem cell10 : Ranges 6295327 6297375 6775784 6775921 :=
  .leaf 6295327 2048 6775784 6775921 (by decide +kernel)
private theorem cell11 : Ranges 6297375 6299423 6870605 6870744 :=
  .leaf 6297375 2048 6870605 6870744 (by decide +kernel)
private theorem cell12 : Ranges 6299423 6301471 6718187 6718323 :=
  .leaf 6299423 2048 6718187 6718323 (by decide +kernel)
private theorem cell13 : Ranges 6301471 6303519 7109039 7109183 :=
  .leaf 6301471 2048 7109039 7109183 (by decide +kernel)
private theorem cell14 : Ranges 6303519 6305567 6611282 6611416 :=
  .leaf 6303519 2048 6611282 6611416 (by decide +kernel)
private theorem cell15 : Ranges 6305567 6307615 6311446 6311574 :=
  .leaf 6305567 2048 6311446 6311574 (by decide +kernel)
private theorem cell16 : Ranges 6307615 6309663 5913333 5913453 :=
  .leaf 6307615 2048 5913333 5913453 (by decide +kernel)
private theorem cell17 : Ranges 6309663 6311711 6747044 6747181 :=
  .leaf 6309663 2048 6747044 6747181 (by decide +kernel)
private theorem cell18 : Ranges 6311711 6313759 5856901 5857020 :=
  .leaf 6311711 2048 5856901 5857020 (by decide +kernel)
private theorem cell19 : Ranges 6313759 6315807 6295920 6296048 :=
  .leaf 6313759 2048 6295920 6296048 (by decide +kernel)
private theorem cell20 : Ranges 6315807 6317855 6636420 6636555 :=
  .leaf 6315807 2048 6636420 6636555 (by decide +kernel)
private theorem cell21 : Ranges 6317855 6319903 6583236 6583370 :=
  .leaf 6317855 2048 6583236 6583370 (by decide +kernel)
private theorem cell22 : Ranges 6319903 6321951 6530175 6530308 :=
  .leaf 6319903 2048 6530175 6530308 (by decide +kernel)
private theorem cell23 : Ranges 6321951 6323999 6427946 6428077 :=
  .leaf 6321951 2048 6427946 6428077 (by decide +kernel)
private theorem cell24 : Ranges 6323999 6326047 6473237 6473369 :=
  .leaf 6323999 2048 6473237 6473369 (by decide +kernel)
private theorem cell25 : Ranges 6326047 6328095 6763342 6763480 :=
  .leaf 6326047 2048 6763342 6763480 (by decide +kernel)
private theorem cell26 : Ranges 6328095 6330143 6514226 6514359 :=
  .leaf 6328095 2048 6514226 6514359 (by decide +kernel)
private theorem cell27 : Ranges 6330143 6332191 6461540 6461672 :=
  .leaf 6330143 2048 6461540 6461672 (by decide +kernel)
private theorem cell28 : Ranges 6332191 6334239 5870617 5870737 :=
  .leaf 6332191 2048 5870617 5870737 (by decide +kernel)
private theorem cell29 : Ranges 6334239 6336287 6698020 6698157 :=
  .leaf 6334239 2048 6698020 6698157 (by decide +kernel)
private theorem cell30 : Ranges 6336287 6338335 6596228 6596363 :=
  .leaf 6336287 2048 6596228 6596363 (by decide +kernel)
private theorem cell31 : Ranges 6338335 6340383 5664575 5664691 :=
  .leaf 6338335 2048 5664575 5664691 (by decide +kernel)
theorem curvGroup93 : Ranges 6274847 6340383 208578279 208582510 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
