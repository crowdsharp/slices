import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 638751 640799 509971316 509971463 :=
  .leaf 638751 2048 509971316 509971463 (by decide +kernel)
private theorem cell1 : Ranges 640799 642847 493160567 493160716 :=
  .leaf 640799 2048 493160567 493160716 (by decide +kernel)
private theorem cell2 : Ranges 642847 644895 559202914 559203076 :=
  .leaf 642847 2048 559202914 559203076 (by decide +kernel)
private theorem cell3 : Ranges 644895 646943 521671704 521671860 :=
  .leaf 644895 2048 521671704 521671860 (by decide +kernel)
private theorem cell4 : Ranges 646943 648991 532324742 532324903 :=
  .leaf 646943 2048 532324742 532324903 (by decide +kernel)
private theorem cell5 : Ranges 648991 651039 505500770 505500922 :=
  .leaf 648991 2048 505500770 505500922 (by decide +kernel)
private theorem cell6 : Ranges 651039 653087 536174262 536174425 :=
  .leaf 651039 2048 536174262 536174425 (by decide +kernel)
private theorem cell7 : Ranges 653087 655135 522993428 522993585 :=
  .leaf 653087 2048 522993428 522993585 (by decide +kernel)
private theorem cell8 : Ranges 655135 657183 483362840 483362988 :=
  .leaf 655135 2048 483362840 483362988 (by decide +kernel)
private theorem cell9 : Ranges 657183 659231 503766232 503766385 :=
  .leaf 657183 2048 503766232 503766385 (by decide +kernel)
private theorem cell10 : Ranges 659231 661279 540388465 540388631 :=
  .leaf 659231 2048 540388465 540388631 (by decide +kernel)
private theorem cell11 : Ranges 661279 663327 471758722 471758868 :=
  .leaf 661279 2048 471758722 471758868 (by decide +kernel)
private theorem cell12 : Ranges 663327 665375 534248011 534248176 :=
  .leaf 663327 2048 534248011 534248176 (by decide +kernel)
private theorem cell13 : Ranges 665375 667423 469699726 469699873 :=
  .leaf 665375 2048 469699726 469699873 (by decide +kernel)
private theorem cell14 : Ranges 667423 669471 470259325 470259471 :=
  .leaf 667423 2048 470259325 470259471 (by decide +kernel)
private theorem cell15 : Ranges 669471 671519 493219272 493219427 :=
  .leaf 669471 2048 493219272 493219427 (by decide +kernel)
private theorem cell16 : Ranges 671519 673567 512697729 512697892 :=
  .leaf 671519 2048 512697729 512697892 (by decide +kernel)
private theorem cell17 : Ranges 673567 675615 474964654 474964806 :=
  .leaf 673567 2048 474964654 474964806 (by decide +kernel)
private theorem cell18 : Ranges 675615 677663 456626923 456627069 :=
  .leaf 675615 2048 456626923 456627069 (by decide +kernel)
private theorem cell19 : Ranges 677663 679711 482206994 482207149 :=
  .leaf 677663 2048 482206994 482207149 (by decide +kernel)
private theorem cell20 : Ranges 679711 681759 504564530 504564692 :=
  .leaf 679711 2048 504564530 504564692 (by decide +kernel)
private theorem cell21 : Ranges 681759 683807 452156671 452156818 :=
  .leaf 681759 2048 452156671 452156818 (by decide +kernel)
private theorem cell22 : Ranges 683807 685855 480466912 480467069 :=
  .leaf 683807 2048 480466912 480467069 (by decide +kernel)
private theorem cell23 : Ranges 685855 687903 483888216 483888374 :=
  .leaf 685855 2048 483888216 483888374 (by decide +kernel)
private theorem cell24 : Ranges 687903 689951 469049639 469049794 :=
  .leaf 687903 2048 469049639 469049794 (by decide +kernel)
private theorem cell25 : Ranges 689951 691999 436133299 436133443 :=
  .leaf 689951 2048 436133299 436133443 (by decide +kernel)
private theorem cell26 : Ranges 691999 694047 460970588 460970742 :=
  .leaf 691999 2048 460970588 460970742 (by decide +kernel)
private theorem cell27 : Ranges 694047 696095 470443376 470443534 :=
  .leaf 694047 2048 470443376 470443534 (by decide +kernel)
private theorem cell28 : Ranges 696095 698143 455949682 455949836 :=
  .leaf 696095 2048 455949682 455949836 (by decide +kernel)
private theorem cell29 : Ranges 698143 700191 411997170 411997309 :=
  .leaf 698143 2048 411997170 411997309 (by decide +kernel)
private theorem cell30 : Ranges 700191 702239 445163873 445164024 :=
  .leaf 700191 2048 445163873 445164024 (by decide +kernel)
private theorem cell31 : Ranges 702239 704287 474996558 474996721 :=
  .leaf 702239 2048 474996558 474996721 (by decide +kernel)
theorem curvGroup7 : Ranges 638751 704287 15619979110 15619984041 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
