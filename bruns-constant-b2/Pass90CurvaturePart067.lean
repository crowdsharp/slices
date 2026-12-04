import Pass90CurvatureCore

namespace TwinBrunSieve.Certificate90Curve
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
private theorem cell0 : Ranges 4570911 4572959 10260693 10260807 :=
  .leaf 4570911 2048 10260693 10260807 (by decide +kernel)
private theorem cell1 : Ranges 4572959 4575007 12230656 12230793 :=
  .leaf 4572959 2048 12230656 12230793 (by decide +kernel)
private theorem cell2 : Ranges 4575007 4577055 12220563 12220699 :=
  .leaf 4575007 2048 12220563 12220699 (by decide +kernel)
private theorem cell3 : Ranges 4577055 4579103 12748942 12749084 :=
  .leaf 4577055 2048 12748942 12749084 (by decide +kernel)
private theorem cell4 : Ranges 4579103 4581151 11841224 11841356 :=
  .leaf 4579103 2048 11841224 11841356 (by decide +kernel)
private theorem cell5 : Ranges 4581151 4583199 11562518 11562647 :=
  .leaf 4581151 2048 11562518 11562647 (by decide +kernel)
private theorem cell6 : Ranges 4583199 4585247 12269642 12269781 :=
  .leaf 4583199 2048 12269642 12269781 (by decide +kernel)
private theorem cell7 : Ranges 4585247 4587295 11901141 11901275 :=
  .leaf 4585247 2048 11901141 11901275 (by decide +kernel)
private theorem cell8 : Ranges 4587295 4589343 11354826 11354953 :=
  .leaf 4587295 2048 11354826 11354953 (by decide +kernel)
private theorem cell9 : Ranges 4589343 4591391 12327860 12327998 :=
  .leaf 4589343 2048 12327860 12327998 (by decide +kernel)
private theorem cell10 : Ranges 4591391 4593439 12674771 12674913 :=
  .leaf 4591391 2048 12674771 12674913 (by decide +kernel)
private theorem cell11 : Ranges 4593439 4595487 11772413 11772545 :=
  .leaf 4593439 2048 11772413 11772545 (by decide +kernel)
private theorem cell12 : Ranges 4595487 4597535 12119031 12119168 :=
  .leaf 4595487 2048 12119031 12119168 (by decide +kernel)
private theorem cell13 : Ranges 4597535 4599583 10951617 10951741 :=
  .leaf 4597535 2048 10951617 10951741 (by decide +kernel)
private theorem cell14 : Ranges 4599583 4601631 11743086 11743218 :=
  .leaf 4599583 2048 11743086 11743218 (by decide +kernel)
private theorem cell15 : Ranges 4601631 4603679 11644301 11644433 :=
  .leaf 4601631 2048 11644301 11644433 (by decide +kernel)
private theorem cell16 : Ranges 4603679 4605727 12433894 12434035 :=
  .leaf 4603679 2048 12433894 12434035 (by decide +kernel)
private theorem cell17 : Ranges 4605727 4607775 11713360 11713494 :=
  .leaf 4605727 2048 11713360 11713494 (by decide +kernel)
private theorem cell18 : Ranges 4607775 4609823 13122566 13122715 :=
  .leaf 4607775 2048 13122566 13122715 (by decide +kernel)
private theorem cell19 : Ranges 4609823 4611871 11694072 11694206 :=
  .leaf 4609823 2048 11694072 11694206 (by decide +kernel)
private theorem cell20 : Ranges 4611871 4613919 12038701 12038837 :=
  .leaf 4611871 2048 12038701 12038837 (by decide +kernel)
private theorem cell21 : Ranges 4613919 4615967 10259920 10260036 :=
  .leaf 4613919 2048 10259920 10260036 (by decide +kernel)
private theorem cell22 : Ranges 4615967 4618015 11930352 11930488 :=
  .leaf 4615967 2048 11930352 11930488 (by decide +kernel)
private theorem cell23 : Ranges 4618015 4620063 12803723 12803870 :=
  .leaf 4618015 2048 12803723 12803870 (by decide +kernel)
private theorem cell24 : Ranges 4620063 4622111 11293215 11293343 :=
  .leaf 4620063 2048 11293215 11293343 (by decide +kernel)
private theorem cell25 : Ranges 4622111 4624159 11724150 11724283 :=
  .leaf 4622111 2048 11724150 11724283 (by decide +kernel)
private theorem cell26 : Ranges 4624159 4626207 12243288 12243427 :=
  .leaf 4624159 2048 12243288 12243427 (by decide +kernel)
private theorem cell27 : Ranges 4626207 4628255 10385193 10385311 :=
  .leaf 4626207 2048 10385193 10385311 (by decide +kernel)
private theorem cell28 : Ranges 4628255 4630303 12750517 12750662 :=
  .leaf 4628255 2048 12750517 12750662 (by decide +kernel)
private theorem cell29 : Ranges 4630303 4632351 11422099 11422229 :=
  .leaf 4630303 2048 11422099 11422229 (by decide +kernel)
private theorem cell30 : Ranges 4632351 4634399 11675662 11675795 :=
  .leaf 4632351 2048 11675662 11675795 (by decide +kernel)
private theorem cell31 : Ranges 4634399 4636447 11403121 11403251 :=
  .leaf 4634399 2048 11403121 11403251 (by decide +kernel)
theorem curvGroup67 : Ranges 4570911 4636447 378517117 378521393 :=
  (.join (.join (.join (.join (.join cell0 cell1) (.join cell2 cell3)) (.join (.join cell4 cell5) (.join cell6 cell7))) (.join (.join (.join cell8 cell9) (.join cell10 cell11)) (.join (.join cell12 cell13) (.join cell14 cell15)))) (.join (.join (.join (.join cell16 cell17) (.join cell18 cell19)) (.join (.join cell20 cell21) (.join cell22 cell23))) (.join (.join (.join cell24 cell25) (.join cell26 cell27)) (.join (.join cell28 cell29) (.join cell30 cell31)))))
end TwinBrunSieve.Certificate90Curve
