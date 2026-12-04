import TwinJacobsthal.TwinProductRounding

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_00100 :
    TwinProductBracket 1000000000000 100 (661377084537,661377084558) := by
  have hc : twinRoundedRun 0 100 (1000000000000,1000000000000)=(661377084537,661377084558) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 0 100 (1000000000000,1000000000000) (twinProductBracket_initial 1000000000000)
  simpa only [hc] using h

theorem twinProductBracket_00200 :
    TwinProductBracket 1000000000000 200 (660658216870,660658216912) := by
  have hc : twinRoundedRun 100 100 (661377084537,661377084558)=(660658216870,660658216912) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 100 100 (661377084537,661377084558) (twinProductBracket_00100)
  simpa only [hc] using h

theorem twinProductBracket_00300 :
    TwinProductBracket 1000000000000 300 (660487108147,660487108205) := by
  have hc : twinRoundedRun 200 100 (660658216870,660658216912)=(660487108147,660487108205) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 200 100 (660658216870,660658216912) (twinProductBracket_00200)
  simpa only [hc] using h

theorem twinProductBracket_00400 :
    TwinProductBracket 1000000000000 400 (660398965442,660398965516) := by
  have hc : twinRoundedRun 300 100 (660487108147,660487108205)=(660398965442,660398965516) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 300 100 (660487108147,660487108205) (twinProductBracket_00300)
  simpa only [hc] using h

end TwinJacobsthal
