import TwinJacobsthal.TwinProductCertificate26

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_10500 :
    TwinProductBracket 1000000000000 10500 (660167949909,660167951189) := by
  have hc : twinRoundedRun 10400 100 (660168010284,660168011554)=(660167949909,660167951189) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 10400 100 (660168010284,660168011554) (twinProductBracket_10400)
  simpa only [hc] using h

theorem twinProductBracket_10600 :
    TwinProductBracket 1000000000000 10600 (660167902429,660167903717) := by
  have hc : twinRoundedRun 10500 100 (660167949909,660167951189)=(660167902429,660167903717) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 10500 100 (660167949909,660167951189) (twinProductBracket_10500)
  simpa only [hc] using h

theorem twinProductBracket_10700 :
    TwinProductBracket 1000000000000 10700 (660167832492,660167833792) := by
  have hc : twinRoundedRun 10600 100 (660167902429,660167903717)=(660167832492,660167833792) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 10600 100 (660167902429,660167903717) (twinProductBracket_10600)
  simpa only [hc] using h

theorem twinProductBracket_10800 :
    TwinProductBracket 1000000000000 10800 (660167769621,660167770932) := by
  have hc : twinRoundedRun 10700 100 (660167832492,660167833792)=(660167769621,660167770932) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 10700 100 (660167832492,660167833792) (twinProductBracket_10700)
  simpa only [hc] using h

end TwinJacobsthal
