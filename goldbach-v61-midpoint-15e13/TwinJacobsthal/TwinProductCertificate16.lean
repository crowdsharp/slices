import TwinJacobsthal.TwinProductCertificate15

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_06100 :
    TwinProductBracket 1000000000000 6100 (660173010311,660173011102) := by
  have hc : twinRoundedRun 6000 100 (660173226684,660173227463)=(660173010311,660173011102) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 6000 100 (660173226684,660173227463) (twinProductBracket_06000)
  simpa only [hc] using h

theorem twinProductBracket_06200 :
    TwinProductBracket 1000000000000 6200 (660172818085,660172818887) := by
  have hc : twinRoundedRun 6100 100 (660173010311,660173011102)=(660172818085,660172818887) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 6100 100 (660173010311,660173011102) (twinProductBracket_06100)
  simpa only [hc] using h

theorem twinProductBracket_06300 :
    TwinProductBracket 1000000000000 6300 (660172598293,660172599108) := by
  have hc : twinRoundedRun 6200 100 (660172818085,660172818887)=(660172598293,660172599108) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 6200 100 (660172818085,660172818887) (twinProductBracket_06200)
  simpa only [hc] using h

theorem twinProductBracket_06400 :
    TwinProductBracket 1000000000000 6400 (660172352551,660172353381) := by
  have hc : twinRoundedRun 6300 100 (660172598293,660172599108)=(660172352551,660172353381) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 6300 100 (660172598293,660172599108) (twinProductBracket_06300)
  simpa only [hc] using h

end TwinJacobsthal
