import TwinJacobsthal.TwinProductCertificate14

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_05700 :
    TwinProductBracket 1000000000000 5700 (660173866644,660173867390) := by
  have hc : twinRoundedRun 5600 100 (660174114154,660174114888)=(660173866644,660173867390) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 5600 100 (660174114154,660174114888) (twinProductBracket_05600)
  simpa only [hc] using h

theorem twinProductBracket_05800 :
    TwinProductBracket 1000000000000 5800 (660173666543,660173667299) := by
  have hc : twinRoundedRun 5700 100 (660173866644,660173867390)=(660173666543,660173667299) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 5700 100 (660173866644,660173867390) (twinProductBracket_05700)
  simpa only [hc] using h

theorem twinProductBracket_05900 :
    TwinProductBracket 1000000000000 5900 (660173357508,660173358280) := by
  have hc : twinRoundedRun 5800 100 (660173666543,660173667299)=(660173357508,660173358280) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 5800 100 (660173666543,660173667299) (twinProductBracket_05800)
  simpa only [hc] using h

theorem twinProductBracket_06000 :
    TwinProductBracket 1000000000000 6000 (660173226684,660173227463) := by
  have hc : twinRoundedRun 5900 100 (660173357508,660173358280)=(660173226684,660173227463) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 5900 100 (660173357508,660173358280) (twinProductBracket_05900)
  simpa only [hc] using h

end TwinJacobsthal
