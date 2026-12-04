import TwinJacobsthal.TwinProductCertificate17

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_06900 :
    TwinProductBracket 1000000000000 6900 (660171565041,660171565924) := by
  have hc : twinRoundedRun 6800 100 (660171733945,660171734816)=(660171565041,660171565924) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 6800 100 (660171733945,660171734816) (twinProductBracket_06800)
  simpa only [hc] using h

theorem twinProductBracket_07000 :
    TwinProductBracket 1000000000000 7000 (660171387637,660171388533) := by
  have hc : twinRoundedRun 6900 100 (660171565041,660171565924)=(660171387637,660171388533) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 6900 100 (660171565041,660171565924) (twinProductBracket_06900)
  simpa only [hc] using h

theorem twinProductBracket_07100 :
    TwinProductBracket 1000000000000 7100 (660171267665,660171268570) := by
  have hc : twinRoundedRun 7000 100 (660171387637,660171388533)=(660171267665,660171268570) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 7000 100 (660171387637,660171388533) (twinProductBracket_07000)
  simpa only [hc] using h

theorem twinProductBracket_07200 :
    TwinProductBracket 1000000000000 7200 (660171138322,660171139237) := by
  have hc : twinRoundedRun 7100 100 (660171267665,660171268570)=(660171138322,660171139237) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 7100 100 (660171267665,660171268570) (twinProductBracket_07100)
  simpa only [hc] using h

end TwinJacobsthal
