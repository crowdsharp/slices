import TwinJacobsthal.TwinProductCertificate68

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_27300 :
    TwinProductBracket 1000000000000 27300 (660163978445,660163981430) := by
  have hc : twinRoundedRun 27200 100 (660163987332,660163990307)=(660163978445,660163981430) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 27200 100 (660163987332,660163990307) (twinProductBracket_27200)
  simpa only [hc] using h

theorem twinProductBracket_27400 :
    TwinProductBracket 1000000000000 27400 (660163974033,660163977023) := by
  have hc : twinRoundedRun 27300 100 (660163978445,660163981430)=(660163974033,660163977023) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 27300 100 (660163978445,660163981430) (twinProductBracket_27300)
  simpa only [hc] using h

theorem twinProductBracket_27500 :
    TwinProductBracket 1000000000000 27500 (660163965264,660163968264) := by
  have hc : twinRoundedRun 27400 100 (660163974033,660163977023)=(660163965264,660163968264) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 27400 100 (660163974033,660163977023) (twinProductBracket_27400)
  simpa only [hc] using h

theorem twinProductBracket_27600 :
    TwinProductBracket 1000000000000 27600 (660163958299,660163961307) := by
  have hc : twinRoundedRun 27500 100 (660163965264,660163968264)=(660163958299,660163961307) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 27500 100 (660163965264,660163968264) (twinProductBracket_27500)
  simpa only [hc] using h

end TwinJacobsthal
