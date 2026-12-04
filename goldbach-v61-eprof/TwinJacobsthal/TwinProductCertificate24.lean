import TwinJacobsthal.TwinProductCertificate23

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_09300 :
    TwinProductBracket 1000000000000 9300 (660168851236,660168852383) := by
  have hc : twinRoundedRun 9200 100 (660168936166,660168937302)=(660168851236,660168852383) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 9200 100 (660168936166,660168937302) (twinProductBracket_09200)
  simpa only [hc] using h

theorem twinProductBracket_09400 :
    TwinProductBracket 1000000000000 9400 (660168768159,660168769317) := by
  have hc : twinRoundedRun 9300 100 (660168851236,660168852383)=(660168768159,660168769317) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 9300 100 (660168851236,660168852383) (twinProductBracket_09300)
  simpa only [hc] using h

theorem twinProductBracket_09500 :
    TwinProductBracket 1000000000000 9500 (660168657202,660168658375) := by
  have hc : twinRoundedRun 9400 100 (660168768159,660168769317)=(660168657202,660168658375) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 9400 100 (660168768159,660168769317) (twinProductBracket_09400)
  simpa only [hc] using h

theorem twinProductBracket_09600 :
    TwinProductBracket 1000000000000 9600 (660168606425,660168607605) := by
  have hc : twinRoundedRun 9500 100 (660168657202,660168658375)=(660168606425,660168607605) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 9500 100 (660168657202,660168658375) (twinProductBracket_09500)
  simpa only [hc] using h

end TwinJacobsthal
