import TwinJacobsthal.TwinProductCertificate79

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem twinProductBracket_31700 :
    TwinProductBracket 1000000000000 31700 (660163657919,660163661324) := by
  have hc : twinRoundedRun 31600 100 (660163664516,660163667911)=(660163657919,660163661324) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 31600 100 (660163664516,660163667911) (twinProductBracket_31600)
  simpa only [hc] using h

theorem twinProductBracket_31800 :
    TwinProductBracket 1000000000000 31800 (660163651365,660163654780) := by
  have hc : twinRoundedRun 31700 100 (660163657919,660163661324)=(660163651365,660163654780) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 31700 100 (660163657919,660163661324) (twinProductBracket_31700)
  simpa only [hc] using h

theorem twinProductBracket_31900 :
    TwinProductBracket 1000000000000 31900 (660163646809,660163650231) := by
  have hc : twinRoundedRun 31800 100 (660163651365,660163654780)=(660163646809,660163650231) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 31800 100 (660163651365,660163654780) (twinProductBracket_31800)
  simpa only [hc] using h

theorem twinProductBracket_32000 :
    TwinProductBracket 1000000000000 32000 (660163642928,660163646356) := by
  have hc : twinRoundedRun 31900 100 (660163646809,660163650231)=(660163642928,660163646356) := by decide +kernel
  have h := twinRoundedRun_sound 1000000000000 31900 100 (660163646809,660163650231) (twinProductBracket_31900)
  simpa only [hc] using h

end TwinJacobsthal
