import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment492403 : Bracket 492403 (14533907463,14533942048) → Bracket 492928 (14531488531,14531523153) := by
  have hm : (compositeMask 492403 525 divisors)%2^525 = 0x1fffeffbfbfeffeffffbffefffffffffeffffbffbebbfffffeffaffeffffffffaffeffefbfebfebfffbffefffffeffeffffffeffeffffeeffffeefffffffeffbfbbe := by decide +kernel
  apply segment_sound_trim (width:=525) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment492928 : Bracket 492928 (14531488531,14531523153) → Bracket 492929 (14531488531,14531523153) := by
  have hm : (compositeMask 492928 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment492929 : Bracket 492929 (14531488531,14531523153) → Bracket 493953 (14526777319,14526812011) := by
  have hm : (compositeMask 492929 1024 divisors)%2^1024 = 0xfffafbffbffffeffffeefffbeffffffffeebbffefffefffffffbffeefeffafffeffffffffefffbfffbefffbfffffbbefbfffffeffbfbfffffffffeffffbeffbffefffffffbaefffffeffffbfffeffffeffeffbffaffffffefbffbffafbfefefffefeffbffbfbefbaffafffeffffffbfffefbfffbefeffefffffbffbfffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment493953 : Bracket 493953 (14526777319,14526812011) → Bracket 494977 (14521901261,14521936019) := by
  have hm : (compositeMask 493953 1024 divisors)%2^1024 = 0xffffbffffbefbfefffbbfffffefffffefbfffffffffbffefbffffebfefbefbfbbefffbefbfefbffffbbfbfffeefeffffbbffffbafffffbfffebffffeffffffbffffffaffffffefbffffbaffeffbeffefffbfefffffffbeffebfefbffefffffefffffbfffffbffffbeffefffffbefeffbefeffffbfeffefbffffffefffbefbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment494977 : Bracket 494977 (14521901261,14521936019) → Bracket 496001 (14516744045,14516778874) := by
  have hm : (compositeMask 494977 1024 divisors)%2^1024 = 0xffffbfefbfbefbfffbfbfffffbefffeffffffbffffebefffffafbbffeeffefaffffffffefbefffffbffbffffbfefeffaebffffebfffafbafffffffbfffbffffbffffffeefeffeeffefeffeffeffefbfebffbbefffbfffbeffeffefeffffffeffffeffbffbfffeffffeffaffbefffbeefffffffffbbfffffaeffffefffffffbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment496001 : Bracket 496001 (14516744045,14516778874) → Bracket 497025 (14512651433,14512686324) := by
  have hm : (compositeMask 496001 1024 divisors)%2^1024 = 0xfefbffaffffffffbffefffffffbeffeefaffefbffffefefffffeefffffeffffffbfffbffefffffbfbfffbeffefffffffffbffffeffffffbbffffffefffffffffbffbefbeefbffbefffbffbffffffbfffefffffffffbbeffffeffbefafbfffffbffffffaffffbfffefbfffffbffffffffbbffffffffffbeffbffbffbffffbffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment497025 : Bracket 497025 (14512651433,14512686324) → Bracket 498049 (14507985016,14508019981) := by
  have hm : (compositeMask 497025 1024 divisors)%2^1024 = 0xffffffffefffbeeffefefbeffffffefffffffbfffffeebfffbffbfbfffeffeffffffebffffffeefeffbfbfeffeffefbfbbfffffefffffffbeffbfbfffeefbffefffeffebeffbffbeffeffeffffffbefbffffefffffffffbffbfffbffefbefbfebfefeeffffbfffffffffeffffefbfffeffeeffffeebfffefffffeffffbbeffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment498049 : Bracket 498049 (14507985016,14508019981) → Bracket 499073 (14503504464,14503539496) := by
  have hm : (compositeMask 498049 1024 divisors)%2^1024 = 0xfbbfffffbefbefffffffeffeeffefffbfefbfbfffbfffffefffffafffffefffffffbffbbebffbeffeffbeffffffffffaffbfffffefbbffffffebffbfffbeffffefbfffffbafffffeefffffebefffffbffffffefaefbfffffbeffffbffbffffffefffffffbffafffffffbfffeffffffefffbbffffbfffffbfffaffefffeffefef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment499073 : Bracket 499073 (14503504464,14503539496) → Bracket 500097 (14498801937,14498837040) := by
  have hm : (compositeMask 499073 1024 divisors)%2^1024 = 0xfffbffeffefffeffeffffefffffffbeeffefffbfffbfffffbefffbbfffffeffffffffbfffefffbeffffffffbfbfeffefbfffebbfbeefaffeffeeffefffbeffbffffbffbfeffffffbbffbffeffafffffbffffbfffbffffbefbffffffaffefffffbeffeffffffbeffbffefffffeffffbffffefafffffafbfebeebfeffffbffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment500097 : Bracket 500097 (14498801937,14498837040) → Bracket 501121 (14493994834,14494030007) := by
  have hm : (compositeMask 500097 1024 divisors)%2^1024 = 0xffffbffeffeffffffffbefaffbeffefffffeffffeefbffeffaffaffffbbefeffefffffbfbffffebfffbffeffffffffeffefbbefffbefffefbfffffffffeffffffbfffbfbffbfffffffffbfbfefeffffbfebffbfffbffbffeeffffeeffffefbffffefeffeeffffbffbffffffefeffaebffffeffeffffaefbffeffffffffbebbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment501121 : Bracket 501121 (14493994834,14494030007) → Bracket 502145 (14489545729,14489580972) := by
  have hm : (compositeMask 501121 1024 divisors)%2^1024 = 0xefeffeffffffefbebfffbefffbbfffffeffeeffffffbbffefbfffbffffbffffeffffffbffffeffebeefffbfffffbfefffffffffbffbffbaffbfffffffbffffefffbefffefefffefffbffffffffffffbfbfefffffffbffbfffffbfbfefeffffbfffbfffffafffffeffffbffbfffbffefffffeefbefefbefbbffefffeffffbebfe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment502145 : Bracket 502145 (14489545729,14489580972) → Bracket 503169 (14485856515,14485891811) := by
  have hm : (compositeMask 502145 1024 divisors)%2^1024 = 0xffbffbfefbfbffffffffffefffffefffbffffefffbffffffeffefffffefffebffffffffbffffefffbeffeffbffbffffbeffafffffffffeffefffbbffbfffeffffbfbfebfffefffefbffffffffeefbfffffeffbebffbffffffffbfeffefeffefffefffffffffffffbfffeffffefffffefffebffbfeffffeffffffffeffbffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment503169 : Bracket 503169 (14485856515,14485891811) → Bracket 504193 (14481198168,14481233530) := by
  have hm : (compositeMask 503169 1024 divisors)%2^1024 = 0xfbefffffefafbbfffeffffbffffffeffefffbffffffefbfeffefbffefbbffbfbfebfffbfffffffbfeffefbfffffbebfffbffbffafbfffeffbfffffeffbffffffffffbfefbfffffaffaffbefffffffbffafbfffffffffeffffbffffffeffeffbfbfefbfffefaffeffbfbffbffffefffbeffbffffbfffefffebbffefbfefffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment504193 : Bracket 504193 (14481198168,14481233530) → Bracket 505217 (14476493658,14476529093) := by
  have hm : (compositeMask 504193 1024 divisors)%2^1024 = 0xeffefffbefffffaffffbfefbefbffefbfffefbeffafffebbffffffffafbfffbffefbbefeffffffefefffefbffeebffffffeeffffaffbffffbfffffffffbffffffffffbefbbefffffffbffaffbfbefffffffbfffbffffbaffffffffffbeffeefffffffffffffbffeffaffffbeeffefffbffbbfbfeffffefffffbfffffeffeffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment505217 : Bracket 505217 (14476493658,14476529093) → Bracket 506241 (14472200133,14472235629) := by
  have hm : (compositeMask 505217 1024 divisors)%2^1024 = 0xffffffeffeffffbfebfffffbfffbffbeffeffffbffbfffffbffffffffffffffffbfefeffefffffbfbffbffffffefbbffffffffffbbfbffffffeefffbbfffffffbfffafffebffffefbefffbbefffbefbeffffffefffbffffefffbfebfefeffeffeffbffbfffeffffaffbffffffebfeffffbffbebeffeffffbafffffffffefbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment506241 : Bracket 506241 (14472200133,14472235629) → Bracket 507265 (14467631161,14467666728) := by
  have hm : (compositeMask 506241 1024 divisors)%2^1024 = 0xfffffffffffeffffeefffffffbffaffaffffbeefbfffffafbffffeffffefffffffbeffbffffbffffeffeffffbfbbefbffeffeffffbeffffffeffefbfbfefffffffbffafffffffbfebbffffbfffbfffeffffeffbebfffeffbffbffeebfffffbeffbffbfffebfeffffffbefffffeffefffffefbbfbeebffffffffbfeffefbffbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
