import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment228045 : Bracket 228045 (16402032735,16402049597) → Bracket 229069 (16389120101,16389137042) := by
  have hm : (compositeMask 228045 1024 divisors)%2^1024 = 0xfffffffeffbfffffbffefbffffebefffffefbfebfefffbaffeffbefbeffefffffffaeffffefffefbffeebfffefbffffffefffffffbfeffffafbfefefbeeffffbffffbfffaefafffffffbfefeefbfbfffbebfeffffffbfffffbeffeefbffffbbebfffefffffefbfffeffbffbfbafffeffffffffffbfbbffeffbeffffefffeffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment229069 : Bracket 229069 (16389120101,16389137042) → Bracket 230093 (16375847384,16375864409) := by
  have hm : (compositeMask 229069 1024 divisors)%2^1024 = 0xefeefffbbffbffffffefffbffffebfffaffeffaffffffffbefffffffffffebeeffffbefffbfffeefafbbebffbffbfefbfbbeffeffffffffffafbbffeffeffafbffffefeebfffeffbffbfbffbfffeffbfffffeffbffefbbeffffefffffbfbffffeffeffffffbfffbefeebfefffbeefffbfefeffbffeefffbefbbffffffeffefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment230093 : Bracket 230093 (16375847384,16375864409) → Bracket 231117 (16363637020,16363654123) := by
  have hm : (compositeMask 230093 1024 divisors)%2^1024 = 0xfebffffffbffbffeffeffbffafffebffffefeffbfffebeefffffffffbfffeffaffefffefbfbffbffffffbebbeffffbffeffbfffffeffbffffbfefbffffffffbffefffffffbaffbffbfffffffbefffffbfbbffeeffffbffffffffeebbffeffeeffebffbfffafbffbfefefffeffffbefbefeffbffefffffffffefbefffbeffbeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment231117 : Bracket 231117 (16363637020,16363654123) → Bracket 232141 (16352197265,16352214434) := by
  have hm : (compositeMask 231117 1024 divisors)%2^1024 = 0xffeffefefbffbfebefffffaffffffffefbbffffffffbefffbbffffbbfffefefffefbffbfffebffbaffeffbffffbffffffffffffffbfefefffffefffeffffbffbfffebbfbfeffffbfbbfbbffeeffffffbfeffebfffaffffbfebffbfefffffffbffbfbfebfffbfbeffffbeeffefaffffffeffffbfffffeffffffefffffffffbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment232141 : Bracket 232141 (16352197265,16352214434) → Bracket 233165 (16341939061,16341956290) := by
  have hm : (compositeMask 232141 1024 divisors)%2^1024 = 0xebfffafffffeefffffffbffafffffffffffeffffffffbfffffafffffeffffbffbeffbffefbfefefbfffffbbfbfefffffefffffebfefffffffaffbfffeffefbffffbfeffefffbfefbffffbbfffeffffffbfefffbffbffffffafbffbefffefaffffbfefffbbefffffeffffffbbffffffffffbfffffffffeffbfffebfffbfffefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment233165 : Bracket 233165 (16341939061,16341956290) → Bracket 233970 (16333684687,16333701969) := by
  have hm : (compositeMask 233165 805 divisors)%2^805 = 0xffffffebfffaefbffffffebfffeffbffeffffffffffffffeffffbffbbffffffeffffeebbffefbffffeffffeefeffbfbfffffffefafffffffffeffffeffefffffffffefffbaffbffffffffbffeefbeffebbfffffeefffbffbfffbffbfbfeffffeffffbfeff := by decide +kernel
  apply segment_sound_trim (width:=805) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment233970 : Bracket 233970 (16333684687,16333701969) → Bracket 233971 (16333684687,16333701969) := by
  have hm : (compositeMask 233970 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment233971 : Bracket 233971 (16333684687,16333701969) → Bracket 234995 (16321291016,16321308374) := by
  have hm : (compositeMask 233971 1024 divisors)%2^1024 = 0xfbfebfefaffefffefffbfefffbfffffbeffeefffbffffebeefeffbffbffffbeffbefbfbffffffeffbffefbfffffbfffbffeffafffefffffefaffafffeffeffffffbeebbfffffefffffffffffefffffbfffebfefeebfffffbefbfeffeffffefffffbefefbaefbffefbffbfefeffbfffefffbefffefffffefffbffffefffbfefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment234995 : Bracket 234995 (16321291016,16321308374) → Bracket 236019 (16311037058,16311054476) := by
  have hm : (compositeMask 234995 1024 divisors)%2^1024 = 0xbffffbfffeffefffefffffefeffffbfebffbefffffbffffffffaffffbaefffffffeefffffefffffeffffefbfebfffffffffbffefbfefffbfffefbffbbffeefbffffbbeffffffffefaffffffffffbffffffbffffbffbffffffaffffbfffbffffffebfeffffeffeffffbbeffeffffffffffbeffefefffffbffbefefffffffbaeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment236019 : Bracket 236019 (16311037058,16311054476) → Bracket 237043 (16300420886,16300438370) := by
  have hm : (compositeMask 236019 1024 divisors)%2^1024 = 0xfffffefeffffbfebfffffffefffffffbfbffbaffaffafffffffffffffbefffffeefafffffbffbfbeffbefaffffbffffefbffbffeffffbffffffffbfefffbffffefeffeefffffebeffbffbffffbffffefeffefbbffffffffefbbeffffffbbeffffffbffffffeffeffafffffffffefffbfefffbfffeeffffeffbfbeffbfffffffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment237043 : Bracket 237043 (16300420886,16300438370) → Bracket 238067 (16289856823,16289874372) := by
  have hm : (compositeMask 237043 1024 divisors)%2^1024 = 0xffffffebeffeffbfbbffffbaefefffffffbfffeffbfffefbfffebefffffffbffffffeffbffeefffbffbbfffffefbfebeffbfffffffffeffeffeffffffbfefefffefffffffffbffffeffffeffffffffffffffbfbffffefbffbfffeffeffefbffbffeefbefffbfffffbfffbffefffffefbfebbefefbffffffffffebfffaefffbfe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment238067 : Bracket 238067 (16289856823,16289874372) → Bracket 239091 (16277842848,16277860473) := by
  have hm : (compositeMask 238067 1024 divisors)%2^1024 = 0xefbffbfffbfffffeefbfffffefffffeffffbeeffffafffffbffeebfffefbffbbfbffffffbffbfbffffeffeffffaefffbeffeffbfbfffbfbfeffeffffffffeffffbfffffefffebfeffffeffffbbefeffeffefffefbffffbfffffbbebffffefeffbfbefffefffffefbffeffbfbeffbefbffffbfefeebeffbfffffffbeefbffafff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment239091 : Bracket 239091 (16277842848,16277860473) → Bracket 240115 (16266299060,16266316755) := by
  have hm : (compositeMask 239091 1024 divisors)%2^1024 = 0xbbfbffbfffbffeffaebfffffbeefefffffbffefbfefffbbffffffffbffefbfffbebeffefffffeeffffeeffffffbfffbeffffaffeffbfffefffffffbfbfeffefffbfefeffeffbffeefeefbffbffffbffffffbffffbfebefbffffffaeffffffbfefffbbfffffffbfefffbfeffefefbafffffffbffffefeeffffeffbfffefffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment240115 : Bracket 240115 (16266299060,16266316755) → Bracket 241139 (16255622539,16255640307) := by
  have hm : (compositeMask 240115 1024 divisors)%2^1024 = 0xffeffbfffffbffeffafbfebffbfefffbfffbffffffefefbfefffffffbffefbfebffbfefbffbffbfffefffbffffffbeffffeefbefeffefbfffffbfffeffffbfefefffefeffafffeffffeffffffffbfbeffeffefbffffffffbbffbfffffffffefeffffbafbffffefffffffeeffefeebfffffffffffbefbfffffbbfffeffefeffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment241139 : Bracket 241139 (16255622539,16255640307) → Bracket 242163 (16243518640,16243536483) := by
  have hm : (compositeMask 241139 1024 divisors)%2^1024 = 0xbffeffffbfeffffbfbfefffbfebfffffffffffbfffbffafbfeffeffefeffaffeeffffefbbefbffefffffefbeefffbfebfefffffffeffefffeffffeefeffeeffefeeffffffffebbfbffffefafffefbffffbafffffbffffbeffbffbffbfbffffffaffffffebfffefbbefbfbfeffeffffeffafbbffffbffffefffffefbfbffffffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment242163 : Bracket 242163 (16243518640,16243536483) → Bracket 243187 (16232945972,16232963881) := by
  have hm : (compositeMask 242163 1024 divisors)%2^1024 = 0xffffefbbfbffbfffaffbfbfefffbbfffffffffeffffeffeffbfffeffffffffffeeffefffffefffbeeffffffffffefbeffbfbfefbfffffefffebfffbfffffbfbbfffeffefefbbfbbffeffefffffffffeffffbffaffbfffefeeffefffbafbffffefbffefbfffbefffbffffffbffffbffffffefbffbbffefffeffffffbbfffffaff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
