import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment476019 : Bracket 476019 (14608424437,14608457962) → Bracket 477043 (14603581507,14603615099) := by
  have hm : (compositeMask 476019 1024 divisors)%2^1024 = 0xffeffebafffffbfbbfffffffffffbfbfeffffeeffffbeffebfffeffffffeffffefffffefbfefbfffefbffbfffebffffeffefefbffffefeefeefeffffffffffffffefbeffffffebfefffffffffbeeffefbffffbffbeffeefffffffbfffeffffefffffffbefbbffeffffffffefffefffffefbfffffeefbffafbffffeffffaffaef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment477043 : Bracket 477043 (14603581507,14603615099) → Bracket 478067 (14599484559,14599518205) := by
  have hm : (compositeMask 477043 1024 divisors)%2^1024 = 0xefffffefffffffffbfefffbbfffffefbffffffbffeffffbfffefbfefefffebfebffbefffffaffffffefeefbffffffffffbeffffffffbffeeffffffbfffbefffbaffefffefbefffbffffffbfbffffefffffffbfffffefffffaffffbffbffbbffffbfffbfffefffffffbfbffbffffffffffefffbfffefffffffffefffbbfffffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment478067 : Bracket 478067 (14599484559,14599518205) → Bracket 479091 (14594177394,14594211115) := by
  have hm : (compositeMask 478067 1024 divisors)%2^1024 = 0xffbfffffffffbffaefffffefefffffeeffffefbeefffbffbbfffefeffbfbfeffefeffaffbffeffffbefffefaffafffefffbfffeffffffefffbeefffffefffbfefafffffffffefefffffffbfebffffefaffbfbefbbefeefefffffffffefeeffffbfffffffffffaffefbfebffffffbefeffbfffebffbfffeffbfffeffeffeffffa := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment479091 : Bracket 479091 (14594177394,14594211115) → Bracket 480115 (14589309715,14589343505) := by
  have hm : (compositeMask 479091 1024 divisors)%2^1024 = 0xbefbfeffffeffaffaeffffeebbfffffffffefffbaffefffffffbeffeffaffffbffffefbffbfbfffbffefbeffbfbbfffffffffffbffffffffffffffeffbefffffefbffbffbfbfffeffbffffbbffbfbfffbffbffffbfebfefffffffeffbefffbffffffeffbfbfeffeffffeeffffeefeffbffbfbfebffffffffbeffbeffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment480115 : Bracket 480115 (14589309715,14589343505) → Bracket 481139 (14584636044,14584669898) := by
  have hm : (compositeMask 480115 1024 divisors)%2^1024 = 0xfbfefffbffbbefffbefffefefffffbffbebffbfeffefeffffbbfbfefefffffffbffffffbffeffefffffefffefffbffbffbffbeffffbefffffffffffbffeffffffffffffffeefffbeffbffbfbefbbfbeeffffffffebfebffffefeffbfffefeefbeffffbebffbffbfffeffefffffffffffffffffffbeffffffffaffbffeffbffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment481139 : Bracket 481139 (14584636044,14584669898) → Bracket 482163 (14580033910,14580067833) := by
  have hm : (compositeMask 481139 1024 divisors)%2^1024 = 0xfffffffffefbfffafbffffeffffeffefbbfbbffffbfffffffefffffefffffffbfffffeeffefbffaefbfffffbefbffeffffbfffafffffffbffffebbffbfbefffeffefbffefffffffbffbefffffbfffeffffbffbffbffffbffffefffbfffbfbffffefefbfeffffeffffffffeebbfffffffffffbfffeffffeefeffffbbefffbbefb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment482163 : Bracket 482163 (14580033910,14580067833) → Bracket 483187 (14575201257,14575235252) := by
  have hm : (compositeMask 482163 1024 divisors)%2^1024 = 0xfeffeefffffeffefffffffbfffffeffbffffffefffbffffffffffefffbfefbfffffbfffebfffffbfebfffffbfefefffefffbfffbefefbfeffeffebeeffffaeffffeeffffbfbefbfffffbbfffffbffffffeffefefbafbfffeffffffffffbbffeffbefafbefffeffefeefffffefffbffffffbfffeffffeffaefffbfefffbfeffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment483187 : Bracket 483187 (14575201257,14575235252) → Bracket 484211 (14570200031,14570234098) := by
  have hm : (compositeMask 483187 1024 divisors)%2^1024 = 0xefbfbffbfeffffafffffbefbeffffeffeffefbfffffbfefeffffffeffffeffffbfffbfbffffefffffefffbeffbffeffafffebffffefffbefbbeffffbefeffbffbfffffefffffbefffbfefeffffffffbffefbeffbfffeffffeefeffbffefffffeffbfffffaffbfbffbfeffffeffbffefbffffffbfbffffffeefefbbfbfebfffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment484211 : Bracket 484211 (14570200031,14570234098) → Bracket 485235 (14566292871,14566326995) := by
  have hm : (compositeMask 484211 1024 divisors)%2^1024 = 0xffffffafbffffffeefbfffffbefeffbffbffffbfffeefbffbffbfbffffeffeffffffffefffffeffffffffffffffefffbfffffbfffffffffeffbfbeffeffffbefffffeffefffffffffffeeffffbfbaffbffffbfffffffeffefffffffffbaffffffebfefefffffbefffbfffffbbfbffffeffefffffebfffefffffefffefffbffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment485235 : Bracket 485235 (14566292871,14566326995) → Bracket 486259 (14562395269,14562429450) := by
  have hm : (compositeMask 485235 1024 divisors)%2^1024 = 0xffefffffebfffeffbffafffefffffefbffefffeffeffffeffbfbfebbffefffffffbfffbfffeffffbfffefffbfefbffffffffffffffaefeffffffffffbfffffbffffebffbfffbffbfffefffbfefffffffffbeffbeffffefffffefffffeffbffbfffefffffffeffbffefbefffffbeffefeffeeffffffffefffffffffffefffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment486259 : Bracket 486259 (14562395269,14562429450) → Bracket 487283 (14557489467,14557523717) := by
  have hm : (compositeMask 486259 1024 divisors)%2^1024 = 0xfffffbffeffffffefafffffeefbffffffffffbffffeffefbffefbfffbebffffffbfbefffefffbefffffaefffbefffefffffffffbffffffefbffbbffffbfffbffaffbffffffffbfbfffbffeebeefffbfebbffffbfffbffbefffbfeffffeffefffebeffeffbfffffffbeffbfffffeffbebfebffffffbfbfebeffbefffbffbfffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment487283 : Bracket 487283 (14557489467,14557523717) → Bracket 488307 (14552476586,14552510912) := by
  have hm : (compositeMask 487283 1024 divisors)%2^1024 = 0xefffefffffebffbfefaeffffaefbfffffeffbfbbefffffeffffffffffffbffbefffffffbfebefbfffefbffffffeffbffffffffbebfffbffffffeffebfefeffffbbefffbffbfffbfbeffbfbeffeffbfffffbebffbffffffeebffbffffffbffffffffffffeffffbfbbebefbfeffffaeffffffbeefbfffefffbffffffffbeeffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment488307 : Bracket 488307 (14552476586,14552510912) → Bracket 489331 (14547654145,14547688540) := by
  have hm : (compositeMask 488307 1024 divisors)%2^1024 = 0xbffffffefffeffffefbfffafffffbffffbeffeffffbbfffffbefffbbfbfffffffffbfbfefffffefeffbfbffbffffeffeffffffbffbffbbffeffffbffffffbefbfffffbeffeffffeffbefffbefbeffbffaffffffffeffafbeffbefefffffffbeffffffeffffffbfefffffffbffeffffbffffebfefaffffbffffffbefefbbfbbeb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment489331 : Bracket 489331 (14547654145,14547688540) → Bracket 490355 (14542784323,14542818787) := by
  have hm : (compositeMask 489331 1024 divisors)%2^1024 = 0xfffeffffffbbfffffefbeeffffafbfffefffefbfffefffbfefefffffffbbefefbfffffffffbfffffaffefffebffbffbfffafffebffffffaffbffefffebfffeefffbfefbffeefafffffffbfffeffbfffffffffebfebbffefbffffeffffbfffffffffefffbaffeffbffffffffbefefffffbfbfefeeffffaffffbffffefbfffefbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment490355 : Bracket 490355 (14542784323,14542818787) → Bracket 491379 (14538044989,14538079517) := by
  have hm : (compositeMask 490355 1024 divisors)%2^1024 = 0xbefffbbffafbaffffffebfffefbffbfefffffffefbffbffffffeefeffbffbfbffffffffffebffffeffffaffffffffeffafffffaffbebffbfefbfbffffefffbfffeffbffbfbffffffffffeffebffffffbfbffffffffbfffffffebfffeffeefeffffffeffebaffeffbebbfffeffffefbffbfffeefbfffffffbbfffffbfffffefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment491379 : Bracket 491379 (14538044989,14538079517) → Bracket 492403 (14533907463,14533942048) := by
  have hm : (compositeMask 491379 1024 divisors)%2^1024 = 0xfbfbffbfffffffffffffeffffefbffbfffffbafffffeffffffffffffffffffffffffffffbfeffffefbfefafbeffffbffbbefffffefbfbfffeffffffefffffeffffffbeffbefffbbffefffffbfbeffbfffffeffbeffeffefffffffbfbfffaffefbefffeffffaffbfffffffffebeefffffebbfbefffffbfffffffbefbfffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
