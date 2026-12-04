import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment552607 : Bracket 552607 (14281244296,14281282832) → Bracket 553631 (14277113905,14277152503) := by
  have hm : (compositeMask 552607 1024 divisors)%2^1024 = 0xeffffefbfebeffbffbffbefffbffbbeffffffbfefefbfefefbfffbeffffffffffbeffeffffffffffbffffffebfffffbbffffbfffeefffbffbfeffffbffafffeffffeebbffffbeffbefefbfffffbffffefeffefffffffffffffbbffeffeefffffeffefbfbffbffbfffaefffffffbebfffefffffaeffffffbfffeffbffffffffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment553631 : Bracket 553631 (14277113905,14277152503) → Bracket 554476 (14273918869,14273957524) := by
  have hm : (compositeMask 553631 845 divisors)%2^845 = 0x1fefffbefffeffebfffffffefbffffffefffffffbffeefbfffffbeffffffbbfffffaffffbfefeefffffffbfbefbffffffaffbfffffeffffffffbefeffeffbfffebffffffbffaffffbbfffffbeffffbffbfffffefffffbffffbfebfefffbefffffeeffefbffeffffbefff := by decide +kernel
  apply segment_sound_trim (width:=845) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment554476 : Bracket 554476 (14273918869,14273957524) → Bracket 554477 (14273918869,14273957524) := by
  have hm : (compositeMask 554476 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment554477 : Bracket 554477 (14273918869,14273957524) → Bracket 555501 (14269958491,14269997209) := by
  have hm : (compositeMask 554477 1024 divisors)%2^1024 = 0xffbbfffffefffffbfffebffffffbfbffffeffeffefffffffbefefbfeffffeebffffffeffeffffffffffbfffffbfffffbfeffefbfbeeffffeffaffeffffffffffffefeffbfbfffffbbfffffbebbffffffffefbaeffeffffbefaffbffbfbefbfffbffffbbfbffffefefbffffebefbfffbffefffffeefffffffffbbfffffbffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment555501 : Bracket 555501 (14269958491,14269997209) → Bracket 556525 (14266468712,14266507489) := by
  have hm : (compositeMask 555501 1024 divisors)%2^1024 = 0xfbeffffffbbeffffbfffefffffffffbbfffffefffffbfbffbbefefffffeffbebbefeffbffeffbfbffffffeeffffbffffffffbffffbfefffffebfffbfbeffbefffbfffffffffbffeffeffbffffffffffffffbffeefffffebbfffffffffffffbeffffbbfffffffbfefbfbefbfefffffeffffffffffeefffffffeffffffffafffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment556525 : Bracket 556525 (14266468712,14266507489) → Bracket 557549 (14262217429,14262256275) := by
  have hm : (compositeMask 556525 1024 divisors)%2^1024 = 0xffeeffebffffffefbffffeffefbffffbffffffffffefafffffffbfefeffefbffffefeefeffffffffffffffeefffffffffbeffffffffffffffefbfffeffafffefefbeeffffbffbefffbfefffbbfbfffffffffbfbfffbebfefeffffbafbffbeefeffefbfeffefffbbffeffeebbfbffffffbffbffbffeebeffffbbefffbffffefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment557549 : Bracket 557549 (14262217429,14262256275) → Bracket 558573 (14258333361,14258372276) := by
  have hm : (compositeMask 557549 1024 divisors)%2^1024 = 0xffbffffebeefefffffafbffbeeffeffffffbbefeffeffffffffffffffbfffffbffbfffebfffffffebfeffffbffefbeffffbffbfffeffbfffefeeffffbfbfffbffefffffeffeffbffffbefffffffffffffbfffffbbfbffffffaeffffffbffffffaffeffbfffebffbaffaffefffffefffffbfbfffffbefffffbffffbfffefbfffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment558573 : Bracket 558573 (14258333361,14258372276) → Bracket 559597 (14254457584,14254496566) := by
  have hm : (compositeMask 558573 1024 divisors)%2^1024 = 0xfbfbefbfeffebeffefbfebffffffbffeffbfbffffffefffffeffffffebfefffbfffffbefffeffffeffffbfffbffbffaebfeffffbeffffefffffeffbfffffbeffefffbfffafffffffffffeeffffbeffffffbfefbfffeffffeffeffefbfffffffebfffffffebbeffeffeffffffbfeffffbffffbffffeffffbffeffffbffbffbbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment559597 : Bracket 559597 (14254457584,14254496566) → Bracket 560621 (14250080876,14250119932) := by
  have hm : (compositeMask 559597 1024 divisors)%2^1024 = 0xeffffeffffffffeffbfbffbffffffaffaffafbffbffbfeffffffbfffefffffffffeffefffffefbffaeffefffffffefbaefbefefbfffbffbebffbfeffefffbeefbffeefaffffffffbfbfefbeffffffbfffefbffffffbfffffefbeffffbeffffbfefeffbfffefbfbfffeefffffffbfbffffffefbfffbfbefbfffeffbebfffffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment560621 : Bracket 560621 (14250080876,14250119932) → Bracket 561645 (14246474786,14246513904) := by
  have hm : (compositeMask 560621 1024 divisors)%2^1024 = 0xfffffffffbfbfffffffffbebffffefeffffffffffffffefffffbffffbfeffffeffeefbfbffbbffffffefbffffffeffffffbffffefffffffbfbfefeffeffffffffffffefaefbfbbfffebefbffffffbfffffffffefeffffffebfefffffffeebbffeefbfffffeffbfffffbefffbffbbefefffeffffbfffeffefbffefffeffebfffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment561645 : Bracket 561645 (14246474786,14246513904) → Bracket 562669 (14242724964,14242764147) := by
  have hm : (compositeMask 561645 1024 divisors)%2^1024 = 0xfbffbfffebfefefbfffaffafffffffffeffffafffefefffeffffbffffbffbeefefbbffffffffeefaffeeffffefbeefbfbfebffbffffffbffffffefeffeffefffffbfffeffffffbffbfffffffffffbffffebffbfefffbfeffefffbbffbfbeffbffffffffffffffffbfeffffeffeffbffffbeffffffeffffeffbffffffffbfffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment562669 : Bracket 562669 (14242724964,14242764147) → Bracket 563693 (14238830438,14238869684) := by
  have hm : (compositeMask 562669 1024 divisors)%2^1024 = 0xfffffffbeffffffffbfffffbefbfffffeffbfbfffffffffaffefffffbfffebffffffaebfefffffeffffafbfffffbfffffffffbfffffbffefffffffbffffefffbffffffeeffffbffaefffbfffeeffffffbbebfffeffaffeffbfbefbbffefbffbffffefeeffffffbffffffeffbfffefffffefeffffbbefffbfffeffbfbbebfffee := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment563693 : Bracket 563693 (14238830438,14238869684) → Bracket 564717 (14234843697,14234883010) := by
  have hm : (compositeMask 563693 1024 divisors)%2^1024 = 0xeefafffffbfbbffeffbfffffeffbffeffffffffffffffeffbfffffefbfffffbbefeffeffffbfebeffbfffebbfbefffffffbfefbebffffffaffefbfffeebffffffefbfffeffbffefffefbfffffbefeffffffebfefefffffeefffbffbfffbfffffbffeefffffffeffbeffeffffbffefbfefeefffffffefffffffbbffffbfffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment564717 : Bracket 564717 (14234843697,14234883010) → Bracket 565741 (14230865399,14230904778) := by
  have hm : (compositeMask 564717 1024 divisors)%2^1024 = 0xfffbbfffffffffffffbeffbffefffffeffbefefbffbbfbeefffffffafbbfffefbffefbffbfeffebfffffffebbebfffeffffbeefffbfffbffefbfeffebffbeefffffffbfffefbefbfbffffffffbfffafffffffffeffefeffbfffffefffefefbbefffbffffefffbaffffbfffeffbffffffffffbffffffeefffbfffefffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment565741 : Bracket 565741 (14230865399,14230904778) → Bracket 566765 (14227146587,14227186029) := by
  have hm : (compositeMask 565741 1024 divisors)%2^1024 = 0xfbffffefffbaffbefeffeeffffbefffbefffeffffffffffffbbefafbafffeffffffffffffffffeffaefaffeeffffefbfffffffffbfffffbffbffffffffefffffffffebbffeffeffffbbeffeffeffffbfffffbeffeffeffffeffbfffffbffbffeffffbeffffffffefffebfebfffafffffbfffeffffffffeffffefbfffafffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment566765 : Bracket 566765 (14227146587,14227186029) → Bracket 567789 (14223736242,14223775742) := by
  have hm : (compositeMask 566765 1024 divisors)%2^1024 = 0xffbffbeffbffeffffbffffffefffefbebeeffffbfffffbefffffffeffffffffeebffffffbefbffffbfffaffbfffffffbeffefbeffbffffffffffbbfffffffffefffbefffffffffffefffffbebffffffffbffffefffbeefffffffbfbefffffbfffebffbffbfefbfbfffbfbffffffbfffffffbffffefbfffeffefffffffbfffffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
