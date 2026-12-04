import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment343249 : Bracket 343249 (15366663093,15366687792) → Bracket 344273 (15358797826,15358822603) := by
  have hm : (compositeMask 343249 1024 divisors)%2^1024 = 0xefbefafbefbfefeebfffeffeebbefeffffffffefbffffffbffffffefffbfffeeffffeffffffffbffbfbbeffffeffeefbffffffffffffffafbeeffebffbfffaffffffffffbfffefffffbffffbeffeffbfbbfffffeffafbbfffebffbbffaffeffffffefefffffffffffeffbffbfffebfebeffffffffeefbffeebbffefffffbefef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment344273 : Bracket 344273 (15358797826,15358822603) → Bracket 345297 (15352206480,15352231321) := by
  have hm : (compositeMask 344273 1024 divisors)%2^1024 = 0xffffffbfbbffffffebeffffffeffefffffffffbbefffffeffffefffffbffffbefffffafbfefffbfffefbafffeffffeefefffefbffeffbefffbffffebffbeefbfffffffbeefffffffbfffffeffaffbfffefffbfefeffbffbffbffffbfffffbffffffffffefffbbfffffefffffefbefffffffffffbfbfefbffffbeffffffebfffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment345297 : Bracket 345297 (15352206480,15352231321) → Bracket 346321 (15345104954,15345129865) := by
  have hm : (compositeMask 345297 1024 divisors)%2^1024 = 0xffefbfffffefffebffffffffbeffbefffbfffefffffbebefffefbffefbffbffffffbfbbfffffefffeffffbfffffefffefffbfffbfffebeffefffefffffffbefbfbffbfffeeffefeffbebbffffbeffeffbefffbffbbefffffffbebfffeefbffffbbffefffefbfffffbfbeffaffbffffbfffeffffffffbfffffffffffeffffbbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment346321 : Bracket 346321 (15345104954,15345129865) → Bracket 346328 (15345016336,15345041248) := by
  have hm : (compositeMask 346321 7 divisors)%2^7 = 0x7e := by decide +kernel
  apply segment_sound_trim (width:=7) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment346328 : Bracket 346328 (15345016336,15345041248) → Bracket 346329 (15345016336,15345041248) := by
  have hm : (compositeMask 346328 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment346329 : Bracket 346329 (15345016336,15345041248) → Bracket 347353 (15337231213,15337256195) := by
  have hm : (compositeMask 346329 1024 divisors)%2^1024 = 0xffeffeffeffffaffbffffffefbffbefbfffefeefffbeefbeffffaffafffffffbffffffafbafbfefefffffffbfffffffffaffffbbefffffffbffbffeefbfffeffffbffffffffefffffffbffbffbfffeffbffbffffffebfefaffbffbffffbeffeffffffebefbbffeffffffefffffffefffefbebeefeeffffaebfffeefeffeffefb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment347353 : Bracket 347353 (15337231213,15337256195) → Bracket 348377 (15330531388,15330556433) := by
  have hm : (compositeMask 347353 1024 divisors)%2^1024 = 0xffbffefffffffbfffbffffbfffeffbefbebfffeefeffffbfeffffbffeffffffffffffefffbefffffeffbffbffefbfefeebaffeffafbfffeefffffffbfbbffefffffeffffffefeffefffffbebffbffbfffaffeffbffffffffbffffbffffefeffeffffbbfbfffafffffbefffbeeffffefffffffffffbeffffffbfeffffffffffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment348377 : Bracket 348377 (15330531388,15330556433) → Bracket 349401 (15323238789,15323263907) := by
  have hm : (compositeMask 348377 1024 divisors)%2^1024 = 0xaffbebeeffefffbefbfffeffbffbfffffffffffefffffffbbfbffbbefbffffffffeffeffeffbeffebffffffbfbbfffffffbfffafffffffffeffefffbafbffffefbfffffffbffbefbfffbfffffffbfefbeffffbfbffffefffffffffbfeffffbefeffefffffffbbffbfbbefbffffbfffffffffbfffffaefbfbeebfebffbeffefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment349401 : Bracket 349401 (15323238789,15323263907) → Bracket 350425 (15316670891,15316696076) := by
  have hm : (compositeMask 349401 1024 divisors)%2^1024 = 0xbffbffffffeeffffffbbffffffffffffeffefffffefeffeffffbefffffbffbffffbffffeffffffbbffeebfffffffffffbeeffffffbffffefffbbffeffbebbfbefbbfffffffbffffefeefaffbeffefefbffffffbefffffeffefeffefffffffbbfffffeffffffffbffeffbffbffefffffeffbffbfbeffbefbfffffffffffbffafb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment350425 : Bracket 350425 (15316670891,15316696076) → Bracket 351449 (15308991391,15309016652) := by
  have hm : (compositeMask 350425 1024 divisors)%2^1024 = 0xffeffbffeffeefbfbffffebffbafffffffbfefeebfffeffaffffffefbefffffffffbffffefbfffeffefffffeffffafffebefbeefbfbffbffffefaffbfbfffbeffffffffffbfbbeffeffffbfbfffffffefbffefbffbbffffbeefaffbfbffbffffefffbeffffffefeefffffefbfffffaffeffffffeffffbffffffffffbefbbefaf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment351449 : Bracket 351449 (15308991391,15309016652) → Bracket 352473 (15301773326,15301798659) := by
  have hm : (compositeMask 351449 1024 divisors)%2^1024 = 0xffbbfffeffffaffafbbfffeffebeefefffefbfffefeffffffebbfffeffefeffefffefeffefffffffffffeffbffaffefffefeeffefefbffffefffbfffbffffbffbffffffaffbeffffffbfffffbbfbbfffeffffbfbeffffbeffbffafffebbffffbfffbfffffbefeffbffffffffffbffbfffffbffbffffeffefffbeffffbfeffeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment352473 : Bracket 352473 (15301773326,15301798659) → Bracket 353497 (15295098792,15295124190) := by
  have hm : (compositeMask 352473 1024 divisors)%2^1024 = 0xfefffebffbeffbffeffffbfeffefffffffbfffefeefeefffffefffffffbfffffeffffffffafffffbeffeffebfefffbeffffbfffeffeffeefbfffffeffbffffbfffefffffaffbfbffffebfffffbfffbffeffeefbffaeffffffffffbffeeffebffffffbffffbffffffefffffeefffbffbeffeffbffffffefbffffbffbfffeefaff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment353497 : Bracket 353497 (15295098792,15295124190) → Bracket 354521 (15287583095,15287608567) := by
  have hm : (compositeMask 353497 1024 divisors)%2^1024 = 0xffffffffffbfefaffbfbbfffeffffeffbfbeebfffefffefefbeefbefffffffbffaebbffffffffeffffffeffefbffefbbfffefffffefbfffeffffffbaefbfbeffbefffffffffbfffffbfefeefbffefbffbfebfffffffefffbefbfefffbeffbffffbfeffffffbffbffbeeffffeeffeffebeffbfbffffffffbfeffffffbbfffffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment354521 : Bracket 354521 (15287583095,15287608567) → Bracket 355545 (15280436834,15280462384) := by
  have hm : (compositeMask 354521 1024 divisors)%2^1024 = 0xeffeffaefbebfffbffffbefffefffbfefffffffffbfffaffffbbfbfefffbfeffffffffeffffffffffffbfffefffffbfffffffbffbfffaffbefbffeffbefeffafbbfffebfefffbbebfefeffffffffffbffffffaefefffffbfbeefffffffbfbffbfffbffbfbeffbfffffaffeffeffbefffbbfffffbfffffffbeffffffebffbefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment355545 : Bracket 355545 (15280436834,15280462384) → Bracket 356569 (15274086465,15274112076) := by
  have hm : (compositeMask 355545 1024 divisors)%2^1024 = 0xbaffefffefffffefefffffbffbffeefaffffffffffbffbffffffffbfffefbfffbffbffbfffffaffffbfffffbffffefffffebffffffaefefbfeffefefffefffffffffbfffbffffffffffffebfffbffaeffffeeffffbfffffbffefbefffffbfbffbfffbefffbfefffffffaeffffeffffbfeffffbfbfefffffeffffbfffebffbfef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment356569 : Bracket 356569 (15274086465,15274112076) → Bracket 357593 (15267928765,15267954440) := by
  have hm : (compositeMask 356569 1024 divisors)%2^1024 = 0xfbbffafbbfbfffffffefefbffffffeffffffffefbfefffffffeffeffffbeebffffffbfffffeffaffbfbffffebfeffffbffaffffbfefffffffbfbffffebbffffbbeffffffbfffbfffffffbfefeefeffbffbffeebfffffffefbfffefffffffffbfebfffbfffffffffeffeffefbffffffefefffffffbfffbfffffefffffffbffbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
