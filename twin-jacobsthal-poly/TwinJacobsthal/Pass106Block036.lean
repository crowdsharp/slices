import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment736819 : Bracket 736819 (13679805906,13679856292) → Bracket 737843 (13676800565,13676851023) := by
  have hm : (compositeMask 736819 1024 divisors)%2^1024 = 0xfffffeffbfbbfffffbefffbeffffbfebffffffeeffffefbfffbffbffbfffffaffffbeeffffffbafffffafbbffeefffffffffffefeffaffffffffffffffaffeffeffffbfffaefafffeffeffffffffffeeffffeeffffeffefffebfefefffffbefffffefbefafffffbfffffbefffbffbfefffbfefbfffefffbfffeeffffeeffffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment737843 : Bracket 737843 (13676800565,13676851023) → Bracket 738867 (13674133411,13674183931) := by
  have hm : (compositeMask 737843 1024 divisors)%2^1024 = 0xeffeefeffefffefffbeffbfffffbffefffffbfbefffffffbfffffffeffffeffffffffbebfffffffefefffefffbfeffeffffbffbffefffffbfffebfefeefbfffffbfbffffebbffbffffffffefffefffffefbefffbfffffbfeffefffffffbffafffffeffeffffbfefffbfffeffeffffbffbfffffffffafbfffffbfefffbffbbffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment738867 : Bracket 738867 (13674133411,13674183931) → Bracket 739891 (13671026635,13671077229) := by
  have hm : (compositeMask 738867 1024 divisors)%2^1024 = 0xfffffffafbeffffbfffbffeffeffbeffefeffffffefffffefbffffffffffbffbaffbfffebffffeffffffbbfffffeffaefffbfffffbefffffefbfffffffebaffefbbeffefffbeeffffeebfffeffbffffbffbfffffbfffaffeeffefeffbfffffffbbefeeffeffffbfbfeffffeefbfffefffbffbfffbfbfffbffeebffffffbffbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment739891 : Bracket 739891 (13671026635,13671077229) → Bracket 740915 (13668478718,13668529365) := by
  have hm : (compositeMask 739891 1024 divisors)%2^1024 = 0xffefbaffffffffffbfffffffffffbffffffffffffbffbffffbaffffbefbfeffefafffffffffffeefeffbffffbffbfffbefbfbffffffefbbffbfffffffbeffffffffefffeffefefffffbebfffefffefeffffffffffbfeffffffffebfffeffbfbfebfffefffffeffeffffffefbffbfffebfeffffffffffaffbefeffefffffbffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment740915 : Bracket 740915 (13668478718,13668529365) → Bracket 741939 (13665713618,13665764332) := by
  have hm : (compositeMask 740915 1024 divisors)%2^1024 = 0xffbfffbffffffefbfbfebfefffbeffffbefffefbffffffffffffffbffbfffefeebfefbffffbfffffffffefbfffffbefffefbfffffffbfffaffefbaffbfffffeffffbbfbffffffbfffffeebbffffffffffffefffffffbffffbaffffffffbefffffeffffffbeefaffffbffffebeffbfbfeffeffffeefbffbffffbfffeffefffeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment741939 : Bracket 741939 (13665713618,13665764332) → Bracket 742963 (13663063280,13663114055) := by
  have hm : (compositeMask 741939 1024 divisors)%2^1024 = 0xfffbefffffffbbffbeffffffffffffffffffbfffbffbefffffebfffffffefbeffebfffbfbfefbffffffffeffefffeffeffffeffbfbbeffefbefeffffffffffbfffefffffffbfffbffbffbfffeffffbeffffeffffbefbfffffbfebffbfefaffafbfffffffffafffffeffbefffffffffbbffbffffbefffffbfffeffffbeffffffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment742963 : Bracket 742963 (13663063280,13663114055) → Bracket 743987 (13660490529,13660541362) := by
  have hm : (compositeMask 742963 1024 divisors)%2^1024 = 0xfffffffffefffbfebbfffffeffbffffffebffbbffefffeffeffebffffffefffeffffeffffbbfffebffbfffffffffffbfffeffefbffffebfffffffffeffffffffffffffefffffefffffbfffffbffefffffefbffbfffffbfffefbbeffefffffffbffbefffffebbefafffefbebeffefffffbffffbfeffeffffeffffffefaffbffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment743987 : Bracket 743987 (13660490529,13660541362) → Bracket 745011 (13658032030,13658082922) := by
  have hm : (compositeMask 743987 1024 divisors)%2^1024 = 0xffbfffffbfffeffbfbfffffbeffffbfffffffeffffffbbefbeffffefffffefbffffeffefbffefbfffffbfffaffbfbbffffffefefffffffffeffefeffffffefeffbfffffffffeffffefffffaffbebffbeffffbfffffffffbffbfffefffffffaffeffffbfffeeffefeffffffffffbfefffbffffffefbeffffffefffffefffffffa := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment745011 : Bracket 745011 (13658032030,13658082922) → Bracket 746035 (13655504100,13655555052) := by
  have hm : (compositeMask 745011 1024 divisors)%2^1024 = 0xbfefbfffefbffbfbffffeffefaffffffefffffffbffefffffbffffbffffffffffffffbaefbfbefffebfebfffffbfffffbfffeffbffbfbffffffbefffffeffebffbfffffffffbeffffffffffffffffffbeffeffbffbffefbffffffefbffffffbfffffaeffefffffffbffafbfffffffffbfbfffbffeffffffffefffefffbbefffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment746035 : Bracket 746035 (13655504100,13655555052) → Bracket 747059 (13652723973,13652774990) := by
  have hm : (compositeMask 746035 1024 divisors)%2^1024 = 0xfbbffbfffffffffffbfbffbfebeffeffffffffeefeffffbbfffffeeffffffbeffbefffbbfffffaefbffefffffffffffbeffefbfffffffffffffbfffffffebffffffafffffaefbffeebfffffffffffbfffafffffffffefeffbfffffbffffbefffeffffefffffeffaeffffbefbefefbeefffbfffffbffbfefafffffffbffffefbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment747059 : Bracket 747059 (13652723973,13652774990) → Bracket 748083 (13650057899,13650108978) := by
  have hm : (compositeMask 747059 1024 divisors)%2^1024 = 0xffffffbfffeffffafffeffeffebfffffbffbffffebffffffbfffebeffbffafbafffefffffffbfffeffffefbeffffbfffffffefbfffffeffffffefeffeffeeffffefbfeffffbfbffffebbffffffefbebffffefbffefbfefffbfffbfffeffffeefffffffeefbfffeffffefffeffffeefffffffffbbfffeffffffbeffffffffbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment748083 : Bracket 748083 (13650057899,13650108978) → Bracket 749107 (13647213689,13647264832) := by
  have hm : (compositeMask 748083 1024 divisors)%2^1024 = 0xfffbfebffbfffefffffefffefffffefbfbfefffffffbffbfffffffbefbeffbffbfffebeebfefbffbffbffeffffffffbefbefeffeeffffbffffffebbffffbbefbfbffffeffffffbfffeffbffeffefbfefeffbffbffffffffffffefeffffbfffeebefffffffbfffeffafffffbffffffebeefefffefffbffffffffbfffffffffaff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment749107 : Bracket 749107 (13647213689,13647264832) → Bracket 750131 (13644555814,13644607021) := by
  have hm : (compositeMask 749107 1024 divisors)%2^1024 = 0xffafffffbffefbfffefffffbfffeffffffbffffefffffffaffeefffbfefaffffffeffefeffffffffaefffffefbffbffefbffbfffeffbfffffbfffefbffbffffffffffffefffffffbffefffffffffffffffffeefbfbbeffebefffffbfbfefffffffeefefffefffffebfffeffeffbfbffbfffeffbffbffeffeefffbbefbfbfffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment750131 : Bracket 750131 (13644555814,13644607021) → Bracket 751155 (13641865854,13641917126) := by
  have hm : (compositeMask 750131 1024 divisors)%2^1024 = 0xeefafbfeffffefffeffffffbbffffffefbffefbfffefbfffbfffefffbffbffffffffffffefbbfffffbffbfbefbeeffffbffffbffffffafbefffeffeffefbfbffbffffffbffeffffffeffffbfffffffbbfbffffefffbfffbffffbfffefbffbfffefffffffbfffffffffafffffeffffffffffffffbefffbefffffefbfebbefffba := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment751155 : Bracket 751155 (13641865854,13641917126) → Bracket 752179 (13638853355,13638904698) := by
  have hm : (compositeMask 751155 1024 divisors)%2^1024 = 0xbffffffbffbffffbeefffbfefffffffbffffbfefffbffbfeffffbffbffefffffbfbbfbffffefeefffbffbfffeffbffeffefffffeefbefeffeffbeffffefffffbfbfffefbaefffbbffffffeffeffffbffffbeffffffffffbfffeffbefffffeffefffffffeffeefbefefffefaffefbbefffbbffefffffbffffbfefefbbebffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment752179 : Bracket 752179 (13638853355,13638904698) → Bracket 753203 (13636099282,13636150689) := by
  have hm : (compositeMask 752179 1024 divisors)%2^1024 = 0xfbeeffffffbfffeefbeffffffffeffefffffffffffefeeffefbfbfffbffffffffffbbfffefeffeffbffefbffffffaffaffbefbfbfffefffffefffffffffefafffebffffffeffeffefffffeffbffbffbfffffffffefefbfefffbefffffeffafffeffffbffffffefffffefefffffffffffeefaefbfbfeffeffffffffffeebbfbef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
