import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment861779 : Bracket 861779 (13368278867,13368337194) → Bracket 862803 (13365550464,13365608871) := by
  have hm : (compositeMask 861779 1024 divisors)%2^1024 = 0xfffbefbfbffffffeffefffffeffffffffbfffebfffbeffffefffffeffaefefbffbfffffffffbfbeebfefffffefbfffefbfbfebfeffffbfffffeffeffeffeffbfbeffbffaffbfbfebfeffeffffefbbeffebfffeffbefbffffbffffffefbffffffaffffbbffbfffebffffffefbbfbffffefaffffbbefffbbfffffbeffffeebffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment862803 : Bracket 862803 (13365550464,13365608871) → Bracket 863827 (13363661782,13363720243) := by
  have hm : (compositeMask 862803 1024 divisors)%2^1024 = 0xfffffebfffeffeeffffbefffbfffeffffbbfffefffffffbfbfffffbfffbfffffffbffffebfffbffbffbeffefffffffffffffffffffffbfffbffefffffffffefffbfeffefeffffffeffffeffffffffbfffeffffffbfeffefeefffffffefbfffffffefffffffbffefbeefffbfffbffefffffafbaffffffeffffbfffffffffefeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment863827 : Bracket 863827 (13363661782,13363720243) → Bracket 864851 (13361095314,13361153845) := by
  have hm : (compositeMask 863827 1024 divisors)%2^1024 = 0xffffffffbefeffbffbfffffbffffbbfffffefffeffefbfffffffbfebeffbfffffeebffffffeffbfbffffebeffeffffffffffbfeffefeffeffffffeffffaffffbfffeeffefaffbffbfffffeffffffebfefeffefffffafffefffbeffaffeeffeffebfffffbaffbfbfffaefffffefffffefffffffffbbfbfebfefeffafffefeffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment864851 : Bracket 864851 (13361095314,13361153845) → Bracket 865875 (13358501699,13358560297) := by
  have hm : (compositeMask 864851 1024 divisors)%2^1024 = 0xeefeffeffffbfebfefbfffeffebffbeefbffbfbbffffffefbffffbfffeebfffeffbffbefffbfffffffffbfffffeffefbfebbffffbfffffffffffbffffffefffefbfbeeffefbfbefbfffffffffafbefffefffbaffbfffffbfffefbfffffffbfffeffeeffffbfbbfbefffffffffebffbfeffefefbefffffffbeffbffeeffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment865875 : Bracket 865875 (13358501699,13358560297) → Bracket 866899 (13356435711,13356494365) := by
  have hm : (compositeMask 865875 1024 divisors)%2^1024 = 0xfffffffbffbebefffffeffffffffefbfffefffefbffffbbefffbbefffffffbffaffbeffffffffffbfbffffffffffffefbffffffffbeffbfffeffefffbfffeffbffffffffbfffffbfffebfffbffefffffffffffeffbfbfffbffefffffbffffffffeeffffbfbeebfffffbafffffbfffebeffbffefffffbffffbbffffffffffbffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment866899 : Bracket 866899 (13356435711,13356494365) → Bracket 867923 (13353910587,13353969309) := by
  have hm : (compositeMask 866899 1024 divisors)%2^1024 = 0xffbfffffefffefffbffffffaffbffeffbffbfbffffffeffbffeffffbffbfebfffffbffbfefeebffffffbffbefeffbefbffffffebffffeffffeefbffeffeffffbbfbbfbfffeffffffefbfffeffffbffffbfefeebbffffbefffefefffffffbffbfefeffeffbffffffeffeffefefffffbffeffeefbfffffffbeffbffbfbeffbfbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment867923 : Bracket 867923 (13353910587,13353969309) → Bracket 868947 (13351481268,13351540058) := by
  have hm : (compositeMask 867923 1024 divisors)%2^1024 = 0xeebffffffbfffefefbbeffffbfbfffffbfffafbeeffefffffffaffefffffffbefffffbefffffeffffffbfeffffefbfffafffffbebffffffffbaffffffefaffffffefffbffbfffaffbffffbffbeefffbffffefffbeeffffbffffbfffeffefffffbefffbeffffffebfefefffffbfbbfffeffefbffeffffffefffffffeffeefffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment868947 : Bracket 868947 (13351481268,13351540058) → Bracket 869971 (13349147284,13349206142) := by
  have hm : (compositeMask 868947 1024 divisors)%2^1024 = 0xffefefffffeffffbfefbefefffefffbffffffeffaffffffebbffffbefffffffbfeffffbeffffefbfffffffffffffebfefefffeffefefffffbffffbffbfffeefbfffefbfffefbffeffffbfebffffffeffffbbffeefaffffbfffbebfffbffffffefffffefbffffbfffbeffefffffffffbffbfefbffeffffbbfffebbffffffffbef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment869971 : Bracket 869971 (13349147284,13349206142) → Bracket 870995 (13346693812,13346752738) := by
  have hm : (compositeMask 869971 1024 divisors)%2^1024 = 0xffefbfefffbffffebffbeefbffbfffeffffbefffbfeffebffffefffbffffffeefeffffffeffeffeffffffffebffbfffbffbfbbffbffffffefffbfffbffffbeffeffffbfffffbaffffbeeffefffffeffffffbffbefffffbfffeffeffffbffaffbeffefffbfffffbbfbfefffbeeffffbffbffefffffeffafffeffffbeffffbefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment870995 : Bracket 870995 (13346693812,13346752738) → Bracket 872019 (13344856208,13344915179) := by
  have hm : (compositeMask 870995 1024 divisors)%2^1024 = 0xbfffffbefffbfefbfffffeffeffffbfffefffefffffffbffefbffffffbfffefeffffffffefffffffffefafffffbfbeeffffbfbfffbfbfffeffffbffffefffbbffffffffbffeeffffefffffffffffbffffffffffbffbfffffffefffbfffeffeffbfffebfffffffffffbbffeeffeffffffffffeffffffffffbfffffbfefbffffbb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment872019 : Bracket 872019 (13344856208,13344915179) → Bracket 873043 (13342531409,13342590445) := by
  have hm : (compositeMask 872019 1024 divisors)%2^1024 = 0xffffffbfffefffffffffefaefffffeffffffffffffffeffffeffffffffffffebffffffbffaffbeffffffffffefffeffebfefffffebfebffffeffffeebffbfffbffffffffffffebeffffbffbbfbfefeffffbeebffbfffaffffffefbffffffffbffbffbefefbeefffffefffbffbbffaffbebffbffffefeffbffbefffbfffbfbfef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment873043 : Bracket 873043 (13342531409,13342590445) → Bracket 874067 (13340454210,13340513306) := by
  have hm : (compositeMask 873043 1024 divisors)%2^1024 = 0xeffffffbffffffbfbfebfeffffefffffffffffbffffffffbffeffffffffffffffffffefbfbeffffffeffefbffaffffbfffeefefffebffffebffffffffffebfffbffaffafffffffbffffffbebfffffbfefaffeeffffffffffeffbeffeffebfffffbffffffeffeefffffffffbffffffffffffbfffefbffbfbbfffefeefbfffffbe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment874067 : Bracket 874067 (13340454210,13340513306) → Bracket 875091 (13338166268,13338225432) := by
  have hm : (compositeMask 874067 1024 divisors)%2^1024 = 0xbfffffffffffffbefffefffffeffffeffbffffffffeffffffebfefbffeffefffefeffbefefffffbefefffffeffbebfefffbbffbfbffbfeffebfffefffffbffefffeffffeefbfffffffffffeffbfffebffffffeffffbefbfefffbffffefefbeffffffebfffffbeeffffbffffbffbbffffbfffffffffefffffefbbfbeefeefffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment875091 : Bracket 875091 (13338166268,13338225432) → Bracket 876115 (13335485453,13335544694) := by
  have hm : (compositeMask 875091 1024 divisors)%2^1024 = 0xfeefbfffebfeffffffbfffeebaffffffebffbffffefffbbefffffffbfffffffffefffbfffbfffeffffeefbffaffffbfefffbeffbffbebfffeeffeffffafbbfffffaffeffffffffefffffafbbeffefffbffffffeefffbfebfffffbbffbffefffffafbeefbfffebffffffaebfffeefbffffbbfbfffeffffffffffbffbffbbeffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment876115 : Bracket 876115 (13335485453,13335544694) → Bracket 877139 (13333264565,13333323865) := by
  have hm : (compositeMask 876115 1024 divisors)%2^1024 = 0xfbfffbebfffeffffbfffbffefffefffffefffffffefffffeffffbfffbffffbffffeffffaffffbfefbffffbeeffffbfbfebfffeffaffffffffffbfffbfbeefffffefeefffbffbffbfffffffffbeffffffbfffaffffffffeffaffffffffffffffafffffbfbfebfffeefbffefffffefbfffffbbfffffeefaffbfffffffbffbeffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment877139 : Bracket 877139 (13333264565,13333323865) → Bracket 878163 (13331077111,13331136472) := by
  have hm : (compositeMask 877139 1024 divisors)%2^1024 = 0xefbefffeffffbefeffbefbffffffffafffebfefffbfffffffffffbfebffffffafffffeefaefffbfefbffefbfffffffeffefffffffefffffffffefffffffffbfefffffffaffbfbfffffbbefffffeffefffffffffffffffbefffffffffeffefeebfffeffefbfefeffbffbfbffbbefffffefffffffbffeffbffeffefbffbfffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
