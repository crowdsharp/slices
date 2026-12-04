import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment284659 : Bracket 284659 (15827637780,15827658541) → Bracket 285683 (15818093543,15818114382) := by
  have hm : (compositeMask 284659 1024 divisors)%2^1024 = 0xffbefbfffebfebfffaffefffffffbfebbffefbffbbffffbfffffbbefbeffffbffbffffffffffbfffffffeffffffbfffbffaebffffffefffffefbffffefeffeffffbfeffeffffafbffbfeffefefffffbfffefefffeffffbffffbffbffffffeffbfffebfffbfffffbfffefaffefbeeffffefbfffeffaebbebefffefbffbfbffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment285683 : Bracket 285683 (15818093543,15818114382) → Bracket 286707 (15809805753,15809826659) := by
  have hm : (compositeMask 285683 1024 divisors)%2^1024 = 0xefbfefffbffffeffffbffefbbfffebffffffffbeebffffefbffefbeefbfbfebbfffffefbfefffbbffbffaffffffffbfffffffbffbfffffffffbeffffffffffeffffffefeffffffffbfffffefffffffbfebffbefffffeffbfbbffeebfffffbbffbfffffffffffffffefffffffaffeeffffffffffbfbeefbfbfffeffbffaffbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment286707 : Bracket 286707 (15809805753,15809826659) → Bracket 287731 (15801880715,15801901683) := by
  have hm : (compositeMask 286707 1024 divisors)%2^1024 = 0xfffffffbffbfbfebfffffffffbfffefffbfffefffffbfbffbfffffffebfeffffffffffbffbffffffffffbeeffffffffefbfbefbfffffbeffaffbffbeffebbffeffffffeffefbefeffbfbbffffbfefefbeffffffebfeffffffffffeeffefbfbffffffffffefffffffffffffbffeffffffeffffbffbffbffbefeffaffffbffbfef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment287731 : Bracket 287731 (15801880715,15801901683) → Bracket 288755 (15793660048,15793681082) := by
  have hm : (compositeMask 287731 1024 divisors)%2^1024 = 0xeffffaffffffffbfbeeffffbfbafffffffffffffffefbeffefeffeffaffffffefbffbffefbffffffbefffbfefffbefffffaffbfffffffbbefffbfeffffffbfefbffeffffbeefeffaffffffffffbffffffbffffbffbfffbfbbfffffefffefffffffbffffffffefbffbfffffffefffbeefbebffffffbfbffbffbeffffffffefffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment288755 : Bracket 288755 (15793660048,15793681082) → Bracket 289779 (15784052924,15784074031) := by
  have hm : (compositeMask 288755 1024 divisors)%2^1024 = 0xfefeeffffbfbefbbfffffffffffbffbffefbffffffeefffbffbbffefffefffffffefffffbffbfbeffbffefffefbffffbfffbffbfbffbefffffeffbffbefeffbffffbbebffffffbffffbbfbfebfffeffaffafffebeefffffffeefffbfefaffaffffbbebfefbfffffefffebfffbefffffffbfffffaffefbfefbffefffffffbefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment289779 : Bracket 289779 (15784052924,15784074031) → Bracket 290803 (15774812273,15774833450) := by
  have hm : (compositeMask 289779 1024 divisors)%2^1024 = 0xffefffffefbfffffbfffffeefbfffffbebeebffffffeebbefffbbffffffffbfffefaeffffbffbfbfffafffffeebffbfeffffefbfefffbfefeeffffeffbffffffffffffffffbeffbffeffbfbffbefffffbffffbbfffefbefffffeffffffbfefafbeebfeffeffefffbeffbefffbfffffffffbfbfffeffefbeebbfffffffffffbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment290803 : Bracket 290803 (15774812273,15774833450) → Bracket 291827 (15766258169,15766279412) := by
  have hm : (compositeMask 290803 1024 divisors)%2^1024 = 0xffbfffffeffeffffffefefffefbffffbfebffbfffbffaffffffeffffffffffffbeeffefeffffbffbeffeffbfffffbffeebfffeffffffffffbaefeffbffbefffffffefbefffefffbbffffffffbfbfefeffffbafffffefffffffbeebffbffbfffffffebbfffffbefefbefffefeeffffffffeffffffbfffeffbfbffffebfefbfffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment291827 : Bracket 291827 (15766258169,15766279412) → Bracket 292851 (15757308580,15757329892) := by
  have hm : (compositeMask 291827 1024 divisors)%2^1024 = 0xbfbbfffeffefbfbfffbfffefbfffffeffbebeffbffefbefbffffffeeffffffbfffffbbffbffbfbfefffbfffffbbefbebfeffffbffeffffffffbffbffeeffefefffffeffbfbfffefffeffffbfbfefefffffffffebfffffbfefbfbfffffffffaffaffbffbffffbfefbfffffbffeefefffffffffffefffffaffeffbfbffbbffffbb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment292851 : Bracket 292851 (15757308580,15757329892) → Bracket 293875 (15749790827,15749812201) := by
  have hm : (compositeMask 292851 1024 divisors)%2^1024 = 0xffebffffffeefffffeffeffffbeffffbffffbefbfffbffffbbfffefeffefbffbbffeefffffffffffffeffffffffefffffeffbefefbffbfeffffbffeffffffffffbeffeffbfffeffffffffffbebbffffffffbfbefbffffebbfffffaffffbefffefefbefbfeffffffffffffbffffffbffefbbffffffffbffbffbffffffeffeffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment293875 : Bracket 293875 (15749790827,15749812201) → Bracket 294899 (15741019240,15741040685) := by
  have hm : (compositeMask 293875 1024 divisors)%2^1024 = 0xfbeffffbfefffffffbfbffbeefbefbfbffbbeffffeffffffefffffffbffeffafbffbfffffffffffffffeffefffffbefffbfeffffeffefbffffefeffffffefbefefffffffbefbbfffebaffffbbffbfbfffeefbffeeffeffeffffaffaffbfbfffeefffffeffffffffefefbfefffbeffbffaffbeffffffbfffbfffffffffefbffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment294899 : Bracket 294899 (15741019240,15741040685) → Bracket 295923 (15732708900,15732730410) := by
  have hm : (compositeMask 294899 1024 divisors)%2^1024 = 0xfffbebffffebaffbfbeefbeffefffffffeffbfbfefefffffefffffeefbffffffefffffffffffffffbfeffffeefffbffbfffffbbffffffffffffeffffafbbffbefffffefffffefbfffffbffefbffffefefbeffeffeffbfffeffffaffeffffffffbfffffbeffefffffffafbfffffbfebbfffffeffbebfeffffffbafffffeefefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment295923 : Bracket 295923 (15732708900,15732730410) → Bracket 296044 (15731539540,15731561059) := by
  have hm : (compositeMask 295923 121 divisors)%2^121 = 0x1bffeffbeffffbffffbffbfebefbfff := by decide +kernel
  apply segment_sound_trim (width:=121) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment296044 : Bracket 296044 (15731539540,15731561059) → Bracket 296045 (15731539540,15731561059) := by
  have hm : (compositeMask 296044 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment296045 : Bracket 296045 (15731539540,15731561059) → Bracket 297069 (15722736662,15722758249) := by
  have hm : (compositeMask 296045 1024 divisors)%2^1024 = 0xbeffeffffffbbfffffffbaffaffffffeffefeffaffffffffffffffffbfebbfbfffeefffffebbffeefeffaffbeffffefbbffefbffbfffffbffffffffbbebfffaefbfffffffbfebbffeffaefffffffeeffffffffffffffefefbfefbfffffffffffbffbfbeeffffafbefffefeffeffffbfffffbffffefeffeffffbfffbffbfffffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment297069 : Bracket 297069 (15722736662,15722758249) → Bracket 298093 (15714813883,15714835535) := by
  have hm : (compositeMask 297069 1024 divisors)%2^1024 = 0xfbfffffbffefbffbfefefffffaffffbbffefffffbffffbbffeefeffffffeffefefffffaffeefffbffffefffffffbfbffbfffbfbfffffbfffeffefbeefbeffefefffffffffffeffbffefbfffbeffebfeffffbfffeffffbefbffefbffbfffffffffeffffffeffffffbefbbffeffffffffffbffffefeffbfffeffffefffefffbbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment298093 : Bracket 298093 (15714813883,15714835535) → Bracket 299117 (15706711206,15706732923) := by
  have hm : (compositeMask 298093 1024 divisors)%2^1024 = 0xefbfbffbfffffbbefffffebfefbffbeffffffffffffbefffffffffeffffffffefefbefffffafffebffffeffffafffffeffbffefffebbebffbfffbffffbfefffbeffefbbffffbffffffffffefffffffbeffffffbfffffbfffaffbfffffeeffffefbbffbffffbbffffbffffefffbfefffbfebfefffbfffaffaefffffffffffffbe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
