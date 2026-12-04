import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment328393 : Bracket 328393 (15472938536,15472962257) → Bracket 329417 (15465789999,15465813782) := by
  have hm : (compositeMask 328393 1024 divisors)%2^1024 = 0xfffefefbfffffffffbffeffeefeffaeffeffebfefffbfefffffebeffbffeffbfffffbffffbffbfeffefafffffbeffffffbfffeffffffeffffefffffffbfebfffeefbfbfffffffebfefefffefffffebeefffffefffffffeffefffffbffffbfffbffaeffebffffffaffbffffffffbfffffbebffffffeffffffffffbfefeffbffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment329417 : Bracket 329417 (15465789999,15465813782) → Bracket 330441 (15457636191,15457660049) := by
  have hm : (compositeMask 329417 1024 divisors)%2^1024 = 0xbebbffeeffffefbfffffbffbfffafffebffffebfffbfffffbefeebfefffbbfffffffbfffeffbebffffffbefffffffbefefbeeffffaffffbefffefeffefbbeffffffffffbfbfffefbbffffffffffffffaffeffbeffefffffffefbefbfffffbbefbfbeffffbfebfefffbefbbffffffefbfffefffbfffbffefffebfffffffffbffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment330441 : Bracket 330441 (15457636191,15457660049) → Bracket 331465 (15450445584,15450469504) := by
  have hm : (compositeMask 330441 1024 divisors)%2^1024 = 0xfffbbfffffbfffffbfbffffebfffeffaefffbffbeffffbeffffbfefeffbffeefbfffffbffbffbefbefffbffffffbfffeffffbffffbffbbffefffefffbfffffffffbfffffeffbfbffbfeffffaefffbfffaffffffebbffffbfffeffffbfebfffbefefbbfffefeffaffffbffbbffffbfffefbefffffffffffefffffffffefffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment331465 : Bracket 331465 (15450445584,15450469504) → Bracket 332489 (15442721556,15442745550) := by
  have hm : (compositeMask 331465 1024 divisors)%2^1024 = 0xffeebbefffbefffffefbffbeffffffffffffffffffefefbfffbffeffbffbffffffebffbaffbfbbfffebffbffffffeefffbfffeffefffefffbffffffaffafffffefbfefffbefffeffebfefefbffbffffffafffffbfffeffffeefefffefffbffffffbffeebffffffbffbffffffffeefbffeffafffffeebbefffbbfbfeffeffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment332489 : Bracket 332489 (15442721556,15442745550) → Bracket 333008 (15439566065,15439590093) := by
  have hm : (compositeMask 332489 519 divisors)%2^519 = 0x7ffeebffffffffbbffeffeffffbfffbefefffffbffeffffffffbffbffbffbfffefbffeffffbffbffbffffffffffeffffbefbffffffffeebefffffffffffeeffffe := by decide +kernel
  apply segment_sound_trim (width:=519) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment333008 : Bracket 333008 (15439566065,15439590093) → Bracket 333009 (15439566065,15439590093) := by
  have hm : (compositeMask 333008 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment333009 : Bracket 333009 (15439566065,15439590093) → Bracket 334033 (15431882822,15431906921) := by
  have hm : (compositeMask 333009 1024 divisors)%2^1024 = 0xbfefffffefefffefffbfffeffefbffbfffffffffbffeffffffffeffffbfebbfbfeffeffffefffebeffeffbffbefbffffbfffbfbfffffffefeffffbfffffbefffefffbeebffbffffefaffbefbfbffffefffbfffbfffefeefbfbfffffbffbbffafffeffffefbfffeffeffbfffffefffffbfbfffffbaeffffffbffffefeffafbbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment334033 : Bracket 334033 (15431882822,15431906921) → Bracket 335057 (15424412170,15424436339) := by
  have hm : (compositeMask 334033 1024 divisors)%2^1024 = 0xfbbffeefeffefffebbffeffbfffffffbfffffffefaffefffeffffbfffffffffffefbbefbffbebfffffbeeffffbeffefffbeffbfbeffffbfffbfffffffffeffebeffffffebbffefbfffffffffbfffebaffffbfefbfbfffbffefffebffbffffefeffffffefffbfffbfffffffbfefbefbffefffffefbffffffbefffffeffefefbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment335057 : Bracket 335057 (15424412170,15424436339) → Bracket 336081 (15417426504,15417450735) := by
  have hm : (compositeMask 335057 1024 divisors)%2^1024 = 0xbffffbfffeffafffffffbfffffffffeeffefffffeffffeefffbffffefffbfeffefeebffffffffbfffffbbffeffbfffffeefeffefbfeffefefffffeffffbffbffbfeffffbffbfbffbffffffeefffbeeffffeffefbffffffaffffffffbeffffbfffffbfffefeffeffeffffffefefbfffffffebfeffeffffbfbeefbfffefeeffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment336081 : Bracket 336081 (15417426504,15417450735) → Bracket 337105 (15409367110,15409391414) := by
  have hm : (compositeMask 336081 1024 divisors)%2^1024 = 0xfefbfeffeffffeffbfbfefefffefefbefffefffffffeffffbfebffbfffbfbeffffffebbffffbbeffffeebeefffffffbfffffbffefbffbbffeefbffbfffefffbefbfefbfbffbfffeebeffffbbfbffffffbfffffeffffbfffbefffffeffefeffffffffeffbffffffffffbfebbfbffbaffbffbfffeffffbefbfbffffefeefafffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment337105 : Bracket 337105 (15409367110,15409391414) → Bracket 338129 (15402521989,15402546360) := by
  have hm : (compositeMask 337105 1024 divisors)%2^1024 = 0xffbffffffffffffffffffffefbfeffffbfffffeeffefefffffffbffbaffbfffebbebefffeffffefffffeffefffffbfbfeffffefffffefbfeffefeffbffbefbfffebfffffbfffffffffaefeffefbffffebffffffeeffffffbfffbffeffffffebeffefbbffbffeffeffbfbafffefffffffffbaeffeffeffffffffefffffffeffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment338129 : Bracket 338129 (15402521989,15402546360) → Bracket 339153 (15394790332,15394814769) := by
  have hm : (compositeMask 338129 1024 divisors)%2^1024 = 0xbffaffbefffbbffbffffbbfffeffffffbfffffbeffffffffbfffffffbfffefffeffffffbfefbffbffffffffbffbffeeffefefbfffbffeffbffffbbffeffbfffffffffffeffffffebefbbffffbffbfffffffeffffeeffeffeffffbfbfebbfffefbffefffffbebfffaffeffeefbfbfebbffbffefbfffefbbefffbffbbebeffeeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment339153 : Bracket 339153 (15394790332,15394814769) → Bracket 340177 (15388175029,15388199528) := by
  have hm : (compositeMask 339153 1024 divisors)%2^1024 = 0xfefffffffffebeefbfbfffffbeffaefeffefbbffffbfffbfffffffbfffbffffffffbffffbfffffbffffebffbeefbffbffffffefeffafffffbffffbffffffbebffbeeffefbffeeffeffefbfffffeffffbffbfeffffffbfffffbfffffffeffffefffffefffefffffffeffbfbfffbfffeffffffbeffbfbfffbffbfffffbffeffeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment340177 : Bracket 340177 (15388175029,15388199528) → Bracket 341201 (15380950046,15380974609) := by
  have hm : (compositeMask 340177 1024 divisors)%2^1024 = 0xffbffbfbffffffeffffbffffffffbbffffbafffefffbfeffffbffffbffffeffffaebbfbeefbefeffeffffbfefffffffbfbfefeebfeffffeffffffffbffefffefbfffffeefefbfefffbfffeffbfbaefffbfffefffffbffffffffeefffffebbfffeffffeffeefbeffefffffffafffefffffefffbfffbefffffeffffffbfeffffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment341201 : Bracket 341201 (15380950046,15380974609) → Bracket 342225 (15373569804,15373594439) := by
  have hm : (compositeMask 341201 1024 divisors)%2^1024 = 0xfffbfbefbbfbffffffffbffbfffffbefffffeebfebfebfeffffffffffeffbffffbbebbffffbfffbfffffffbfffbffbffbffbefeffffffffeebffffefbffeffffffefffbefffffbffbeffefbefffbeffbfffeffefffbffffefffbeffbffefffebffbbffffbfffffffffffffffeffbfbeffaffbfbfefbefeeffffffffefbfbfffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment342225 : Bracket 342225 (15373569804,15373594439) → Bracket 343249 (15366663093,15366687792) := by
  have hm : (compositeMask 342225 1024 divisors)%2^1024 = 0xfbeffffbffffbefffefefbfeffefffbfffffffffbefeffeffbffeffffbffffffeffffbffffeffffefffffffbfeffffafbfffbefeffeffffbbfbffffffeefffffeffffffffefbffbefffbefbfffffffffbfbefffffefffefbffffbefffffefffeffebfffaffffffefefffffeffbebffbffbaeffffbffffbfffafffffefffebeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
