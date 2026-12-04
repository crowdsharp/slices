import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment372470 : Bracket 372470 (15172990937,15173017566) → Bracket 373494 (15166158232,15166184930) := by
  have hm : (compositeMask 372470 1024 divisors)%2^1024 = 0xf5fffffddf7dfffffffffffff7ffdfffd77f7ddffdffffff77dffff7fffffffffd7fff5dfdf7dd7fdfff7dfffffdffffffffdffff7fdfff7ffffffdffddfffffdf5ffffffd7fffff7fff7ffff77dffdffdfdf77ff7f7df7fffff77dffdffdf7ffdff5ffff7ff7fdf7f7fff7f7fff5dffffffffffffffffdfffdffdfff7fff7f7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment373494 : Bracket 373494 (15166158232,15166184930) → Bracket 374518 (15160239208,15160265968) := by
  have hm : (compositeMask 373494 1024 divisors)%2^1024 = 0xffff7fffdfffff7ffdd7fffffffffdff7ffffffdfddfff7ff77fffdf5dfffffffffffdffffdfffdfff7ff77ffdff7ff7ffdf7dffff77dfff7dfffdf5ff7ffff7fdffdf7ff7dffdfdf7ffffff7dffffffffff5fffff7ffdfffffffffdf7ffff77fffffff77fffff7fffff7f77f7fffdff7f7ffffffffffdf7f7ffffffff7fff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment374518 : Bracket 374518 (15160239208,15160265968) → Bracket 374588 (15159915404,15159942167) := by
  have hm : (compositeMask 374518 70 divisors)%2^70 = 0x1fffffff7ffff7dfff := by decide +kernel
  apply segment_sound_trim (width:=70) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment374588 : Bracket 374588 (15159915404,15159942167) → Bracket 374589 (15159915404,15159942167) := by
  have hm : (compositeMask 374588 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment374589 : Bracket 374589 (15159915404,15159942167) → Bracket 375613 (15152238285,15152265129) := by
  have hm : (compositeMask 374589 1024 divisors)%2^1024 = 0xfbffefffffefbbeffffefbbffaffffffefffbfefafbffffffefbfffbfffebbfbfffefffffffbffffffafffffaebbffefbbffefbfffffffefbefefffffbebeffaefbfbfffffbfefbffeffafffffeebeefffffefffbfeffffefbfefbfbffffffeffaffffbffbfefefbffbfefeffeffeffbeffefffbaefefffeffebffffffffbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment375613 : Bracket 375613 (15152238285,15152265129) → Bracket 376637 (15146116300,15146143208) := by
  have hm : (compositeMask 375613 1024 divisors)%2^1024 = 0xebbfffefbffefbeeffffffbfffaffffbfeffffbefafbffffffffffeffffbeffffefffffbffffffffffbfefbfbfffffffffeefbfffffffbfffbffbfffefbffefbffffffafffeffffbffeffbfffeffefaefffbbfbbffffffffbfbffffebfffffffffefffefeffffffffbffbfbeffeefffbfffffffebbffffffefbffffbbffbfbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment376637 : Bracket 376637 (15146116300,15146143208) → Bracket 377661 (15139611620,15139638600) := by
  have hm : (compositeMask 376637 1024 divisors)%2^1024 = 0xfeffffeffbeffffbeffeffffaefffbeffbefefffffbffefbffbfffffffffffffffefbfffafffefbfbfebffffffefbbfffffbeffffffbffbffffefffbfebfffffbfefefbfffffbffffffbffbfbffffffeffbfffffffffefbffefffebbefffffefaffffffffefbeefffbbfbbefefbfffeffaffffffefeffeffbffbfbffffeffffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment377661 : Bracket 377661 (15139611620,15139638600) → Bracket 378685 (15133608048,15133635092) := by
  have hm : (compositeMask 377661 1024 divisors)%2^1024 = 0xbffbbefffffffeffbfffefeffbffaffbfbfffeffbffefbfeffffffbbffeffbfffffffbefffffbfffefeffffffffeffffffefbefefffeffebfefbffffffefffbffbbffaffeffbfffffeffefbffbffffffeffffbbfbffbfffeffffbffffffffffffbfffffbffefffffbfbffbbfffefeffeffbfbfeffeffeffffefbfffffbefffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment378685 : Bracket 378685 (15133608048,15133635092) → Bracket 379709 (15126984731,15127011851) := by
  have hm : (compositeMask 378685 1024 divisors)%2^1024 = 0xfbbeffebffbbffefffeffffffbfeffffbebffffefeffbfffeffebfffffffffbfbfebefffeffffafbbfffeffffffbfefffbffbfffefbeeffffffffffffffffbfbfebfefffbeffbffeffbffffbeffbefeffffffffbeffffeebfeffffeffbffeefeffeffbfffefeffbffefffffffffffaefefffefffbfffeeffffbeffffefffffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment379709 : Bracket 379709 (15126984731,15127011851) → Bracket 380733 (15120938392,15120965580) := by
  have hm : (compositeMask 379709 1024 divisors)%2^1024 = 0xefffefbfffffffffffefbfeffefafffffffbffffffbefffffefffffffbffffbffffebefbeffffbeffffffffbefffbffffffeebfffaffbfbbfffebfffbffffbfffffbaefeffbfffffffbeffaffefffffffffffbffbffbeffffffffffaefffbfffbfffffffbbffeefbffeffeffffbeeffeffffefbfffffbfeffffffbfffffbafff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment380733 : Bracket 380733 (15120938392,15120965580) → Bracket 381757 (15114593946,15114621198) := by
  have hm : (compositeMask 380733 1024 divisors)%2^1024 = 0xfeffafffffefbfefffffefffbffffefafffffbffffffffeffbfffefeebbffefffffbefffbeffffbbffffbeffeffefbeebfffffbbffffbbfffeffebfffffffefffbeffaffeffffffeffebfffffffffffffffbeffffefbfefffbfeffffbfbfeffffbefbffefbffffeffefeffffffebfebfffffbaffffbfffbeffffefffffefffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment381757 : Bracket 381757 (15114593946,15114621198) → Bracket 382781 (15108743811,15108771130) := by
  have hm : (compositeMask 381757 1024 divisors)%2^1024 = 0xefefbffbbfffebfffefbfefffffffaffefbffbfeffffeffefbbffbffeefefffffbfbbffefffffffbeffffffebffffffffbfffeffbefbffffbffffffbfffffffbbffeffeffafffffffffeffffbfbffffffffffefffbfffbffeefefffffefffeffffaffaffeffffffefbeffffefbffffffffffffbeffefffffefffffebffffffee := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment382781 : Bracket 382781 (15108743811,15108771130) → Bracket 383805 (15102438291,15102465678) := by
  have hm : (compositeMask 382781 1024 divisors)%2^1024 = 0xfefbffeffbfbefffffefbffffffeffafffffafbfffefbbffafffffbffefffefefffefbebffffffefbfffffbffffffeffaffffbefffffbfffffbfffffeffffbefbfefffbefffffffffebfffffffffbfbfffefbbffffffefbebfffaefeffffbfeffefbffbffbffffbfffefffffbefffbffffffffbfebbefffbbffffffefbefffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment383805 : Bracket 383805 (15102438291,15102465678) → Bracket 384829 (15095759060,15095786519) := by
  have hm : (compositeMask 383805 1024 divisors)%2^1024 = 0xbeefffffffffbefffefbffeefffbfffeefbfffefffffffeffffbbfbffbfefeefffffffbffefffffeffeffbebeefffffffefffffffbbffffbfffbfbfffbffbffefffebfebfeffffaefbffffbfffffbfefbffefffefbfbfeffffefbfffeffbffbeffeffffeffefffefffbbffefbffbfeffffbefeffffbffffefffffffaeffefefb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment384829 : Bracket 384829 (15095759060,15095786519) → Bracket 385853 (15089570773,15089598303) := by
  have hm : (compositeMask 384829 1024 divisors)%2^1024 = 0xffbefbffefbfffeffbffbffffffebffffffefffffffffffaeffffbfbfefffbfefaffbebffbffffefbffbfffefeffeffbffffffffefffefffbeebffbffffffbffffbbefffffffaffbffbeffeffffffbfffffbefffffbffbeffebfebfffefffffbebfeffeffffbffbffeffeffffffeffeffffefffffbefbfffefffffffffbbefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment385853 : Bracket 385853 (15089570773,15089598303) → Bracket 386877 (15083322758,15083350356) := by
  have hm : (compositeMask 385853 1024 divisors)%2^1024 = 0xffffffbffbffffffefffffffefffffffbfffbfbbeffffeeffeffffffbbeffefeffafffffbfffeffffefbefffeffffeffeffffbfffffffefafffebfeffffaffafbfffffbeeffffffbaffffbfffbffeffeefbfbffffffffffeffebeefbffaffafffffeffbfffffffbbebffffeffffefbfffffbfffffbbffbffffbeeffffeffffbf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
