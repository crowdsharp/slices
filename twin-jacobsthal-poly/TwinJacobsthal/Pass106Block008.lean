import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment314030 : Bracket 314030 (15585016337,15585039055) → Bracket 315054 (15577288360,15577311146) := by
  have hm : (compositeMask 314030 1024 divisors)%2^1024 = 0xfdff7fffff5fffff7dffffff77ffff7dff7ffdfffffdffffffdfffffdfff7dffffffd7dff7ffdfffffddfddfff7fffffffffdff7ffddffffdd7dff7ff7ffff7dfffdfff7fff7dfffffdfff7ff7fffdfffdf5fffffffffd7dffdff7ffffffdfffffffdd77ffddf7dfdf7fffff7fff7ff5fffff7f7ff77dfffffff7ffddfffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment315054 : Bracket 315054 (15577288360,15577311146) → Bracket 316078 (15569392439,15569415296) := by
  have hm : (compositeMask 315054 1024 divisors)%2^1024 = 0xf7dfffdfff75ffffffdffffff7fdf7ff7ff7ffffffdfdf7fd7fffff7dfffff7fffdfdfffffdffffffdfddffffffffd77dfff7dffffffdffdfff77ffdf77ffff7fdfddffff5f77fffff7ff7ffdf7fd7ff7fff7ff5ffff7ff77ff7ff7ffffffff7fffffff7ff7ff7ddfffffdfffffdf7ff5ffffffffffffdffff7df7ffdfffdfdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment316078 : Bracket 316078 (15569392439,15569415296) → Bracket 317102 (15560838007,15560860936) := by
  have hm : (compositeMask 316078 1024 divisors)%2^1024 = 0xfff5ff7dfdfffdffff7f7fdfdffdfffffff77dfff7fffdffddffdffdffff5f7dffffffd7fff7f7fdf7f7fdf7ffffffff7ffdd7dff7fffd7ff7ff77ff7ffffffffdf7ddffffffffdfffffdf5f7ffffd7fff7ffdff7dffffdffdffff7fdffffddffff7ffff77dffffdffdfffd7fffddf7ff7f77ff7fffff7ffdf7fffff7ff7fdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment317102 : Bracket 317102 (15560838007,15560860936) → Bracket 318126 (15553000982,15553023979) := by
  have hm : (compositeMask 317102 1024 divisors)%2^1024 = 0xffffddffffff7ffffffffffffdfffdf7ffddffd7dd7fffffffd7fffdfffdfffffff7fffdfddfffffff7f7df75ffffffd7fd7ff7dff7f7ffffdfdffdfffffff77f7fdf5dfffffdf7fffdffffffffdffd7dfffffdf7fff7dffdfdffdffffffdfdff5ffff7dd7fffffffffdff5df7ffffffdffff7ff7f7fdfdffdffffffffdfffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment318126 : Bracket 318126 (15553000982,15553023979) → Bracket 319150 (15544217089,15544240156) := by
  have hm : (compositeMask 318126 1024 divisors)%2^1024 = 0xdfff75ff7ffff77fffff7f77f7ff7ddffffff7ffffdfffffff7ffffffd7ddffff7d7fffdfffff7f7fdf7d7fff7ff7ffffffd7df7fffff7ff7fdfdd7dffff7ff7ff7ffffff7ff7f7ff7fd7fffffffdffffdfffffff7dff7ffdffdffdffddffffff7ffffff5ff7ffddf7ff5ff5f7fdffdffdfff77fffd7dffdff5f7ff7fffff7fd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment319150 : Bracket 319150 (15544217089,15544240156) → Bracket 320174 (15535564247,15535587393) := by
  have hm : (compositeMask 319150 1024 divisors)%2^1024 = 0xfffff77d7ffffdf7df7fffd7fffdf77ff5ffdfffd7fff7ff7f7dfffffff7ddfdffff77ffdffffffff7fffd7fd7dfffffffffffdf7fdfff75ffffffdfddf5f7fffffffdfffffffdf7fd7ff7fdffffdf7ffffdfdffdff7df7f7fff7ff5f7dfffdffdfddfffffff7dfddffdf7f7fffff7fdffffdfffff7ffdffdff7fffdfff7fdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment320174 : Bracket 320174 (15535564247,15535587393) → Bracket 320200 (15535467204,15535490350) := by
  have hm : (compositeMask 320174 26 divisors)%2^26 = 0x3ffffdf := by decide +kernel
  apply segment_sound_trim (width:=26) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment320200 : Bracket 320200 (15535467204,15535490350) → Bracket 320201 (15535467204,15535490350) := by
  have hm : (compositeMask 320200 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment320201 : Bracket 320201 (15535467204,15535490350) → Bracket 321225 (15527911984,15527935196) := by
  have hm : (compositeMask 320201 1024 divisors)%2^1024 = 0xeffffbbefbfffefbffffbfffffffeffffbffeeffffefbfefbffeffbffffffffffffeffebffbbffbffbfffffffbeffbfbbeffefffffffbfffffbfbfffeffffffefffbefbfffeffaffbffffbfffaffffbffffffafffffbeffefefffffffbefbffffeffffbffefffeffebfefffffffffbfeffefffbfebfffeebffffffaffffbeeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment321225 : Bracket 321225 (15527911984,15527935196) → Bracket 322249 (15519709405,15519732693) := by
  have hm : (compositeMask 321225 1024 divisors)%2^1024 = 0xbbefefffeffffefffffafffffffbffffffaffeefffbefbfefbffafffffeefeffbfbffffeffebffffffffbfeffefffffffffbbffeefaeffffbffffbffffefbfbfeffeffebffffffbfffefffbfffbffafbfffefffefafffefbffffffffefffffffffebfffefbfffbffeffbefffbffbbfbfffeffafbbebfeffeffffffffffbfbffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment322249 : Bracket 322249 (15519709405,15519732693) → Bracket 323273 (15512305992,15512329350) := by
  have hm : (compositeMask 322249 1024 divisors)%2^1024 = 0xfffffafbfeffffffbeffffffffffffeffefbfbffffefefbbefffffeffffffbfffefbaffffffefbffbffbfffebfffeffbffefbffbfeffffffffffbfffffaffaffeffbffffbfffefffffffffeffffefffebbffefbfffafbfebffbfeffefffbbeffefffffffffbbfffffeeffefefbefffffffffffaffbffbfbfffffffffffbfeffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment323273 : Bracket 323273 (15512305992,15512329350) → Bracket 324297 (15505121165,15505144591) := by
  have hm : (compositeMask 323273 1024 divisors)%2^1024 = 0xeffffffffffbffbfffbefaffbffffbfffeffbfbffbffbeffeefefffefbffefffffbffffbfffffbffffffefbfffefbbffffbbffffbfffffffffeffffbfffaefefffffbfbfffffffffefbbfbfffffffffffbbeffffbfffffafbfebffbfffeffeffffffebfffffffebbfffffafffffbefffffffaefaffbfffebeffffffffffffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment324297 : Bracket 324297 (15505121165,15505144591) → Bracket 325321 (15496340004,15496363512) := by
  have hm : (compositeMask 324297 1024 divisors)%2^1024 = 0xbfebefffffffbffffeffffaffafffeffebeffffbfeffffefffffffffeffebfffbffbfbfffbebfefeefbfbafffffeefeffbffffffefeeffffafffffbfbffffffaffbfbfefeffbefffbfeffffffbfefefffeffefffbeeffffafffffeebffffffeffffffefbefffbefbfffeeffffaffafbbfbfffbefbffffffeffffeffeffbfffeb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment325321 : Bracket 325321 (15496340004,15496363512) → Bracket 326345 (15488731983,15488755559) := by
  have hm : (compositeMask 325321 1024 divisors)%2^1024 = 0xfffffbffeffffffffffffefbfffffffbfffbffeffffbffbeebafffffbeffebffbbffffbeffffffffbfffffbefbffffffefbfbbfffeffffeffafbefffeffeffffffffefbfffffaefefffebbfffefbffeffeebfefefbfffffbffbbffffbfeffffffbffffffaeffffeeffffffbfefffbbefbfbfffeffbfffffffbffffffefbfefff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment326345 : Bracket 326345 (15488731983,15488755559) → Bracket 327369 (15481246906,15481270552) := by
  have hm : (compositeMask 326345 1024 divisors)%2^1024 = 0xfffffbbefbffafbbfffeffefffbffbbffffffffafbfefffbfffbffffffefbfffffffffffbfbffbffffffffbefbbebeffbfffffffbbebfffbffffbffffefeebbfffffffbffffffffffffbefffffffeefffffffbefefbeffffbafffffefffefaffeeffefffbaffeffaffffffffbeffffbffbfffefeeffffffffffffffffefffebf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment327369 : Bracket 327369 (15481246906,15481270552) → Bracket 328393 (15472938536,15472962257) := by
  have hm : (compositeMask 327369 1024 divisors)%2^1024 = 0xffebefffefffbfebbfffffbffbfbefbffffefbffffffeffffffffefbfffffffffebeffefbfeffffffbaffbfbefffffffbfffffbbffbffeffeffffbeffffffefeffafffebffbfebbffeffaffffbffffeffffafffefffbfffefffefbefffbfffeffbffffbfffaffbffaefffffeffefbffbebffbeefbffffbfeffebfebeffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
