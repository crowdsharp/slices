import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment200000 : Bracket 200000 (16755503552,16755518490) → Bracket 201024 (16742304956,16742319959) := by
  have hm : (compositeMask 200000 1024 divisors)%2^1024 = 0xfff77fffd77ff7fffffffffd7fffdf77f7fdffd7dffff7ffffffff7fdfdff7f7fffffffff7f7fdfff7fdffff7ffdffff7ffffffdffdf77f7ddfffffffffffffdfffffff7fff7dffff7dfffffff7dffff5ff7f7df7fdffdf7fffffddffffdfffdffffdf77fffffdff7f7df7ff7dfffff7ffdfffffff7fffff7ffffdfddf7dfdf7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment201024 : Bracket 201024 (16742304956,16742319959) → Bracket 202048 (16727692606,16727707682) := by
  have hm : (compositeMask 201024 1024 divisors)%2^1024 = 0xffff7fdffffddffff7dffdfdf7fdfff77f77ffddfdffffffff7ffdd75ffdffdf77dffd7fdfff7ff7ffffdfdffff7fdf7dfdfffffdf7ff7ff7fdfddffffdff7ffffffdf7ff5d7fffdfffff5ffdfffffdff5ffdfffffff7ffffdfdfffff7ffff7dfffffff77ffdfffff5f7fdffffff77ff7ff7fffd7ff7dffffffdfffffdffdf7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment202048 : Bracket 202048 (16727692606,16727707682) → Bracket 203072 (16714320633,16714335774) := by
  have hm : (compositeMask 202048 1024 divisors)%2^1024 = 0xfffdf7ff7fff7df7ff7ff7dfdf7fffdfffd7fdfff7fffdff5ffff7fffdffff7dffff7ffffdffffdd77ffddffdfffffdfff7ff7dfffff5ff7dfdfffff7ffdff7fffdffffdff7fffffdffdff7ffffffdfffffffdf7fdf7dffffddfff77ff7fffdffff5ffdffffffff7ff7ff7fffdfff77ffffffffffffd7dffdff7ff7ffff75ffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment203072 : Bracket 203072 (16714320633,16714335774) → Bracket 204096 (16701354684,16701369891) := by
  have hm : (compositeMask 203072 1024 divisors)%2^1024 = 0xfffffff7f7ff7fffff77df7f7fdffdf5fffdf7fffffdff5ffdfffffddffdfff7ffffdffd7fffdfffd77dfffffffffffdffffffffffdf75dffdfff7fdffffff7ff7fdf7ffdffff7ffffffffffffffffd7fdffff5ff5fffffdf75ffff7fd7fd7fff5df5fffdfff7ffffffdfffdf7dfdd7fffff7fdfffffffdfffffdfffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment204096 : Bracket 204096 (16701354684,16701369891) → Bracket 205120 (16688299558,16688314838) := by
  have hm : (compositeMask 204096 1024 divisors)%2^1024 = 0xff7f7dfffdffdf7ffff7fd7ff7ffffffff77dffffff7fff7f7ddffffff7fff7ff5ffffffffdffff7dd7fdfffffff5fffdfff7ff7ffffff7ff7fffffdffff7fdffd7ff77ffff7dffffffffddf5fffff7dffffdffff75f77ffffffdffffdf77d7dfffff5ff7f7fd7fffffffffff7fffdffffffffffffffdff5ff7f7ddffffff7df := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment205120 : Bracket 205120 (16688299558,16688314838) → Bracket 206144 (16674507505,16674522862) := by
  have hm : (compositeMask 205120 1024 divisors)%2^1024 = 0xfffff7fffffffff5dfdffff77f7df7dffdfffd7fdfff77df5ffdfffffdfffffff77fffffff7fdfff7dffffffff7ffff77ffffffffdffff7fffffffff5df7fffdf7f7ff77ffdfffffff7ddffdfdff7ff7ffdf77dfff7fdffdfdf75dffff5f7fffffffdffff7ff7f7ff7fdfffffff7ffdfffdfff7fd7fdfff7fff7ffdf7fdfddff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment206144 : Bracket 206144 (16674507505,16674522862) → Bracket 207168 (16661115813,16661131239) := by
  have hm : (compositeMask 206144 1024 divisors)%2^1024 = 0xfffffff7ff7dfdffffffff7dffdffffddfdffddffffdfffffffffd7ff7dff7df5ffdff7f7ffffffffffff7d7df77ffff77ffffffdffffffffffff7fffffffffff7fd7ff77ffff7ddffffffffff7f7fff7f7fffdffdf7dff7dfff7ffffff7d77f7fff7ffdffff77dfffffffff77f7fd7dff7ff5ffddffdffdf7df7f75fffffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment207168 : Bracket 207168 (16661115813,16661131239) → Bracket 208000 (16649079573,16649095064) := by
  have hm : (compositeMask 207168 832 divisors)%2^832 = 0xdfffffd77ffdf7dff7f7ffffffffffdfdfffff7ffdffdff7ff5ffffffdf7ffff7ffffd7fdfffffff7d7fdfdff7ffdff7fffffddffffdf7ff77dffff5df5ffdf7fd7fdf7dfff7fdfffffdfdfffffdf77fffff5ff5fffff7dfdf7fffdffdfffd7ff7ffffff5f77fffd := by decide +kernel
  apply segment_sound_trim (width:=832) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment208000 : Bracket 208000 (16649079573,16649095064) → Bracket 208001 (16649079573,16649095064) := by
  have hm : (compositeMask 208000 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment208001 : Bracket 208001 (16649079573,16649095064) → Bracket 209025 (16635349900,16635365459) := by
  have hm : (compositeMask 208001 1024 divisors)%2^1024 = 0xefffffeebffffffaffffffebbffffbfffaffeffffffffbefffffffbfbffbffffffbffffbfefefffffaffbffefbfeffffffbbfffeffffaffefffffefffffeffbebfebeeffffefbafffefefffffefffebbfbffbffffffeefffbfeffffbfbafffefefffffbfbeefbfffeffffffffffbebfefeffbffbfffffefbfefeffeffffffefa := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment209025 : Bracket 209025 (16635349900,16635365459) → Bracket 210049 (16620907497,16620923129) := by
  have hm : (compositeMask 209025 1024 divisors)%2^1024 = 0xffefbffbfbfffffbbefbffbefffbfebfefffffffbfffffeefbffefffebeefeffeffffbbfffffbfffffaffbefffbfffeffbffbfbfffafffffefffebfebbffefbfefffbffffeffffefbffbfefeffbffffffefeffeffbffaefbffefbfefbffbffffffebbefefffefbefeffaffeffbefffbffbfffffbfffffffeffffbfbfffffbfef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment210049 : Bracket 210049 (16620907497,16620923129) → Bracket 211073 (16607176723,16607192433) := by
  have hm : (compositeMask 210049 1024 divisors)%2^1024 = 0xfbaffaffbfffffffbfffffffffbeffffbffefbfebbefffffffeffeefffbffbbffafbffffffeffefffffbfbffbeefffffffffbffbfffbffbffbfffebfffffffffefffffefbbfffffbfbbefffbefffffefffefffbaffbffffffebffbfffffbaffffbfffbefffbeffbefeeffffefffebbffeeffefffbbfbbffeefeeffffffbfffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment211073 : Bracket 211073 (16607176723,16607192433) → Bracket 212097 (16594151301,16594167079) := by
  have hm : (compositeMask 211073 1024 divisors)%2^1024 = 0xfffefffffeffffbfefffffffeffffbfeffffefbfebbffffffffaffaefbfbfffffffffefbfeffefeefffffffbefffbbffbfffebfeffffaefffbbffffbffffefffbfebffbfffbffffffffbebefffffeffefffefefbfffffbffffffeeffffeffbefffbefffefbfbffbfffffbeffaffaefffbefbfefffffebffffefffffffeeffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment212097 : Bracket 212097 (16594151301,16594167079) → Bracket 213121 (16582604082,16582619924) := by
  have hm : (compositeMask 212097 1024 divisors)%2^1024 = 0xbffffefbffbffbfffffbffefbbffffbffbeffefffffffffffbefefbefffefeebfffbfbeffbfffffeffbffeffffffffffffffffffeffffbefaffffbfffefbfffffffefbfbeffeeffffffffffffbefffffbffbefefbfefffbbfbffffffbffefffefffffffffffffeeffefffffffffbbffbfffebbffffbfffbeffffeffbfbeffffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment213121 : Bracket 213121 (16582604082,16582619924) → Bracket 214145 (16569103180,16569119095) := by
  have hm : (compositeMask 213121 1024 divisors)%2^1024 = 0xefeefffffffffbbfffefbffbfbfebfeffebbffeffeeffffeebbffeffbfffefffbefffffbffbffefbefffffbfbfffffffffbffeffbefefffffffffffffbfefeefffbfebffbfefffffffeefffbeffbfffffffbfefffbeffeffffffffffbfefbfbffffebfeffefeffbffbfffebeffffbfefbfffefbefefbfeffefefffffeffbebff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment214145 : Bracket 214145 (16569103180,16569119095) → Bracket 215169 (16556756421,16556772411) := by
  have hm : (compositeMask 214145 1024 divisors)%2^1024 = 0xfefeffaffffbffffffffbfefffbffbfffffffffffffefbffffbfffffbbfffffefffffbfbfffbffeeffffbffefbbfffebbffbfbbfffefeefbfffffffbfffefbbefbffbfbfffffbbffeffffffebfffeffbffaffbfbfffaffefbefbffbeffffffffbfbfefeffbffbfffffffffeffefffbfffffbfffbeffffbebffffeffefffbfffb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
