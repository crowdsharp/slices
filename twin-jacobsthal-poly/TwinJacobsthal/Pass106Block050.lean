import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment957031 : Bracket 957031 (13165817785,13165882089) → Bracket 958055 (13163755444,13163819814) := by
  have hm : (compositeMask 957031 1024 divisors)%2^1024 = 0xebeeffffbffefffefffbfffefbbffbffffbffffffbffbeffffeffffffebfefffffffffbbfffeffffeffbffbebfffffffffefffebffffffeffaffefffffefbbeffffbffffffeffffffffffffffffaffefbbeffffffffffbffbffbefffbffffffbfffffefffefbffffbfeffffbffbffbfbffffefbffeffaffbeffffeffefffebbe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment958055 : Bracket 958055 (13163755444,13163819814) → Bracket 959079 (13161778004,13161842434) := by
  have hm : (compositeMask 958055 1024 divisors)%2^1024 = 0xfffffffffffffffffbffffffffbeefbfffffaffbffffbbffefbefffffbefffbfeffeffffeffbffffffffeffbffffffffbefefbafffffffbfeffffbfffffffbfffffbaebfffeeffffaffefbffffeffffefffefffffffbffbffafbbefeefbefefbfffffbffffffafffffffffffbffffbfeffffeeffffbfffebfffffffffffffefb := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment959079 : Bracket 959079 (13161778004,13161842434) → Bracket 960103 (13159720690,13159785186) := by
  have hm : (compositeMask 959079 1024 divisors)%2^1024 = 0xffffffbfffefbbfffeffebfffffffffffbfffbefbffefbfefffffefefbaefffffffefffffbfbffffefbffefffffbffeefffffffbfbbfffefffffffeffbffefbfffeffffbffffffbffffffffffbfebaefbffbffffffffffffffbefbfbeffeffefbfeffffffffffeffaeffffffbfefeffafffffeffbffeffbeffefffffffefbfef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment960103 : Bracket 960103 (13159720690,13159785186) → Bracket 960167 (13159556214,13159620715) := by
  have hm : (compositeMask 960103 64 divisors)%2^64 = 0xfffeffebeffaffff := by decide +kernel
  apply segment_sound_trim (width:=64) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment960167 : Bracket 960167 (13159556214,13159620715) → Bracket 960168 (13159556214,13159620715) := by
  have hm : (compositeMask 960167 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment960168 : Bracket 960168 (13159556214,13159620715) → Bracket 961192 (13157419577,13157484146) := by
  have hm : (compositeMask 960168 1024 divisors)%2^1024 = 0xd77fffff5f7fd7dff7dfdff5f77ffdd77ffffffdffdffff7ff5f7dfffdffffddf7fffffffffdffffff7ffffffddffffdf7fdfffffff7fffffdffffffdf7ff7ffdff7fffd77dffffffffdfdf7dffdffffffffff75fffff5dffffff7fffffffffff7ffffffdf7fdffffdffdff5fffffff7dffffffff7f7ffffdffdffff7f7fffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment961192 : Bracket 961192 (13157419577,13157484146) → Bracket 962216 (13155285437,13155350072) := by
  have hm : (compositeMask 961192 1024 divisors)%2^1024 = 0xffffdffffdfffdfffffff7ff7ffff7ffffdfff7ff7fdfdfffff5fffd7fdfdfffdfff7dff7fffffffffff7f7fdfdf7dfffffdd7ffffdf7dfdffdff7f7ddffffff7ff77f7fff5dfff7ddf7f7dffdffffffff7fffd7fff5ffff77ffff7ffffff7d77ffff7ffffff5dfffffffffffff7ffff7dfffffff7ddfffffff5fffffffffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment962216 : Bracket 962216 (13155285437,13155350072) → Bracket 963240 (13153235888,13153300591) := by
  have hm : (compositeMask 962216 1024 divisors)%2^1024 = 0x7ff77ff7ffff77dfdff7ffff7ffffdffff7dffffffffffff77ff7ff7fffffdfffff7f77ffffffffdff5f7fffffffd7dfffff5fffffff7fff5f77fffffff77dfffffffffffff5df5fffdffffff77dfdf7fff7fffdfdffff7dffffffdf7dffffdf7fd7ff7dff7ffddffffffffffff7ffffdfffffffdf7ffffffff7fdfff7ddffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment963240 : Bracket 963240 (13153235888,13153300591) → Bracket 964264 (13151188805,13151253572) := by
  have hm : (compositeMask 963240 1024 divisors)%2^1024 = 0xd7dffffffff5df7f7ffffffffffd7fffdffffffffdfffdfffffffdff7ff7dffdfffffff7dfffffff7ffffffdffd7ffffdf7f7fff7d7ffffdf7ff7dfff7fff5ff7ffff7ff7fd7dff5fffff7f7dff7ffdfffff7dffffdfffff7ffffffffffffff5f7fdffffdffffffff7f7ffffdffff7ff7fffdf5ff7f7ff7fd7fff7ffffffdffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment964264 : Bracket 964264 (13151188805,13151253572) → Bracket 965288 (13149062450,13149127286) := by
  have hm : (compositeMask 964264 1024 divisors)%2^1024 = 0xfffff7fffdfffdf7fffffddf5ff5f7fdfff7fff7ffddffdffd7ffffff7ff7fffff7fffffffffdfdd7ffffff7df7ffdfffdfdf77f7fdfffffffdf7ffffffdf77fffffddfffffffdffff7ddfff7fffdfffffdffffffdffffdf7df7ff7ffffff7ff5ff7d7ffffffff7ffffffdff7dffffffffffdff7df7ff7dfffffdf7dfdf7fff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment965288 : Bracket 965288 (13149062450,13149127286) → Bracket 966312 (13147183700,13147248600) := by
  have hm : (compositeMask 965288 1024 divisors)%2^1024 = 0xf7ffdfffff7ffdfffdfdf7dff5ffdf7fffffffdfdff7fffffddffffffffffffffffdffdfffd7ffffdf7ffdf7fdffffff7fffffffdffffffffdf7f7fffffffffdff7ff5dfff7fdfffffffff7fffffffdffff7ff7f7fff5ff7f7ffffffff7fff7fffdfff7ff7fff7f7fff7ffdff7ffdf7ff77d7ffffffdffdffffffdffdfff7ff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment966312 : Bracket 966312 (13147183700,13147248600) → Bracket 967336 (13145279943,13145344900) := by
  have hm : (compositeMask 966312 1024 divisors)%2^1024 = 0xdf7d7ffffdfdffffffd7ffffffdffffffdfffffff7fffffff7fdffff7fffffffffffdffdfffffff7fff7df7ffff7fdfffffdfff77df7ffdff7ff5f7ffffffffffdfff7ffffdfffffff7fffff7fffffffffffdfffd7dfffff7ff5dfffffff7fffffdff7ffff7dffdff7f7fdffff7fffff7f7ff7fdfdffdff5dffffdf7fdfff77d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment967336 : Bracket 967336 (13145279943,13145344900) → Bracket 968360 (13143134182,13143199209) := by
  have hm : (compositeMask 967336 1024 divisors)%2^1024 = 0xfdffffddfdff7ff7f7fffdf77ff7ff5fffffdfffdfffffdfff7ff7ddffffdd7fdffdffffff7ffffdfff7ddfff77ffff7fffdff7ffdf7ff7fff7fffffddfff7ff77ff7f77fffffff7dffff7fd7ff7fffdffdff7dffffff77ffffffff7ffff7fffff7fff7ffffffffdffff77dfdffdfffff7f7fdffd7ffffffdf7ffffff5ffdfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment968360 : Bracket 968360 (13143134182,13143199209) → Bracket 969384 (13141235105,13141300194) := by
  have hm : (compositeMask 968360 1024 divisors)%2^1024 = 0xfdffff7ff75fffffffffdfffffff7ff5dfff7dffffffffffffd7ff7ffffff7f7fffddffdfff7ff7ffffdfddffffff7fffffffff7f77ffff7ffffdf5ffdffff7ffffdffffff77f7fdfdfffffffffdfffffff5fffdfff7fdffffff77ff7dfffffffffffdffffdf7fdffffdfffd7fff5fffff7ff7f7ffffdf7f77ffffffdfddffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment969384 : Bracket 969384 (13141235105,13141300194) → Bracket 970408 (13139202798,13139267955) := by
  have hm : (compositeMask 969384 1024 divisors)%2^1024 = 0xffff7fffffffff7ffffffffdff7dffff7ff7d7ff7fdf7ff5dffdfffffffffffff7ffdfffff7ffff77fffdf5ff7f7ff77ffffffffdffdfffffffffffdf77f77fffdffdfdf7ff7ffffffdffdffdf7fffff77dfff7ffffd7dffffffff5f77fffffddfffffffff7dfffffdff7fffffdfffffdf7dfffdfff7ddfff7fd7fdfff77ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment970408 : Bracket 970408 (13139202798,13139267955) → Bracket 971432 (13136902445,13136967671) := by
  have hm : (compositeMask 970408 1024 divisors)%2^1024 = 0xdff7fffdffd7dff7ffddfff7ffffffdffff7fd7dff7ff7ffdfffffff7fdffffdf7fffddf5fffffff7ff7dfffdfff7fd7ff7fd7dfffff5ff7fffd7dffff77ff7fffdf7ffff7dff7d7ff7fffdffddfff7dd7fdfffffff7fffffdfffff7ff7ffff7fdfff7fdfffffff7ffff7fdffdffdffdffffffffffdffdffdffdff7dfdff5fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
