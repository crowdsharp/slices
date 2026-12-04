import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment971432 : Bracket 971432 (13136902445,13136967671) → Bracket 972456 (13134740057,13134805357) := by
  have hm : (compositeMask 971432 1024 divisors)%2^1024 = 0xfff7ff77fffd77ffffffdffffdf77dfdff7dffffffffdf7f77ffffffd7dfffff5ffffffff5fffffdd7fd7dfffff7ff7f7fffff7fff5ffdfffdffdfddffff7f7ff7dffddfff77ffffffff7df7fffdffdfffffffff7fff7f7dfffffff7fdfff7dff7ffffffd7ff7fffffffffff7ffffdf5ffdffffffdfdffdff7f77dfffffffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment972456 : Bracket 972456 (13134740057,13134805357) → Bracket 973480 (13132877205,13132942569) := by
  have hm : (compositeMask 972456 1024 divisors)%2^1024 = 0xfffff7ffff7fffdff5ffdff7ffdf7fffffffd7fdfffffffdf75fffffdfffffffffdffffff7fdfdffff7ffffdfffffff7fffdfdd7fdf7fffd7ffffff5ff7ffdff7fffff5fffffffffd7ff7fffdfffff7ffdf77fffff7df7fffffffffffffffdffffdffff77fffdffdffdfff7fd7ff7fffddffffdfffffdfffffffffdffdfddfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment973480 : Bracket 973480 (13132877205,13132942569) → Bracket 974504 (13130989692,13131055114) := by
  have hm : (compositeMask 973480 1024 divisors)%2^1024 = 0xfdfdfffdfff7fff7df7ff5f7fdfff77fffff7ffffffdffdfffffdfff7ddfdffdffffffffdfffffdff5ff7d7ff77dfff7fff7fffdffffff7fdffdfdfffffdf7ffffffffffdfffffffff7fffddf7ffffffffdfffdfff7fdffdffd7dfffff5fffffff7ffffffff7fdffdffdffffff7fffffffdf7ffffffdfff7fdfdf7ffffffff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment974504 : Bracket 974504 (13130989692,13131055114) → Bracket 975528 (13128781146,13128846638) := by
  have hm : (compositeMask 974504 1024 divisors)%2^1024 = 0xf5ffdffddfffffff7fffff7df7dfffffffdf77ff7fffff7ffff7fdffffff7ddfff75fffffffffdffff7df7dfffffdf7fffdffffffffffdf7ff7fffddfffffffdf7ff7fdf7df5ff5fffffff77fffffff77f7df75ffdffdfffd7fff7ffffffdffdffd7fdfffffd77fffffffffffdd7ffffffffffff7f7fdffff7df7ff5f7fffdf7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment975528 : Bracket 975528 (13128781146,13128846638) → Bracket 976552 (13126898115,13126963668) := by
  have hm : (compositeMask 975528 1024 divisors)%2^1024 = 0xfffdfffffdffdffdf7df7ffddf7f7ffffff7f7fffffffdffff7fffffffffd75fffff7f7fffdfffff7ffff7fffdf7fdfffffff7ffff7fdfdf7fd7ffffffffffff7dffffddffff7ffdff7fffff5ffffffff7d7fff7ffdffdff7ffff77ff7f7dfffffffffffff77f7ffffffdff7ffff7fdffdf7ffdff7ffff7fffdffffffd7fffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment976552 : Bracket 976552 (13126898115,13126963668) → Bracket 977576 (13125178482,13125244090) := by
  have hm : (compositeMask 976552 1024 divisors)%2^1024 = 0xff7ffffff7fffdfdf7ffffffffffffff7fdfffffd77ffffffffdf75f7ffffff7fffff7ffffffdffdfff77dfffffdf7ff7f7fff7fffd7fffffffff7ffff7fffdffdff7fffff5fffffff7fffffffdf7fffdfff7fdffffff7ffffffddffffff7dffff7ffffdffffffffffff7dffdff7ffffffdffffff75fffdfff7dfffffff7fd7d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment977576 : Bracket 977576 (13125178482,13125244090) → Bracket 978600 (13123138906,13123204580) := by
  have hm : (compositeMask 977576 1024 divisors)%2^1024 = 0x7ffffffdffffffdffffdff7ffff7ff7dff7dfdfffff7ffdff7ffdfffffff7fd77dfff7ffffffff77dfdfffffff7dff7dfdf7ffffd7ffffdf5ffffffffdfffff7ff5d77ffddfddf7ffdf77dfffffff7ffffffffff77fffffdfffdffffdffdffff7ff7dff7ff7ffffffdfff7fffff77fffffdffdff7fffffffffdffff5fffd7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment978600 : Bracket 978600 (13123138906,13123204580) → Bracket 979624 (13121155337,13121221079) := by
  have hm : (compositeMask 978600 1024 divisors)%2^1024 = 0xffffffffffffff7ffddf5ffdff7ffffffffdff7ffdffff7fff7ffff7fffff7ddfdffff7ddf7ffdfffff7f7fdffdfffffffdff7f77dffdffdf7f77fffffffffdfdf7fdfffffff5fffffdf7ffffdfddfffffdffffff7fff7ffdff7fffff7ff7f7fd7ff7fffdfffff5fffffdfffffdf7fff7ffdfffdfdf7ffffffff77fffff5f7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment979624 : Bracket 979624 (13121155337,13121221079) → Bracket 980648 (13119495494,13119561293) := by
  have hm : (compositeMask 979624 1024 divisors)%2^1024 = 0xfdffffdfffff7d77f7ffffdfdfffffffffff7ff5ffff7ff7fdffff7f7dfffdfdfffdfff7ffffffff7dfffff7dfffffffdffdfffffff7ffffdffff7dfff7fdffdf7ffdff7fffffdff5fffff7ffff7fffffffff7fffdffffdffffffd7ff7fffdf7fdffffffffff7ff7ff7ffff7ffffffdff7ffffffdfdffff7fffffffff7ffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment980648 : Bracket 980648 (13119495494,13119561293) → Bracket 981672 (13117463166,13117529025) := by
  have hm : (compositeMask 980648 1024 divisors)%2^1024 = 0xffffdfffdfff7ffffd7ff7fdfdffffffffff77dfffffdffdfdf7fff7f75ffff7ffffdf7ffddfffffffffffff7f7fdffd77ff7f7ffffdffffdffdff7ff7ffdfffff7ff5dffffffffff7ffddf7dffdffdfff7df7ff7ffffffff7dffffffffdff5ff5df7ffffffff7ffff77fffff5ffffffdffffffffff5ff5f7ffffd7fdfffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment981672 : Bracket 981672 (13117463166,13117529025) → Bracket 982696 (13115593474,13115659389) := by
  have hm : (compositeMask 981672 1024 divisors)%2^1024 = 0xdf7ffffffffff7fdffdfdff7ffdffdd7ff7fffffffffffffffddffffffffdffffffffffff7fdffdffff7ff7f75fffdffffdffffffd7fffffffff7ffdd7fffff77ff7ffff77ffdfffdfff75ff7ffff75dffffffffdfffffffff77fffdffd7dfffff7dfffffd7fffffffffffffff7df5ffdffffffdfffffffff7fffdf77df7f7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment982696 : Bracket 982696 (13115593474,13115659389) → Bracket 983720 (13113645966,13113711944) := by
  have hm : (compositeMask 982696 1024 divisors)%2^1024 = 0xffffd7fffffffff7fffffffffdffffdfffd7ffffdfffffd77f7dfffff7ffffffdffd75ff5fffff7ffffffdf7f7fff7fffd7fdffff7fffffff7dffff77dfffffdffdfdff7dffffddfdff7f77dfffffff7ffdf7fffffffffffffffffffdfdf7ffffff7f7ffffdf7fffffff77ffff75ffdff7fffdffdf7dfdff7fffdfffffffff7d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment983720 : Bracket 983720 (13113645966,13113711944) → Bracket 984744 (13111674162,13111740201) := by
  have hm : (compositeMask 983720 1024 divisors)%2^1024 = 0xffdffffff75ffdfffff7fffffffffffdf7fffdf77ffff7ffffd7fffffffffdf7fdffffddffffdff7dfdf7fdf7f7fff7f7ddfddfdf7fff7d7ffffffffffdffdfffffff7ff7fffffff7fffdfffff7d7ffffff7f7fffff7ff7fdffffdff7ffdf7ffffffff7ffffdf7ff7ffffffdffff5ffdfffffff7ddf7ff5f7df7fffffffdffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment984744 : Bracket 984744 (13111674162,13111740201) → Bracket 985768 (13109731355,13109797461) := by
  have hm : (compositeMask 984744 1024 divisors)%2^1024 = 0xff7fffdffdf7ffdf7fffff7ff7fdffff7f7fffdffddffffff7fffff7fff5ff7ffff7df77ff7f7ff77ffdfffdfff77ffff7ffffff7ff7f7fffff7dff7ff5fffffdffffffff7dfffffffddffffff7ffffdfdffdffdffff7fff7dfffffff7ffdf77ffffffffff7ff7fff7f7dd7ffffffddffff7df7ffffffdfffffffffffffddfdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment985768 : Bracket 985768 (13109731355,13109797461) → Bracket 986792 (13107657940,13107724112) := by
  have hm : (compositeMask 985768 1024 divisors)%2^1024 = 0xfff7ff7f7fdffdfdff5ff7ffdffffffff7fffdfdfffdffff5dffdffd77ffff7fdfff7fd7fdffffdf7fffffffdfdffdf7fffffffffdffff7ff7dfffffffffff7dfff7fdffff7fffffdf7fdf5ffdffffffd77df7fffdffdfffffff7fffdf7fffff7fffffdd7fd7ddffff7ffdfffdffff7fffffdf77fffffffffff7ff7f7fff5fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment986792 : Bracket 986792 (13107657940,13107724112) → Bracket 987816 (13105852370,13105918605) := by
  have hm : (compositeMask 986792 1024 divisors)%2^1024 = 0xfdf7ddfffffffffffff7fffffdfffdfffffffff7ffffff7fffff7f7df7ffffff7fffdfdff7ffdffff7fffdff7dfffffdffffffffff7f7ffffdfdfffffffffdfff7dffffffffff7fffff7fff5ff7d7fffffffffff7fff7fffffddfdf77ff7dfdff7ffdf7fdfffffdf5ffff77fffdfdd7fffff7ffffffffffdf5ffdffff7dffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
