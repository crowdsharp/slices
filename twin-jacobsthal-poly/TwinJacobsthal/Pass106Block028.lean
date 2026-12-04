import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment614058 : Bracket 614058 (14055503444,14055545959) → Bracket 615082 (14052118979,14052161558) := by
  have hm : (compositeMask 614058 1024 divisors)%2^1024 = 0xfffdfff7dfffdffdffffffffd7fffdffffffffdff7f7fff7ff7fffdffd7dfffdfffffffffffff7ffdf77d7ff7ff7fff7f7ddffdffd7fffdf7fdf7d7fffffffff7d7fffdffddfffffdffffdf7fffffffff7ffff77fffffdff7ffffffffff7ff7fffff75ffdffdfffffffffffdffffffffdd7fdfff7ddfff7fff7ff7f7ffffdfdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment615082 : Bracket 615082 (14052118979,14052161558) → Bracket 616106 (14048604038,14048646685) := by
  have hm : (compositeMask 615082 1024 divisors)%2^1024 = 0xdfffffdf77fffdfffffdfffffdf7fffffdfffff7f7ffffdffdffffddfff7ffffffff75f7ffffdf7ffff7df7fd7ddfdff7ff7ffffffd7fff7ffffffffdf7fdfdfffff7ffff7fffdffff7ff7ff75ffdf7fffff7ff7ddfff7fd7ff7fdffdfffffd77fffff7ffdff7ffff7fdf7ffff77fffffffffdffffff7fdfff7ffffffdd7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment616106 : Bracket 616106 (14048604038,14048646685) → Bracket 617130 (14044549028,14044591754) := by
  have hm : (compositeMask 616106 1024 divisors)%2^1024 = 0x7fdffdffffdff7fffdf5ffdffdfffdffd7dfffffff7fdfdff7fffff7ff7ffff7dfffff7d7ff7ffffffdf75dfff7ff7fff7ff7df7ffdfffffff77fffffddffffffffff7f7fdfffffffdff7f7ddf7df7ff7f7fffddffffdf7ffffd7fff5dffffdf7fffffffdf7f7dffff7ff7fff7fffdfff7ddfddffffff7fd7ff77ff5ff7ff7df := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment617130 : Bracket 617130 (14044549028,14044591754) → Bracket 618154 (14041001950,14041044740) := by
  have hm : (compositeMask 617130 1024 divisors)%2^1024 = 0xfffffdffdffffffffdfffffff77f7fd7ffffffffffdffdfddfdffffffff7ffffffdfdf7fff7ffdfffffdff7f7fdfff7fdf5ffffffdfdd7fdfdf77f77ffff7ddffffffffffffffdfdffffffffff7dff7ff7ffffffdf5dfff7dffff7fffdff7ffdffff7ddffff5f7dfffdffff7ffff77ff7f7ff75fffffffffd7ffffff7f7dfffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment618154 : Bracket 618154 (14041001950,14041044740) → Bracket 619178 (14037688713,14037731570) := by
  have hm : (compositeMask 618154 1024 divisors)%2^1024 = 0xff7fdffffdfffff7dfffffffdffdf77fffff7dfdff5ff7dffdfdfffffff7ff7fff7ffffffdfff7fd7fdf7f7fdfffffdfffffffffffffffffffdffddfffffdfdffffffdf7fffdffffff75f77dffdffdffffff7ff7ffffffffffdfffffd7fff7f7dfffffff7fff7ff5ff7f7dffdff7ffdfffd7ff77fffff5ffffffdffffff7ff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment619178 : Bracket 619178 (14037688713,14037731570) → Bracket 620202 (14034427066,14034469985) := by
  have hm : (compositeMask 619178 1024 divisors)%2^1024 = 0x77ffdffdff5ffffffffff7dffdfffffffffffdffff77fffffddffdf5ffdfffffffffff7ff7ff7ffffffdffff7f7fdffdf5dfff7ffffdfdff7ff5ffffffdffff7df7ff7ff7ffffffff7f7ddfff7dff7ff7fffdf7fffffdffffffff7dffffffffffffffffff7dffff7fdfffffffdffff77dfffffd77ff7f7dfffffffffdffff5f7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment620202 : Bracket 620202 (14034427066,14034469985) → Bracket 621226 (14030854910,14030897894) := by
  have hm : (compositeMask 620202 1024 divisors)%2^1024 = 0xdf7fffffffffffffffffddf7ffff7fff7ffdfffffdfffdffd7ff77dfdffff7fffff7fdfff77fffd7ffffdffff7ffff7fffddf7f7ffffffff75ffdfffdffdfff7fffff77fffdfdf7fdfdfffdffffdfffffdff5f7ff7fffdffdffdfffdfffffdf7ffff77f7fff7ff7f7fdf7ffddfdfffff7ff7dfdf7ffffffff7fdffd77dffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment621226 : Bracket 621226 (14030854910,14030897894) → Bracket 622250 (14027334935,14027377986) := by
  have hm : (compositeMask 621226 1024 divisors)%2^1024 = 0x5d7ffffffffffff5ff7fffd7dffff77dfff7dffdffff7dfffd7dfffffdff7ff7ffdffffffffff77ffdff7ffff7fdffd7ffffffff7ff7ffffdffffdff7ff7f7fdffff7fffd77fffdfdfffffff7fd7fd7dffffffdffffffffff7ffdf7fffffffffff7ff7fdfdffddfdfffffff7fffdffdf7ddf7ffff7fff7ff7ffffffdffff5ffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment622250 : Bracket 622250 (14027334935,14027377986) → Bracket 623274 (14024361884,14024404992) := by
  have hm : (compositeMask 622250 1024 divisors)%2^1024 = 0xf7d7fffffffff7ff7ffffffffdfffffffffffffffdffffffffdffd7fff7fffdf7f7df7fdffffdff7ffdfffdffffff7ff7fdffff7ff7ffffffff7ffff7ff77fffffdfffff7dfff7fffffffff7dfffffd7fff5f7ddffffff7dff7ff5ffff7fdf7ffff7fd77ffffffffffffdfffffd7ffffffdfffdfff75ffff7ff7fffff7ffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment623274 : Bracket 623274 (14024361884,14024404992) → Bracket 623709 (14022787402,14022830538) := by
  have hm : (compositeMask 623274 435 divisors)%2^435 = 0x7fdfffd77d7fff7ff7f7ff77fffffdffffffdffffff7dff7ffffffffff7fffffffff7dfdf7fff7f7ddfffffff5ff7ffdf7fffddfdff5f := by decide +kernel
  apply segment_sound_trim (width:=435) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment623709 : Bracket 623709 (14022787402,14022830538) → Bracket 623710 (14022787402,14022830538) := by
  have hm : (compositeMask 623709 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment623710 : Bracket 623710 (14022787402,14022830538) → Bracket 624734 (14019013822,14019057028) := by
  have hm : (compositeMask 623710 1024 divisors)%2^1024 = 0xddf7ff5fffffdfffdffff7dffffffffdf5f7fff7ffffffff5ffff77f7ff7fdfdff5fffdfdfffffdffff7fdffffffffffdfffd7fdf5ffffffff7dffdfdff7f77ffff7ddfdffffffdfff7fdf7ffdfffff7f7ffffdffff5ff7dfffffdffff7df7ffdf7fdfff77dfffffff7ff5ff5fffdffdffffffffdfffffffddfdfffdfff7dd7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment624734 : Bracket 624734 (14019013822,14019057028) → Bracket 625758 (14015875020,14015918287) := by
  have hm : (compositeMask 624734 1024 divisors)%2^1024 = 0xffffffffffffffd7fffffffd77ffdf7ddf7ff7fffd7ffffffffffdfff7ff7fdffff7df7fffffdffffffffff7ff7ffffff5fffdfdfffffdffdfffffddffdfff7fff7dffff7ffdffdf7fd7ffffffff77fffd7dfffdfffffdf7fffff7fffffdff7ffdf77ff7ffffffffff7fffffffffffffdfddfdff7ffff7df7ddffff7dffffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment625758 : Bracket 625758 (14015875020,14015918287) → Bracket 626782 (14012608003,14012651332) := by
  have hm : (compositeMask 625758 1024 divisors)%2^1024 = 0xffdff7ff7f7fffdff5ff7f7ddffffdffffffff5d77d7fd7fff7fffffffffdf7ffdfffffff7ff7fffffffdffffffffffff77ff7ffdfffdf7f7fdf7fffffffffffff7fdffdfffffffdf7fd7ff77ffdffdfffffff77fffffffffffdffdffff7ffffd7ff7fffdff7fffffddffdfff77fffffdffdff7fffff7dffdfdfffff7ff7ffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment626782 : Bracket 626782 (14012608003,14012651332) → Bracket 627806 (14009302353,14009345748) := by
  have hm : (compositeMask 626782 1024 divisors)%2^1024 = 0xfd7ddfff7fffff7fff7ff7ff7ffffffff7df5fffdf7fffd7dffff7fffffffdffdf7ffffffdffffdff5fffffff7fff7fffffffffdfdd7fffff77ffff7ffffff7f7ffffd7ff7dfffffdff7ffff7dfffff7dfffffdfdffdffff7fd7dff5ffdffff7fffff7ffffffdfffffddf7dffff7f77ffffffdffffff7fffff77fffff7ff7ffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment627806 : Bracket 627806 (14009302353,14009345748) → Bracket 628830 (14006136677,14006180135) := by
  have hm : (compositeMask 627806 1024 divisors)%2^1024 = 0xffdfdff5ffdd7ffffd77fffffff7ff7fdffdf5f7ffffdffffffffffffffdfdfffff7ffdfffffffffffdf7dff7ffffffdffffddfffffdfdffdf7fdf7ffffffffdffff7ff7ffffdf7ffffffdffd77dfff77dffdfffffffdffdfffffff77ffffffdf7d7ff7fff7f7fffffffff7ff7f7ddfffffdfdff7fffffffffdffff7ffffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
