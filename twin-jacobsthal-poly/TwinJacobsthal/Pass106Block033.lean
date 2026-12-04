import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment690988 : Bracket 690988 (13811295902,13811343346) → Bracket 692012 (13808060783,13808108300) := by
  have hm : (compositeMask 690988 1024 divisors)%2^1024 = 0xdffdf7ff7dfffffdffff7fd7ff77df7ffdf7ffffff5dfdfffdfff7ff7fffff77ffff7fd75ffdffddf7dffffdff7ffdf7fffffffff5f7fdffffdfffff7fffffff7fdffffff7ff7fffdfffffdff7fffdffff7ffdf7ddfffffdffdfdfffff7fffffdff7fffffff7ddf5ffffffd77fffdfdff5fffffff7fff7ff7ffdffffffffddff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment692012 : Bracket 692012 (13808060783,13808108300) → Bracket 693036 (13804990415,13805037997) := by
  have hm : (compositeMask 692012 1024 divisors)%2^1024 = 0xffff7ffffffff7ffdf7dfffffdd7fdfffffdfffffff7ff7ffffffdfffffffdff7f7fdfdff7ffdffdf77fffdffffff7ff77dffffdfffffff7fdfff7fffff75fffdfdfffffffffff7f7dffdff7f7fdf7d7fd7fff7fffdf7ffdf7fffdff5ff7dfddffffdff7fffdfffffff7ffffffdffd7dfffffdffff7fdffff7f77f7fffffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment693036 : Bracket 693036 (13804990415,13805037997) → Bracket 694060 (13802004927,13802052579) := by
  have hm : (compositeMask 693036 1024 divisors)%2^1024 = 0xfffff7dfff7ffffffdfffff7dffff7ffffffffffffffddf7ff7f7ffffd7fffdff7dfff7ffffdfff77d77fffffddf5f7dfffd7ffffffdff7ff7dfffffff5ffffffffdd77ffff7fdf7fffffffffffdf7fdffdf5dfffffdfff7dfffdfff7dffffffff7fffffdffffffff7ffffffffff7fd7fdfdffdff7fffff7dfdff7fffdffffdd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment694060 : Bracket 694060 (13802004927,13802052579) → Bracket 695084 (13798825797,13798873522) := by
  have hm : (compositeMask 694060 1024 divisors)%2^1024 = 0xdffdff7ff7fffffddfff75ff7f7ffffdf7fffffff7fffdfffff7d77ffffffff5fffffffffdf5ffff7fff7fffffddffffffffffffffff5fffdfff7fdffdf7ffff77f7fdfdffff7fd7fffff75ff7ffdfffffff7fffdffff77dfdf7ddfdff7df7f7dffffffffdd7fd7ffffffff7fff7dfddffffffffffffffff7fffffff77d7fdfd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment695084 : Bracket 695084 (13798825797,13798873522) → Bracket 696108 (13795731388,13795779179) := by
  have hm : (compositeMask 695084 1024 divisors)%2^1024 = 0x7fffff75ff7dfdffffffff7ffff7ffffffffffffff7ff7fdffff7fffd7df7fffff77ffffffdfdff7ffdf7ffffdf7fffff7fffdffd7fdfff77fffdfff7dffff77dffdfdf7dffffffffffffdf7ff7ffdff7ffff7dfffffff77fffdffdf5fffff7fffd77ffdffddffdffdf7dfff77fffffff7ffffffff7ffffffdff7ffdf7ff7fd7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment696108 : Bracket 696108 (13795731388,13795779179) → Bracket 697132 (13792642450,13792690308) := by
  have hm : (compositeMask 696108 1024 divisors)%2^1024 = 0xf7dff7fffdf7f7fdf7ffdfffdfff7ddffff5ffffffdfffffdfdfffff7ffdd7fffffffd7fffdf77ff5fffdfffffff7dfff7dfffd7ffffff7ff7ffff7dfffffdf7df77ffffffffdfffff7ffdff7dfff7df7fdfffffdfffffdf7ffdff7fffff7dffd7fdf7ffff7ddfffffffdff7f7ddfff7fffffffffffffdfffffffdfffffff7fd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment697132 : Bracket 697132 (13792642450,13792690308) → Bracket 698156 (13789716625,13789764546) := by
  have hm : (compositeMask 697132 1024 divisors)%2^1024 = 0xfffffffffff7ffffff7dfffffd7ff7fffddffff7dfff7df7fff7ffdfffffddffdf7ffdfffffffffff7ff7fffffff7ffffff5fffffdd7fffff7fd77dfdfffffff7dffffffff5ff7f77fffffdfffffff77d77fffffdfffffddf7dffff7ffdff5ff7d7dfffff7fffff7fffff7fffffff77d7fffffffffdf7fdffffdfffffdfffdfd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment698156 : Bracket 698156 (13789716625,13789764546) → Bracket 699180 (13787032534,13787080514) := by
  have hm : (compositeMask 698156 1024 divisors)%2^1024 = 0xffdffdf7fffdfff7dfffffdffddfff7dfffdfffffff7dffff7dfffffffff7fff7ffff77f7fffffffffdfffff7dffffffffff7dffffffffffdf7fdffdfffffffdfffdffdffffffffffff7fffff7fdfff77f77dfff7fff7f7ff7fffff7fdffff5dffffdf7fff7ff7ffff7fdffff7ffddf7ffdff5ff5ff7fffffffffffff7ff7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment699180 : Bracket 699180 (13787032534,13787080514) → Bracket 700204 (13784155797,13784203837) := by
  have hm : (compositeMask 699180 1024 divisors)%2^1024 = 0xd7ffffff7fffffffffd7fffdf77ff7d7ff7fdfffffff7fffffdffffffff7dfdf77ff7ffffffffffffffff7fffffffff7dfffffd7fffff7ddfffffdfff7fdffdfffffffffffdfdff7ffdffffffffdff7ffdfffd7fd7dff7fffdfffffdf7ffdf7dff7fffffdffff77df7fffff7ffff77ffff7fd7fff7fffdffdffffddf7ffdf77f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment700204 : Bracket 700204 (13784155797,13784203837) → Bracket 701228 (13781205262,13781253369) := by
  have hm : (compositeMask 700204 1024 divisors)%2^1024 = 0x7d7fdfffffff5ffff7ff7ffffffdffffffdffffffffff7ffdff7ff5fffdfffffff7ffdffddfff7ff7fdfff7df7ffffdffdf7ffff7fdffdfdfffff7f7fffffffdfff7ffffdfdfffffff77df7ffffffdf7ffdd7fdfffffdfff7fffff7ffffff7ff7fffffddf7ffffffd77ffff75fffff7f7ff7ff77fffff5ffffffffddfdf7ff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment701228 : Bracket 701228 (13781205262,13781253369) → Bracket 701587 (13780065743,13780113876) := by
  have hm : (compositeMask 701228 359 divisors)%2^359 = 0x7d7ffffffdffff77fffd7fdfdff7dffffdf77fffff5dffd7fff7dffff5fffdffdfffffff7f7ff7ffffdfffffff := by decide +kernel
  apply segment_sound_trim (width:=359) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment701587 : Bracket 701587 (13780065743,13780113876) → Bracket 701588 (13780065743,13780113876) := by
  have hm : (compositeMask 701587 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment701588 : Bracket 701588 (13780065743,13780113876) → Bracket 702612 (13776925902,13776974105) := by
  have hm : (compositeMask 701588 1024 divisors)%2^1024 = 0xf7f7fd7ffffffdf7ff7fdf7df7f7dffffffdffff7ff7d7fffdf7fff7ff7fffffdd7ddfdf7fd7ffffff5ffdffdffff7ffffff7f77dfff7dffffffff5f77ffdffdfffffdff7fffffffffffdf77ffffffffdf7df7fffffffffff7ffffdffff7fffffdffff7ffffff7f7ffffdffffdff7ff7f7ff7fffdff5fffdfffffd7dff5fffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment702612 : Bracket 702612 (13776925902,13776974105) → Bracket 703636 (13774143731,13774191995) := by
  have hm : (compositeMask 702612 1024 divisors)%2^1024 = 0xf7ffffffffffffffffd7ffffdf7fffffff7fdffff7f77ff7dfffffff7fffdfff7ffffdfdffff77dffdfdfffffdff7fffdf7ff5f7df7fffdfffffdffffffd7ff75dffffffffdffffffffff7dffffdfffff7f7ffffffffffdfffffdffffdf7dffdfffd77ffff7fdfdf7fff7ffdfffffff7fd7fdfff7dffff77f7fffffffffff7fd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment703636 : Bracket 703636 (13774143731,13774191995) → Bracket 704660 (13770857741,13770906080) := by
  have hm : (compositeMask 703636 1024 divisors)%2^1024 = 0xdff7ffffffdfff7fdffd7fd7fff5fffff7dfff7ffffffdfffdfdd7dfffff7ffff7dffffffffdffffffffdffdf77ff7d7fdffff7f7fdfff7dfffffdf7dfffdfdffdff7ffdf7fdfff7fffdff7ffffffd77dfdf7ff7fdfffffdfdf7ffffffff77dfff7fdffdffdffdffff7ffffffdffffff7fdffffdffdff5ff7f7ff7dff7dfff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment704660 : Bracket 704660 (13770857741,13770906080) → Bracket 705684 (13767928426,13767976831) := by
  have hm : (compositeMask 704660 1024 divisors)%2^1024 = 0xffffffffff7ff7fffdfffffffffffff7fffffdffdfffff7d7ffffffdfffffdff7dffdf7ffdfffffffffffffffffdff7ffdfffdfdff7ff7ffffffffdffdf7fdffd75fffffdff7f7dfffdffff7dffffdff7ff7ffdd7ff7ddf7ffffffff7ffddfffffffdfffffff75dfdff7dfff7ff7ddfff75f7fdfff7fff7ff7dffffff7dffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
