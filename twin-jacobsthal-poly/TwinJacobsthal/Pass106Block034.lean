import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment705684 : Bracket 705684 (13767928426,13767976831) → Bracket 706708 (13764809311,13764857781) := by
  have hm : (compositeMask 705684 1024 divisors)%2^1024 = 0xf7fffff7fdfdffffffd7fdfdff7dffffffffdfff7fffff7fff7f7ff7dffff7ffffffff7fdfff7ffffffddffdffffdfffffddfddf7f7fff7ffdfffffdfffdf7dfdff7fffff5f7fdfdfffdfdff7fffffff7fff5ff7dfff7fdf5ffdfffdf7fffdffdffff7ffff7fff7ff7f7ffffdfdd7dffffffff7d7fdf7ff7ffdfffffdfffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment706708 : Bracket 706708 (13764809311,13764857781) → Bracket 707732 (13761889988,13761938523) := by
  have hm : (compositeMask 706708 1024 divisors)%2^1024 = 0xff7df7ffffdf7df5fffdf7ffdf7ffffffffffffdff5ffff7fff7fffffdffffffff7f7ffffdf5fffff7fffff7fffff7fffdffffdfffff7dfff7fffdffdfffffff7ffffdf7ffdffff7dff7ff7ffdf7ff7ffffff7fffdfffffd7fff7ff7ff7ffdffdffff7ffffd7df7fdfff7ffffffff7ddfdffffffdfdf7fffff7dd77ffddffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment707732 : Bracket 707732 (13761889988,13761938523) → Bracket 708756 (13758586871,13758635481) := by
  have hm : (compositeMask 707732 1024 divisors)%2^1024 = 0xf7fffdfffffff7ffdfffff7ffff7dfffffffffd7dff7ffdf77fffffff7fdffffddffd7dfffdffffdffffffff7fffffff7fd7df77ffdffff7fffdf77ffdffff7ffffdf5fffff7ffff7fff5fffff5f7ff7fdffff7ffffffdfdd7dff7f7df77fffff5ffdffdd7ff7ddf7ff7fffff7ffddffdfdffff77ffdffddfdfffff7ffdf7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment708756 : Bracket 708756 (13758586871,13758635481) → Bracket 709780 (13755755113,13755803786) := by
  have hm : (compositeMask 708756 1024 divisors)%2^1024 = 0xdfdffffffd7fdffffff7fd7ff7dff7ff5fffffffffd77ffdffffffdfff7fdf7ff7ff7ffffffffdfffd77ffdffddfdffffffdfffffff5ffdfffdfff7fffff77d7fffffffdf7ffdf7fdffffffffffdd7fd7fff7dffffdfffffffffdfff7ffffffffffdf5ff7ffff7fff7dfff7fdf7f7dffffffff5ffff7fff7ffff7fffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment709780 : Bracket 709780 (13755755113,13755803786) → Bracket 710804 (13752734179,13752782915) := by
  have hm : (compositeMask 709780 1024 divisors)%2^1024 = 0xfff7ff5fffffffffffffffdffffdff7ffff7ffffdfff75ffdf77fffffddfddffffff77f7dff7ff7f7fdfff7fdf5ffffffffff7fdf7df7ffff7fdfff75fffff7dffffdffddffffffffd7ff7fffdfffffffffffffffff7ffffffdfdffffffd7fffff77ffdffff7fdfff77dfffffff7dfddfdfffff7f7fdfdf77ff7f7dffff7fdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment710804 : Bracket 710804 (13752734179,13752782915) → Bracket 711828 (13749602230,13749651032) := by
  have hm : (compositeMask 710804 1024 divisors)%2^1024 = 0xffdf7fffdffffffffdf5ffff77ffdd7dff7ff7fffffddffffdffdffffffdf7dfff7fffff7fff7dfdff5ffff7fff7fffffdff7fffdffdffffff7fffdfffffdffdff7f7ff7ffffff7ffffffff7ffdfffff7dfdff7ffff7fd7fdfffffdfdfffffffffdfdffff75fffdffd7fdf7ff7f7fffddffdf5f7fff7ffdf77ff5ff5fffffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment711828 : Bracket 711828 (13749602230,13749651032) → Bracket 712852 (13746668575,13746717445) := by
  have hm : (compositeMask 711828 1024 divisors)%2^1024 = 0xf75dffff7ff7fffffdffffffffff7ffffdf7ffddf7dffdffff7ffff7ffffff5ffffffd7fdfffffff7ffff77f7ddf7dfffffff7ffdd7fdfdffffffffffffdffff7f7fd7fff5ffdff7fffffffffdffff7ffff7fff7ff5ffdfffffdffdffdfffdffffff7fff7ffffffdfff7fffff7fdf7f7ff7fdfdf7fdfff7fdffdffff7ff7f7fd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment712852 : Bracket 712852 (13746668575,13746717445) → Bracket 713876 (13743739717,13743788651) := by
  have hm : (compositeMask 712852 1024 divisors)%2^1024 = 0xdff5ffffffd77ffff7ffffffff7fffdf77dfffffffffffffdffff7fdffffff7fff7ff5ffffffdf7ffffffdfffffdfddf7ffdff7fffffffffffdf77f7fdfdfffffdd77fffdffff5fffff7dfff7dffff77df7ffffffff5f7df7ff7fd7fffdffdff7ffffffdffff7ffff7fffdfffffffffdfdf7dff7ff7ff7ffddffff5f7fffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment713876 : Bracket 713876 (13743739717,13743788651) → Bracket 714900 (13741162095,13741211087) := by
  have hm : (compositeMask 713876 1024 divisors)%2^1024 = 0xfdf7dffdfffd7fd7ff7fffdffdff7dfdfffff7ff7ffff7ffffff7ffddfffffffffffff7fffdfffffdfdf7df7ffffdfddfdf7fff7d7fff7ffff7fffffffffffffffdfffdffdfdffffffffffffff7fffffdff7ffff77fffff7ffffffdf7ff7f77fffffdf7fffffffdffdfffffdfdffffffffff7dfffffdfffd7ff7fdfff7ff7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment714900 : Bracket 714900 (13741162095,13741211087) → Bracket 715924 (13737974092,13738023159) := by
  have hm : (compositeMask 714900 1024 divisors)%2^1024 = 0xf7fdf7ffdff5df7f7fdf7ffff7df7fdffdffdfffffdfff7ff7ffffff7fffd7ffffdf7f77fffdfdffffffff5f77fffdffdfff7fffff7fdfffffffddffd7fff7dffffdfffffdffddffff7fffffdff5ffdfffffff7fdf7dfdf7ffffffddffff7ff5d7ffffff7ffdfffff7ffddf7ffdffff7ff7ffffff7ffff7ffffd77fffff7f77f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment715924 : Bracket 715924 (13737974092,13738023159) → Bracket 716948 (13735213124,13735262250) := by
  have hm : (compositeMask 715924 1024 divisors)%2^1024 = 0xffffdffdffff5ffffffdfddfffffff7f7fdffffdf7ffffffff75ff7fffdf7ffdf7fff7f77fffffddfdfffffff7fdffff7ffdf7ff7ffffffdff7f75ffff7dd7fffffffd7ff7fdf7fffffff7ffffffdfffff7f7ff7ffffdfdffffffffffffffffffd7fdffff7dfff7dfffffff7fffff7ffffffdfffffff77f7fffddf5ffff7fff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment716948 : Bracket 716948 (13735213124,13735262250) → Bracket 717972 (13732609633,13732658819) := by
  have hm : (compositeMask 716948 1024 divisors)%2^1024 = 0xf7ffffffffff75fffffff77fffffff7fdfffffdf7f7dfffffffffff7fffffff7ffffdfff77ff7f7dfffff7ffffffffddfdfffff7f7ff7dd7fff7ffff7ffffff7ffdf7fff7f7dfffdfffffffffffffdff7f7dfffffddffff7ff7ffffffdfffffffff7ffffffdff5ff7df7ffddf7ff5ffffffffff7ffffffff7fdfff7dfffff7d7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment717972 : Bracket 717972 (13732609633,13732658819) → Bracket 718996 (13730010413,13730059658) := by
  have hm : (compositeMask 717972 1024 divisors)%2^1024 = 0xfffffdfffffff7df7ff7fffddffffff7fffff7dffffffdf7dffffffffff7ff7dffff7dfff7ff7ffffffddfffffdffdffff7fffff7ffff7ff7dffffffd7fffdfffffff7ddffffdf77ff7ffff77d7ffffdfdf7df7fdffff7fffffff7ff7fffdfffffffffffff77ff5f7fffff7fffdffffffdf7ffffffff5f7ffffffff7fffdff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment718996 : Bracket 718996 (13730010413,13730059658) → Bracket 720020 (13727071975,13727121285) := by
  have hm : (compositeMask 718996 1024 divisors)%2^1024 = 0x7ff7fffdfdfffff7f77dfffffff7f7fdfffffffffffff7dffdfdffdff7ff7dffffddffff7f7ddfff7fdf5ff7ff7ffff7dffffffff5fffffdd7fdfffffdfffffff7ffff7ffffffff7dfffff7dffffdfffdfffffd7fffdffffffffdfffdfff7ffffff5ff7fffff7dfdf75ff7ffddf7fffff7fffdfffffff7f7dfffdfff7fff5ff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment720020 : Bracket 720020 (13727071975,13727121285) → Bracket 721044 (13724024132,13724073511) := by
  have hm : (compositeMask 720020 1024 divisors)%2^1024 = 0x7dfffffdff7df7f7ff7fdfff77ff7fffdffd7ff7fdfdffdff7fffdffffffffd7ff7df77ffff7fffffffff7dfff7dfffdfdffffffff5f77ffffffff5fffff7ffff7ffffffdf7fdffffffffff7fffffdf77dfffffdf7d7fffffffff7f7fd7fdf5fffffddffdffdfdff7ffddfff7dfffff7fffdf7fffffdff5fffffff7dfffffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment721044 : Bracket 721044 (13724024132,13724073511) → Bracket 722068 (13721057078,13721106523) := by
  have hm : (compositeMask 721044 1024 divisors)%2^1024 = 0xf7fff7ffff77ff7ffdf7ff7fffdff7ffffffdffdffff7f7fffff7fdf7fffffffffffdff7ffffffffff7dfffffdf7dff7fffff5fffffff7fd7dfffdffffdf7fdfff7fffdfffffff7fffdfffffff7ff7fffffffffdff7d7fff7ff7ffddffd7ff7fff7f7fff7dffff7ffdf77df7f7fffddfdf77fffd7fdffdf5fffff7f7ffffdf7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
