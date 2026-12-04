import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment628830 : Bracket 628830 (14006136677,14006180135) → Bracket 629854 (14002976903,14003020416) := by
  have hm : (compositeMask 628830 1024 divisors)%2^1024 = 0xffdfffffdffddfffffdf7dffffddf7ffdffdff7ff5dfffffff7ffffffdf7d7fff5fffff5fffffff7fffff77fffdfdfffdffff7ffff7ff7dff7fffd7fdffffdff5ffffffdfffffff7fffdfff7dfffffffffdffffff7dffffffdf7fffff7fffffff7ffffdfffffff7dffd7df77ffff7fffffffd7fff7f77fffffff7fff7ffff7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment629854 : Bracket 629854 (14002976903,14003020416) → Bracket 630878 (13999733854,13999777428) := by
  have hm : (compositeMask 629854 1024 divisors)%2^1024 = 0xfdfdfffff7ffddffffdf7ffffffffffffff77ffdf77f7ff7ff7fffdfffffffffff7dfff75df7fffdfffffff7d7ffffff7ff7f7dfffdffff7fffffffffdfffffffff77ffffffdffdfdffff7fffdfffdffff7fffffff77ff7ff5dffdfffffdffffdf7fffffffdfffffdfff7df7ffffff5ff7ffdfffffdff5f7fffdd7dffff7ff77 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment630878 : Bracket 630878 (13999733854,13999777428) → Bracket 631902 (13996142428,13996186074) := by
  have hm : (compositeMask 630878 1024 divisors)%2^1024 = 0x7ff7ffffdf5f7ddfffffd7ffffff7ffffffff5ffdf7fdf7dfffffff5ffdfffffdfffffdf7fff7ffdf77ffdff7ff7d7fff7dffffddffd7fd77fffff7ffff7fdfddffffff77fffdfffffffdfffdffff5ffdff5ffff7dffffffffdf7fdfff75ffdf7ff7ffffffffffffff7ffffdffffff7fdf7ffffffdffffff7ffffdfddf5f7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment631902 : Bracket 631902 (13996142428,13996186074) → Bracket 632926 (13992601709,13992645422) := by
  have hm : (compositeMask 631902 1024 divisors)%2^1024 = 0xdffdfff7fff7fffff7dfddffffff7ffffffff77fffffddffffff77ffdfffdf7f7ffffdffff5dfff7fffdfffffff77ffffffff7fffd77ffdff7ffdffdfffffffffffff77f7fdfdff5dffff5d7ffffd7fffff7dff7dffffddf7ff7ffff7ffffffff7df7fffdf7fff7ff5d7ffffff7ff7ff7ffffffff5dfdffffffffff7ddfff7fd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment632926 : Bracket 632926 (13992601709,13992645422) → Bracket 633950 (13989421099,13989464873) := by
  have hm : (compositeMask 632926 1024 divisors)%2^1024 = 0xfdf7dfdfffffffffdf7ffffffffff7fdffffdd75ff7ffdff7dffdfffffffffffffffffdfff77ffff7dff7ffdfffdffd7fdfffffffffffffff7fdfff75d7ff7ffffdffffdf7fffdd7fffdfffff7ffff7fdffffdfffdfdf77fffffff7ff7ff7fdffffff7fdffff7fffffffffdffdffdfff7fff7fffff7ff7f7dff7dfffffff5fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment633950 : Bracket 633950 (13989421099,13989464873) → Bracket 634974 (13985673219,13985717065) := by
  have hm : (compositeMask 633950 1024 divisors)%2^1024 = 0xf7fffffdd7fdfffffd7fdffffdff5f7ff7fffff7fdfff7fffffffd7fdf7ffdff7f7dfffdf5ffffffd7dffffffff7df7ffff77dffffff7fdfddfdffdf7fdffdfffffff7ffff7fffff7fffff7dfffffdffddfff7df7ffffdf7df7ffdf77ffdffdffdffdf77f7fd7fff7ffffffffdf7dffdffff7ffffffdffff7fdffdfffffdf7f7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment634974 : Bracket 634974 (13985673219,13985717065) → Bracket 635998 (13982196538,13982240457) := by
  have hm : (compositeMask 634974 1024 divisors)%2^1024 = 0xff7d77f7fdffffdfffdf7f7fff5ffdffdffff7ff7fff7f77f7fffff7fffffffff7d7fffddffff7ffffffdf7ffdfffff7ffddfffffffddfffffff7dfdffdfffffdffdff7ff7f7fdfdff7fffff5fffffddf5dfdf7fff7f7fff5dfdffddffd7fffffffffddf7fffffffffff5ffffffdfffffffdfffffff7dffdffff7fffdfffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment635998 : Bracket 635998 (13982196538,13982240457) → Bracket 637022 (13978901879,13978945860) := by
  have hm : (compositeMask 635998 1024 divisors)%2^1024 = 0xffffd77ffdfffdfff7dfffdffd7fffffffff7ffdffdfffff7f77f7ffffff7f7fd7ff7fdfdff5fffff7fffff7ffff7ffffdffdf7ffffffffff7dff7df5f7fffffffdffffff77fffffffffff7ff5dffffffffffdf7fdffdffdf7ff7ffddf7ffdf7fdf7fffff7dffff7ffffffffff7ff77fffff5ffffffff5ff5fffdffffdf7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment637022 : Bracket 637022 (13978901879,13978945860) → Bracket 638046 (13975700831,13975744869) := by
  have hm : (compositeMask 637022 1024 divisors)%2^1024 = 0xfffffdffffffffffffffffffffd77fffff7fffffdff7fffffff7fd7ff7ffffffdd7fdffffdfffff5df7d7fdfdfffff7ff7ffffffdffffdd77fffff7ffffffdffd7fdf7ffdff7fffdfddffdfffffd7ff7ffffffdff7ffff7fd7fdf5ff7ff7dfdf7dffffffdfff7ffffff5ffffffdfdf7fffdff7fffffff7fffdf7dfffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment638046 : Bracket 638046 (13975700831,13975744869) → Bracket 639070 (13972943328,13972987415) := by
  have hm : (compositeMask 638046 1024 divisors)%2^1024 = 0xffff77dfffffffddfdf7fff7dffdffffff7fdfffffff7fffffff77fffdffffdffff7fffffffdfffffffffffd7fffdff7ffff7dfffffff77f7fffffffdf7ffdfffffffffdffffff7ff7ffffdfdf7fff7dfdffffffffffffdffdffdffffdff7ffdffffffff7dfffffff7fffffff7ffffd7dff5ffdfffffdf7ffffffff7fffddfdd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment639070 : Bracket 639070 (13972943328,13972987415) → Bracket 640094 (13969623014,13969667171) := by
  have hm : (compositeMask 639070 1024 divisors)%2^1024 = 0xffffff7f7ff7ddffdfdff5ff7ffdfffffdff7f77fffffddffffffffffff75ffdf7ffffffffffffffffff7fffdfdffdf7fd77f7fd7dfffffdff7dfffffff5ff7ff7dfdfffdfff7fff7dffff5dffffffffdffdf7fffffffffdffffdff7fffff7f7fffddfdfffffff7dd77fffffffffdfffffff7ff5ff7dfdf7ffffffffffdfdfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment640094 : Bracket 640094 (13969623014,13969667171) → Bracket 641118 (13966352287,13966396510) := by
  have hm : (compositeMask 640094 1024 divisors)%2^1024 = 0xffff7f77df7ffff7dffffffffffffff7ffff7ddf7f7dff7ffdffdf7fdffff7ffdf7dff7ffffffffff7fff7dfffffff7f7dffffffffddffff5dfff7fffdff7f7fffff7ddfffffffffffd7ffffffdfffdf7ffdf7ffffffff7fdffffffffff7dfffffff7fffffddfffffdffdf5ff5fffd7ddffffff7ffffffdff5ffdffdf7ff7fdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment641118 : Bracket 641118 (13966352287,13966396510) → Bracket 642142 (13963174670,13963218960) := by
  have hm : (compositeMask 641118 1024 divisors)%2^1024 = 0xff7ff7f7fffffffd7dfffff7ffffffff5fffffff7ff7fdfffffff7dfff7ff7dff7f7ddffffdff7df5f7fdffd7ffffff7ff5ffffffff7ff7ffff7fffffffffdf7fdffffffffff5ffffffd7ffffff5f7ffffdffdfddfff7ff77fffdf5fffffdfffdffffffffffdff7fffdffdfdffff7ffffdffdfff7fdf7ffffffdfffffdffd7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment642142 : Bracket 642142 (13963174670,13963218960) → Bracket 643166 (13960046305,13960090654) := by
  have hm : (compositeMask 642142 1024 divisors)%2^1024 = 0xfffffffff7f7ffffdffdf7f7ff7fdfddfdff7ff7ff7ffff77ffff7dff7dfffffdfdffff77d7fff7ffff7fffff7fd7dffdff7ffffffd7ffffffff7fffdff7fffffffffffdff7fffffff7fffdf7fdfff75ff7ffffffdfffffff7ffffffdfdffddfffffff7ff5fffffffffffffffffff7ffffff7df7f7fdf7dffd7fffffffdf7d7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment643166 : Bracket 643166 (13960046305,13960090654) → Bracket 644190 (13956793655,13956838064) := by
  have hm : (compositeMask 643166 1024 divisors)%2^1024 = 0xffff7ffdf7fd7fd7df7fdf7ff7fffffff75dffff7ffff7fffdfffff7f77f7ffffdfdfffffff7ddf7ffdff5ffffffffffffffff7ffffffdfffff7dffffdf75ff7ffff7fd7fdf7ffdfffffff7dfffdfff7dfffffdfffdfff7fffff7df77ffdff7f7fffdfffffff77fffffffffffffffd7ffffff7ffffffdffdfff77ffdffddffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment644190 : Bracket 644190 (13956793655,13956838064) → Bracket 645214 (13953113817,13953158299) := by
  have hm : (compositeMask 644190 1024 divisors)%2^1024 = 0xffffffdfdfffffff7ff7dffffffff7dfdf7fdffff7f77ffddf5ffdfffff7fffffdffff7fdffd7fdffff7ff5df7ffdf7ffffffff77f7dfffdfff7dfffd7ff7fff7ffdfffd7fff7dffff7ff7fffd77fffff7df7f7fffdffdf7dfffd7fffffffffddffdffffdff7fffd77ffddf7ff7ffdfffffff7dfffffff77fffdffdffffff77d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
