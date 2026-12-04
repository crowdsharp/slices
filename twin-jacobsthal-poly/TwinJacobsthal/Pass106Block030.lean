import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment645214 : Bracket 645214 (13953113817,13953158299) → Bracket 646238 (13949829763,13949874313) := by
  have hm : (compositeMask 645214 1024 divisors)%2^1024 = 0x7ffffffffdf77d7ff7fd7fdffffffffffddffffff7dffffffdffdfff7fdfffffdf7fffffff77ffffffdf7f77ff7ffff7dffdf7ffffffdfffdfffffdffdffd7fdfff7fdffdfdfffff7ff5f7ff7fffdffdfffd77dffffffffff5f7fffdd77ff7ffdfffffdff5ffdff7ff7ffdfffdfff7dffff7fff7fffffffffffff7fffff7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment646238 : Bracket 646238 (13949829763,13949874313) → Bracket 647262 (13946594753,13946639367) := by
  have hm : (compositeMask 646238 1024 divisors)%2^1024 = 0x7fffffffffdff7f7ff7ffffff7ffdfffdfff75ffdffff7ff7ff7fdfdf7ffffdffff5ff5fffff7ffff7fdfff77ff7f7ddf7ffdfffdf7dfdffffffffff7fdfff7ffffffff7fffffffdffff7fffffdf7dffdff7fffffff75fffff7df7ffddffffffffffffffff7ffff7fd7fdfdf7fffdfffffffffdfffffff5f7fdffff5dfdf7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment647262 : Bracket 647262 (13946594753,13946639367) → Bracket 648286 (13942892047,13942936738) := by
  have hm : (compositeMask 647262 1024 divisors)%2^1024 = 0xdfff7fd7fffdff7ff7dffdfdff7f7fffffffff7ffdffdf77fffdf7ff5ffdf7ff7fdffdffffdfffffdff5ffffffff7f7fff5fffffff7fdffd7fff7ff7ffff7dffdffff7dd7fffddffffff7dfffffddfdff7ffdff7f7fff7dfdfffff7dffffddffff7dfff7ff7fffff7ff7ff7ff7fff5ffffffdfdd7fff7f7df7fffdff7ffffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment648286 : Bracket 648286 (13942892047,13942936738) → Bracket 648657 (13941859997,13941904711) := by
  have hm : (compositeMask 648286 371 divisors)%2^371 = 0x777fffd7fd7fdffffffffffdfffffffffffff7ffffff7fffffff7ff77fffffffffdfdd7dffffffd7fdfff7fffff77 := by decide +kernel
  apply segment_sound_trim (width:=371) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment648657 : Bracket 648657 (13941859997,13941904711) → Bracket 648658 (13941859997,13941904711) := by
  have hm : (compositeMask 648657 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment648658 : Bracket 648658 (13941859997,13941904711) → Bracket 649682 (13938467298,13938512080) := by
  have hm : (compositeMask 648658 1024 divisors)%2^1024 = 0xfffff77dfddf5ffdf7ffffffff77dfdffff7ff7fffddf5ffddffd7ff7ffffffdd7fffdfffff5ffff7fffffffff7ffdfffdfdd77ff7ffffffffff7fffffffdffffff7ddf7fffdfffffff7df5f77dfffffdfffffffdf77fffffdff7f7fff7dfff7dfffff5fffdfddffff7ffffffffdfffffdfffdfffffffdffdff7ffff7ff7dfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment649682 : Bracket 649682 (13938467298,13938512080) → Bracket 650706 (13935466169,13935511013) := by
  have hm : (compositeMask 649682 1024 divisors)%2^1024 = 0xf7fffffff7fffffffffddfff7fdfdff7ffddfff7df7fffdffffffffdd7ffffff7ffffffff7ff7ffdffffffdffdffff5ff7fffffdff7ff7f7fffffffdfff7fffff7ddfffffffffffffffffdfdffff7fdffdffffffffff7dffffdff7ff7fffffff7fff7ffdff7fffd7ddffff7dfff7fff7ff5f7ddf7d7fffdffdfffff7f7ff7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment650706 : Bracket 650706 (13935466169,13935511013) → Bracket 651730 (13932427761,13932472669) := by
  have hm : (compositeMask 650706 1024 divisors)%2^1024 = 0xdfffffff7f7dfffdffff5f7fffff7ffffffdfffffffffffffffff7f7dfffdf7f7ff7ffffd7ffffffff77ffffffff7ffdfffdfdfffffff77f7fdfff7ddfdfffd7ffffff5ff5ff7fffffddffdffff7df7fffffddfffffdfff7fd7ffffffdfffdffff7ffff7dff7dfffffffff77d7fdffff7df7f7fffffffdffff5fffffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment651730 : Bracket 651730 (13932427761,13932472669) → Bracket 652754 (13928754291,13928799267) := by
  have hm : (compositeMask 651730 1024 divisors)%2^1024 = 0x7df5f7ddfffffdfffffffdff7dfffffdf7ff5f7fdfff77dfdff7d7fffffffdfdf7fffffffff5dffff7ff7dfffffff7f77f77ffddfdff5ffffffdfddffff7fffd77f7ff7fdffff7ffffffff7fffffff77ffffffdf5fffdfffffdf7ffdfffff7fffffdffffffdfffffff7ff7ffff77f7df77ff5ffff7fd7dff7fffff5ffffffff5 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment652754 : Bracket 652754 (13928754291,13928799267) → Bracket 653778 (13925684352,13925729388) := by
  have hm : (compositeMask 652754 1024 divisors)%2^1024 = 0x7fff7ff7dfffffff5dfff7dffffffdfddf7fffd77fffff7ffdfffd7ffffd7fffdffdd7fdffff7ff7ffffffdffffffffffffffffdf7fffdffff7fdfffffff7f7dfffffdffffffff5df7ffffffffff7fdffffff75ffffffdffffff7fffff7fffffffd7dfffff7ff7ffdf75ff7f77dfffffffdffff77ff7dffffdfffffdffffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment653778 : Bracket 653778 (13925684352,13925729388) → Bracket 654802 (13922194208,13922239314) := by
  have hm : (compositeMask 653778 1024 divisors)%2^1024 = 0xdffff5ffdffff7ddffdffffff77fffdfdffffffffff7dff5ff7f7dfffdffff7ff5ff5ffff7fdfdffffffffffffdffdf7f7fff7fffffdfffff7dffffdfffdf7f7ffffffff7fffff77d7ff7fffddffff5d7ff7ffffdffffdffff7ffffdfff7dffff7ddfdff7f7fff7f7dffdff7ff5fffffddf7ff5fffffffffffdffdffff77f7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment654802 : Bracket 654802 (13922194208,13922239314) → Bracket 655826 (13918965180,13919010351) := by
  have hm : (compositeMask 654802 1024 divisors)%2^1024 = 0xffffdffffffffffff7ffffffddf7fffff7dfffffff7d7df7ffffffff77ffddffff5ffdf7fdfff7ddffff7fffdffff7ffdfffffffffdffdfdf7fff7dfff7dfffffff7ff7dff7df7fffd7ff7ddfdfffffff7fffff7ffffffff7fdfdfffdffff7fffffdf77ff7f7fd7fdfffffdfffffdffdfdf7ffffff7ff7fffff7ffdffdf77ffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment655826 : Bracket 655826 (13918965180,13919010351) → Bracket 656850 (13915869428,13915914663) := by
  have hm : (compositeMask 655826 1024 divisors)%2^1024 = 0xffdf7ffdff7fffdfdffdffff77f77ffffffdf7ffdd7fdfff7dffffffffff7dd7fdffffff7fffffffdfdffffffffddfdffdfffffff7dfffdffff7ff7dfffffdfff77d7fdfdf7dffff7ddffffff7fff7fffffffffffdffff7df7ff7fdf7ffffffff7ffdfffffdfffdffffffffdffffff7fffdfffdfff77f7fffdfffffdff5fffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment656850 : Bracket 656850 (13915869428,13915914663) → Bracket 657874 (13912863658,13912908957) := by
  have hm : (compositeMask 656850 1024 divisors)%2^1024 = 0xffdfffff7ffdffff7fff7ffdffffffffdfffffdffddffffffffff5f77fffffff7fdffff7d7fffff7fffdff7dfffffd75ffff77fffdffdfdffff7fdffffdfffff7ffdfffffdff5ffdff7f7ff7ff7fffff7ffffffff77dfffffffffffffddf7f7ffffd7fdfdff7ff5ffff7ff7fffff77ff7fffdfdffdfffdf7fffffdffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment657874 : Bracket 657874 (13912863658,13912908957) → Bracket 658898 (13909609713,13909655078) := by
  have hm : (compositeMask 657874 1024 divisors)%2^1024 = 0x7ffdff5fffffff77dfff7fdfffffdfffffff5fffffffffffdfffff7fffdfff7ddf7ffff7df7fd7fdf7fffff5fffffffffdffffdff7fffff7dfff7fff7ffdffdffdffdfffd7ffffdf5ff7dfffffd7fff7f7dffffffdfdffdffdffff7fdf7ffdffddf7dfffffffdff7ff7dfdffffffffff7fffdff7ffdffdfffd7fffdffff7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment658898 : Bracket 658898 (13909609713,13909655078) → Bracket 659922 (13906361579,13906407010) := by
  have hm : (compositeMask 658898 1024 divisors)%2^1024 = 0xf7fffdffff7f7fdfff7dffdffdffffffffdfffff5ffff7fffdff7ffff77fffd7ff77ffdff7f7fd7ff7dfffff7dfffffdfdff7f7ff77fffff7dfff7fff7ffddfffffffffffdffff7ffff7dff7fffdffffdffffffdfff7dff7fffffff7ff75ffdfffff7ffffffff7fffff7f7ddffdfffffdffdfff7dffdff7d7fffdfffffdf7dff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
