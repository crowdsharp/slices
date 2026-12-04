import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment674604 : Bracket 674604 (13860829365,13860875736) → Bracket 675628 (13857380526,13857426967) := by
  have hm : (compositeMask 674604 1024 divisors)%2^1024 = 0xffdf77dfdffdffdff7d7fd7ffffff7ffffffdffff7dfdfffffff7df7fff7ffffffffff7dfffff7dfff7ffffff7f7fd77f7fffdfffffdff7f7dff5ff7fffd7fffddffdfff77f77ffffffffdffffffffff7fdffffddffdffdffffff7fffff7ff7fdf7ffdd77ffdfffffdffff77d7fdfdff7ff5f7fd7dff7dfdfffff7ffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment675628 : Bracket 675628 (13857380526,13857426967) → Bracket 676652 (13854552422,13854598927) := by
  have hm : (compositeMask 675628 1024 divisors)%2^1024 = 0xdfffffffffffddfdfffdffffffffffff7ffffffdfffffdf7ffffffff7dff5ffff77ffdff7ffdff5fffffffffdfdff7ffff7dffdfffff5f7fffffffff7fffff7fffdffff7f77ffffffdfddf7f7df7ffffd7ffffff5dfff7ffffff5f7fffffffdfddfff77fffd7ff77dffffdfffdfffffff7f77fffffdfffffffffffffffff7ffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment676652 : Bracket 676652 (13854552422,13854598927) → Bracket 677676 (13851483637,13851530207) := by
  have hm : (compositeMask 676652 1024 divisors)%2^1024 = 0xffffdff7f7ff7fffffffff7fffff5ffff77d7fffffffffffffd7fd7ff7dffff7ffffffff7fff7ffdfffffdff5ff5fffffffffffffffff7d77ffdffffffffdff7ffff7ffffff7d77fffffddffffdfffdffdfdff7fffdf7d7ff7dffff7df77f7fdf7ff7f7ffffd7ffffffdfffff7ffffffff7f7ff77ffdf7ddfff7fffff7fffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment677676 : Bracket 677676 (13851483637,13851530207) → Bracket 678700 (13848461377,13848508015) := by
  have hm : (compositeMask 677676 1024 divisors)%2^1024 = 0xffffffffff7dd7ddf7ffff77f7dffddfff7fdffdfdffffffff7dffd7fff7ff7ffdfffdfdd7dffff7ff77fffff5ffdfffffff7fdffffffffdfffffdfddf7f77f7ff7fdffdfffffdfffffff5fffffdfffdfff7fdfff7fffffffff7fffff7df7ffff7ffffffff7fffffffdfffffff7ffdfffff7f77ff7ffffffdffffdfffffff75f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment678700 : Bracket 678700 (13848461377,13848508015) → Bracket 679724 (13845199369,13845246078) := by
  have hm : (compositeMask 678700 1024 divisors)%2^1024 = 0xfffdff7f7fdffdfffffff7dffffff77dffffffffdfffffdf7ff5fffdfff7fffff7ff7fffdff7dfdf7ffffdfddf5ffffffdfff7fdffdffff5ffffffdffffdf77ff7fffff7ff5ffddffffff77ff7fffff7ffff7fff7ff5dffffffffffdffff7ff7fdf5ffffffff7dffff7ff7ff7fffffddf7ffdfffffff7df75dfdff7f7fd7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment679724 : Bracket 679724 (13845199369,13845246078) → Bracket 680748 (13841739411,13841786194) := by
  have hm : (compositeMask 679724 1024 divisors)%2^1024 = 0xffffffffff7fffffdfffffdf7fffdff7ff7ffdff7fffd7ffffff7f7ffffd77ffdffffffffdff5ff7ffdf7fd7ff7fdfffffdf7dfff7dfffff5d7ffffff7ffdffdfffffddf7ffdffdfffd7ffffffdf7fff7fffff5dffff7ffff7ff7fffff77dffdffdfddf7fffdfff7fd7fdf7f77ff7f7fff7dfdf7fff7ffdffdffffffd77dfdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment680748 : Bracket 680748 (13841739411,13841786194) → Bracket 681772 (13838570093,13838616942) := by
  have hm : (compositeMask 680748 1024 divisors)%2^1024 = 0xff7fffffff77f7ffffffdffddffffff7fff7f7fdf7fffdffffff7dffff7fff5fffffddf7dfffffff5fffff7f7fd77fffffff77dffffddffffff7fffdfffff7ff5d7ffffdfdffffffffff7ff7fff7ffdff7ffdfffff5fffff7dffd7dfffff7f7fdfdd7fff7ff7ffffffdffdffffffffd7dffddffffff7ffffdf7ffff7fff7f7fd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment681772 : Bracket 681772 (13838570093,13838616942) → Bracket 682796 (13835406283,13835453203) := by
  have hm : (compositeMask 681772 1024 divisors)%2^1024 = 0xfdffdfff7ff7ff7ddf7fffff5ffff7dfffdffffdfffffff7fdffffffffffff7fff7ff7f7ffffdf7ff7f7fff7f7ff7ddf7ffffffffdffdfffffddf7dfff77ff5ffdffff7ff7fdfdff7ff7fffff7ffffffd77dfffffffffffffff7fdf7ffdffdffffffdfddfff75f7ffffdf7ff7fffdfff7fff7fffffffffd7dff7ffdfffff7dfd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment682796 : Bracket 682796 (13835406283,13835453203) → Bracket 683820 (13832653140,13832700119) := by
  have hm : (compositeMask 682796 1024 divisors)%2^1024 = 0x7ff7fffdf7dffff7ff7fdf7ff7dffd7df7dffffffd7fffffffffff7df7fffff7ffffffffffffdff7ffdf75f7fdfdf7fdfffffff7dffffddffffdf7fdffff7dfff77fffffdfffdf7ffff7ffffffdffffffffff7fdf7ffdff7fffffff77ff7fffff7dffffdffff7ffffffff7fff7f7fdfffffffdffffffffffffffffffff7f7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment683820 : Bracket 683820 (13832653140,13832700119) → Bracket 684844 (13829419320,13829466363) := by
  have hm : (compositeMask 683820 1024 divisors)%2^1024 = 0xdffdffffdff7d7fffdd7fdf7ffff77ffdfffffff7ffffffff77dffffdffff7ff7dffdff5ff7ffff7fffffffdffffddffff7f7fdf7f7ff7ffffff7dfffffd7fdfdffff7fffdd7fffdfffffff7fffddffffff7ffffff7dfffffff7d7ddffff7ffffffffdfffdffffdff7fffff7fffffdffff7dff7ff5ff7ff7ffdff5dfff7fd7fd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment684844 : Bracket 684844 (13829419320,13829466363) → Bracket 685868 (13826352516,13826399626) := by
  have hm : (compositeMask 684844 1024 divisors)%2^1024 = 0xff7fdfffffff7fffffdffdfffff7df7f7dff7dffffdffff7fdffffdffdf7fdfddffff7ffffffffff7ddffff7d7fffdfffff7ff7dfffffd7fdfffffdffdffd7dfffff5ffff7fffddffffff7ffffd7fff7fffffff7ffffdfdffffffdffff7ffdf77dffdfdff7df7ff7f7ff7fffdffdffddffdffdffffff7fffffffdffffdffdfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment685868 : Bracket 685868 (13826352516,13826399626) → Bracket 686892 (13823492275,13823539448) := by
  have hm : (compositeMask 685868 1024 divisors)%2^1024 = 0x7ff7fff7ffff7dffffffffddfdfffdffdfffffdf5f7ffffffff7fff5fffffff7ffffff7fffdfffffff7ff7fffffff7dff7fffff7dffffddffdfff7dfffffffffffff77dfff7dffddfffffdfffffd7fffffffffffffdfddffffddfffffdf5ff7ffdffff7fd7ffffffdf7fd7fd7fff5f7ff77ffddf7fffff7fffffff7fffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment686892 : Bracket 686892 (13823492275,13823539448) → Bracket 687916 (13820033623,13820080872) := by
  have hm : (compositeMask 686892 1024 divisors)%2^1024 = 0xfffdfdfffffffffff7f7fdf7ffdfffff7f7df7fffdffdfffdfff7fff7f77fffffff7ddfff7ffffffdffdfffff7f7fdffff5dffff7fffdfdffddfff7dd7fffdff7dfdf7fffff7fff5ff7ffdf77f7fdffdffffffffffdff7ffffffffff7fff5ff7ff7f7fdffd7dffff7fdffdffffdff7f75df7ffddffdf5f7fff7ffffffff7ffdd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment687916 : Bracket 687916 (13820033623,13820080872) → Bracket 688940 (13817022660,13817069977) := by
  have hm : (compositeMask 687916 1024 divisors)%2^1024 = 0x7fffffff7fffdffff77dfffffffffffdfff7fff7dfff7dff7dfddffdffffdffff7fdfddffffdf77dfffffff7fffdffdffff7ff7ffff7fffffffdfffffd77ffdff7ff7f7ddfff7ffffdffff7dfffffdffdffffdfffffddffffff7dfffdfff7ffffff7ff7f7dfffff7ffdff7ffdf77fffffff77ffdff7fffffdfffdffdffff7f7d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment688940 : Bracket 688940 (13817022660,13817069977) → Bracket 689964 (13813736474,13813783863) := by
  have hm : (compositeMask 688940 1024 divisors)%2^1024 = 0x75f7ffffdfddfff7fd7ff7dd7fff7ffff77ffff77dfdff7f7fdfffffffff7fdfff7dffffffffffffdffdfdffff75ff7dffffdff7fffffffffdffffffffff7d7fffdff7ffff7fffddf7ffdffdfffdffffddfdffff7ff7ff7ddffffddfff7fffdffffffff7fffffdff7fffdf7ffddfddf7f7ffffdfdffdfffff7ffff7fdffdf7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment689964 : Bracket 689964 (13813736474,13813783863) → Bracket 690988 (13811295902,13811343346) := by
  have hm : (compositeMask 689964 1024 divisors)%2^1024 = 0xffffffffdfffffdff7ffffffd7fff5ffffffd7ffffdfffffdf7ffffffdffffffffd7ffffffdfffdffdfffffffdffff77fffdf7ffffffdffdfdfffff5fffd7fffff7fffdff7df7f7ff7fdffffdff7fffffdffff7ffffffdffdff5ff7fffffdfffffffffff7fffff7ffff77ff7f7fff7ffdfffdfff7ffffdffffffffffff7dffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
