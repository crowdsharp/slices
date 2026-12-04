import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment892850 : Bracket 892850 (13298655850,13298716150) → Bracket 893874 (13296512336,13296572701) := by
  have hm : (compositeMask 892850 1024 divisors)%2^1024 = 0x7fdf7fffdffff7fffff7ffff7fffffffdffffddffff7ffff7fdfff77ffffffffff7dffdfffffdffff7ffffff7ff7ffff7fdfffffff7f7ff7fdf7dfffffd7fffddfdff5fffff7ffffffff7ffff77ffff7fdfdf7ffffffdfffff7ff5fffdffd7ddfdf7fffffffdfdff7f77dffffddffdfff7ffffdffff7ffdffff7fffff7fff7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment893874 : Bracket 893874 (13296512336,13296572701) → Bracket 894898 (13294193235,13294253670) := by
  have hm : (compositeMask 893874 1024 divisors)%2^1024 = 0xf7ffffd7fffffffffffffdffff5ffdfffdfff7fffdff7f77ffff7ffffdfffffdf7fffff5fffff7f7ffffdffdf7ffdf7fdfdffffffffffffd7fffddfdff5dffdffffdffffffdfff7ffffff7ffdf77fffdffdfdf7df7fd7dff5ff7ffdf7fdffd7fffdff7ff7fffff7dfdfffff7fffffdffdff7fffffffffffdf77ff7ffdf7fff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment894898 : Bracket 894898 (13294193235,13294253670) → Bracket 895922 (13291788265,13291848773) := by
  have hm : (compositeMask 894898 1024 divisors)%2^1024 = 0xff7fd7ff7fdffff7ffff7fffdff7ff5ff5ff7dfff7ffffff7f7ff7dffdff7f75fffd7fff7dfff7ffffdffdfdffff7fffff7ffffdffffffffd7df7fffffffd7ffffff7dffffff77dfdff7ffdf77fffdfdf7fffff7dd7fdffffdfffff7fffdffd7dffff7dfffffffffdfdffffffd7fdfffffff5df7fffff7fffffdfffffdf7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment895922 : Bracket 895922 (13291788265,13291848773) → Bracket 896946 (13289890448,13289951015) := by
  have hm : (compositeMask 895922 1024 divisors)%2^1024 = 0xffffdf7fffff7fffdffdfffffff7fffffffdffffdffdfffffffffffdd7ffffffff77f7ffffdfff7fff7ffffffdfff7ff77f7df7dff7ff7fffdffdffffff75dffffff7ffffffff7ff7fff7df7ffddfffffd77ff7fffdfffffffffffffff7fdfffffdfffffdffffdff5df7fffffff7ffffdfffffffff7dfffdfffffff7fffff7df := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment896946 : Bracket 896946 (13289890448,13289951015) → Bracket 897970 (13287610050,13287670686) := by
  have hm : (compositeMask 896946 1024 divisors)%2^1024 = 0xfffffdfffdfffffdfdffdf77ffffffdffff7ff7ffffffff5ffffffdfffffdffff5dffdffffdfffff5ffff7ffffdf7f7ff77dfdf77fffffdff7fffd7fffff75f7fffdff7fffffff7ffffff7ffdff7ffff7fd7fdf7ffffffd7dffdff7ff7dfffffffdffffffdf7ffff77ffdfffd7fffff7fdfdf77ffffffdfddfffffdffffdff7d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment897970 : Bracket 897970 (13287610050,13287670686) → Bracket 898994 (13285303054,13285363762) := by
  have hm : (compositeMask 897970 1024 divisors)%2^1024 = 0xfdf7ffffffdfffffdf7fffff7f7fff7dfff7ffffffddf7fffffdffff7dff7fffffdff7fffffdffff77d7fffffffff7f7dfffffffffff7f77dffffddffffff7fd77fffdffffdffdd7ff7fffffffff7f7fffffffdfdffdfffdfddffffdf7fd7fdfdff5ffdff7f7fdffff7dfff77ffff7ff7dfffff5dfffffff7ffdf7ffffffdffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment898994 : Bracket 898994 (13285303054,13285363762) → Bracket 900018 (13283442227,13283502985) := by
  have hm : (compositeMask 898994 1024 divisors)%2^1024 = 0xffdf7ffff7fdfffffffdfffff7ffdff5ff7fffdffd7fffdfffffdfffdffdffff7f77ffffffdfdffff7df7fdffdffffffffff7dffffffffffffffffff7dffdffffffdfff77dffffdffff7fff7ff7ffdffffffffffffffff7ff7fffdffff7fdffffff77ff7ff7ffff7dd7fff5f77fffffdfffffffffffff7ff7dffffffffff7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment900018 : Bracket 900018 (13283442227,13283502985) → Bracket 901042 (13281229777,13281290600) := by
  have hm : (compositeMask 900018 1024 divisors)%2^1024 = 0xfffffff75ff7fffff5ffdfffff7d7ff7fffffffffff7dffffffffff77ffdf7fffff7fd7fdfdf7fffdffff7ff7fff5ffdff7fffffdfffdfff75df7f7dff5ffdffffffdffffdff7ffff7fffdffffffff7ff7fffffffffff7fffd7ffffdfff7ddfffffdf7ff7f7fff7ffffffdffff7f77f7ddffff7fffdffd7ffffff7fffff7fffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment901042 : Bracket 901042 (13281229777,13281290600) → Bracket 902066 (13278990720,13279051609) := by
  have hm : (compositeMask 901042 1024 divisors)%2^1024 = 0xfff7dfdff7ff7f7ff77ffff7fdffffff7dffdff5fffdfffffff7ffff7ffffdfdfffffdf7ffffffdff5fffff7f7ffffdfdfffff7ffdfffffff7ffffdfffffdffffdffff7ff77ff5ff7fffdfff7ddf7ff5dffffddfffffffdffffffdf7fffff7ffffffdf7ffff75ffffffff5dfff7fdf7d7ffffff7f7ffffdfff77ffdffddfffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment902066 : Bracket 902066 (13278990720,13279051609) → Bracket 903090 (13276960568,13277021519) := by
  have hm : (compositeMask 902066 1024 divisors)%2^1024 = 0xffdf7ffffffff7f7ff7ffffffdf77dfdff7ffff7ffffffdfffffff7fffff7ffffdf7ffdffff7ff7ddf7f7ffffffddfffffffdff7f7fdf7ffdffffffdffd7dffdff7dffffffffff7ffdf7fffdf7dfffff7ff7fffff7ff7ff7fffffff7ddfff7ffffdfddffff7fffd7fffffffdffffff7fdffdfffffffff77fffdfffffff5fffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment903090 : Bracket 903090 (13276960568,13277021519) → Bracket 904114 (13274962399,13275023409) := by
  have hm : (compositeMask 903090 1024 divisors)%2^1024 = 0xffdf77dfff75ffff7ffffdfdfffffffffdffdffff7ffffffdf7ffdfffdffdfffffff7ffdfffffdfffff7ffff77dffffffffff7f7fdfff77fffff7f7ffffff7dfffffffff7dfffdf7ffdffffffff7ffdfffff7d7dfffff7ffddffd7ffffdfdffdff7ffdffdffffffffff7ff7dffffffdffdfff7fffdfffdffdfdffffffff7dfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment904114 : Bracket 904114 (13274962399,13275023409) → Bracket 905138 (13272614691,13272675770) := by
  have hm : (compositeMask 904114 1024 divisors)%2^1024 = 0x7ffdffdfffffddffdffdf7fffffffffdffd7fdfffffffffffff5ffdffdd7ffffdf7df7ffdfffffdffdff7f77f77f7fdffffff7df7fffff77ff5ffdd7fffdf77dfdffff7fffff77ffdffffffdfdf75ffdff7dfffffdffff7fffffffffdfffffff7f77ffffffffffffdf7f7dfffff7fffffffffd7fdf7f7ff7fffff7fdffffff77 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment905138 : Bracket 905138 (13272614691,13272675770) → Bracket 906162 (13270504395,13270565535) := by
  have hm : (compositeMask 905138 1024 divisors)%2^1024 = 0xfffffff7ff5ffdffff7ffffffffffdfff7dff5dfdffffffffddfdffffffdf7f7ff7ffffffffffffdff7ffdfffdffffdfffdf5fffffffffdf7ff7f7ddf7fffdfddffff7f77fffdffdf7ffffffdffffffffffdff7dfff7fff7f77ffffffff7fffffff7fffffffdfdff7ffffffd7dfffff7ffff7ffffdfff75ff7f7fffddf7ffddf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment906162 : Bracket 906162 (13270504395,13270565535) → Bracket 907186 (13268104139,13268165349) := by
  have hm : (compositeMask 906162 1024 divisors)%2^1024 = 0xdfff7dfffff5f7ffffdffdffffff7fdfffffffdff5fffffffffff7fffff7dffd7dffdff7ffff7ff7ffffdfdfffdf7f7fff7ffdffdff7d7ffffdfff7df7fdffdf7fffff7f7fffff77ff7ff7fffffff7fff5fffdf7ffff7fdf7f7ff7ffffffddf7fffdffdfdf7dfffff7dffd7ff77ffff77fffffddffffff77fffdfdf7fdfdffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment907186 : Bracket 907186 (13268104139,13268165349) → Bracket 908210 (13265736231,13265797507) := by
  have hm : (compositeMask 907186 1024 divisors)%2^1024 = 0xfff7ffddffffff7fff7f7fff7ff7ffff7fdfff77ff7ffffffffdd7ffffff5ff7ffffffdfff77fffdffffdfffff7dffdffff5dfff7fffffffd7fffff7ddf7ffdff5fffffddf7dfff7fffffffffff7dfffdf7ff7ffffffff7dfff7ff7fd7ff7fdfff7dffffffd75fffff5dfffffffdff7ffff77fffdffdfdfffff7f7df75ffdfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment908210 : Bracket 908210 (13265736231,13265797507) → Bracket 909234 (13263313103,13263374453) := by
  have hm : (compositeMask 908210 1024 divisors)%2^1024 = 0xffff7ffdfffffff7ffffdffff7ffdf7dfffd7fffdff7ffddf7dfddffffff7fffffffdf7fffffdfffd7fff7ff5fffd77d7ffffff5f7dff7fffffdffdff7f7fdfdffdfffffffffd7fff7fffffddf7ffdf7dff7f7fffff7ddf7df7f7fdffd7fffdffdff7f7ffffd7ffffffff77ffddf7fffffff77ffffffdfffffffff7fff7ff7f7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
