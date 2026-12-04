import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment582800 : Bracket 582800 (14166975972,14167016454) → Bracket 583824 (14163139123,14163179676) := by
  have hm : (compositeMask 582800 1024 divisors)%2^1024 = 0xfffffdffdf7dfdfffdffffdf7ffffffdfffffddffdf7ffff7fd7dff7fffffdffffffff7dfff77f7fdfdffdffdff7ff7fffffddfdf7df7fffff7fff7ff5ffffffffdff7ff7df7fffdffdfdfffdf7fffdfdff5fffdf7f7ff7fffffffff7fffdfffffffff7fd7df7fffff7fd7fdffdffdf7fffffff7ff7ffffff7d7ffffffdffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment583824 : Bracket 583824 (14163139123,14163179676) → Bracket 584848 (14159746218,14159786828) := by
  have hm : (compositeMask 583824 1024 divisors)%2^1024 = 0xfffffffffdffff5ffdff7ffffffdfff77df7f7dfffdfff77fffffff7dffdf77df7fffffddffffff7ffffdffffffffd7fffff7fffdffdf7ff7df7fdffff5ff7ffffffffff7ffffd7fffdffdfffffffffff7ffff7fff7ffdffdffffffffff7fffdffff7ddffffdf7fff7ffdf7fdffdfffffffdffffffdf7fffff7dffd7dffdffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment584848 : Bracket 584848 (14159746218,14159786828) → Bracket 585872 (14155682788,14155723469) := by
  have hm : (compositeMask 584848 1024 divisors)%2^1024 = 0xff7ddf7d7fffffffff7f7ff7ffffdfdf7ddf7dfffffff7ffdf7fffdff7fffff7fffdfdf7ddfdffff77ffffffdfff7fdffffff7dffff7dfffffdfffff7f7fff7fffffddffffddfffffdf7ff5ffff7fffffffdffff7ffffffff7ffdffff7ff7df7ffffffdd7fdffdf5df7f77ffff7dffdff7f7ff7ffffff7df7ffdffff7ddf7ffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment585872 : Bracket 585872 (14155682788,14155723469) → Bracket 586896 (14151868961,14151909715) := by
  have hm : (compositeMask 585872 1024 divisors)%2^1024 = 0xffffff7ffffdfddffff7d7fdfdf7fffdffffffdffff7ff7fffdfff7ff7fffffffd77fffdf5ffdffdf77fffff5fffffffffd7dfffff7f75fffffddffffff7fff7ffff75ffdfffffff7fdfdff7ffddffffffffdfffffdfffffdffffffffdf7f7fdf5ff7fffff7ffdf7fdf7ffdffffffdffdfdffffffffdffffffff5d7ff7fdf5df := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment586896 : Bracket 586896 (14151868961,14151909715) → Bracket 587920 (14147532832,14147573666) := by
  have hm : (compositeMask 586896 1024 divisors)%2^1024 = 0xfffffdf77fffff7ffdfffdf7ffdfffffdfffd7fffdd7fdf7ffff7fffdf7fdfdff7fffffdff5dfff77ffff7fff7ff5ff7df7f7dfffdfffffdf7f7fffddfdffddffffff7dff7ffffffdfffffffff7dff7dffd77ffffffffff7fffdffdff7dfffffdf7df7f7dff7dfff7fffff7dd7fffdffddffffffffd7dffdff7ff7dffd7fdf7d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment587920 : Bracket 587920 (14147532832,14147573666) → Bracket 588944 (14143782421,14143823322) := by
  have hm : (compositeMask 587920 1024 divisors)%2^1024 = 0xddffffff7fffdffddf7fffffff7ff7fff7fffffff7df7fffff7ddfffffff7ffff7fdf7fffd7dff7ff7fffffffffff5fffffffffdfddfdf7fdffdffff7fffffddfffffff7dfdf7ffffd7ff7ffffffff7fffdfffdffffdfffd7fdfffffff7f7fffdd7fff7ffff7fdfdfffdfff77dffdffff7dffff7f7ff7fd7fff5ff7ff7ffdf7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment588944 : Bracket 588944 (14143782421,14143823322) → Bracket 589968 (14140423489,14140464451) := by
  have hm : (compositeMask 588944 1024 divisors)%2^1024 = 0xffffffffdffdffff7fffffddffd7ff7fffdffff77ffdff7ffff77d7fffffffdf7ffffffdfffffffff77ffffffd7dff7f77fffffffffff5fffff7ffdffdff7fffd7ff7ffffffdfffff7ffffffdfdffff77ffffffdf5fffdfffffff5ff7ff7df7fffd7dffff77ffff7fff7ff5fffffffffff7ffdfffff7dffffffffffdfffffdd7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment589968 : Bracket 589968 (14140423489,14140464451) → Bracket 590992 (14136927518,14136968536) := by
  have hm : (compositeMask 589968 1024 divisors)%2^1024 = 0xf77ffff77ffffffdf5fffff7fffffff7ffffff7dfff7ddffdffffff7fffdffdfffff5dffffffffffdff5ff7dfff7fffdff7dffffdf7fffff7dfffffffffffdffffffffffffdf7fffff7f7fdf7dfff7dfffffff75ffdfffffff7fd77ff7f7ffffffff7dfffffff7fffdffddf5f77ffff7ffffdf7ffffffdfdf7dfffffddffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment590992 : Bracket 590992 (14136927518,14136968536) → Bracket 592016 (14133725175,14133766251) := by
  have hm : (compositeMask 590992 1024 divisors)%2^1024 = 0xffffffffffdfff7ffffdffffffffdfdf7dffff7fff7dfff7ffffffff7ff7ffffdf5f77ffffffdffff7fffdfff7ddffffff7ff7fd7fffdfffff7dfffffff7ffdff7ffffffdffdfff7ff7fdfff77ff7ffdffffffffdfffff5fffdffd7fff7ff7fffffdfffffffffdffdffff5fffffdf77ffdfffff5ff7ff7dfdfffffff7fffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment592016 : Bracket 592016 (14133725175,14133766251) → Bracket 593040 (14129813660,14129854803) := by
  have hm : (compositeMask 592016 1024 divisors)%2^1024 = 0xffdffffff7fdf7ffdf7ffffff7f7ff7fff7dffffddffdfddf7fffffffffffdfffffff77ff7dfff77ffffffdffdffff5ffdf77fffdffdfddfdffdfffdfff7fff7ffdff7fffdf7ffdf7fd7ffffdffffffffd77fffd7fdf7f7dfffdffd77ffdffffffdfffffdfff75ffff7fffffffffdffff7ddfdfffff7ff7ffdffddfdfffff7f7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment593040 : Bracket 593040 (14129813660,14129854803) → Bracket 594064 (14126100090,14126141300) := by
  have hm : (compositeMask 593040 1024 divisors)%2^1024 = 0xffff7fdfff7ffffffdf7fdfdffff7fffdfffffff77ffffffdf7ff7ff7fffffffffffff7dff7fffffffffffff77fffdfffffffff77dfdd7fffff7dff7ffdffffffff7f7ff7df7ddf7ff7dfffffd7fffdfffff7d7ff7dffffffdfffffff5fffffdd7fffdffdff7fffd77ffdd7fffff77f7ffffdf5fffff7f7ffffff5ff7ff7f7fd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment594064 : Bracket 594064 (14126100090,14126141300) → Bracket 595088 (14122109265,14122150550) := by
  have hm : (compositeMask 594064 1024 divisors)%2^1024 = 0x7dfddffdfff75ffffffff7ffdffdfffd7dfffff5ffdf7ff7fdfffffffdffffffd75ffffffdffffdfffff5ff7fffdffdffdffff7ff7ffdffddffffdfffffffffdf5f7ff7fffdff5ff7ff7ffffffd7fdfdfffff7dffff5dffff7ff7f7ffffffdfffd7ff7ff75ff7ffffffdfff7fff7f7fdfff7fff5df7ffdffff7ff77ff7ffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment595088 : Bracket 595088 (14122109265,14122150550) → Bracket 596112 (14118410686,14118452035) := by
  have hm : (compositeMask 595088 1024 divisors)%2^1024 = 0xffffdff5ffdff7df7ffff7dffdffffffdfff75df5f77ff7fffffffffffddfffffff7fffffdff7dffffffffffffffdfdfffdf5f7fff7ffffffffffffff7ffdffffffff5f7ffffd7fffff77dfffffffdffffffd7fffffffff7ffffffd7dff7ff7ff7dfff7dff7ff7ffdf77dfdf7fffdfffff7dffff5fffff5fffd7fdf7dffffddf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment596112 : Bracket 596112 (14118410686,14118452035) → Bracket 597136 (14114766916,14114808331) := by
  have hm : (compositeMask 596112 1024 divisors)%2^1024 = 0xd77ffffffffffffdfff7ddffff7ffffffffff77dfff7ffffdfdd7fdffff7ffff7fff5df7ff7f7fdffff7ffdff7ff7fffdfddfffffff7ffdfffff5f7fdffffdff7ff7ff7df7f7ddfffffffdfffffff77ffdffffffdfffffffff77ffff7ffffffdf7ffffdfffffdfffffd7ff7dffddf7f7ff77fffdfffffff7ffff7ff77fffff5f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment597136 : Bracket 597136 (14114766916,14114808331) → Bracket 598160 (14111130328,14111171809) := by
  have hm : (compositeMask 597136 1024 divisors)%2^1024 = 0x7f7fdfff77fffff7dfff7ffffdf5ffffffffff7fdfffffff7ffffffffdf7ffffd7fdffffdff7dffffdf77ffff7ffffdffd7ddffffffffffffffdfdff5d7ff7fff7dfffffdfff7ddfddffff7f7ff7fff5fffffdfffffdfffff7ffddfff7fd77ff7f7fff7dfddffffffffff7dfffffff5f7fdfff7fffdffdfffffffffdfffffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment598160 : Bracket 598160 (14111130328,14111171809) → Bracket 599184 (14107783714,14107825257) := by
  have hm : (compositeMask 598160 1024 divisors)%2^1024 = 0xfffffffdd77fffffdfffffff7fffdfffffffffff5ffdf77ff7dfdf77ffffffd7ffffff7ff7f7dff7ffdffdfffffdffff7fdf7dfffffffffffd7dff7ffff77dffdffdf5f7ffffffdffffffffff7ffffffddffffffffdffd7fffff7dff7f7ff7dfffff7ff7f7fdf7ffffffdffffff77fffffffffdfffffffdff7fffffdd7fffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
