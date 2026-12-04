import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment431600 : Bracket 431600 (14830662974,14830693569) → Bracket 432624 (14824417772,14824448451) := by
  have hm : (compositeMask 431600 1024 divisors)%2^1024 = 0xffdfffffd7fdfdff5ffff7ff7fff7f77f7ff7ffffdfdffddffffdffdff5fffdfff7fdf7dfff7dfffdfff7ddffffff7fdfff7fffff77fffffff75ffdf75fffdfffffdfffffdf7f7dff7df7f7fff7dfdff7ffffffff7ffddffff7f7ff77dffd77dfffffd7fffff75dffffdffff7ffffff5fffff7ffdfffff7f75ffffffffddf7f7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment432624 : Bracket 432624 (14824417772,14824448451) → Bracket 433648 (14818942673,14818973424) := by
  have hm : (compositeMask 432624 1024 divisors)%2^1024 = 0xff7df7ffff7ffffffdf7ffffdffffffffdf7dfffffff5fffdfff7fdfdfffff7dffffddfddf7ffdffff7fdffff7ffff77d7ddfdffdfffff7dfdf7ffffffff7fdffff7dffff7df7f7dffdff5fffdfffffff7ffdf77fffd7ffffff7f7fff7ffdfffffdffdff7ffdffffffff5dffdfffffffdf7dff7dfdffffffffffffd7ffffdf7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment433648 : Bracket 433648 (14818942673,14818973424) → Bracket 434672 (14813482300,14813513115) := by
  have hm : (compositeMask 433648 1024 divisors)%2^1024 = 0xfff7ff7ffffffff7ffddffffdff5fffffffffdffdfdfffff7f7fd7ffffdf7ffff77fffd77dfff7fdf7fffff7ff7f7ddffffff7dffdf7dfffdffdfdff7ff7ff7fffffdfffffdd77ffff7dffffffffff7fdffff5ffffffdfff77ffff7ff7fffffffffdf7dfffd7ff7ffffffddffffff7ddffff7ff7fffdf7ffff7ffffd7dff5ff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment434672 : Bracket 434672 (14813482300,14813513115) → Bracket 435696 (14807356457,14807387349) := by
  have hm : (compositeMask 434672 1024 divisors)%2^1024 = 0xffff7fffdfdd7ddfff77fffffdff7df5f77dffdffdffffff7ffffdfffffff7ff5ff7f7fff5dffffff7ff7fdf7fffffdff7ffff77dfff7dff7fffff5fffffff77d7fffdff7f77f7ffffd77ffffffffff7fffddfffffffffffdfddfff7dff7f7df75ffdffffffdfdf7fdfdff7f77dfdf77ffff7ffffdffff7fffff5ffff7fdf7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment435696 : Bracket 435696 (14807356457,14807387349) → Bracket 436720 (14802197540,14802228493) := by
  have hm : (compositeMask 435696 1024 divisors)%2^1024 = 0xdfffffdf7ffdfffff5fffff7dfff7fff7ffff7ffffd7fff5f7fff7fffff5dfff77ffff7ff7fdffff7fffffffffdfff7ffffffdd7fff7f77dffffdfffff7ffdffffffffdff7ffdf77ffff7ffffffdf77dffffdffffffff7ffdff7dfff7fdfffffd7fffff7fdf7ffddfdfffff5ff7f7ffffdfffffffff7fdf7ff7ff7d7ffffdfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment436720 : Bracket 436720 (14802197540,14802228493) → Bracket 437744 (14797052608,14797083625) := by
  have hm : (compositeMask 436720 1024 divisors)%2^1024 = 0x7ffdff7fffffdf7ddfffffd7fdffdffffffffff7ffffffdfff77df7f7fdfddfffffd77ffffffffffffdffdffd7fffff7df7ffffffdffffffdf7f7dff7ffff7dffff7fffdff7fffffff7ddfddfffffd7fffdff7df7ffffffffdfffff7ff7dfff7df77dffffffffffdfffffdffff7fffdffdff7ff7f7fdffffffffffdfffd7fd7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment437744 : Bracket 437744 (14797052608,14797083625) → Bracket 438213 (14795228307,14795259347) := by
  have hm : (compositeMask 437744 469 divisors)%2^469 = 0x17f7fffffffdffffff7fd7fffffffff7fffffffffd7fffdffdfffdfffffdffff7df7fffff7ffdffffffdfff7dffdffdffff7fdfffffffff7fffdff := by decide +kernel
  apply segment_sound_trim (width:=469) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment438213 : Bracket 438213 (14795228307,14795259347) → Bracket 438214 (14795228307,14795259347) := by
  have hm : (compositeMask 438213 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment438214 : Bracket 438214 (14795228307,14795259347) → Bracket 439238 (14790102931,14790134031) := by
  have hm : (compositeMask 438214 1024 divisors)%2^1024 = 0xfffff7fffdfffdffdfdf7fff7f7fdffffffffff7fffdfffffffffffff5ffff7ddffdf7f7ff77fffff7ffdffdff7f7fff7dfff75ffffffff7fffff7f7ffffff7ff7ffdf7ffffffddf7fffff7dfdffdff7ff7ffff7fffdffff7dd77fffdffffdffdfffffddffffdff7f7fdfff7ffffffff7ff7fff7ff7ffdf7fdffdf7ff7f7fdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment439238 : Bracket 439238 (14790102931,14790134031) → Bracket 440262 (14784655426,14784686596) := by
  have hm : (compositeMask 439238 1024 divisors)%2^1024 = 0x7ffffdffdf7ffddffffdd7dffdffffffdfffffff7f7dfffffffffdfdfffdfff7fffdff7f77f7ff7ffffffdfffdffdfdfffdf7f77fffffdffdffdffdf7fdfddf7fffff7dfff7ff77dffffdf7ffffdfdffff7ff7fffdf77dfdffff7ffffdfdffff7ffffdfddffff7ff5f7ff7ffffff7ffdff7f7fdffffffffdfff7fdf7ffff7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment440262 : Bracket 440262 (14784655426,14784686596) → Bracket 441286 (14778954299,14778985541) := by
  have hm : (compositeMask 440262 1024 divisors)%2^1024 = 0xf7fffdf7ddffff7ffffffff5dfdff7ff7ffffffdf7f75f7ffffdf7ffff7fd7ff7fffdfffff5dfffffdf7ff5ffffffdfdff7ffffffdfff7fffdff7ff5ffffffff7ff7f7ffffdfdf7dffffffd77f7fff5ff7ffffffffffffff5ff5fffd7df7fdffff5f77fffffdffffffd7fdfffffffdf77dffdfffffdfdf77fffdfdfffff7ff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment441286 : Bracket 441286 (14778954299,14778985541) → Bracket 442310 (14773870888,14773902192) := by
  have hm : (compositeMask 441286 1024 divisors)%2^1024 = 0xffffdfdffdffffffdf7f7ff7fdf7f7ff77dfff7ddfdffff7ff7ff7ffffff7f7ffffff5dfdff5dfffffffdffff7fff7ffdff7dffffdff7ffffffff5ff5fffdffd7fdffffffffdfff7fffff7fdf7ffffffdffffdfffdffdf7dffffdffff7df7fdffffddf7fffdffffdffff7ff7dfffff7fffdffffffffff5ff7ffffffdffdfffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment442310 : Bracket 442310 (14773870888,14773902192) → Bracket 443334 (14768067147,14768098524) := by
  have hm : (compositeMask 442310 1024 divisors)%2^1024 = 0xffffffffff5ff7f7fdfff7df7ddf7fffdfff7fffddf5f7dffff7df7ffffff7ff7ffdd7fff5fffff7dfff7ddfdf7fd7fffffffffdfffdfffffdffff7fffdf7d7df7fdffff7f77f7dff7dfff7ff7fffddfdffffffffffffff7ffdff7f7ffffd75ffffffff7dfff7fff5ff5ffff7ff7fdfdfffffffffd7ffffffddfffffff7dfdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment443334 : Bracket 443334 (14768067147,14768098524) → Bracket 444358 (14762278710,14762310164) := by
  have hm : (compositeMask 443334 1024 divisors)%2^1024 = 0xff5d7fffffffdfff75f7fdffff7ffffffffff7ffffdf5f7dfffdffffddf7f77ffff7fdfffffffddfff7ffffdf5ffddfffffff7ff5fffff7f7fdf7ff5f75fffdfff7ffffffffffdfff7dff5f77fffdffffdff7ff5ffffffdfffffff7ffff7dffddffffdd7fdfdff7fffffff7ff7ffffdfff7fff7dfddf7dffff7ffff7dff7df7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment444358 : Bracket 444358 (14762278710,14762310164) → Bracket 445382 (14757102733,14757134254) := by
  have hm : (compositeMask 444358 1024 divisors)%2^1024 = 0xffffdfffffdffff7ffdff7ffddfdff7fffffff7ffffffdffddfff7ff7fff7ffffffffdf7ddffff7ffffffff5ff5ffff7ffffdfddfff7fff7f7ffffff7f7ddf7f7ddffff7f7fff7dfdff5fffffdffffffdffffff7ff7fffff7dfffff7f77ffdfffdffff7ffff7ff77dfdff5df7ffffffdfff77d7ff7dfffff7fffd7ffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment445382 : Bracket 445382 (14757102733,14757134254) → Bracket 446406 (14752271793,14752303377) := by
  have hm : (compositeMask 445382 1024 divisors)%2^1024 = 0xf5ff5fffffdff7ffff7fdfff7fff7ffdf7fd7ffffffddf7fffff7d7fdfffffffff7ff7dffdfffffdf7ffffff7ff7fffffff7dffffffff5fffffdf7dfffffffffdfdf7dffff7dffff7ffffdfdff7fffd7ffffdf7ffffffffddfdffffffff7f7fff5ffdfffff7f7dff7dffffff77ffffffdfdfffff7ffdff7dfff7dfffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
