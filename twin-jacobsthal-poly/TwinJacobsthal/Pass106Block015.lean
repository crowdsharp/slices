import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment416418 : Bracket 416418 (14912883687,14912913255) → Bracket 417442 (14907733963,14907763592) := by
  have hm : (compositeMask 416418 1024 divisors)%2^1024 = 0xf7fffdffffffffdd7dffffffff7dfff7dffff7fdffdffffdffdffdff7ffdffddf7f77f7ffffff7dfdf7fff7f7ffffffffffff7ffdd7fdffff7fffffdf7fdffffffffffffffdf7f7ffffd7fdf7ff7fffff7ffffffff7fffffffffdffffff7fff7fffdfffffff7d7ffffff7ffdf7ffffffdffdffff7fd77dfff77ffdfffd7ffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment417442 : Bracket 417442 (14907733963,14907763592) → Bracket 418466 (14901528910,14901558612) := by
  have hm : (compositeMask 417442 1024 divisors)%2^1024 = 0xfdffdffffddfffffffdff7f7fff7d7dd7dff7fffdfff7fdf7ffdfffffffffdffdfdff7f77f7ff7ffffff7ffff7ffffdfdf77fffdfdffddffff5ff7ffdfffff5f7df7fdfffffffdfffd7ff7dfffffdffff7fdffff7ffff7fdffdfff75df5ffffffdffffdfffff7dffdfdf7fffffffd77fffdf7ff7fffdffd7fff5ffdfffff7dff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment418466 : Bracket 418466 (14901528910,14901558612) → Bracket 419490 (14895768478,14895798250) := by
  have hm : (compositeMask 418466 1024 divisors)%2^1024 = 0xfdf77dfdff7dfff7df7fff7fffdfffffffdfffff7ff7ffdf7dff7ffff7ff7fffdfffffff7fd7dffdff7ffdf7ffffffffffffdffffffd75dffffffffffff77df7ffff7ffffdf7df7ff7ffff7dffddf7ff7df7fffdf5ffdf7ddffdfdffdffdffff7ff7fdfffffffdff7ffff75ffffffd77ffffffffdf7fffffffffdffff7ffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment419490 : Bracket 419490 (14895768478,14895798250) → Bracket 420514 (14890095068,14890124911) := by
  have hm : (compositeMask 419490 1024 divisors)%2^1024 = 0xffddffff5ffdff7fffdffff5fffff7ffdfffdf7f77f7fdfdd77dfff7ffffd7dff7ff7ffff7ffffff5ffffffdfff7ffffffffffdf7fffff7fffffdf77f7ffffff5fffffffffdf7ffff75f7ffffff7ffff7fffffffffddf7fffd7fd7ff7fffff7fdfffffffdff7f7dffffffffdffffffdfff7dd7dffdffdd77ffff7fdfff7ffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment420514 : Bracket 420514 (14890095068,14890124911) → Bracket 421359 (14885780100,14885809997) := by
  have hm : (compositeMask 420514 845 divisors)%2^845 = 0x1ff7fdfdffff7fdfffffdf7fffffff7fffffffdffff7f77ffddffdfff7fd7fffdff7ff5fffffff7ff77ffdff7ff7ffff7fdffffff7ff7fdffffdfffffffffd75fffffffffd7ddffff5ff7ff7ffdf7dfffffffffdfdf7dffffffffffffff7ffdf7ffffd7ff7dfffffff7f := by decide +kernel
  apply segment_sound_trim (width:=845) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment421359 : Bracket 421359 (14885780100,14885809997) → Bracket 421360 (14885780100,14885809997) := by
  have hm : (compositeMask 421359 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment421360 : Bracket 421360 (14885780100,14885809997) → Bracket 422384 (14880135656,14880165624) := by
  have hm : (compositeMask 421360 1024 divisors)%2^1024 = 0xfdfdf7fdfff7fffdff5ffff77ffff7fffdf77f7ffffdf7ffff7fffffffffddfdfffd7fd7fd77dfdf7dfffdffdfffffffdff7ffdfffffff7ffffffdf7fff7ffffffffff7fff7fffff7dffff7fffffffffd7ff7fdf5f75f7ffffffddfff77dffdffd7fffffffffff7fffffffffdfffdfdff7ff5ff7dffffdff7dfdffdfffdffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment422384 : Bracket 422384 (14880135656,14880165624) → Bracket 423408 (14874577661,14874607702) := by
  have hm : (compositeMask 422384 1024 divisors)%2^1024 = 0xf7ffdffffffffff7dffff7fff7f7fd7ddffff5f7fffddfdffdffff7ff7dfffffffffdf7dffdf7df7f7fff7dfdff7fffff7dffdfff7fffdffffffffff77ff7ff5dffd7fd7ddfffffff7fffff7dfdffffffd7ddfffffffff77dffdfffffffdfffffff7dfffffffffdfdf77df5ffdffffffffffffff7ffff7dfffff7fffff7ffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment423408 : Bracket 423408 (14874577661,14874607702) → Bracket 424432 (14868753917,14868784033) := by
  have hm : (compositeMask 423408 1024 divisors)%2^1024 = 0xdf7fffffdfffffffffff7f77f7fffdfffffffffd77dfff77ff7f7fffff7ff7fffdf7dff7f7fdfddfff7fd7ff7fffffffffdff7f7ff75ff5ffdfffdffdffff7ffffffffff77ffdff7df7fffff7ffff7ff7fd7fdf7ff5fffff7ffdf7fdfffffff7fffdfffffffdfffdfff7dfffff5ff7dfffffffdf7dfffdffdf5dffff7f77ffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment424432 : Bracket 424432 (14868753917,14868784033) → Bracket 425456 (14863086698,14863116882) := by
  have hm : (compositeMask 424432 1024 divisors)%2^1024 = 0xfff5ffff75fffffdf7fdfff7ffffffddffdfdffdf7fd7dfffff7ffddffffff7fdfdfffffffffd7fffff7fff7dffff7ff7ff5ffff7ff7fffff7dfffffff7dfffff7fffffddf7ff5fffff7dffdf5ffdff5f7fffffffdf5ffdffffffd7fffdfffdf7f7ff7dfffff7ffffffffddffffddfff7fd7fdffff7fffffdffdff7ffff7fffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment425456 : Bracket 425456 (14863086698,14863116882) → Bracket 426480 (14858341929,14858372176) := by
  have hm : (compositeMask 425456 1024 divisors)%2^1024 = 0xffdffffffffff7dfff7dffdf7ffffffdfffff7ff7f7fdfff7fffffffdffffddffff7ffddfffffff5fffffff7ffffff7ff5ffddffdffffffffffff77fffd7fdffff7ffff7ffffff7f77ffff7fdfddf7ff5ffff7dffdff7f77fffffffffffffffdffdffffdffffffdffdfffffffdf7ff7ffffff7ffdfffdffd7fffdffdfffd7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment426480 : Bracket 426480 (14858341929,14858372176) → Bracket 427504 (14852636365,14852666680) := by
  have hm : (compositeMask 426480 1024 divisors)%2^1024 = 0xffffffdffffdf77f7ddf5dfff7ffffd7fdffff7fffdf7fffd7fffff77ffffffd75dfffffdfffffffdffdffff7fffffffdfff7ffffd7dd7fffff77fffffdffddfffffd7ffffffdff7ff5dffffddffff7f77fffdffffffffff7ff7f7dff5dfff75f7ffffd7fdf7ffffffdffffddf7ffff7ffffff7ffff7fd7fdfff7fffffffff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment427504 : Bracket 427504 (14852636365,14852666680) → Bracket 428528 (14847501321,14847531701) := by
  have hm : (compositeMask 427504 1024 divisors)%2^1024 = 0xffffdf7ffdfffd7fffffffffdffff7fdfffffffdfffdfff7ffffffff75fffffdfffff5ffff77dffffffffffddf7dffd77dffffffffffdff7ffffffff7d7df77ffff7dd7ffffd7fdf5ff7ffff7dfffffff75ffff7fdffffffffdfffffd7dfffffff7fffdf77df7ffffffdffffffffffffffd7ffffdf7ff7ffffffffdffdf7ddff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment428528 : Bracket 428528 (14847501321,14847531701) → Bracket 429552 (14841896428,14841926880) := by
  have hm : (compositeMask 428528 1024 divisors)%2^1024 = 0x77fffdfdff5f7dff7fffd77ffdffff77ffddffdfdfffff7dffd7fffdfffffffffff5df7ff7fffdfff77df7ffdfffdffffdfffff5ff7f7fdfdffff7fffffffff7fffffdff7ffffffdffffdf7ffffffffffff7fffffdff7ff7f7fdfffffd7ddffffdffff7fffdff7ffffffffdff7df7f7dffff7ddffffffffffff7fd77df7ff7f7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment429552 : Bracket 429552 (14841896428,14841926880) → Bracket 430576 (14836513098,14836543620) := by
  have hm : (compositeMask 429552 1024 divisors)%2^1024 = 0xf7fffdff7fffffdd7ff7ff7fffffffdffffdf7fff7fffdffffffffdfff7fdfff7fff7ffdff5ff7f7fffffffffffffffdfffffffffff7f7fffdffffffd7fdffffddfffffffff7dd7fff7fffd7fffdff7df5ffdf77d7fd7dffffffd7fffff77dffffdf7fffdfffffffffd77f7fffdffff75dffd7fff7ff7fffffff7fd7dffff7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment430576 : Bracket 430576 (14836513098,14836543620) → Bracket 431600 (14830662974,14830693569) := by
  have hm : (compositeMask 430576 1024 divisors)%2^1024 = 0xdfffdfff7fffffffdffdfdffffffff7ffffffd7dffdf7fffff7fffddfdf7fffff7fdffff7ffdff7fffd7fdf7ffdffff7dff7ff7fffdffffdf7dffffffff7f7fff7dfff7ff77fffdfddffff7ff7d7ffffdfdffffffdffd7fdf7f77dffdfff7dffff77f7ff7fdf7ffdfffd77d7fff7ffdff5f7ffffff7ffdfffffffffff5ffdff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
