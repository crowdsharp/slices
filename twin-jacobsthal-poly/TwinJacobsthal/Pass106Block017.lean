import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment446406 : Bracket 446406 (14752271793,14752303377) → Bracket 447430 (14747783412,14747815049) := by
  have hm : (compositeMask 446406 1024 divisors)%2^1024 = 0xdffff7f7fffffffffff7ffffdfddfdfffffffffffdd7fdfff7ff77dfff77ffdf7ffffffff77ffdffdf7ffffdffdfff7fffffffdfdff7fffdfff7fffdffff7ff7fd7fff5ff7fffdfffffdffdfdfffffffffff7dfdf7ffffdfff77fffffffffffff7fdfffffffff7df7ffffff7f7ff7fff7ffffffdffffff77ff7ffdf7fffff7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment447430 : Bracket 447430 (14747783412,14747815049) → Bracket 448454 (14742713977,14742745682) := by
  have hm : (compositeMask 447430 1024 divisors)%2^1024 = 0xdfffffff7fffff7fdfdf7ddffdfffffff7f77dfffffffffffff7f7fffffffdfdf7dff7f7fd7fff5ffff7fdffff7ffff7dff7fffffddfff7fdffdfdfffff7fffdffffffffdf7f7fdf7fffdffff7ff5df7fffff5ffdfffff7f7dfffffffffd7fffdf7ffffffff77ffff7dfffffffffd7ffffff7ffdf7ff7ffffff7ffddffd7ddff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment448454 : Bracket 448454 (14742713977,14742745682) → Bracket 449478 (14737658684,14737690457) := by
  have hm : (compositeMask 448454 1024 divisors)%2^1024 = 0xf7ffdffff77fffd7dffdffff7fffdff7dfff7ff7fdfddffdffff7d7ff7dfffdffff7d7ffffff5ff7f77fffd7ff7fdfff7fdf7fffffdfffffffffdfdd77fffff7ffffffdffdffffdfffffddf5dfdf7fdfff7ffffdf7f7fffff7ffffff7f7dfffffdf7fdffffdffffffff5dffffdff7ffffffff7ffffffdffdffffffffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment449478 : Bracket 449478 (14737658684,14737690457) → Bracket 450502 (14732092528,14732124377) := by
  have hm : (compositeMask 449478 1024 divisors)%2^1024 = 0xff7df5f7ffffdffffdff7f7fdffdfdf7fdf7ff7dfffffffdff5f7dff7fffd7fffdffddf7f7fdf7fffff7f7fffff7fdfff7fd7fffdf7ddfffffffff7fdfdff7ff5fffdfddfdff7ff7f7fffffffffdffffffdffff7ff7ffdff7ffdff7dfdffff7fffffffffdf77f77dfdff7fffff7f7ff7fffdfffff5df7f7dffffffffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment450502 : Bracket 450502 (14732092528,14732124377) → Bracket 451526 (14726866765,14726898679) := by
  have hm : (compositeMask 450502 1024 divisors)%2^1024 = 0xddffffdffff7fffffffff5ffffffdfff7fdffffff7fffdf7dffff77d7ffffd7ffffff7fffffffffdf7fffd77fffdffffffffffff7df77fffff7ff7dffdffffff7fff7dffffdfffff7dfff7ff77ffdf7dd7ffffdffdf5ff7ff7d7dd7fdffffdf7fffffffdfdffdfffdfff7ffffff7d7fffff7fff5ffdf7fffdf7fffff77fffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment451526 : Bracket 451526 (14726866765,14726898679) → Bracket 452550 (14721784999,14721816986) := by
  have hm : (compositeMask 451526 1024 divisors)%2^1024 = 0x7fd75ff5fffff7ffffffffff7fdffffffffff7f7fff7ffdffffffff7fffffff77ffdff7ffffffdf7dfff7ff7fdffffdff5ffffffdffffffffffddf7ffffffff7f7dff7f7ffffdffffdf7ffffd77ff7ff7d77fffdf7ffdfffff7dfdfffffdf7fdffdffff7dfffffdfff7fdfdff5ff5df7ffff7fff7ff7f7ffffdffffff7df7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment452550 : Bracket 452550 (14721784999,14721816986) → Bracket 453574 (14717561484,14717593525) := by
  have hm : (compositeMask 452550 1024 divisors)%2^1024 = 0xd7fdf7fffffdffffffffffffffff7fdfffffff7fffffffffd7ddffffdffff7ff7dff7f77ffff7ffffdfdffdff7f7fd7fff7ffff77ffdf77ffdffdffffffff7ffff7fffff7dffffffff7dffffff77ffffffdffffffffffff77ff7fffffdff7f7dff7fffff7ffdffffffdfffffff7ff5fffdfffffffff77fffdfff7fdfdfffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment453574 : Bracket 453574 (14717561484,14717593525) → Bracket 454598 (14712570791,14712602895) := by
  have hm : (compositeMask 453574 1024 divisors)%2^1024 = 0xffffd7ffffffdd7ffffff7df7fffdfffffff5ffffffff7f7ffffdfdffff77dffffdffff7fdf7ffff7fffff7dfffd7fdf5ffdfffdfffffdfdff7fffffff7ffffffdfffd7ffffdf5ff7ff7fffdfdf7fff7ff7fffdfdff7dffff7ff7fffffddfff7fdfffffd7fffffffff7ffff7ffffff5dffffdffddfdfffd77dfff7fff5ffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment454598 : Bracket 454598 (14712570791,14712602895) → Bracket 455622 (14707205744,14707237918) := by
  have hm : (compositeMask 454598 1024 divisors)%2^1024 = 0xffffdd7fffdf7fff7ffff7ddfff7ffffd7fdf5ff7fffdf7dffdffdf7f7ff7ffffff7ff5f7ff77f7fffdfffff7d7fffff77dfdffff7fffff7ddfdff7fffffdfffffdf7fffffffff7dfff7ffffdfdffdffff75fffffdffdff5ffdfffd7ffffffdff5dffffdfffffdfffff7ffddffffffffd7fd7ffffffdf7ffffffff7fdffff7df := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment455622 : Bracket 455622 (14707205744,14707237918) → Bracket 455741 (14706560253,14706592433) := by
  have hm : (compositeMask 455622 119 divisors)%2^119 = 0x77ffff7dff7ffdd7ffffdffdffffdf := by decide +kernel
  apply segment_sound_trim (width:=119) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment455741 : Bracket 455741 (14706560253,14706592433) → Bracket 455742 (14706560253,14706592433) := by
  have hm : (compositeMask 455741 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment455742 : Bracket 455742 (14706560253,14706592433) → Bracket 456766 (14701661826,14701694071) := by
  have hm : (compositeMask 455742 1024 divisors)%2^1024 = 0xdffffff7fdfffffff7ffddffffff75f7fffdff5dffffdf7fdffd77ffdff7df7ffddfffffffff77dffdffdffff7dffffff7fdfff77ffff7ffffffff7fdffffffffff7f7fdfffffff7fffffdfffd7ffffffdff5fffdfffffff7ffdff7ffdff7dfdf77ff7f7fff7ff7f7ff7ffffdffff7fffdfff7fffddffff7ffff7dfffff7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment456766 : Bracket 456766 (14701661826,14701694071) → Bracket 457790 (14696518565,14696550875) := by
  have hm : (compositeMask 456766 1024 divisors)%2^1024 = 0x7fffffff7fffdffffffdfff7fdfdf77f7fdfdfffff7ff5ffffffffdffdf7dfffffff7ddfffffffff7fdffffff7ff7fdfdd77ff7ffddfffffdf7ffdffdffffffd7ddfff7ff7ff7fff7ff7ff7dfffffff5ffdfffff7fffd7ddfffffff7f7dfffff7f7fd7fdffdffffdff7fffffdfffff5ffff77dffffffffffff7fd7fffdfffff5 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment457790 : Bracket 457790 (14696518565,14696550875) → Bracket 458814 (14692029944,14692062316) := by
  have hm : (compositeMask 457790 1024 divisors)%2^1024 = 0xfdff7d7fffffffffdffff7fdffff7fffdfff7dffdffdff7f7fdffdf7ffff75fffffdff5fffffff7fffdf7ffffff7fffffffffdf5fffff7ffdf7fffff7ddf7f7ffffffffffffffffdffffdffdff7d7fdf7fffffffffffddffffffffffff7df77dfdffdffff7ffffdf5ffffffffdfffffff7fdfff7fffdffffffff7f7ff77ffdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment458814 : Bracket 458814 (14692029944,14692062316) → Bracket 459838 (14687040518,14687072956) := by
  have hm : (compositeMask 458814 1024 divisors)%2^1024 = 0xff7ff7ffdffdffffffdfff7ffffffffffdffdfff7dfffff5fffdfddfddfff7ffffffffffffffffd7ff7ffffffdff5dffffdfffdf7fffff7ffdf77ffff7fd77ffff77ff7f7ffffdfff7fffff77dfff7ffffff7ff5fffffffffdfff7ffffd7fffffffffdff7d7dff7dfff7df77dfdd7fdffff7f77ffff7dffdfffdfff7ffffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment459838 : Bracket 459838 (14687040518,14687072956) → Bracket 460862 (14682574662,14682607161) := by
  have hm : (compositeMask 459838 1024 divisors)%2^1024 = 0xffffd7ff7fff7ffff7dff7dffffffffffff7fd7ff7fffff7fff7ffdf77dfdff7ffff7fffdff7fffdffdfffffffffffff7ffdffdffffffff7f7dff7dfdf7fffff7ff7ffffffff77f7ffffdffffdfffdfff7dfffff7f7fdfff7fdffffdfffdffdfddf5f7fdffdffdffffff7ffffffffffff7fffff7f7dff7ffffffdffffffffdf7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
