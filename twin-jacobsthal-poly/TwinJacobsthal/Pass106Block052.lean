import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment987816 : Bracket 987816 (13105852370,13105918605) → Bracket 988840 (13103916432,13103982730) := by
  have hm : (compositeMask 987816 1024 divisors)%2^1024 = 0xdfdfffffffffdf7ffff77fffffdf7fff7fffdffdffffdff5f7ffffffff7fff7f75f7ffffdfdfffffff7fdffdf7fffff7dfff7ffffdfdffffffffff7fdfff7ffffd7dfffdffff7f7ffffff7df7ff5dfff7fffffffffdff7fffdffff5fffdfffffd7dff7fffdffdfff7fdf7f77f7ffffffdffdfffd7fffffffffdffff7ffffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment988840 : Bracket 988840 (13103916432,13103982730) → Bracket 989864 (13102115254,13102181615) := by
  have hm : (compositeMask 988840 1024 divisors)%2^1024 = 0xffffff5f77fffff7dfff7dfffdfddf7fffff7fffffff7fff7f7fff7dffdf7fffffffffd7fffddfffffdffffff7ffffff5ff7fffffdffff77f7ffffffddfffffdf7dfff75ffdfffdfff7ffffff5ff7f7fffffffffffffd7fffffffffff77ffff7fffdff7ff7ffffffdffff7fffffff7fff7ff7ffdffffffdfdfffffdfffd7fdff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment989864 : Bracket 989864 (13102115254,13102181615) → Bracket 990888 (13100104426,13100170853) := by
  have hm : (compositeMask 989864 1024 divisors)%2^1024 = 0x7dfffffff7fdfffffffdff5fffffff7dffffffdfff7ff7fffffffdfffffff7df7fffffff7ddfffffff7ff7fffdf7ff7f7dff7fffdf7fffffffffffffffdfdf7df7fd7fdffff5f7fdf7ffdd7ddffff7ffff7ffffff7ffffffd7fdf7ff7ffdffffffffffffffffffffdff7dfff7fdffd7fffddf7ff7f7ff7fdfddfdfffff7ffddf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment990888 : Bracket 990888 (13100104426,13100170853) → Bracket 991912 (13098069609,13098136100) := by
  have hm : (compositeMask 990888 1024 divisors)%2^1024 = 0xdfdffdf7fd77fffffffffffdf7fffffffdffffff7fdfdff7dfff7fdfffffff7ff7f7fdffd7ff77fffff7ff7ffff7dff7ffff7ff7dff7ffffffdf7fffd7fffdfffff7dfffffdfff7fff7ffdfffffffffdffdfffffffdf7dfffdfff7dff7fffff7fffd7ffffffff7ff7ddf7dfff7df77fffdffffdfffdf7dfdfffffff7dfffffdd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment991912 : Bracket 991912 (13098069609,13098136100) → Bracket 992936 (13096169139,13096235694) := by
  have hm : (compositeMask 991912 1024 divisors)%2^1024 = 0xfff7dfff7ff7fffff75dfff7fffff7fdfdfffffdfffffffffdfff7fff7dffdfffffff7fffffdff7ffdf7ff7ffffffdffdff7fffdfdffffffffffffdffdfddfdffdfffffdfffff7f75fffffffffdfdffffffdffd77ffdffff7ff7ffffffff77fffffdffdffdfffd7fffff7ffffffff7ffffff5ff7ff7ff7d7dffddf7f7ff77fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment992936 : Bracket 992936 (13096169139,13096235694) → Bracket 993960 (13094376380,13094442996) := by
  have hm : (compositeMask 992936 1024 divisors)%2^1024 = 0xffff7fffff7df7ffdf7fffdffff7fdfff75ffffffdffd7fff7ffffffffffffff7ffdf77fffffff7ffffffdf7ffffdfffffffdfffdfff7fffffffdffd7ff7fff7ffdf7fffff7ddfffffff7fffffdffff77fffffff77ffdfffdf7dfdfffdf7f75ffffffdfffffffdfffdfff77fffff7fffffddffdffffff7fdffff7ffff7fff7df := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment993960 : Bracket 993960 (13094376380,13094442996) → Bracket 994984 (13092269754,13092336442) := by
  have hm : (compositeMask 993960 1024 divisors)%2^1024 = 0xfffff7ffdfffdf7ffdf7dfffff7f77ffdfffdf7ffdd7fffdfffffdffff7ffffff7df5ff7f7fffff77dffffffffdffff7ffff77f7fd7fdfffffffffffdffdffff7ffddf7ffffffdfffffd7ffffdf7fffff5fffd7fd77dffffff7ffffd7ddfdfffffff7dff5ffff7ffffdfffffffffffdf7ffdd7fff7ff7ff7ffdfffdfff7dfffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment994984 : Bracket 994984 (13092269754,13092336442) → Bracket 996008 (13090376070,13090442820) := by
  have hm : (compositeMask 994984 1024 divisors)%2^1024 = 0xfdffd77fffff5fffdfff7fffdf7fff7dfffffffffffdfffffffdff7f7ffffffff7fdffff7dfff7ffffdfdf7ff7fdffff7ff7fffd77ffdf7fff5ff7f7fffdffffffffff7fdfff77ff7fffffff7ff7ddfdf7fff7d7fd7fffff7ffffffdfffffff7dff7f7ffffffffffdf7ffff7ffffff5ffffffffdffffffd7ffffff7ffdffdf7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment996008 : Bracket 996008 (13090376070,13090442820) → Bracket 997032 (13088484577,13088551385) := by
  have hm : (compositeMask 996008 1024 divisors)%2^1024 = 0xffd7dffdfffff7df7ffdfffffffffffff7ff75ff7ff5ff7dfffffff7f7ffffdffff7fffff7ffffffff7ffdfffffffffd7fdf5ffdfffd7ffffff7f7ff7ff7fdffff7fffff7fffffdfffffff7ffffd77ffffffff7dfffffffdf7ff7fdfdfffff7f7ddffffffffff5ffdff7ffdd7ddfff7fffff7fdf7ffffffff7fffdfffffff7f7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment997032 : Bracket 997032 (13088484577,13088551385) → Bracket 998056 (13086306592,13086373472) := by
  have hm : (compositeMask 997032 1024 divisors)%2^1024 = 0xffffffd7fdfdffff7fffdff5ffdfffdffffffffdf5ff5fffffffffffffffd77ffdff7ffdffff7fd7ff7ffffff7dffdffff7ff5ffdff7fffdffdfdf7fdffffdf7dfffffff7fffffffffff7fdfff7df7ffffffff7ff7fdffdfff7fdf7f7fd7ffffff7df7f7ff7ffffff7ff7dfffffffff7fd77dffff5ff5f75f7fdffdffdfff7df := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment998056 : Bracket 998056 (13086306592,13086373472) → Bracket 998573 (13085336588,13085403496) := by
  have hm : (compositeMask 998056 517 divisors)%2^517 = 0x1ffdff7ff5ff7ffdfffdffffff7ffffff7ffdf77f7ff7fffddfffffdfffffdffff7fffff7dfdfffffff7dffff7dffddfffffff7dfff7ffffffdf7ffffff7df5fff := by decide +kernel
  apply segment_sound_trim (width:=517) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment998573 : Bracket 998573 (13085336588,13085403496) → Bracket 998574 (13085336588,13085403496) := by
  have hm : (compositeMask 998573 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment998574 : Bracket 998574 (13085336588,13085403496) → Bracket 999598 (13083476819,13083543790) := by
  have hm : (compositeMask 998574 1024 divisors)%2^1024 = 0xffffffffdff7ff7ff7f7ffffdfdfffffffffdfff75ffffffffff7ff7dffdffffffd7ffffdffffdffff7ffffffdf7ff77fffdffff7ff7ffff7fff7fffffff7fdfdfffdffff7dfff7dfffdffff7dfff7ff7ddf7ffdff7f7ff7ffffffff77ffddfdffdf7fffffffdffffdff7df7ffff7ffffff5f7ffffff5ffff77df7ffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment999598 : Bracket 999598 (13083476819,13083543790) → Bracket 1000000 (13082770165,13082837160) := by
  have hm : (compositeMask 999598 402 divisors)%2^402 = 0x3fffddffff5f7ffffdfff7fdfffffdffffdff7ffffffffff7ffffffff77dfff7ffffdf7ffffffffdffddfff7ffffdfdff5ffd := by decide +kernel
  apply segment_sound_trim (width:=402) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment1000000 : Bracket 1000000 (13082770165,13082837160) → Bracket 1000001 (13082770165,13082837160) := by
  have hm : (compositeMask 1000000 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
