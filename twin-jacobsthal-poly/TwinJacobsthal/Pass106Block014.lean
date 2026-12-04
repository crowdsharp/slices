import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment401860 : Bracket 401860 (14994972871,14995001461) → Bracket 402884 (14988713364,14988742024) := by
  have hm : (compositeMask 401860 1024 divisors)%2^1024 = 0xdffdf77f77fffff7dfff7dffffffd75df7ff7fffffffffdf7ffffffffffffff7fffdffdfdf75fffff7f7fdffd7fdf7f7fff7ffffffffff7fffff7fff7ffff77f7fd7fff5ff5fffdf7f7ffffdfff7fdfff7fff5fffffdffffffffffffff5d7fffff7fff5ffff7fffddf7dfdf7ffffffdf7dfffff5dfff7ffffdfdf7fff7ffff7d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment402884 : Bracket 402884 (14988713364,14988742024) → Bracket 403908 (14983289742,14983318466) := by
  have hm : (compositeMask 402884 1024 divisors)%2^1024 = 0xfdffdffdff7dffdffff5ffdfffffff77fffffdffffffdfddfff7fff7d7fffdffdffffffdfff77ff7ffdff7ffdd7fdffffff7ff7fff7ffffffffff7dffffffffff77fffdf7fffff7f77fffdfdffdfffff7dfdff5fffff7ffffffffdffff77fffdfdfffffff7dffff7fff5dfdf7dffffffff5ff7fffffffffd77ffff7fffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment403908 : Bracket 403908 (14983289742,14983318466) → Bracket 404932 (14978102935,14978131718) := by
  have hm : (compositeMask 403908 1024 divisors)%2^1024 = 0xffffffffffffffffffff5f7dff7f7ffffffff77dffffffffffffffdfff7dfffff7fffffffffffffffffdfffffffffdffff7d77ffdf7fdfdf7ffffdffdffff5f77ffff7fd7dfffffdffffffff5ffdffff7fffdd7fff5ffffffdfdfffdf5ffdff7dfffffffff77dfff7fffdfffffff7ffffdfddf5fffdffd7fdffdf7fffdffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment404932 : Bracket 404932 (14978102935,14978131718) → Bracket 405153 (14976771668,14976800469) := by
  have hm : (compositeMask 404932 221 divisors)%2^221 = 0x1ff7ffffffffffff5fffd7ffffd7fdfdffff7fdffff5dfdff7f7fdff := by decide +kernel
  apply segment_sound_trim (width:=221) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment405153 : Bracket 405153 (14976771668,14976800469) → Bracket 405154 (14976771668,14976800469) := by
  have hm : (compositeMask 405153 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment405154 : Bracket 405154 (14976771668,14976800469) → Bracket 406178 (14970644127,14970673005) := by
  have hm : (compositeMask 405154 1024 divisors)%2^1024 = 0x7d7ffffffffffdf7fffff7ffff7dfffffff7fdfff7fff7d7ffffdfdff5fffffff7fff7f7ffffd7df7ffffff5ff7fffdffff7ffddfff7fffdffdff7d7ff7dd7fdfdffff7ffffffddfdfffff7fffff7ff7ff5f7ffffd7ddfff7fffffffd7fffff7df7ffffff7fffffdd7fffdfffffdffdff7f7fff7df5ffdf7fdffdffffdfffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment406178 : Bracket 406178 (14970644127,14970673005) → Bracket 407202 (14965711923,14965740854) := by
  have hm : (compositeMask 406178 1024 divisors)%2^1024 = 0xffdffd7fffff77ff7fffdffffffffdfffffdffdfffffdfffffff7ff7ff7fffdffffffffffdfffffdff7ffdfffff7ffff7ddffff7fffffffffffdff7ff7fffd7fffff7ff7ff7fff5fffffffffdfdd77ff5ffdfffdfff77df5ffff7fffffffdfffffdffffdf7fff7ffff7ff7fdfddfff77ffffffffddfff7dfffffffffdfffffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment407202 : Bracket 407202 (14965711923,14965740854) → Bracket 408226 (14959252720,14959281729) := by
  have hm : (compositeMask 407202 1024 divisors)%2^1024 = 0xdf7d7df7fffff77fffffff7ddffffffffdfff7dfffff7f7ffffdfdffff7fff7d7fdffdfffffdf7fffdf7ffdffff77ffdff7ff7ffdf7fd7dffffffffdf7fffdf77dfdfffffff7ff7dffdf7ff7ffffdffdfdf7dfffffffffdf7ff7d7ff7dffdffffffff7ffffffff7fffdf7f7fd7fdffffff77dffdfddfff7fdf7f7fff7ff5ffdd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment408226 : Bracket 408226 (14959252720,14959281729) → Bracket 409250 (14953617195,14953646272) := by
  have hm : (compositeMask 408226 1024 divisors)%2^1024 = 0xfff7ffff7ffffffdff7ffdff7fffffff7ffffdffff7ff7dffffdff7df7ffdff7fffdfdffdf7fdffffdff5ffffffffff7ff7fff7fffff7f7dfffdfff77dffffdfffffdf7fd7fd7ff7fffdfffdf7dfdfffdffffffffffdff7ffdf7ffffffff7dffdff7f7fffff75dfff7fdfff7fdffff7ffdf77fffffdffffffdffdfdffdff7ff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment409250 : Bracket 409250 (14953617195,14953646272) → Bracket 410274 (14947487256,14947516408) := by
  have hm : (compositeMask 409250 1024 divisors)%2^1024 = 0xffff7ffddf5ffffffdfffffff5fffff7d7ffffd7fffff7dfffffdffffffff7ffff7fdf7dffffdf7fdfdff7fffff7f77d7fdffdf7ffff7fdfdf77fffffff77f7fff7ffff77dffd7fff5ffffffff7fffdfffffff7ff7f7fdf7ffffffdfff7df7fffdfffdf7dfdfffff7f77fffffff7dffdff7fffd7ff77dffffffffd7fffddf5ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment410274 : Bracket 410274 (14947487256,14947516408) → Bracket 411298 (14941593367,14941622594) := by
  have hm : (compositeMask 410274 1024 divisors)%2^1024 = 0xffdffffffdf5ff7f7ffffdfff77fffffdff7ffdfffdfdf7ff7fffdffddffff7f7fdffff5df5fffdfffffff7fffff7fffffddffffffffff7fffff7ffdffdf7ff7dfffffdff5f7fdfff7fff7ffdfffdffdfdfffff7d77ffffffdffffff7fdfffffffdf7dff7d7ff7fff7f7fffffffff5ff7f7ddfffffdf7ff5fffdf7fffdffff5f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment411298 : Bracket 411298 (14941593367,14941622594) → Bracket 412322 (14935281743,14935311052) := by
  have hm : (compositeMask 411298 1024 divisors)%2^1024 = 0xffffdfff7ff77ffff77ffffffdf5ff7f75fffdfff7fdfff7ddfff7fdffff7f7dfffdffd75ffdffdf7fdfffffdffffdf77ffddffffffffdffffffffff7f7fd7ff7fdffffdffffffdfdd7fdf7ff5dffffddffdffffff77ffff75fffff7df7f7df7ffffff5fffffdffdffdf77ffff7dfffff7ff7ffffffdfdff7ffdff7fffffdfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment412322 : Bracket 412322 (14935281743,14935311052) → Bracket 413346 (14930217952,14930247318) := by
  have hm : (compositeMask 412322 1024 divisors)%2^1024 = 0xfffffffffffdf7fffffddffdfdff7fffffdf77ffdfffdfdfffd7ff7fff5ffff75f7fd7fff7ffff7dffff7ffffdffffdffff7ddffffffffd7fdfffffffdff7fffdfffffdfff7ffffdfffffffdfffff7fffffffffffddffdffd7fdfdff7dffd7fffddf7fffff7ffffffffff7df7fffdf7ffffffffffdfff7fdffffffffffddf7ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment413346 : Bracket 413346 (14930217952,14930247318) → Bracket 414370 (14924880245,14924909674) := by
  have hm : (compositeMask 413346 1024 divisors)%2^1024 = 0xdf7ffdfffd7fff5ffffffdf7f7fdffff7ffff77f7ddffffdfffff7fffffdfffff5f77ffdf7fff7f77fffdffd77fffffff7ffffffdffffffdffdfffffdfdff5dfff7ffffdffffdfffffddffffdf7fff7fffdf5fffff7d7ffffff7fffff7fffffff7fdfdfffff7dfff77df7ffffffffff7fff7fffdfff7ff7dffffffffffffff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment414370 : Bracket 414370 (14924880245,14924909674) → Bracket 415394 (14918693556,14918723056) := by
  have hm : (compositeMask 414370 1024 divisors)%2^1024 = 0xdff5ffffffffdfffffdfffffffffff5ffff7ffffdffff7ff7ff5fffdffdf7df7f7ffffd7ff7fdfff77f7ffffdfdffff7ffffdfff7dffdff7ffff7dff7ffdf77fffdfff7fffff7fffff7dff7ffdf75dffffff7dff7ff5df7dfdd7fffff7fd7ff7fffddfffffff7dffdf7ffdffff7fffdfffdffffdf77dffff5ffff7fff7f7dfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment415394 : Bracket 415394 (14918693556,14918723056) → Bracket 416418 (14912883687,14912913255) := by
  have hm : (compositeMask 415394 1024 divisors)%2^1024 = 0x77df5f75ffffffdffffff7fffffffffdff7fffdf7f7ddffffdffff7fffffffdfdf75fffffffffdffff7ff7dfffffffffffdffdffdf7ffdff7df7d7ff7dfffffff7ffffdf7ff7ffffffffddffff5ffddfffffdfffffff7f77ffff7ddfff77f7fdfdffddffff5dffffff7fdfdf7fdffffdf7fdffff7ff7f7ffffdffffdffff7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
