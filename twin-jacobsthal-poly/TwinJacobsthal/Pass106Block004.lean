import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment256134 : Bracket 256134 (16096299197,16096318024) → Bracket 257158 (16087520491,16087539379) := by
  have hm : (compositeMask 256134 1024 divisors)%2^1024 = 0xffff7fffdfffdfdf7fff7f7fff7ffffffff7ffdfffff7ffdff7fffdfdffffffd7ff7ff77fffffffffdffff7ff5ffffffdfff7fffffffd7ffffdffdffffff7fdfddfffffff7dfff7fd7fdf7ffff7fffff7fffdf77dffd7ffffff7fffdfffffff5fffff7dfff7ff7fffff7df7ffffdffffffffffffffdfdffdff5f7ff7dfffdfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment257158 : Bracket 257158 (16087520491,16087539379) → Bracket 258182 (16077034755,16077053714) := by
  have hm : (compositeMask 257158 1024 divisors)%2^1024 = 0xff7ff77ffdffddfdf75f7fffffffdf7ffffffdfddffffff75f7ffffff7dffffff7fffdff7ffdff5d77ffff7fffffffff7dfdffffffffffffdfff75dffff5fffdfff7fffdffdfffdffffdfffffff7ffffdffffdfffd77f7fff7ffdffddf7ffffffdf5ffff7fdffff5ffdffff7fdfff77df7f7fdfff7fdffff5fffffff7ff7dff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment258182 : Bracket 258182 (16077034755,16077053714) → Bracket 259206 (16066472849,16066491883) := by
  have hm : (compositeMask 258182 1024 divisors)%2^1024 = 0xf7fffdf7f7dd7dffffffd7ffffdffffffffffffffff7ffdff7f7fdfdf7ddfdff7ffffffd7ffffffdfffdfffffdffffdffff7dfffdfdfffdffffdf77ff7ffddf7dfff77ffdfffff7dfdf75dffffff7ff7dffdffdffdf7ffffdfddffff7ffff7df7fff7f7ddfff7fff7ffff7fff7d7fd7fffdfffdf7fffff7ff7f7ffffdfff7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment259206 : Bracket 259206 (16066472849,16066491883) → Bracket 260230 (16056701988,16056721088) := by
  have hm : (compositeMask 259206 1024 divisors)%2^1024 = 0xffff75f7fd7fdfdffffffff7fffffdfffff7f7fffffffdfffffdf7d7dff5fffffdffff7df77fffffdfffffffffdffffff77f7dff7ff7fffd7fdffffdffff7fdf7ffff7dff7ffdff7ffddfddf5fffdffffdf7ffffffdff7dfff7fdfdfffffffffdf5fffff7f7fdfff7fdf5fffffffffdffff7ff7fffffff7dffffffffff7fdf5f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment260230 : Bracket 260230 (16056701988,16056721088) → Bracket 261254 (16047221482,16047240648) := by
  have hm : (compositeMask 260230 1024 divisors)%2^1024 = 0xdff7ff7dfffffffffffff5fffffffffdffffff7ff7ff7dff5fffdffdfff75ffdffddfff7fdfdff7ffff7ffffff7ffdf7fd77f7fffffffff5fffdffff7ff7f7dfffffdf77ffffffff7dffffddffff7ffff7ffffdf7f77fffd7ddffdfffffffff7dfffdf7f7ff7ffffd75ffdffdfffffdfffffdff7ff7fffffffffff7dfffffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment261254 : Bracket 261254 (16047221482,16047240648) → Bracket 262278 (16037538648,16037557881) := by
  have hm : (compositeMask 261254 1024 divisors)%2^1024 = 0xfdff7f7fff7dfff7fffff7dffffffff5dfdf7df7fd7dfffffdff7fffd7ffffdffffdfffffdf75ffdffffffffff7ffffffdf7fffffffdfffffdfffffdfddfff7ff77fffdffff7f7dff7fffff7ffffffd77dffdffff7f7df77ffdf7ffffff7dfff7fffffffffddffdffdf5dffffdffff7fdffffff7dff7f7dfffff7ffff7fdffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment262278 : Bracket 262278 (16037538648,16037557881) → Bracket 263183 (16029116575,16029135865) := by
  have hm : (compositeMask 262278 905 divisors)%2^905 = 0x1ffddfffffffff7fdfdff7ff7df7dfdfffdfffffdfff7ffffff7fffff7f7ff7ffffff7f77ffdf7fffff7fffffffdffdfffffd7fffffffdf5f7fdfff7ff77ff7fffff7d7dfffdf7fffff7ffdfffdfff7fd7ffffdf5ff7ff7ffff7fdffffff7ffffdffdfddffff7fffd7ff7dff7f7fdffffff := by decide +kernel
  apply segment_sound_trim (width:=905) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment263183 : Bracket 263183 (16029116575,16029135865) → Bracket 263184 (16028994765,16029014056) := by
  have hm : (compositeMask 263183 1 divisors)%2^1 = 0x0 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment263184 : Bracket 263184 (16028994765,16029014056) → Bracket 264208 (16018421303,16018440669) := by
  have hm : (compositeMask 263184 1024 divisors)%2^1024 = 0xfffffff7fd7ffffff5df7ffdffdff7f7ff7ff7dfffff5fffdf7fffff7fffffdd7fdfdf7fff5ff7fffdffd77ffdf7fff7d7fff7fffffffffd7ffffdfdf7ffffffffffdffffdf77fffffdff5ffdf7fffdf7dfffffddffd7dff7ff5fffffffffff7dfdf7ff7fd7ff77ffdfffffffffff7ffff7fdf7ffdd7fdffff7ff7ffddfdff7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment264208 : Bracket 264208 (16018421303,16018440669) → Bracket 265232 (16008743159,16008762593) := by
  have hm : (compositeMask 264208 1024 divisors)%2^1024 = 0x7fffff7ffdfffffdf7df7fdffdf7dfffffd7ff7fffffffffdfffdfff77df7ffdfffd7fdffff7ff7ffff7ddfdff7fffffff7fd7fff7fffd77f7fdf7dfdf77f7fffffffdfffffffff7fff7df7ff7fffd7fffddffff7dfffffd7fffffffff7fffff7ffff7dffffffff7ff7ffff7ff7ddf7ff7f7ffffdffdf7ffdf7fffffffffdff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment265232 : Bracket 265232 (16008743159,16008762593) → Bracket 266256 (15998625629,15998645137) := by
  have hm : (compositeMask 265232 1024 divisors)%2^1024 = 0xffff7fffdfffffffff7dffff7dfffdfdffdf7ff7ddf5fffff7d77fffd77ffdf7fff7fffffddffffffffdfffffff7f7fd7fdfff7dff7ff7df7ffff7dfffffdff7f7fdffdf5f7fffffffffffffffffffd7df7ffffff7f77dfff75ffffffd7fffdff7ff7ff7f7fffff77dfff77fffdffffffffff5dffffdffffffffdd7fdffd7dff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment266256 : Bracket 266256 (15998625629,15998645137) → Bracket 267280 (15988673604,15988693184) := by
  have hm : (compositeMask 266256 1024 divisors)%2^1024 = 0xdf7ff7fffffdd7fdfff77df7ffff7fffff77d7fffffffdfffffffffffdffdffffdffff7dff7df7ffddf7ffdf7dffdff5f7fffff77fffff5fffdffffddfffffff7f7fffffffff7f7fdffd75df7f7fff7dfdfffffff77ff7ffffffffdffffffdfffffff5ff5ffffffd7ffffffdf7fdffffdffdff7d7fffdffffffffdd7fdffdfdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment267280 : Bracket 267280 (15988673604,15988693184) → Bracket 268304 (15977212453,15977232109) := by
  have hm : (compositeMask 267280 1024 divisors)%2^1024 = 0xfdf7f7ff77ffdfffdffffff77f7fdffff7fffdffffdff7fffffff7ffffdf7ffdf7ffffffdff7fffffffffd7fffdffdfffdf7d7df7fdfff7dfffffddffff7f7df7fdffff7ffdff5ff7d7dffffffff5f77dffd77dfdfffd7fdfdf7dffdffdf7fdffff5df7ffddffd7fdffff7ff7d7ff7dff5ff5fffdffffdffdfffffdff7d7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment268304 : Bracket 268304 (15977212453,15977232109) → Bracket 269328 (15967707582,15967727309) := by
  have hm : (compositeMask 268304 1024 divisors)%2^1024 = 0x7fdffffffffdfffffdf7ffdf7fd7fdfdffdf75ff7fffffdff7ffdffffffdffffdf7dfffd7fdf7fffff5dfff7ddfffffffdff7dfddffdfff7ffffdffff5ffff75d7ffffdf5df7ff5ff7ffddfdffffffdfffffffdffff7dfffffdf7fffffffdffffff7fdf5ff5ff7dfdf7ffffff7ffff7ffffffff7ffffffffffffff7fffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment269328 : Bracket 269328 (15967707582,15967727309) → Bracket 270352 (15957887844,15957907640) := by
  have hm : (compositeMask 269328 1024 divisors)%2^1024 = 0xff7dfdf7ff77f7ff7fff5ffffffd7fdf7dfdffff7fffff77dfff7fd7fdfffffdfffffd7ff7ffffdf5ffffffdfff7dffffffdf7f7fff7fffffdf77f7ffffff7ffffffffffffff7f77fffdffdfdffff77dffdffff7ffff7ff7fdffff7dffffdffff7dffdffff77ff7f7dfffffffffdffdffffdff5ff7dffffdd77dffffff7fdfdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment270352 : Bracket 270352 (15957887844,15957907640) → Bracket 271376 (15948110923,15948130784) := by
  have hm : (compositeMask 270352 1024 divisors)%2^1024 = 0xff77df7fffdffffffffffdff5dffdfdffdff7ffdf7ffffffddfdf7fffffffd7fffdffdffff7ff7fdfff7fff7dfdff7ffffffdf7dfdfffdf7f7fdfff7fffffffff7fffdfdffdfffff5f7ffffff5ffdffdffff7fdfdffdff7ff7f7dfffff7ff7fffdfdf77dfff7fd77f7ff7fffdfffdfffffff5ff7f7dfffdfff7ffffff7f7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
