import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment659922 : Bracket 659922 (13906361579,13906407010) → Bracket 660946 (13902740327,13902785832) := by
  have hm : (compositeMask 659922 1024 divisors)%2^1024 = 0xf7fffdf7fff5f7dffffffff5ffff7fff7d7fdfddffff7ff7fffff5dfdffffffffdfffff5fffdfffffd7fdf5f77fffffdd7fdffff7f7ff7dff7ffffffffff7fffffffff7dffdffd7fdffff5ff7f7ffffffdffff77dffffdff7ffdff7fffd7fff7ffdff7ffff7dffdfffdf7fffff5df7f7dffff7fff7ff5fffdffffdffddf7ffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment660946 : Bracket 660946 (13902740327,13902785832) → Bracket 661970 (13899755969,13899801539) := by
  have hm : (compositeMask 660946 1024 divisors)%2^1024 = 0xff7fd7fdfdfffff7ff7f7dd77fffff7fffffdfffffffffff7f7ffffff7ffff7fffff7fffdf7fdffffffffff7f7ddffffffffffff7df7fffff77ffffffd77fffdffffdffff77fffff7ffff7ff7fffdfffdf7ffffffffffffdfdf7fff7dfff7fff7ff5dffffffffffdffff77f7dd75fffffff7ff7ffffdfdff7fffffdff7fffff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment661970 : Bracket 661970 (13899755969,13899801539) → Bracket 662994 (13896609109,13896654741) := by
  have hm : (compositeMask 661970 1024 divisors)%2^1024 = 0xfffffffff75df5fffff7fffd7ffffffdfffffddf7ffdfffff7f7fff5ffffffdfffffdf7ffff77f7fdfff7fdfdfffff7fffffdfffffdfffdffd7ddfff7ffffdfdf7ffffff7dffffffffdf7fffffff7ff75ffdffddfff7ffffdf7ffdf7fdffffddfffffdffffff7ffffff7d7ffffffddfffffdffffddffdffff7f7fffdff7dffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment662994 : Bracket 662994 (13896609109,13896654741) → Bracket 664018 (13893300386,13893346087) := by
  have hm : (compositeMask 662994 1024 divisors)%2^1024 = 0xff7ff7dfdd77df5fffff7ffffffdfff7ff7ff7ff77fffffdd7fffff7fdfffffdffffff7fffff77fffffdfffff5f7ffffdfffffff5ff5d7fd7df7fdf5ff7ff7ffffffffffffdffffff7ffffff5ffffffffdffdff7fffdffdffff7fffd7ff7dfffff5fffffff7dffdfffffdd7ff7ffffdfffffff7fffffdffff77ff7dfffffdf5f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment664018 : Bracket 664018 (13893300386,13893346087) → Bracket 665042 (13889955610,13890001383) := by
  have hm : (compositeMask 664018 1024 divisors)%2^1024 = 0xdff7ff7dfff7fffff7dffff7fff7fffffffffdffdfffffff5dffffffffffdf77ff7dfff7fffdffffffdffff5dfdff5d7ffffff7ff5f7fdf7f7ddfdff7ff7ff7f7fffddffffffffdffdffff7ffdf7fffdfffff5ff7ff7fffffdffdfffffff7fff5ffff7fdfffffffdffdf7fff7fffffdff7f7fd77f7fdfdfffffdf7fffdfffffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment665042 : Bracket 665042 (13889955610,13890001383) → Bracket 666066 (13886700101,13886745938) := by
  have hm : (compositeMask 665042 1024 divisors)%2^1024 = 0xffffff7fdfddf7ffff7fd7ffffff7dfffffd7fffff7fffffffff7ffdfffffff7fd7ff7dff7ff7ffdfffffddf7ffffffff7fffdffffff77ff7ffdffdffff77df7f7ffffdffffdd7ffffdfffffffdffff7fdfffffffdf7ff7fdfdfffffffffdfddf7ffdffdfffdffdf7ff7f7df7ffffd7fffff7ff7fdfdf75fffff7ffff7fff5df := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment666066 : Bracket 666066 (13886700101,13886745938) → Bracket 667090 (13883700373,13883746273) := by
  have hm : (compositeMask 666066 1024 divisors)%2^1024 = 0xff7ffffffffffffff5f7fffff7ddffffdfffff7f7ffffff7ff7fffdfff7ffffff7d7fdfffffffff77fffd7ff77dffffdff7ffdffddffff5df7ffffffdfdfffffffffd7fff7ff5fffdffff7fffffdf7ffffd75dfffffdffffffffffff7fffff7ffffff7fffff7f7ffffffff77fffffdffddfff7dfffffddffffdff7fffd7fdf7d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment667090 : Bracket 667090 (13883700373,13883746273) → Bracket 668114 (13880414915,13880460875) := by
  have hm : (compositeMask 667090 1024 divisors)%2^1024 = 0xdffff77ffff7fffddfff77ffff7fdfddfffffdfff7ffffff7fffdffffdfffdf5fffff7f7fd7fff7ffff7ff7fff7ff7ffdffffffd7ddfff7fff7f7dffdfffffffffffff7fff5f75fffdffdffdf7ffdff7ffdfffff7ffdd77ffffffffdffdd7fdffff7ff7ff7fffffdff7ffffffd7ff7fffdfffffff7fdfffffff7ff5dffffdffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment668114 : Bracket 668114 (13880414915,13880460875) → Bracket 669138 (13877592113,13877638131) := by
  have hm : (compositeMask 668114 1024 divisors)%2^1024 = 0xf7df7f7dfffd7ff7ffffff7ffff7dfffffdff7fffffddffdfdff7fffffdfffffdf75fffdfffffff7f7fdffdfffffff7ffdf77fffdf7ffdffdff7dfffffffffffdf7d7fdffff5ffdfffffddf5dfff77ffffffffdfffffffffffff7fdffffffffffffffdffffffffffdfffffff7ffffffdfffff7ff7d7ffffdffffdf7ff7ffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment669138 : Bracket 669138 (13877592113,13877638131) → Bracket 670162 (13874525392,13874571470) := by
  have hm : (compositeMask 669138 1024 divisors)%2^1024 = 0xfffdfdff7ffffffd7ffffffffffd7fd7dfffffff7ff7fffdfffffddf7dfdff7ff7ffdffff7dd77dfdfffffffffffddfffffdfffffff7fffffdf7ff7fd77df5ff7ff7fffffddfffffff7fffffdfffffdfffffffffff5fffdffdfff77ffdf7ff7fdffd7dffdfffffff7fffdff7ff5dffdfffffdf7ffffffffffffff7f7dfffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment670162 : Bracket 670162 (13874525392,13874571470) → Bracket 671186 (13871298404,13871344552) := by
  have hm : (compositeMask 670162 1024 divisors)%2^1024 = 0xffffff5ffff7fdfdfffffff7df7fffddffffdff7ff7ffdffddfffffdffdffffdffdfffdf7ffff7fdfff77fffffdffdfffffff77ffdfffffdff5fffdffff7ffff77ffffffdffdfdf7fff7ffdf7fffdfffd7fffff7ddfff75fffdfff7fdfffffffff7fdffffdfffdfff7dff7ff7fffdf7fffdffff7ff7ff7dfdf7dffdf7fff7fff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment671186 : Bracket 671186 (13871298404,13871344552) → Bracket 672210 (13867912133,13867958351) := by
  have hm : (compositeMask 671186 1024 divisors)%2^1024 = 0x7fff7ff7ff5fffdfdf7ddffffddf7fffdf7ffdfffd7ff7fdffffdffff7fd7ffffdf5f7ff77dfdff7dffffffffdfff7dfffffffffdffd7fffff7fdfff7ff7fff7ffff7ffffffddfff7fffff7dffdff7fffff7ffff77ffdffff7fffff7ddfffffdffdfff7fff7fffdfff7ff77ffdfffdffffddffdffff7f77f7fff7ffdffff7ff7 := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment672210 : Bracket 672210 (13867912133,13867958351) → Bracket 673234 (13864861576,13864907863) := by
  have hm : (compositeMask 672210 1024 divisors)%2^1024 = 0xffdfffdf5f7ffffffff7ffffff7f77d7fff5ffff77dfffffdffffdffffffffdf7fdfff77df7fffff7ff7fffdffd7dffffffffddf7dfddffdf5ffdff7ffdfffffffffdffffffffdfff7fd7ff7ffffffff7dff7ffff7ffffffff7ffffdf7ffff7ffffffddffffffffffffffd7ffffff7f7fffdf7dffff77dffdffffdfffff5dfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment673234 : Bracket 673234 (13864861576,13864907863) → Bracket 674258 (13861692598,13861738951) := by
  have hm : (compositeMask 673234 1024 divisors)%2^1024 = 0xff7fdfddfffffffff7dff7ff5ffffffdfdf7fffdfffdffdffd7fffffffff7fffffdffdffff7fdfdfffff7ffffffdffdffffffffff7ffff7dff7f7df7ff7ffffdfffffffffffffffffff5ffff7dd7fffdf77ffffffdf7dfff77ffff7fff7ffdffdffff7fd7ddf7ff5fffdfdd7dff7fffffff7fdffdfff7fff7dffff5fffffdf7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment674258 : Bracket 674258 (13861692598,13861738951) → Bracket 674603 (13860870459,13860916829) := by
  have hm : (compositeMask 674258 345 divisors)%2^345 = 0x1fffffffffdffdfff77fffffff7fffdfffff7ff7fffdffdffffff7ffffdfdf7fdffffff7ffffdffffff77df := by decide +kernel
  apply segment_sound_trim (width:=345) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment674603 : Bracket 674603 (13860870459,13860916829) → Bracket 674604 (13860829365,13860875736) := by
  have hm : (compositeMask 674603 1 divisors)%2^1 = 0x0 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
