import TwinJacobsthal.Pass106Segment

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem segment722068 : Bracket 722068 (13721057078,13721106523) → Bracket 723092 (13718170942,13718220454) := by
  have hm : (compositeMask 722068 1024 divisors)%2^1024 = 0xdffff77ffddf7ff5fffffffffff7df7f7ffffffdffdffff77fffdfffffffdfffdfff7ff7fdf7f7fffffffdffdfff7fdffffffffffdf7fffff7dfffff7ff7fffdffff7fffff5fffdffdffffdff7ff7f7ffffff7ffdf7ffffdffdfdf7fdffdfdffddf7ff7f77ffdfffdfff7dfffffdfffffffffdf7f7dd7fffff77fffffdfffdfd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment723092 : Bracket 723092 (13718170942,13718220454) → Bracket 724116 (13714948240,13714997825) := by
  have hm : (compositeMask 723092 1024 divisors)%2^1024 = 0xf7ff7dfff7fffffffffffffdfff7ddffffddf7f7fdffffff7ddf7dfdffffffff5f7ff7fdf7ffff75f7ffffffdfffff7ff7dffffffffffffffdfffffffff7dff7dffd7fffff77d7ffffdffffffffd7ff7df7fff7ff7fffdfdd7fff7ff7fffdfdfffdffff7fffffdf7fff5f75fffffff7dffdfffdffdffd7ddfffffdf7f7ddf5ff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment724116 : Bracket 724116 (13714948240,13714997825) → Bracket 725140 (13712033791,13712083444) := by
  have hm : (compositeMask 724116 1024 divisors)%2^1024 = 0xfffff7d7ff7ffffdf7ffdfffdfffffffdfffd7fffff7dffdff7ffffffff5fffff7fffffdf7fdfffffdf7fffff5dfdffff77ffddf5fffffffffffffffff7f77f77dffdfddfff7fdf7ffdf7fff7ff5dfff7ff7dffdff7df7dfdfffffff7fdfffffffffffffff7fffddf7ff7ffdff7f7fffffffff7f7fffff7fffffffdfffffff5d := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment725140 : Bracket 725140 (13712033791,13712083444) → Bracket 726164 (13709199708,13709249427) := by
  have hm : (compositeMask 725140 1024 divisors)%2^1024 = 0x7dfdff5ffffffd7ddf7ffff7ffffff7ffff7fdf7f7dff5ffffffdfff7fdffffdffdf7fffff75ffffffff7ffff7dffdfffffffffdffdf7f7ffffffff7fff7f7fdfff7ffffffff7dff7f7fffffffffdf7ff7ff7ffffff7ffffffd7fdfff7fffff7dffdff7ff5fffdfff75dfff7fdffffdfffffffffffffffdfdffdffffffd7fd7f := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment726164 : Bracket 726164 (13709199708,13709249427) → Bracket 727188 (13706370176,13706419954) := by
  have hm : (compositeMask 726164 1024 divisors)%2^1024 = 0xf7ffdff5ffffffff5ffffffffff7fff5ffdffffffd7fdf7ff5f7ffffffdffdffff7df7ff7dfffffffffdffd7ffffff5ffdff7f7ffffff7ffffffffff7ddfdff7ffff7ff7dffdf77f7fd7fdfffffff7fffffdf7dfffffdff7fffdf7dffffff7ff7dfffff7ff5f77ffffffdf7fffff7dffd7fffffffffffffffdfffffff7fdffdf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment727188 : Bracket 727188 (13706370176,13706419954) → Bracket 728212 (13703582702,13703632544) := by
  have hm : (compositeMask 727188 1024 divisors)%2^1024 = 0xd7fff7fffdffffffffff5fffdffffff7fffdfffff7ffff7fdfff7dfffdfffffffdff7dffffffffff7ff5fffffff77ffff7dff7f7fffddfff77ff7ffddffdf7f7ff7fffdf7fffffffdffdfdfffffdffdfffdffffdfffffffffd7ff77ff7ff7f7fffff7fffdff7ffffffdffff7f7fff7ffdfffdfdfffd77dffd7dfffffff7fdffd := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment728212 : Bracket 728212 (13703582702,13703632544) → Bracket 729236 (13700687092,13700736999) := by
  have hm : (compositeMask 728212 1024 divisors)%2^1024 = 0xffffdfff77f77ffdfffffff77fffffffffffffffdfff7fffddfff77fffffdfffff5fffdf7dffd7dff7ff7f7fdfdd7fff7f75f7fffddfffffffff7fffff77ff5f7fdffd7ff7dfffff7ff7f7ff7fffffffffff7dffddf7ffdff7dfffffffdffdf7fffffffdfff7dffffffff5ffdffffffffdfffdfff7fdffdffd7dffffffffffff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment729236 : Bracket 729236 (13700687092,13700736999) → Bracket 729650 (13699372413,13699422350) := by
  have hm : (compositeMask 729236 414 divisors)%2^414 = 0x1f7dfffffdf7dfff7fdf5ff5f7fffff7fff7f7ddffffdfffdf7ffffffffdff7ffdfffd77f7ffffff5ffffffdfdfffff5ffdfffff := by decide +kernel
  apply segment_sound_trim (width:=414) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment729650 : Bracket 729650 (13699372413,13699422350) → Bracket 729651 (13699372413,13699422350) := by
  have hm : (compositeMask 729650 1 divisors)%2^1 = 0x1 := by decide +kernel
  apply segment_sound_trim (width:=1) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment729651 : Bracket 729651 (13699372413,13699422350) → Bracket 730675 (13696820974,13696870967) := by
  have hm : (compositeMask 729651 1024 divisors)%2^1024 = 0xfbeffffffbbffefffeffebfffaefefbfffbfffffffffffeffffbfefeeffffffbffffebfffffffefffffeffffbfffffbffefbfffffbfffbffffbfffeffefffffffbfffeffffffeffffefffffbffffbfffbffbfffeffeffebffffffeebfeffefbefffffffbeffffefffffffbffffffeefeffffbffbffbfffefbfffffbfefeffbff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment730675 : Bracket 730675 (13696820974,13696870967) → Bracket 731699 (13693973855,13694023916) := by
  have hm : (compositeMask 730675 1024 divisors)%2^1024 = 0xfffebffffffeffefffeffefefbbeffffeffffffefefffffbebfffeffffffffeffffffffbfffffbffffbeeffffffbeffffffeffeffffefbbebeffbffeffbfbfebeffbfffffffbfffffbbfffffffffffffbbefbfbfffffffefbffffbbfffffefffffffbbfbffbfeffefffbfefbffeefeffeffbebbffffbbeffffefffffffffffef := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment731699 : Bracket 731699 (13693973855,13694023916) → Bracket 732723 (13691056407,13691106533) := by
  have hm : (compositeMask 731699 1024 divisors)%2^1024 = 0xffbbefffbfffbffffbffffefffbfffbffffffffffffffbfbffbffbffbafffffefbffbfeffffffffffffffffbfffffffffefeffeffefbeeffefffbfffefbbffbebffbeefbffbffbfffffbfffffffbbfffebbfffffffbffbefffffeffffbfffffbfffffbfebfebfffbffbffbfffeffefeefbffeefffffeffefbffffbbfbfefafff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment732723 : Bracket 732723 (13691056407,13691106533) → Bracket 733747 (13688405085,13688455273) := by
  have hm : (compositeMask 732723 1024 divisors)%2^1024 = 0xfbffffffffffbfeffffffffeffeffffeffffffefffffffafffffffffebefffffbffbfffeffffffbeffffbfefaefffbffffeffefaffbffefbffbefbbfffffffbbfffffffffffbffbfbffbfefbfbeeffeffebffffffeffffffffffffffbefbfffffeefefffeffffeffefffffbffbffefffffbfbaffbfffefffffffbfbffbfffeff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment733747 : Bracket 733747 (13688405085,13688455273) → Bracket 734771 (13685422480,13685472736) := by
  have hm : (compositeMask 733747 1024 divisors)%2^1024 = 0xffefffefbfbffbfefffbefffffeefbeffffeffffffffffffffeffbfbefbfffffffffbfffebaffffffeffebeffeffbffbfbfffffffeffffbfffffeffeffffbeefffffffbffbffeefbfbffbeffefffeffeffffbfffffefffffffbfeffffffbbffeffeffbfbfefffbfebfffaffffffffeefeeffffafbffbeffbefffbffffffffbaf := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment734771 : Bracket 734771 (13685422480,13685472736) → Bracket 735795 (13682370240,13682420566) := by
  have hm : (compositeMask 734771 1024 divisors)%2^1024 = 0xfffbffffffeffefaffefffffbfbfffbffefbbfffffffbffffffffffefffbfffffbbffffffffeffefbefbfefeefeffaffffffebfffbefeffffbbeffffeefffffeffefefffefeffffffebfffbefbfbbffbffeeffffffbafffffeffaefbfffefffffeffffbffffffeffebbffbfbffffefffbfefeffbffffbffbfffefbeefffffffe := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

theorem segment735795 : Bracket 735795 (13682370240,13682420566) → Bracket 736819 (13679805906,13679856292) := by
  have hm : (compositeMask 735795 1024 divisors)%2^1024 = 0xbfffffbefffffffffffbffffbbfffefeffefffffbfffefffffffefffffffbfffffffffffffffefffffffffebffffefbfbbffffbeeffefbffaebbffffffffffffffffffebbffeffaefffffffffffffefbffffeffeffffffbfefffbaffffffebfeffebfefffbeffbffeeffffffbbffbfffeffffbfffefbeffffbfffffbfbffbfff := by decide +kernel
  apply segment_sound_trim (width:=1024) (by decide) (by decide)
  rw [hm]; decide +kernel

end TwinJacobsthal.Pass106
