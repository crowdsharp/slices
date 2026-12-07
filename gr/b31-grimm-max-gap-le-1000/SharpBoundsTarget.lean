import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Upper bound `C` on consecutive prime gaps below `1000`: every `n ∈ [2, 999]` has a prime in `(n, n + C]` (`C = 20` exact). -/
def target_pred (C : ℝ) : Prop :=
  2 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 999 → ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ (p : ℝ) ≤ (n : ℝ) + C

end SharpBounds
namespace SharpBounds
private def Gap (lo hi : ℕ) := ∀ n, lo ≤ n → n ≤ hi → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n+20
private theorem segment (a b q : ℕ) (h : q.Prime) (h₁ : b < q) (h₂ : q ≤ a+20) : Gap a b :=
  fun n ha hb => ⟨q,h,by omega,by omega⟩
private theorem merge {a b c : ℕ} (h : Gap a b) (g : Gap (b+1) c) : Gap a c := by
  intro n hn hm
  by_cases hle : n ≤ b
  · exact h n hn hle
  · exact g n (by omega) hm
private theorem g2_18 : Gap 2 18 := segment _ _ 19 (by decide +kernel) (by decide) (by decide)
private theorem g19_36 : Gap 19 36 := segment _ _ 37 (by decide +kernel) (by decide) (by decide)
private theorem g2_36 : Gap 2 36 := merge g2_18 g19_36
private theorem g37_52 : Gap 37 52 := segment _ _ 53 (by decide +kernel) (by decide) (by decide)
private theorem g53_72 : Gap 53 72 := segment _ _ 73 (by decide +kernel) (by decide) (by decide)
private theorem g37_72 : Gap 37 72 := merge g37_52 g53_72
private theorem g2_72 : Gap 2 72 := merge g2_36 g37_72
private theorem g73_88 : Gap 73 88 := segment _ _ 89 (by decide +kernel) (by decide) (by decide)
private theorem g89_108 : Gap 89 108 := segment _ _ 109 (by decide +kernel) (by decide) (by decide)
private theorem g73_108 : Gap 73 108 := merge g73_88 g89_108
private theorem g109_126 : Gap 109 126 := segment _ _ 127 (by decide +kernel) (by decide) (by decide)
private theorem g127_138 : Gap 127 138 := segment _ _ 139 (by decide +kernel) (by decide) (by decide)
private theorem g109_138 : Gap 109 138 := merge g109_126 g127_138
private theorem g73_138 : Gap 73 138 := merge g73_108 g109_138
private theorem g2_138 : Gap 2 138 := merge g2_72 g73_138
private theorem g139_156 : Gap 139 156 := segment _ _ 157 (by decide +kernel) (by decide) (by decide)
private theorem g157_172 : Gap 157 172 := segment _ _ 173 (by decide +kernel) (by decide) (by decide)
private theorem g139_172 : Gap 139 172 := merge g139_156 g157_172
private theorem g173_192 : Gap 173 192 := segment _ _ 193 (by decide +kernel) (by decide) (by decide)
private theorem g193_210 : Gap 193 210 := segment _ _ 211 (by decide +kernel) (by decide) (by decide)
private theorem g173_210 : Gap 173 210 := merge g173_192 g193_210
private theorem g139_210 : Gap 139 210 := merge g139_172 g173_210
private theorem g211_228 : Gap 211 228 := segment _ _ 229 (by decide +kernel) (by decide) (by decide)
private theorem g229_240 : Gap 229 240 := segment _ _ 241 (by decide +kernel) (by decide) (by decide)
private theorem g211_240 : Gap 211 240 := merge g211_228 g229_240
private theorem g241_256 : Gap 241 256 := segment _ _ 257 (by decide +kernel) (by decide) (by decide)
private theorem g211_256 : Gap 211 256 := merge g211_240 g241_256
private theorem g139_256 : Gap 139 256 := merge g139_210 g211_256
private theorem g2_256 : Gap 2 256 := merge g2_138 g139_256
private theorem g257_276 : Gap 257 276 := segment _ _ 277 (by decide +kernel) (by decide) (by decide)
private theorem g277_292 : Gap 277 292 := segment _ _ 293 (by decide +kernel) (by decide) (by decide)
private theorem g257_292 : Gap 257 292 := merge g257_276 g277_292
private theorem g293_312 : Gap 293 312 := segment _ _ 313 (by decide +kernel) (by decide) (by decide)
private theorem g313_330 : Gap 313 330 := segment _ _ 331 (by decide +kernel) (by decide) (by decide)
private theorem g293_330 : Gap 293 330 := merge g293_312 g313_330
private theorem g257_330 : Gap 257 330 := merge g257_292 g293_330
private theorem g331_348 : Gap 331 348 := segment _ _ 349 (by decide +kernel) (by decide) (by decide)
private theorem g349_366 : Gap 349 366 := segment _ _ 367 (by decide +kernel) (by decide) (by decide)
private theorem g331_366 : Gap 331 366 := merge g331_348 g349_366
private theorem g367_382 : Gap 367 382 := segment _ _ 383 (by decide +kernel) (by decide) (by decide)
private theorem g383_400 : Gap 383 400 := segment _ _ 401 (by decide +kernel) (by decide) (by decide)
private theorem g367_400 : Gap 367 400 := merge g367_382 g383_400
private theorem g331_400 : Gap 331 400 := merge g331_366 g367_400
private theorem g257_400 : Gap 257 400 := merge g257_330 g331_400
private theorem g401_420 : Gap 401 420 := segment _ _ 421 (by decide +kernel) (by decide) (by decide)
private theorem g421_438 : Gap 421 438 := segment _ _ 439 (by decide +kernel) (by decide) (by decide)
private theorem g401_438 : Gap 401 438 := merge g401_420 g421_438
private theorem g439_456 : Gap 439 456 := segment _ _ 457 (by decide +kernel) (by decide) (by decide)
private theorem g457_466 : Gap 457 466 := segment _ _ 467 (by decide +kernel) (by decide) (by decide)
private theorem g439_466 : Gap 439 466 := merge g439_456 g457_466
private theorem g401_466 : Gap 401 466 := merge g401_438 g439_466
private theorem g467_486 : Gap 467 486 := segment _ _ 487 (by decide +kernel) (by decide) (by decide)
private theorem g487_502 : Gap 487 502 := segment _ _ 503 (by decide +kernel) (by decide) (by decide)
private theorem g467_502 : Gap 467 502 := merge g467_486 g487_502
private theorem g503_522 : Gap 503 522 := segment _ _ 523 (by decide +kernel) (by decide) (by decide)
private theorem g467_522 : Gap 467 522 := merge g467_502 g503_522
private theorem g401_522 : Gap 401 522 := merge g401_466 g467_522
private theorem g257_522 : Gap 257 522 := merge g257_400 g401_522
private theorem g2_522 : Gap 2 522 := merge g2_256 g257_522
private theorem g523_540 : Gap 523 540 := segment _ _ 541 (by decide +kernel) (by decide) (by decide)
private theorem g541_556 : Gap 541 556 := segment _ _ 557 (by decide +kernel) (by decide) (by decide)
private theorem g523_556 : Gap 523 556 := merge g523_540 g541_556
private theorem g557_576 : Gap 557 576 := segment _ _ 577 (by decide +kernel) (by decide) (by decide)
private theorem g577_592 : Gap 577 592 := segment _ _ 593 (by decide +kernel) (by decide) (by decide)
private theorem g557_592 : Gap 557 592 := merge g557_576 g577_592
private theorem g523_592 : Gap 523 592 := merge g523_556 g557_592
private theorem g593_612 : Gap 593 612 := segment _ _ 613 (by decide +kernel) (by decide) (by decide)
private theorem g613_630 : Gap 613 630 := segment _ _ 631 (by decide +kernel) (by decide) (by decide)
private theorem g593_630 : Gap 593 630 := merge g593_612 g613_630
private theorem g631_646 : Gap 631 646 := segment _ _ 647 (by decide +kernel) (by decide) (by decide)
private theorem g647_660 : Gap 647 660 := segment _ _ 661 (by decide +kernel) (by decide) (by decide)
private theorem g631_660 : Gap 631 660 := merge g631_646 g647_660
private theorem g593_660 : Gap 593 660 := merge g593_630 g631_660
private theorem g523_660 : Gap 523 660 := merge g523_592 g593_660
private theorem g661_676 : Gap 661 676 := segment _ _ 677 (by decide +kernel) (by decide) (by decide)
private theorem g677_690 : Gap 677 690 := segment _ _ 691 (by decide +kernel) (by decide) (by decide)
private theorem g661_690 : Gap 661 690 := merge g661_676 g677_690
private theorem g691_708 : Gap 691 708 := segment _ _ 709 (by decide +kernel) (by decide) (by decide)
private theorem g709_726 : Gap 709 726 := segment _ _ 727 (by decide +kernel) (by decide) (by decide)
private theorem g691_726 : Gap 691 726 := merge g691_708 g709_726
private theorem g661_726 : Gap 661 726 := merge g661_690 g691_726
private theorem g727_742 : Gap 727 742 := segment _ _ 743 (by decide +kernel) (by decide) (by decide)
private theorem g743_760 : Gap 743 760 := segment _ _ 761 (by decide +kernel) (by decide) (by decide)
private theorem g727_760 : Gap 727 760 := merge g727_742 g743_760
private theorem g761_772 : Gap 761 772 := segment _ _ 773 (by decide +kernel) (by decide) (by decide)
private theorem g727_772 : Gap 727 772 := merge g727_760 g761_772
private theorem g661_772 : Gap 661 772 := merge g661_726 g727_772
private theorem g523_772 : Gap 523 772 := merge g523_660 g661_772
private theorem g773_786 : Gap 773 786 := segment _ _ 787 (by decide +kernel) (by decide) (by decide)
private theorem g787_796 : Gap 787 796 := segment _ _ 797 (by decide +kernel) (by decide) (by decide)
private theorem g773_796 : Gap 773 796 := merge g773_786 g787_796
private theorem g797_810 : Gap 797 810 := segment _ _ 811 (by decide +kernel) (by decide) (by decide)
private theorem g811_828 : Gap 811 828 := segment _ _ 829 (by decide +kernel) (by decide) (by decide)
private theorem g797_828 : Gap 797 828 := merge g797_810 g811_828
private theorem g773_828 : Gap 773 828 := merge g773_796 g797_828
private theorem g829_838 : Gap 829 838 := segment _ _ 839 (by decide +kernel) (by decide) (by decide)
private theorem g839_858 : Gap 839 858 := segment _ _ 859 (by decide +kernel) (by decide) (by decide)
private theorem g829_858 : Gap 829 858 := merge g829_838 g839_858
private theorem g859_876 : Gap 859 876 := segment _ _ 877 (by decide +kernel) (by decide) (by decide)
private theorem g877_886 : Gap 877 886 := segment _ _ 887 (by decide +kernel) (by decide) (by decide)
private theorem g859_886 : Gap 859 886 := merge g859_876 g877_886
private theorem g829_886 : Gap 829 886 := merge g829_858 g859_886
private theorem g773_886 : Gap 773 886 := merge g773_828 g829_886
private theorem g887_906 : Gap 887 906 := segment _ _ 907 (by decide +kernel) (by decide) (by decide)
private theorem g907_918 : Gap 907 918 := segment _ _ 919 (by decide +kernel) (by decide) (by decide)
private theorem g887_918 : Gap 887 918 := merge g887_906 g907_918
private theorem g919_936 : Gap 919 936 := segment _ _ 937 (by decide +kernel) (by decide) (by decide)
private theorem g937_952 : Gap 937 952 := segment _ _ 953 (by decide +kernel) (by decide) (by decide)
private theorem g919_952 : Gap 919 952 := merge g919_936 g937_952
private theorem g887_952 : Gap 887 952 := merge g887_918 g919_952
private theorem g953_970 : Gap 953 970 := segment _ _ 971 (by decide +kernel) (by decide) (by decide)
private theorem g971_990 : Gap 971 990 := segment _ _ 991 (by decide +kernel) (by decide) (by decide)
private theorem g953_990 : Gap 953 990 := merge g953_970 g971_990
private theorem g991_1008 : Gap 991 1008 := segment _ _ 1009 (by decide +kernel) (by decide) (by decide)
private theorem g953_1008 : Gap 953 1008 := merge g953_990 g991_1008
private theorem g887_1008 : Gap 887 1008 := merge g887_952 g953_1008
private theorem g773_1008 : Gap 773 1008 := merge g773_886 g887_1008
private theorem g523_1008 : Gap 523 1008 := merge g523_772 g773_1008
private theorem g2_1008 : Gap 2 1008 := merge g2_522 g523_1008
theorem target_bound : target_pred 20 := by
  refine ⟨by norm_num,?_⟩
  intro n hn hm
  obtain ⟨p,hp,hl,hu⟩ := g2_1008 n hn (by omega)
  exact ⟨p,hp,hl,by exact_mod_cast hu⟩
end SharpBounds
#print axioms SharpBounds.target_bound
