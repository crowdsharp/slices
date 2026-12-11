import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Third Composite Weak-Giuga Gap: No Composite Squarefree n ∈ [859, C] Satisfies p ∣ (n/p − 1) for All p ∣ n (`forall composite squarefree n in [859, C], exists p | n prime with not (p | (n/p - 1))  (sharp 1721, before 1722)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 859 ≤ n ∧ (n : ℝ) ≤ C + 0 * (n : ℝ) ∧ ¬ Nat.Prime n ∧ Squarefree n → ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ ¬ (p ∣ (n / p - 1))

end SharpBounds

namespace SharpBounds

private def goodPrime (n p : ℕ) : Prop :=
  p.Prime ∧ (p = n ∨ (p ∣ n ∧ ¬p ∣ (n/p-1)))

private instance (n p : ℕ) : Decidable (goodPrime n p) := by
  unfold goodPrime
  infer_instance

private theorem readWitness {lo k n : ℕ} (hLo : lo ≤ n) (hHi : n < lo+k) (hN : ¬ n.Prime)
    (w : Fin k → ℕ) (h : ∀ i : Fin k, goodPrime (lo+i.val) (w i)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬p ∣ (n/p-1) := by
  let i : Fin k := ⟨n-lo,by omega⟩
  have hc := h i
  have he : lo+i.val=n := by dsimp [i]; omega
  rw [he] at hc
  rcases hc with ⟨hp,heq|hd⟩
  · exact (hN (heq ▸ hp)).elim
  · exact ⟨_,hp,hd⟩

private def w0 : Fin 32 → ℕ := ![859,2,3,431,863,2,5,433,17,2,11,3,13,2,3,19,5,2,877,439,3,2,881,3,883,2,5,443,887,2,127,5]
set_option maxRecDepth 12000 in
private theorem w0Good : ∀ i : Fin 32, goodPrime (859+i.val) (w0 i) := by
  intro i
  fin_cases i
  · change goodPrime 859 859
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 860 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 861 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 862 431
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 863 863
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 864 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 865 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 866 433
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 867 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 868 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 869 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 870 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 871 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 872 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 873 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 874 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 875 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 876 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 877 877
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 878 439
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 879 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 880 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 881 881
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 882 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 883 883
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 884 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 885 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 886 443
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 887 887
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 888 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 889 127
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 890 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w1 : Fin 32 → ℕ := ![3,2,19,149,5,2,3,449,29,2,17,11,7,2,181,3,907,2,3,5,911,2,11,457,3,2,7,3,919,2,307,461]
set_option maxRecDepth 12000 in
private theorem w1Good : ∀ i : Fin 32, goodPrime (891+i.val) (w1 i) := by
  intro i
  fin_cases i
  · change goodPrime 891 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 892 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 893 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 894 149
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 895 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 896 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 897 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 898 449
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 899 29
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 900 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 901 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 902 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 903 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 904 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 905 181
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 906 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 907 907
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 908 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 909 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 910 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 911 911
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 912 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 913 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 914 457
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 915 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 916 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 917 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 918 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 919 919
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 920 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 921 307
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 922 461
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w2 : Fin 32 → ℕ := ![13,2,5,463,3,2,929,31,7,2,3,467,5,2,937,67,313,2,941,3,23,2,3,11,947,2,13,5,3,2,953,3]
set_option maxRecDepth 12000 in
private theorem w2Good : ∀ i : Fin 32, goodPrime (923+i.val) (w2 i) := by
  intro i
  fin_cases i
  · change goodPrime 923 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 924 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 925 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 926 463
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 927 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 928 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 929 929
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 930 31
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 931 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 932 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 933 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 934 467
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 935 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 936 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 937 937
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 938 67
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 939 313
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 940 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 941 941
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 942 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 943 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 944 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 945 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 946 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 947 947
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 948 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 949 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 950 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 951 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 952 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 953 953
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 954 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w3 : Fin 32 → ℕ := ![191,2,11,479,7,2,31,13,3,2,5,7,967,2,3,5,971,2,7,487,5,2,977,3,89,2,3,491,983,2,5,17]
set_option maxRecDepth 12000 in
private theorem w3Good : ∀ i : Fin 32, goodPrime (955+i.val) (w3 i) := by
  intro i
  fin_cases i
  · change goodPrime 955 191
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 956 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 957 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 958 479
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 959 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 960 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 961 31
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 962 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 963 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 964 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 965 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 966 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 967 967
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 968 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 969 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 970 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 971 971
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 972 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 973 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 974 487
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 975 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 976 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 977 977
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 978 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 979 89
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 980 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 981 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 982 491
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 983 983
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 984 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 985 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 986 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w4 : Fin 32 → ℕ := ![3,2,23,3,991,2,331,7,5,2,997,499,3,2,7,167,17,2,3,503,19,2,1009,5,337,2,1013,3,5,2,3,509]
set_option maxRecDepth 12000 in
private theorem w4Good : ∀ i : Fin 32, goodPrime (987+i.val) (w4 i) := by
  intro i
  fin_cases i
  · change goodPrime 987 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 988 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 989 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 990 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 991 991
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 992 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 993 331
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 994 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 995 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 996 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 997 997
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 998 499
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 999 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1000 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1001 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1002 167
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1003 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1004 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1005 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1006 503
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1007 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1008 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1009 1009
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1010 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1011 337
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1012 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1013 1013
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1014 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1015 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1016 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1017 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1018 509
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w5 : Fin 32 → ℕ := ![1019,2,1021,7,3,2,5,3,79,2,7,103,1031,2,1033,11,3,2,17,173,1039,2,3,521,7,2,5,523,349,2,1049,3]
set_option maxRecDepth 12000 in
private theorem w5Good : ∀ i : Fin 32, goodPrime (1019+i.val) (w5 i) := by
  intro i
  fin_cases i
  · change goodPrime 1019 1019
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1020 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1021 1021
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1022 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1023 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1024 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1025 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1026 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1027 79
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1028 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1029 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1030 103
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1031 1031
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1032 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1033 1033
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1034 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1035 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1036 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1037 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1038 173
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1039 1039
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1040 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1041 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1042 521
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1043 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1044 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1045 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1046 523
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1047 349
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1048 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1049 1049
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1050 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w6 : Fin 32 → ℕ := ![1051,2,3,17,211,2,7,23,3,2,1061,3,1063,2,5,13,11,2,1069,5,3,2,29,179,5,2,3,7,13,2,47,541]
set_option maxRecDepth 12000 in
private theorem w6Good : ∀ i : Fin 32, goodPrime (1051+i.val) (w6 i) := by
  intro i
  fin_cases i
  · change goodPrime 1051 1051
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1052 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1053 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1054 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1055 211
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1056 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1057 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1058 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1059 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1060 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1061 1061
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1062 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1063 1063
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1064 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1065 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1066 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1067 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1068 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1069 1069
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1070 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1071 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1072 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1073 29
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1074 179
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1075 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1076 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1077 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1078 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1079 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1080 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1081 47
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1082 541
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w7 : Fin 32 → ℕ := ![19,2,5,3,1087,2,3,5,1091,2,1093,547,3,2,1097,3,7,2,367,29,1103,2,13,7,3,2,1109,5,11,2,3,557]
set_option maxRecDepth 12000 in
private theorem w7Good : ∀ i : Fin 32, goodPrime (1083+i.val) (w7 i) := by
  intro i
  fin_cases i
  · change goodPrime 1083 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1084 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1085 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1086 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1087 1087
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1088 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1089 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1090 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1091 1091
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1092 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1093 1093
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1094 547
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1095 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1096 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1097 1097
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1098 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1099 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1100 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1101 367
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1102 29
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1103 1103
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1104 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1105 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1106 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1107 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1108 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1109 1109
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1110 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1111 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1112 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1113 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1114 557
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w8 : Fin 32 → ℕ := ![5,2,1117,13,373,2,19,3,1123,2,3,563,7,2,1129,113,3,2,11,3,5,2,379,569,17,2,7,571,3,2,5,191]
set_option maxRecDepth 12000 in
private theorem w8Good : ∀ i : Fin 32, goodPrime (1115+i.val) (w8 i) := by
  intro i
  fin_cases i
  · change goodPrime 1115 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1116 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1117 1117
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1118 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1119 373
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1120 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1121 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1122 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1123 1123
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1124 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1125 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1126 563
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1127 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1128 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1129 1129
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1130 113
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1131 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1132 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1133 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1134 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1135 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1136 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1137 379
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1138 569
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1139 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1140 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1141 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1142 571
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1143 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1144 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1145 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1146 191
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w9 : Fin 32 → ℕ := ![31,2,3,5,1151,2,1153,577,7,2,13,3,19,2,3,7,1163,2,5,11,3,2,7,3,1171,2,23,587,5,2,11,19]
set_option maxRecDepth 12000 in
private theorem w9Good : ∀ i : Fin 32, goodPrime (1147+i.val) (w9 i) := by
  intro i
  fin_cases i
  · change goodPrime 1147 31
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1148 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1149 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1150 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1151 1151
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1152 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1153 1153
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1154 577
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1155 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1156 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1157 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1158 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1159 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1160 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1161 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1162 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1163 1163
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1164 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1165 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1166 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1167 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1168 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1169 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1170 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1171 1171
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1172 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1173 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1174 587
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1175 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1176 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1177 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1178 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w10 : Fin 32 → ℕ := ![3,2,1181,197,13,2,3,593,1187,2,29,5,397,2,1193,3,5,2,3,599,11,2,1201,601,3,2,241,3,17,2,13,5]
set_option maxRecDepth 12000 in
private theorem w10Good : ∀ i : Fin 32, goodPrime (1179+i.val) (w10 i) := by
  intro i
  fin_cases i
  · change goodPrime 1179 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1180 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1181 1181
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1182 197
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1183 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1184 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1185 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1186 593
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1187 1187
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1188 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1189 29
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1190 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1191 397
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1192 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1193 1193
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1194 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1195 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1196 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1197 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1198 599
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1199 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1200 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1201 1201
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1202 601
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1203 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1204 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1205 241
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1206 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1207 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1208 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1209 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1210 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w11 : Fin 32 → ℕ := ![7,2,1213,607,3,2,1217,7,23,2,3,13,1223,2,5,613,409,2,1229,3,1231,2,3,617,5,2,1237,619,3,2,17,3]
set_option maxRecDepth 12000 in
private theorem w11Good : ∀ i : Fin 32, goodPrime (1211+i.val) (w11 i) := by
  intro i
  fin_cases i
  · change goodPrime 1211 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1212 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1213 1213
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1214 607
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1215 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1216 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1217 1217
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1218 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1219 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1220 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1221 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1222 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1223 1223
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1224 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1225 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1226 613
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1227 409
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1228 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1229 1229
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1230 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1231 1231
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1232 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1233 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1234 617
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1235 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1236 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1237 1237
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1238 619
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1239 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1240 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1241 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1242 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w12 : Fin 32 → ℕ := ![11,2,5,7,29,2,1249,5,3,2,7,11,251,2,3,17,1259,2,13,631,421,2,5,3,7,2,3,5,31,2,19,7]
set_option maxRecDepth 12000 in
private theorem w12Good : ∀ i : Fin 32, goodPrime (1243+i.val) (w12 i) := by
  intro i
  fin_cases i
  · change goodPrime 1243 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1244 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1245 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1246 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1247 29
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1248 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1249 1249
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1250 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1251 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1252 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1253 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1254 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1255 251
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1256 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1257 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1258 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1259 1259
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1260 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1261 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1262 631
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1263 421
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1264 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1265 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1266 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1267 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1268 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1269 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1270 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1271 31
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1272 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1273 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1274 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w13 : Fin 32 → ℕ := ![3,2,1277,3,1279,2,61,641,1283,2,5,643,3,2,1289,5,1291,2,3,647,5,2,1297,11,433,2,1301,3,1303,2,3,653]
set_option maxRecDepth 12000 in
private theorem w13Good : ∀ i : Fin 32, goodPrime (1275+i.val) (w13 i) := by
  intro i
  fin_cases i
  · change goodPrime 1275 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1276 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1277 1277
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1278 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1279 1279
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1280 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1281 61
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1282 641
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1283 1283
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1284 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1285 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1286 643
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1287 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1288 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1289 1289
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1290 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1291 1291
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1292 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1293 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1294 647
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1295 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1296 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1297 1297
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1298 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1299 433
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1300 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1301 1301
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1302 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1303 1303
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1304 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1305 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1306 653
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w14 : Fin 32 → ℕ := ![1307,2,7,5,3,2,13,3,5,2,439,659,1319,2,1321,661,3,2,5,13,1327,2,3,19,11,2,31,23,5,2,7,3]
set_option maxRecDepth 12000 in
private theorem w14Good : ∀ i : Fin 32, goodPrime (1307+i.val) (w14 i) := by
  intro i
  fin_cases i
  · change goodPrime 1307 1307
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1308 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1309 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1310 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1311 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1312 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1313 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1314 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1315 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1316 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1317 439
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1318 659
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1319 1319
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1320 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1321 1321
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1322 661
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1323 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1324 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1325 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1326 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1327 1327
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1328 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1329 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1330 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1331 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1332 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1333 31
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1334 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1335 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1336 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1337 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1338 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w15 : Fin 32 → ℕ := ![13,2,3,61,17,2,5,673,3,2,19,3,7,2,11,677,271,2,23,7,3,2,1361,227,29,2,3,683,1367,2,37,5]
set_option maxRecDepth 12000 in
private theorem w15Good : ∀ i : Fin 32, goodPrime (1339+i.val) (w15 i) := by
  intro i
  fin_cases i
  · change goodPrime 1339 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1340 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1341 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1342 61
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1343 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1344 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1345 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1346 673
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1347 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1348 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1349 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1350 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1351 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1352 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1353 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1354 677
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1355 271
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1356 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1357 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1358 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1359 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1360 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1361 1361
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1362 227
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1363 29
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1364 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1365 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1366 683
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1367 1367
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1368 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1369 37
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1370 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w16 : Fin 32 → ℕ := ![457,2,1373,3,5,2,3,13,197,2,1381,691,3,2,5,3,19,2,463,5,13,2,7,17,3,2,11,233,1399,2,3,701]
set_option maxRecDepth 12000 in
private theorem w16Good : ∀ i : Fin 32, goodPrime (1371+i.val) (w16 i) := by
  intro i
  fin_cases i
  · change goodPrime 1371 457
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1372 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1373 1373
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1374 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1375 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1376 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1377 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1378 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1379 197
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1380 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1381 1381
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1382 691
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1383 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1384 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1385 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1386 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1387 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1388 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1389 463
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1390 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1391 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1392 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1393 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1394 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1395 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1396 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1397 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1398 233
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1399 1399
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1400 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1401 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1402 701
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w17 : Fin 32 → ℕ := ![23,2,281,19,7,2,1409,3,17,2,3,7,5,2,13,709,3,2,7,3,1423,2,5,23,1427,2,1429,11,3,2,1433,239]
set_option maxRecDepth 12000 in
private theorem w17Good : ∀ i : Fin 32, goodPrime (1403+i.val) (w17 i) := by
  intro i
  fin_cases i
  · change goodPrime 1403 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1404 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1405 281
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1406 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1407 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1408 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1409 1409
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1410 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1411 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1412 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1413 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1414 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1415 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1416 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1417 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1418 709
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1419 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1420 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1421 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1422 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1423 1423
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1424 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1425 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1426 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1427 1427
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1428 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1429 1429
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1430 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1431 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1432 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1433 1433
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1434 239
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w18 : Fin 32 → ℕ := ![5,2,3,719,1439,2,11,7,13,2,5,3,1447,2,3,5,1451,2,1453,727,3,2,31,3,1459,2,487,43,7,2,5,733]
set_option maxRecDepth 12000 in
private theorem w18Good : ∀ i : Fin 32, goodPrime (1435+i.val) (w18 i) := by
  intro i
  fin_cases i
  · change goodPrime 1435 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1436 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1437 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1438 719
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1439 1439
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1440 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1441 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1442 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1443 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1444 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1445 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1446 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1447 1447
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1448 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1449 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1450 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1451 1451
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1452 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1453 1453
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1454 727
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1455 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1456 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1457 31
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1458 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1459 1459
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1460 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1461 487
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1462 43
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1463 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1464 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1465 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1466 733
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w19 : Fin 32 → ℕ := ![3,2,13,5,1471,2,3,11,5,2,211,739,17,2,1481,3,1483,2,3,743,1487,2,1489,5,3,2,1493,3,5,2,499,7]
set_option maxRecDepth 12000 in
private theorem w19Good : ∀ i : Fin 32, goodPrime (1467+i.val) (w19 i) := by
  intro i
  fin_cases i
  · change goodPrime 1467 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1468 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1469 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1470 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1471 1471
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1472 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1473 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1474 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1475 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1476 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1477 211
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1478 739
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1479 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1480 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1481 1481
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1482 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1483 1483
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1484 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1485 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1486 743
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1487 1487
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1488 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1489 1489
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1490 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1491 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1492 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1493 1493
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1494 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1495 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1496 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1497 499
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1498 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w20 : Fin 32 → ℕ := ![1499,2,19,751,3,2,7,251,11,2,3,5,1511,2,17,757,5,2,37,3,7,2,3,761,1523,2,5,109,3,2,11,3]
set_option maxRecDepth 12000 in
private theorem w20Good : ∀ i : Fin 32, goodPrime (1499+i.val) (w20 i) := by
  intro i
  fin_cases i
  · change goodPrime 1499 1499
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1500 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1501 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1502 751
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1503 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1504 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1505 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1506 251
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1507 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1508 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1509 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1510 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1511 1511
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1512 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1513 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1514 757
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1515 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1516 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1517 37
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1518 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1519 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1520 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1521 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1522 761
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1523 1523
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1524 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1525 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1526 109
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1527 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1528 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1529 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1530 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w21 : Fin 32 → ℕ := ![1531,2,7,59,5,2,29,769,3,2,23,257,1543,2,3,773,7,2,1549,5,11,2,1553,3,311,2,3,19,1559,2,7,11]
set_option maxRecDepth 12000 in
private theorem w21Good : ∀ i : Fin 32, goodPrime (1531+i.val) (w21 i) := by
  intro i
  fin_cases i
  · change goodPrime 1531 1531
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1532 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1533 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1534 59
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1535 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1536 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1537 29
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1538 769
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1539 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1540 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1541 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1542 257
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1543 1543
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1544 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1545 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1546 773
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1547 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1548 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1549 1549
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1550 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1551 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1552 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1553 1553
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1554 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1555 311
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1556 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1557 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1558 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1559 1559
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1560 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1561 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1562 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w22 : Fin 32 → ℕ := ![3,2,5,3,1567,2,523,5,1571,2,11,787,3,2,19,263,1579,2,3,7,1583,2,5,13,23,2,7,3,37,2,3,797]
set_option maxRecDepth 12000 in
private theorem w22Good : ∀ i : Fin 32, goodPrime (1563+i.val) (w22 i) := by
  intro i
  fin_cases i
  · change goodPrime 1563 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1564 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1565 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1566 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1567 1567
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1568 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1569 523
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1570 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1571 1571
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1572 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1573 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1574 787
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1575 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1576 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1577 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1578 263
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1579 1579
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1580 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1581 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1582 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1583 1583
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1584 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1585 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1586 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1587 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1588 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1589 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1590 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1591 37
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1592 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1593 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1594 797
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w23 : Fin 32 → ℕ := ![5,2,1597,17,3,2,1601,3,7,2,107,11,1607,2,1609,5,3,2,1613,269,5,2,3,809,1619,2,1621,811,541,2,5,3]
set_option maxRecDepth 12000 in
private theorem w23Good : ∀ i : Fin 32, goodPrime (1595+i.val) (w23 i) := by
  intro i
  fin_cases i
  · change goodPrime 1595 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1596 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1597 1597
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1598 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1599 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1600 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1601 1601
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1602 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1603 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1604 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1605 107
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1606 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1607 1607
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1608 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1609 1609
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1610 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1611 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1612 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1613 1613
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1614 269
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1615 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1616 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1617 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1618 809
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1619 1619
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1620 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1621 1621
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1622 811
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1623 541
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1624 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1625 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1626 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w24 : Fin 32 → ℕ := ![1627,2,3,163,7,2,23,19,3,2,1637,3,11,2,547,821,31,2,5,823,3,2,17,5,13,2,3,827,331,2,1657,829]
set_option maxRecDepth 12000 in
private theorem w24Good : ∀ i : Fin 32, goodPrime (1627+i.val) (w24 i) := by
  intro i
  fin_cases i
  · change goodPrime 1627 1627
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1628 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1629 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1630 163
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1631 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1632 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1633 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1634 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1635 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1636 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1637 1637
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1638 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1639 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1640 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1641 547
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1642 821
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1643 31
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1644 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1645 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1646 823
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1647 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1648 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1649 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1650 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1651 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1652 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1653 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1654 827
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1655 331
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1656 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1657 1657
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1658 829
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w25 : Fin 32 → ℕ := ![7,2,11,3,1663,2,3,7,1667,2,1669,5,3,2,239,3,5,2,13,839,23,2,41,29,3,2,5,281,7,2,3,5]
set_option maxRecDepth 12000 in
private theorem w25Good : ∀ i : Fin 32, goodPrime (1659+i.val) (w25 i) := by
  intro i
  fin_cases i
  · change goodPrime 1659 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1660 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1661 11
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1662 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1663 1663
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1664 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1665 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1666 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1667 1667
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1668 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1669 1669
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1670 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1671 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1672 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1673 239
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1674 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1675 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1676 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1677 13
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1678 839
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1679 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1680 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1681 41
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1682 29
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1683 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1684 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1685 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1686 281
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1687 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1688 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1689 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1690 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩

private def w26 : Fin 31 → ℕ := ![19,2,1693,7,5,2,1697,3,1699,2,3,23,131,2,31,853,3,2,1709,3,59,2,571,857,5,2,17,859,3,2,1721]
set_option maxRecDepth 12000 in
private theorem w26Good : ∀ i : Fin 31, goodPrime (1691+i.val) (w26 i) := by
  intro i
  fin_cases i
  · change goodPrime 1691 19
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1692 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1693 1693
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1694 7
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1695 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1696 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1697 1697
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1698 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1699 1699
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1700 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1701 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1702 23
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1703 131
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1704 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1705 31
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1706 853
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1707 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1708 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1709 1709
    exact ⟨by norm_num, Or.inl rfl⟩
  · change goodPrime 1710 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1711 59
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1712 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1713 571
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1714 857
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1715 5
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1716 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1717 17
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1718 859
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1719 3
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1720 2
    exact ⟨by norm_num, Or.inr ⟨by decide,by decide⟩⟩
  · change goodPrime 1721 1721
    exact ⟨by norm_num, Or.inl rfl⟩

theorem target_bound : target_pred (1721 : ℝ) := by
  rintro n ⟨hLo,hHi,hN,_⟩
  have hn : n ≤ 1721 := by
    rw [zero_mul,add_zero] at hHi
    exact_mod_cast hHi
  by_cases h0 : n < 891
  · exact readWitness (lo := 859) (k := 32) (by omega) (by omega) hN w0 w0Good
  by_cases h1 : n < 923
  · exact readWitness (lo := 891) (k := 32) (by omega) (by omega) hN w1 w1Good
  by_cases h2 : n < 955
  · exact readWitness (lo := 923) (k := 32) (by omega) (by omega) hN w2 w2Good
  by_cases h3 : n < 987
  · exact readWitness (lo := 955) (k := 32) (by omega) (by omega) hN w3 w3Good
  by_cases h4 : n < 1019
  · exact readWitness (lo := 987) (k := 32) (by omega) (by omega) hN w4 w4Good
  by_cases h5 : n < 1051
  · exact readWitness (lo := 1019) (k := 32) (by omega) (by omega) hN w5 w5Good
  by_cases h6 : n < 1083
  · exact readWitness (lo := 1051) (k := 32) (by omega) (by omega) hN w6 w6Good
  by_cases h7 : n < 1115
  · exact readWitness (lo := 1083) (k := 32) (by omega) (by omega) hN w7 w7Good
  by_cases h8 : n < 1147
  · exact readWitness (lo := 1115) (k := 32) (by omega) (by omega) hN w8 w8Good
  by_cases h9 : n < 1179
  · exact readWitness (lo := 1147) (k := 32) (by omega) (by omega) hN w9 w9Good
  by_cases h10 : n < 1211
  · exact readWitness (lo := 1179) (k := 32) (by omega) (by omega) hN w10 w10Good
  by_cases h11 : n < 1243
  · exact readWitness (lo := 1211) (k := 32) (by omega) (by omega) hN w11 w11Good
  by_cases h12 : n < 1275
  · exact readWitness (lo := 1243) (k := 32) (by omega) (by omega) hN w12 w12Good
  by_cases h13 : n < 1307
  · exact readWitness (lo := 1275) (k := 32) (by omega) (by omega) hN w13 w13Good
  by_cases h14 : n < 1339
  · exact readWitness (lo := 1307) (k := 32) (by omega) (by omega) hN w14 w14Good
  by_cases h15 : n < 1371
  · exact readWitness (lo := 1339) (k := 32) (by omega) (by omega) hN w15 w15Good
  by_cases h16 : n < 1403
  · exact readWitness (lo := 1371) (k := 32) (by omega) (by omega) hN w16 w16Good
  by_cases h17 : n < 1435
  · exact readWitness (lo := 1403) (k := 32) (by omega) (by omega) hN w17 w17Good
  by_cases h18 : n < 1467
  · exact readWitness (lo := 1435) (k := 32) (by omega) (by omega) hN w18 w18Good
  by_cases h19 : n < 1499
  · exact readWitness (lo := 1467) (k := 32) (by omega) (by omega) hN w19 w19Good
  by_cases h20 : n < 1531
  · exact readWitness (lo := 1499) (k := 32) (by omega) (by omega) hN w20 w20Good
  by_cases h21 : n < 1563
  · exact readWitness (lo := 1531) (k := 32) (by omega) (by omega) hN w21 w21Good
  by_cases h22 : n < 1595
  · exact readWitness (lo := 1563) (k := 32) (by omega) (by omega) hN w22 w22Good
  by_cases h23 : n < 1627
  · exact readWitness (lo := 1595) (k := 32) (by omega) (by omega) hN w23 w23Good
  by_cases h24 : n < 1659
  · exact readWitness (lo := 1627) (k := 32) (by omega) (by omega) hN w24 w24Good
  by_cases h25 : n < 1691
  · exact readWitness (lo := 1659) (k := 32) (by omega) (by omega) hN w25 w25Good
  exact readWitness (lo := 1691) (k := 31) (by omega) (by omega) hN w26 w26Good

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
