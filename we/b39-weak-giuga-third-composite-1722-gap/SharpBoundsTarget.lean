import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Third Composite Weak-Giuga Gap: No Composite Squarefree n ∈ [859, C] Satisfies p ∣ (n/p − 1) for All p ∣ n (`forall composite squarefree n in [859, C], exists p | n prime with not (p | (n/p - 1))  (sharp 1721, before 1722)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 859 ≤ n ∧ (n : ℝ) ≤ C + 0 * (n : ℝ) ∧ ¬ Nat.Prime n ∧ Squarefree n → ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ ¬ (p ∣ (n / p - 1))

end SharpBounds

namespace SharpBounds

private def goodPrime (n p : ℕ) : Prop :=
  p.Prime ∧ (p = n ∨ (p ∣ n ∧ ¬p ∣ (n/p-1)))

private theorem goodPrime_self (n : ℕ) (hn : n.Prime) : goodPrime n n :=
  ⟨hn, Or.inl rfl⟩

private theorem goodPrime_of_factor (n p : ℕ) (hp : p.Prime) (hdiv : p ∣ n)
    (hgap : ¬ p ∣ (n / p - 1)) : goodPrime n p :=
  ⟨hp, Or.inr ⟨hdiv, hgap⟩⟩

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
  · exact goodPrime_self 859 (by norm_num)
  · exact goodPrime_of_factor 860 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 861 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 862 431 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 863 (by norm_num)
  · exact goodPrime_of_factor 864 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 865 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 866 433 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 867 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 868 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 869 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 870 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 871 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 872 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 873 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 874 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 875 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 876 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 877 (by norm_num)
  · exact goodPrime_of_factor 878 439 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 879 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 880 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 881 (by norm_num)
  · exact goodPrime_of_factor 882 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 883 (by norm_num)
  · exact goodPrime_of_factor 884 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 885 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 886 443 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 887 (by norm_num)
  · exact goodPrime_of_factor 888 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 889 127 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 890 5 (by norm_num) (by decide) (by decide)

private def w1 : Fin 32 → ℕ := ![3,2,19,149,5,2,3,449,29,2,17,11,7,2,181,3,907,2,3,5,911,2,11,457,3,2,7,3,919,2,307,461]
set_option maxRecDepth 12000 in
private theorem w1Good : ∀ i : Fin 32, goodPrime (891+i.val) (w1 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 891 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 892 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 893 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 894 149 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 895 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 896 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 897 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 898 449 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 899 29 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 900 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 901 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 902 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 903 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 904 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 905 181 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 906 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 907 (by norm_num)
  · exact goodPrime_of_factor 908 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 909 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 910 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 911 (by norm_num)
  · exact goodPrime_of_factor 912 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 913 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 914 457 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 915 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 916 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 917 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 918 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 919 (by norm_num)
  · exact goodPrime_of_factor 920 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 921 307 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 922 461 (by norm_num) (by decide) (by decide)

private def w2 : Fin 32 → ℕ := ![13,2,5,463,3,2,929,31,7,2,3,467,5,2,937,67,313,2,941,3,23,2,3,11,947,2,13,5,3,2,953,3]
set_option maxRecDepth 12000 in
private theorem w2Good : ∀ i : Fin 32, goodPrime (923+i.val) (w2 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 923 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 924 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 925 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 926 463 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 927 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 928 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 929 (by norm_num)
  · exact goodPrime_of_factor 930 31 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 931 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 932 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 933 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 934 467 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 935 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 936 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 937 (by norm_num)
  · exact goodPrime_of_factor 938 67 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 939 313 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 940 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 941 (by norm_num)
  · exact goodPrime_of_factor 942 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 943 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 944 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 945 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 946 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 947 (by norm_num)
  · exact goodPrime_of_factor 948 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 949 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 950 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 951 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 952 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 953 (by norm_num)
  · exact goodPrime_of_factor 954 3 (by norm_num) (by decide) (by decide)

private def w3 : Fin 32 → ℕ := ![191,2,11,479,7,2,31,13,3,2,5,7,967,2,3,5,971,2,7,487,5,2,977,3,89,2,3,491,983,2,5,17]
set_option maxRecDepth 12000 in
private theorem w3Good : ∀ i : Fin 32, goodPrime (955+i.val) (w3 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 955 191 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 956 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 957 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 958 479 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 959 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 960 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 961 31 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 962 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 963 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 964 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 965 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 966 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 967 (by norm_num)
  · exact goodPrime_of_factor 968 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 969 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 970 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 971 (by norm_num)
  · exact goodPrime_of_factor 972 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 973 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 974 487 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 975 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 976 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 977 (by norm_num)
  · exact goodPrime_of_factor 978 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 979 89 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 980 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 981 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 982 491 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 983 (by norm_num)
  · exact goodPrime_of_factor 984 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 985 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 986 17 (by norm_num) (by decide) (by decide)

private def w4 : Fin 32 → ℕ := ![3,2,23,3,991,2,331,7,5,2,997,499,3,2,7,167,17,2,3,503,19,2,1009,5,337,2,1013,3,5,2,3,509]
set_option maxRecDepth 12000 in
private theorem w4Good : ∀ i : Fin 32, goodPrime (987+i.val) (w4 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 987 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 988 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 989 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 990 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 991 (by norm_num)
  · exact goodPrime_of_factor 992 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 993 331 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 994 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 995 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 996 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 997 (by norm_num)
  · exact goodPrime_of_factor 998 499 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 999 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1000 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1001 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1002 167 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1003 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1004 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1005 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1006 503 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1007 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1008 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1009 (by norm_num)
  · exact goodPrime_of_factor 1010 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1011 337 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1012 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1013 (by norm_num)
  · exact goodPrime_of_factor 1014 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1015 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1016 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1017 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1018 509 (by norm_num) (by decide) (by decide)

private def w5 : Fin 32 → ℕ := ![1019,2,1021,7,3,2,5,3,79,2,7,103,1031,2,1033,11,3,2,17,173,1039,2,3,521,7,2,5,523,349,2,1049,3]
set_option maxRecDepth 12000 in
private theorem w5Good : ∀ i : Fin 32, goodPrime (1019+i.val) (w5 i) := by
  intro i
  fin_cases i
  · exact goodPrime_self 1019 (by norm_num)
  · exact goodPrime_of_factor 1020 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1021 (by norm_num)
  · exact goodPrime_of_factor 1022 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1023 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1024 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1025 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1026 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1027 79 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1028 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1029 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1030 103 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1031 (by norm_num)
  · exact goodPrime_of_factor 1032 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1033 (by norm_num)
  · exact goodPrime_of_factor 1034 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1035 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1036 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1037 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1038 173 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1039 (by norm_num)
  · exact goodPrime_of_factor 1040 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1041 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1042 521 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1043 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1044 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1045 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1046 523 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1047 349 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1048 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1049 (by norm_num)
  · exact goodPrime_of_factor 1050 3 (by norm_num) (by decide) (by decide)

private def w6 : Fin 32 → ℕ := ![1051,2,3,17,211,2,7,23,3,2,1061,3,1063,2,5,13,11,2,1069,5,3,2,29,179,5,2,3,7,13,2,47,541]
set_option maxRecDepth 12000 in
private theorem w6Good : ∀ i : Fin 32, goodPrime (1051+i.val) (w6 i) := by
  intro i
  fin_cases i
  · exact goodPrime_self 1051 (by norm_num)
  · exact goodPrime_of_factor 1052 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1053 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1054 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1055 211 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1056 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1057 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1058 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1059 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1060 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1061 (by norm_num)
  · exact goodPrime_of_factor 1062 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1063 (by norm_num)
  · exact goodPrime_of_factor 1064 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1065 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1066 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1067 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1068 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1069 (by norm_num)
  · exact goodPrime_of_factor 1070 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1071 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1072 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1073 29 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1074 179 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1075 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1076 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1077 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1078 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1079 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1080 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1081 47 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1082 541 (by norm_num) (by decide) (by decide)

private def w7 : Fin 32 → ℕ := ![19,2,5,3,1087,2,3,5,1091,2,1093,547,3,2,1097,3,7,2,367,29,1103,2,13,7,3,2,1109,5,11,2,3,557]
set_option maxRecDepth 12000 in
private theorem w7Good : ∀ i : Fin 32, goodPrime (1083+i.val) (w7 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1083 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1084 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1085 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1086 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1087 (by norm_num)
  · exact goodPrime_of_factor 1088 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1089 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1090 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1091 (by norm_num)
  · exact goodPrime_of_factor 1092 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1093 (by norm_num)
  · exact goodPrime_of_factor 1094 547 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1095 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1096 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1097 (by norm_num)
  · exact goodPrime_of_factor 1098 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1099 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1100 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1101 367 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1102 29 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1103 (by norm_num)
  · exact goodPrime_of_factor 1104 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1105 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1106 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1107 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1108 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1109 (by norm_num)
  · exact goodPrime_of_factor 1110 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1111 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1112 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1113 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1114 557 (by norm_num) (by decide) (by decide)

private def w8 : Fin 32 → ℕ := ![5,2,1117,13,373,2,19,3,1123,2,3,563,7,2,1129,113,3,2,11,3,5,2,379,569,17,2,7,571,3,2,5,191]
set_option maxRecDepth 12000 in
private theorem w8Good : ∀ i : Fin 32, goodPrime (1115+i.val) (w8 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1115 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1116 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1117 (by norm_num)
  · exact goodPrime_of_factor 1118 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1119 373 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1120 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1121 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1122 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1123 (by norm_num)
  · exact goodPrime_of_factor 1124 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1125 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1126 563 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1127 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1128 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1129 (by norm_num)
  · exact goodPrime_of_factor 1130 113 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1131 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1132 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1133 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1134 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1135 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1136 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1137 379 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1138 569 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1139 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1140 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1141 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1142 571 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1143 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1144 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1145 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1146 191 (by norm_num) (by decide) (by decide)

private def w9 : Fin 32 → ℕ := ![31,2,3,5,1151,2,1153,577,7,2,13,3,19,2,3,7,1163,2,5,11,3,2,7,3,1171,2,23,587,5,2,11,19]
set_option maxRecDepth 12000 in
private theorem w9Good : ∀ i : Fin 32, goodPrime (1147+i.val) (w9 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1147 31 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1148 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1149 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1150 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1151 (by norm_num)
  · exact goodPrime_of_factor 1152 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1153 (by norm_num)
  · exact goodPrime_of_factor 1154 577 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1155 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1156 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1157 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1158 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1159 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1160 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1161 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1162 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1163 (by norm_num)
  · exact goodPrime_of_factor 1164 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1165 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1166 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1167 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1168 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1169 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1170 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1171 (by norm_num)
  · exact goodPrime_of_factor 1172 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1173 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1174 587 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1175 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1176 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1177 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1178 19 (by norm_num) (by decide) (by decide)

private def w10 : Fin 32 → ℕ := ![3,2,1181,197,13,2,3,593,1187,2,29,5,397,2,1193,3,5,2,3,599,11,2,1201,601,3,2,241,3,17,2,13,5]
set_option maxRecDepth 12000 in
private theorem w10Good : ∀ i : Fin 32, goodPrime (1179+i.val) (w10 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1179 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1180 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1181 (by norm_num)
  · exact goodPrime_of_factor 1182 197 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1183 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1184 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1185 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1186 593 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1187 (by norm_num)
  · exact goodPrime_of_factor 1188 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1189 29 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1190 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1191 397 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1192 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1193 (by norm_num)
  · exact goodPrime_of_factor 1194 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1195 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1196 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1197 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1198 599 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1199 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1200 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1201 (by norm_num)
  · exact goodPrime_of_factor 1202 601 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1203 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1204 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1205 241 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1206 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1207 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1208 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1209 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1210 5 (by norm_num) (by decide) (by decide)

private def w11 : Fin 32 → ℕ := ![7,2,1213,607,3,2,1217,7,23,2,3,13,1223,2,5,613,409,2,1229,3,1231,2,3,617,5,2,1237,619,3,2,17,3]
set_option maxRecDepth 12000 in
private theorem w11Good : ∀ i : Fin 32, goodPrime (1211+i.val) (w11 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1211 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1212 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1213 (by norm_num)
  · exact goodPrime_of_factor 1214 607 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1215 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1216 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1217 (by norm_num)
  · exact goodPrime_of_factor 1218 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1219 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1220 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1221 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1222 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1223 (by norm_num)
  · exact goodPrime_of_factor 1224 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1225 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1226 613 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1227 409 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1228 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1229 (by norm_num)
  · exact goodPrime_of_factor 1230 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1231 (by norm_num)
  · exact goodPrime_of_factor 1232 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1233 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1234 617 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1235 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1236 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1237 (by norm_num)
  · exact goodPrime_of_factor 1238 619 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1239 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1240 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1241 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1242 3 (by norm_num) (by decide) (by decide)

private def w12 : Fin 32 → ℕ := ![11,2,5,7,29,2,1249,5,3,2,7,11,251,2,3,17,1259,2,13,631,421,2,5,3,7,2,3,5,31,2,19,7]
set_option maxRecDepth 12000 in
private theorem w12Good : ∀ i : Fin 32, goodPrime (1243+i.val) (w12 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1243 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1244 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1245 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1246 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1247 29 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1248 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1249 (by norm_num)
  · exact goodPrime_of_factor 1250 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1251 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1252 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1253 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1254 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1255 251 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1256 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1257 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1258 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1259 (by norm_num)
  · exact goodPrime_of_factor 1260 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1261 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1262 631 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1263 421 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1264 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1265 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1266 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1267 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1268 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1269 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1270 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1271 31 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1272 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1273 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1274 7 (by norm_num) (by decide) (by decide)

private def w13 : Fin 32 → ℕ := ![3,2,1277,3,1279,2,61,641,1283,2,5,643,3,2,1289,5,1291,2,3,647,5,2,1297,11,433,2,1301,3,1303,2,3,653]
set_option maxRecDepth 12000 in
private theorem w13Good : ∀ i : Fin 32, goodPrime (1275+i.val) (w13 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1275 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1276 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1277 (by norm_num)
  · exact goodPrime_of_factor 1278 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1279 (by norm_num)
  · exact goodPrime_of_factor 1280 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1281 61 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1282 641 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1283 (by norm_num)
  · exact goodPrime_of_factor 1284 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1285 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1286 643 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1287 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1288 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1289 (by norm_num)
  · exact goodPrime_of_factor 1290 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1291 (by norm_num)
  · exact goodPrime_of_factor 1292 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1293 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1294 647 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1295 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1296 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1297 (by norm_num)
  · exact goodPrime_of_factor 1298 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1299 433 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1300 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1301 (by norm_num)
  · exact goodPrime_of_factor 1302 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1303 (by norm_num)
  · exact goodPrime_of_factor 1304 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1305 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1306 653 (by norm_num) (by decide) (by decide)

private def w14 : Fin 32 → ℕ := ![1307,2,7,5,3,2,13,3,5,2,439,659,1319,2,1321,661,3,2,5,13,1327,2,3,19,11,2,31,23,5,2,7,3]
set_option maxRecDepth 12000 in
private theorem w14Good : ∀ i : Fin 32, goodPrime (1307+i.val) (w14 i) := by
  intro i
  fin_cases i
  · exact goodPrime_self 1307 (by norm_num)
  · exact goodPrime_of_factor 1308 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1309 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1310 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1311 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1312 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1313 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1314 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1315 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1316 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1317 439 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1318 659 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1319 (by norm_num)
  · exact goodPrime_of_factor 1320 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1321 (by norm_num)
  · exact goodPrime_of_factor 1322 661 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1323 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1324 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1325 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1326 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1327 (by norm_num)
  · exact goodPrime_of_factor 1328 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1329 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1330 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1331 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1332 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1333 31 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1334 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1335 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1336 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1337 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1338 3 (by norm_num) (by decide) (by decide)

private def w15 : Fin 32 → ℕ := ![13,2,3,61,17,2,5,673,3,2,19,3,7,2,11,677,271,2,23,7,3,2,1361,227,29,2,3,683,1367,2,37,5]
set_option maxRecDepth 12000 in
private theorem w15Good : ∀ i : Fin 32, goodPrime (1339+i.val) (w15 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1339 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1340 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1341 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1342 61 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1343 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1344 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1345 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1346 673 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1347 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1348 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1349 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1350 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1351 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1352 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1353 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1354 677 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1355 271 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1356 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1357 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1358 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1359 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1360 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1361 (by norm_num)
  · exact goodPrime_of_factor 1362 227 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1363 29 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1364 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1365 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1366 683 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1367 (by norm_num)
  · exact goodPrime_of_factor 1368 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1369 37 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1370 5 (by norm_num) (by decide) (by decide)

private def w16 : Fin 32 → ℕ := ![457,2,1373,3,5,2,3,13,197,2,1381,691,3,2,5,3,19,2,463,5,13,2,7,17,3,2,11,233,1399,2,3,701]
set_option maxRecDepth 12000 in
private theorem w16Good : ∀ i : Fin 32, goodPrime (1371+i.val) (w16 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1371 457 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1372 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1373 (by norm_num)
  · exact goodPrime_of_factor 1374 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1375 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1376 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1377 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1378 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1379 197 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1380 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1381 (by norm_num)
  · exact goodPrime_of_factor 1382 691 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1383 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1384 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1385 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1386 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1387 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1388 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1389 463 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1390 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1391 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1392 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1393 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1394 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1395 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1396 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1397 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1398 233 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1399 (by norm_num)
  · exact goodPrime_of_factor 1400 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1401 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1402 701 (by norm_num) (by decide) (by decide)

private def w17 : Fin 32 → ℕ := ![23,2,281,19,7,2,1409,3,17,2,3,7,5,2,13,709,3,2,7,3,1423,2,5,23,1427,2,1429,11,3,2,1433,239]
set_option maxRecDepth 12000 in
private theorem w17Good : ∀ i : Fin 32, goodPrime (1403+i.val) (w17 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1403 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1404 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1405 281 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1406 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1407 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1408 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1409 (by norm_num)
  · exact goodPrime_of_factor 1410 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1411 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1412 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1413 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1414 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1415 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1416 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1417 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1418 709 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1419 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1420 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1421 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1422 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1423 (by norm_num)
  · exact goodPrime_of_factor 1424 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1425 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1426 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1427 (by norm_num)
  · exact goodPrime_of_factor 1428 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1429 (by norm_num)
  · exact goodPrime_of_factor 1430 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1431 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1432 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1433 (by norm_num)
  · exact goodPrime_of_factor 1434 239 (by norm_num) (by decide) (by decide)

private def w18 : Fin 32 → ℕ := ![5,2,3,719,1439,2,11,7,13,2,5,3,1447,2,3,5,1451,2,1453,727,3,2,31,3,1459,2,487,43,7,2,5,733]
set_option maxRecDepth 12000 in
private theorem w18Good : ∀ i : Fin 32, goodPrime (1435+i.val) (w18 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1435 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1436 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1437 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1438 719 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1439 (by norm_num)
  · exact goodPrime_of_factor 1440 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1441 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1442 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1443 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1444 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1445 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1446 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1447 (by norm_num)
  · exact goodPrime_of_factor 1448 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1449 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1450 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1451 (by norm_num)
  · exact goodPrime_of_factor 1452 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1453 (by norm_num)
  · exact goodPrime_of_factor 1454 727 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1455 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1456 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1457 31 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1458 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1459 (by norm_num)
  · exact goodPrime_of_factor 1460 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1461 487 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1462 43 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1463 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1464 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1465 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1466 733 (by norm_num) (by decide) (by decide)

private def w19 : Fin 32 → ℕ := ![3,2,13,5,1471,2,3,11,5,2,211,739,17,2,1481,3,1483,2,3,743,1487,2,1489,5,3,2,1493,3,5,2,499,7]
set_option maxRecDepth 12000 in
private theorem w19Good : ∀ i : Fin 32, goodPrime (1467+i.val) (w19 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1467 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1468 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1469 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1470 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1471 (by norm_num)
  · exact goodPrime_of_factor 1472 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1473 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1474 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1475 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1476 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1477 211 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1478 739 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1479 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1480 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1481 (by norm_num)
  · exact goodPrime_of_factor 1482 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1483 (by norm_num)
  · exact goodPrime_of_factor 1484 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1485 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1486 743 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1487 (by norm_num)
  · exact goodPrime_of_factor 1488 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1489 (by norm_num)
  · exact goodPrime_of_factor 1490 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1491 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1492 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1493 (by norm_num)
  · exact goodPrime_of_factor 1494 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1495 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1496 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1497 499 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1498 7 (by norm_num) (by decide) (by decide)

private def w20 : Fin 32 → ℕ := ![1499,2,19,751,3,2,7,251,11,2,3,5,1511,2,17,757,5,2,37,3,7,2,3,761,1523,2,5,109,3,2,11,3]
set_option maxRecDepth 12000 in
private theorem w20Good : ∀ i : Fin 32, goodPrime (1499+i.val) (w20 i) := by
  intro i
  fin_cases i
  · exact goodPrime_self 1499 (by norm_num)
  · exact goodPrime_of_factor 1500 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1501 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1502 751 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1503 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1504 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1505 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1506 251 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1507 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1508 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1509 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1510 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1511 (by norm_num)
  · exact goodPrime_of_factor 1512 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1513 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1514 757 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1515 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1516 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1517 37 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1518 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1519 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1520 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1521 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1522 761 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1523 (by norm_num)
  · exact goodPrime_of_factor 1524 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1525 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1526 109 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1527 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1528 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1529 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1530 3 (by norm_num) (by decide) (by decide)

private def w21 : Fin 32 → ℕ := ![1531,2,7,59,5,2,29,769,3,2,23,257,1543,2,3,773,7,2,1549,5,11,2,1553,3,311,2,3,19,1559,2,7,11]
set_option maxRecDepth 12000 in
private theorem w21Good : ∀ i : Fin 32, goodPrime (1531+i.val) (w21 i) := by
  intro i
  fin_cases i
  · exact goodPrime_self 1531 (by norm_num)
  · exact goodPrime_of_factor 1532 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1533 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1534 59 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1535 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1536 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1537 29 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1538 769 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1539 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1540 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1541 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1542 257 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1543 (by norm_num)
  · exact goodPrime_of_factor 1544 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1545 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1546 773 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1547 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1548 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1549 (by norm_num)
  · exact goodPrime_of_factor 1550 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1551 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1552 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1553 (by norm_num)
  · exact goodPrime_of_factor 1554 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1555 311 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1556 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1557 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1558 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1559 (by norm_num)
  · exact goodPrime_of_factor 1560 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1561 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1562 11 (by norm_num) (by decide) (by decide)

private def w22 : Fin 32 → ℕ := ![3,2,5,3,1567,2,523,5,1571,2,11,787,3,2,19,263,1579,2,3,7,1583,2,5,13,23,2,7,3,37,2,3,797]
set_option maxRecDepth 12000 in
private theorem w22Good : ∀ i : Fin 32, goodPrime (1563+i.val) (w22 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1563 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1564 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1565 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1566 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1567 (by norm_num)
  · exact goodPrime_of_factor 1568 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1569 523 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1570 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1571 (by norm_num)
  · exact goodPrime_of_factor 1572 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1573 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1574 787 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1575 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1576 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1577 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1578 263 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1579 (by norm_num)
  · exact goodPrime_of_factor 1580 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1581 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1582 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1583 (by norm_num)
  · exact goodPrime_of_factor 1584 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1585 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1586 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1587 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1588 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1589 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1590 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1591 37 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1592 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1593 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1594 797 (by norm_num) (by decide) (by decide)

private def w23 : Fin 32 → ℕ := ![5,2,1597,17,3,2,1601,3,7,2,107,11,1607,2,1609,5,3,2,1613,269,5,2,3,809,1619,2,1621,811,541,2,5,3]
set_option maxRecDepth 12000 in
private theorem w23Good : ∀ i : Fin 32, goodPrime (1595+i.val) (w23 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1595 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1596 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1597 (by norm_num)
  · exact goodPrime_of_factor 1598 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1599 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1600 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1601 (by norm_num)
  · exact goodPrime_of_factor 1602 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1603 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1604 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1605 107 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1606 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1607 (by norm_num)
  · exact goodPrime_of_factor 1608 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1609 (by norm_num)
  · exact goodPrime_of_factor 1610 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1611 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1612 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1613 (by norm_num)
  · exact goodPrime_of_factor 1614 269 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1615 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1616 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1617 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1618 809 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1619 (by norm_num)
  · exact goodPrime_of_factor 1620 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1621 (by norm_num)
  · exact goodPrime_of_factor 1622 811 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1623 541 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1624 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1625 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1626 3 (by norm_num) (by decide) (by decide)

private def w24 : Fin 32 → ℕ := ![1627,2,3,163,7,2,23,19,3,2,1637,3,11,2,547,821,31,2,5,823,3,2,17,5,13,2,3,827,331,2,1657,829]
set_option maxRecDepth 12000 in
private theorem w24Good : ∀ i : Fin 32, goodPrime (1627+i.val) (w24 i) := by
  intro i
  fin_cases i
  · exact goodPrime_self 1627 (by norm_num)
  · exact goodPrime_of_factor 1628 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1629 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1630 163 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1631 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1632 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1633 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1634 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1635 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1636 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1637 (by norm_num)
  · exact goodPrime_of_factor 1638 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1639 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1640 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1641 547 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1642 821 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1643 31 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1644 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1645 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1646 823 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1647 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1648 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1649 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1650 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1651 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1652 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1653 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1654 827 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1655 331 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1656 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1657 (by norm_num)
  · exact goodPrime_of_factor 1658 829 (by norm_num) (by decide) (by decide)

private def w25 : Fin 32 → ℕ := ![7,2,11,3,1663,2,3,7,1667,2,1669,5,3,2,239,3,5,2,13,839,23,2,41,29,3,2,5,281,7,2,3,5]
set_option maxRecDepth 12000 in
private theorem w25Good : ∀ i : Fin 32, goodPrime (1659+i.val) (w25 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1659 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1660 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1661 11 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1662 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1663 (by norm_num)
  · exact goodPrime_of_factor 1664 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1665 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1666 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1667 (by norm_num)
  · exact goodPrime_of_factor 1668 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1669 (by norm_num)
  · exact goodPrime_of_factor 1670 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1671 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1672 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1673 239 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1674 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1675 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1676 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1677 13 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1678 839 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1679 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1680 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1681 41 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1682 29 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1683 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1684 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1685 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1686 281 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1687 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1688 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1689 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1690 5 (by norm_num) (by decide) (by decide)

private def w26 : Fin 31 → ℕ := ![19,2,1693,7,5,2,1697,3,1699,2,3,23,131,2,31,853,3,2,1709,3,59,2,571,857,5,2,17,859,3,2,1721]
set_option maxRecDepth 12000 in
private theorem w26Good : ∀ i : Fin 31, goodPrime (1691+i.val) (w26 i) := by
  intro i
  fin_cases i
  · exact goodPrime_of_factor 1691 19 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1692 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1693 (by norm_num)
  · exact goodPrime_of_factor 1694 7 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1695 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1696 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1697 (by norm_num)
  · exact goodPrime_of_factor 1698 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1699 (by norm_num)
  · exact goodPrime_of_factor 1700 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1701 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1702 23 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1703 131 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1704 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1705 31 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1706 853 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1707 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1708 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1709 (by norm_num)
  · exact goodPrime_of_factor 1710 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1711 59 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1712 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1713 571 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1714 857 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1715 5 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1716 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1717 17 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1718 859 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1719 3 (by norm_num) (by decide) (by decide)
  · exact goodPrime_of_factor 1720 2 (by norm_num) (by decide) (by decide)
  · exact goodPrime_self 1721 (by norm_num)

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
