import BinaryGoldbachDag.Specs
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace BinaryGoldbachDag.GoldbachEvenShard2

private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime19 : Nat.Prime 19 := by norm_num
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime47 : Nat.Prime 47 := by norm_num
private theorem prime53 : Nat.Prime 53 := by norm_num
private theorem prime59 : Nat.Prime 59 := by norm_num
private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime71 : Nat.Prime 71 := by norm_num
private theorem prime73 : Nat.Prime 73 := by norm_num
private theorem prime79 : Nat.Prime 79 := by norm_num
private theorem prime83 : Nat.Prime 83 := by norm_num
private theorem prime97 : Nat.Prime 97 := by norm_num
private theorem prime127 : Nat.Prime 127 := by norm_num
private theorem prime139 : Nat.Prime 139 := by norm_num
private theorem prime157 : Nat.Prime 157 := by norm_num
private theorem prime173 : Nat.Prime 173 := by norm_num
private theorem prime4999 : Nat.Prime 4999 := by norm_num
private theorem prime5003 : Nat.Prime 5003 := by norm_num
private theorem prime5009 : Nat.Prime 5009 := by norm_num
private theorem prime5011 : Nat.Prime 5011 := by norm_num
private theorem prime5021 : Nat.Prime 5021 := by norm_num
private theorem prime5023 : Nat.Prime 5023 := by norm_num
private theorem prime5039 : Nat.Prime 5039 := by norm_num
private theorem prime5051 : Nat.Prime 5051 := by norm_num
private theorem prime5059 : Nat.Prime 5059 := by norm_num
private theorem prime5077 : Nat.Prime 5077 := by norm_num
private theorem prime5081 : Nat.Prime 5081 := by norm_num
private theorem prime5087 : Nat.Prime 5087 := by norm_num
private theorem prime5099 : Nat.Prime 5099 := by norm_num
private theorem prime5101 : Nat.Prime 5101 := by norm_num
private theorem prime5107 : Nat.Prime 5107 := by norm_num
private theorem prime5113 : Nat.Prime 5113 := by norm_num
private theorem prime5119 : Nat.Prime 5119 := by norm_num
private theorem prime5147 : Nat.Prime 5147 := by norm_num
private theorem prime5153 : Nat.Prime 5153 := by norm_num
private theorem prime5167 : Nat.Prime 5167 := by norm_num
private theorem prime5171 : Nat.Prime 5171 := by norm_num
private theorem prime5179 : Nat.Prime 5179 := by norm_num
private theorem prime5189 : Nat.Prime 5189 := by norm_num
private theorem prime5197 : Nat.Prime 5197 := by norm_num
private theorem prime5209 : Nat.Prime 5209 := by norm_num
private theorem prime5227 : Nat.Prime 5227 := by norm_num
private theorem prime5231 : Nat.Prime 5231 := by norm_num
private theorem prime5233 : Nat.Prime 5233 := by norm_num
private theorem prime5237 : Nat.Prime 5237 := by norm_num
private theorem prime5261 : Nat.Prime 5261 := by norm_num
private theorem prime5273 : Nat.Prime 5273 := by norm_num
private theorem prime5279 : Nat.Prime 5279 := by norm_num
private theorem prime5281 : Nat.Prime 5281 := by norm_num
private theorem prime5297 : Nat.Prime 5297 := by norm_num
private theorem prime5303 : Nat.Prime 5303 := by norm_num
private theorem prime5309 : Nat.Prime 5309 := by norm_num
private theorem prime5323 : Nat.Prime 5323 := by norm_num
private theorem prime5333 : Nat.Prime 5333 := by norm_num
private theorem prime5347 : Nat.Prime 5347 := by norm_num
private theorem prime5351 : Nat.Prime 5351 := by norm_num
private theorem prime5381 : Nat.Prime 5381 := by norm_num
private theorem prime5387 : Nat.Prime 5387 := by norm_num
private theorem prime5393 : Nat.Prime 5393 := by norm_num
private theorem prime5399 : Nat.Prime 5399 := by norm_num
private theorem prime5407 : Nat.Prime 5407 := by norm_num
private theorem prime5413 : Nat.Prime 5413 := by norm_num
private theorem prime5417 : Nat.Prime 5417 := by norm_num
private theorem prime5419 : Nat.Prime 5419 := by norm_num
private theorem prime5431 : Nat.Prime 5431 := by norm_num
private theorem prime5437 : Nat.Prime 5437 := by norm_num
private theorem prime5441 : Nat.Prime 5441 := by norm_num
private theorem prime5443 : Nat.Prime 5443 := by norm_num
private theorem prime5449 : Nat.Prime 5449 := by norm_num
private theorem prime5471 : Nat.Prime 5471 := by norm_num
private theorem prime5477 : Nat.Prime 5477 := by norm_num
private theorem prime5479 : Nat.Prime 5479 := by norm_num
private theorem prime5483 : Nat.Prime 5483 := by norm_num
private theorem prime5501 : Nat.Prime 5501 := by norm_num
private theorem prime5503 : Nat.Prime 5503 := by norm_num
private theorem prime5507 : Nat.Prime 5507 := by norm_num
private theorem prime5519 : Nat.Prime 5519 := by norm_num
private theorem prime5521 : Nat.Prime 5521 := by norm_num
private theorem prime5527 : Nat.Prime 5527 := by norm_num
private theorem prime5531 : Nat.Prime 5531 := by norm_num
private theorem prime5557 : Nat.Prime 5557 := by norm_num
private theorem prime5563 : Nat.Prime 5563 := by norm_num
private theorem prime5569 : Nat.Prime 5569 := by norm_num
private theorem prime5573 : Nat.Prime 5573 := by norm_num
private theorem prime5581 : Nat.Prime 5581 := by norm_num
private theorem prime5591 : Nat.Prime 5591 := by norm_num
private theorem prime5623 : Nat.Prime 5623 := by norm_num
private theorem prime5639 : Nat.Prime 5639 := by norm_num
private theorem prime5641 : Nat.Prime 5641 := by norm_num
private theorem prime5647 : Nat.Prime 5647 := by norm_num
private theorem prime5651 : Nat.Prime 5651 := by norm_num
private theorem prime5653 : Nat.Prime 5653 := by norm_num
private theorem prime5657 : Nat.Prime 5657 := by norm_num
private theorem prime5659 : Nat.Prime 5659 := by norm_num
private theorem prime5669 : Nat.Prime 5669 := by norm_num
private theorem prime5683 : Nat.Prime 5683 := by norm_num
private theorem prime5689 : Nat.Prime 5689 := by norm_num
private theorem prime5693 : Nat.Prime 5693 := by norm_num
private theorem prime5701 : Nat.Prime 5701 := by norm_num
private theorem prime5711 : Nat.Prime 5711 := by norm_num
private theorem prime5717 : Nat.Prime 5717 := by norm_num
private theorem prime5737 : Nat.Prime 5737 := by norm_num
private theorem prime5741 : Nat.Prime 5741 := by norm_num
private theorem prime5743 : Nat.Prime 5743 := by norm_num
private theorem prime5749 : Nat.Prime 5749 := by norm_num
private theorem prime5779 : Nat.Prime 5779 := by norm_num
private theorem prime5783 : Nat.Prime 5783 := by norm_num
private theorem prime5791 : Nat.Prime 5791 := by norm_num
private theorem prime5801 : Nat.Prime 5801 := by norm_num
private theorem prime5807 : Nat.Prime 5807 := by norm_num
private theorem prime5813 : Nat.Prime 5813 := by norm_num
private theorem prime5821 : Nat.Prime 5821 := by norm_num
private theorem prime5827 : Nat.Prime 5827 := by norm_num
private theorem prime5839 : Nat.Prime 5839 := by norm_num
private theorem prime5843 : Nat.Prime 5843 := by norm_num
private theorem prime5849 : Nat.Prime 5849 := by norm_num
private theorem prime5851 : Nat.Prime 5851 := by norm_num
private theorem prime5857 : Nat.Prime 5857 := by norm_num
private theorem prime5861 : Nat.Prime 5861 := by norm_num
private theorem prime5867 : Nat.Prime 5867 := by norm_num
private theorem prime5869 : Nat.Prime 5869 := by norm_num
private theorem prime5879 : Nat.Prime 5879 := by norm_num
private theorem prime5881 : Nat.Prime 5881 := by norm_num
private theorem prime5897 : Nat.Prime 5897 := by norm_num
private theorem prime5903 : Nat.Prime 5903 := by norm_num
private theorem prime5923 : Nat.Prime 5923 := by norm_num
private theorem prime5927 : Nat.Prime 5927 := by norm_num
private theorem prime5939 : Nat.Prime 5939 := by norm_num
private theorem prime5953 : Nat.Prime 5953 := by norm_num
private theorem prime5981 : Nat.Prime 5981 := by norm_num
private theorem prime5987 : Nat.Prime 5987 := by norm_num
private theorem prime6007 : Nat.Prime 6007 := by norm_num
private theorem prime6011 : Nat.Prime 6011 := by norm_num
private theorem prime6029 : Nat.Prime 6029 := by norm_num
private theorem prime6037 : Nat.Prime 6037 := by norm_num
private theorem prime6043 : Nat.Prime 6043 := by norm_num
private theorem prime6047 : Nat.Prime 6047 := by norm_num
private theorem prime6053 : Nat.Prime 6053 := by norm_num
private theorem prime6067 : Nat.Prime 6067 := by norm_num
private theorem prime6073 : Nat.Prime 6073 := by norm_num
private theorem prime6079 : Nat.Prime 6079 := by norm_num
private theorem prime6089 : Nat.Prime 6089 := by norm_num
private theorem prime6091 : Nat.Prime 6091 := by norm_num
private theorem prime6101 : Nat.Prime 6101 := by norm_num
private theorem prime6113 : Nat.Prime 6113 := by norm_num
private theorem prime6121 : Nat.Prime 6121 := by norm_num
private theorem prime6131 : Nat.Prime 6131 := by norm_num
private theorem prime6133 : Nat.Prime 6133 := by norm_num
private theorem prime6143 : Nat.Prime 6143 := by norm_num
private theorem prime6151 : Nat.Prime 6151 := by norm_num
private theorem prime6163 : Nat.Prime 6163 := by norm_num
private theorem prime6173 : Nat.Prime 6173 := by norm_num
private theorem prime6197 : Nat.Prime 6197 := by norm_num
private theorem prime6199 : Nat.Prime 6199 := by norm_num
private theorem prime6203 : Nat.Prime 6203 := by norm_num
private theorem prime6211 : Nat.Prime 6211 := by norm_num
private theorem prime6217 : Nat.Prime 6217 := by norm_num
private theorem prime6221 : Nat.Prime 6221 := by norm_num
private theorem prime6229 : Nat.Prime 6229 := by norm_num
private theorem prime6247 : Nat.Prime 6247 := by norm_num
private theorem prime6257 : Nat.Prime 6257 := by norm_num
private theorem prime6263 : Nat.Prime 6263 := by norm_num
private theorem prime6269 : Nat.Prime 6269 := by norm_num
private theorem prime6271 : Nat.Prime 6271 := by norm_num
private theorem prime6277 : Nat.Prime 6277 := by norm_num
private theorem prime6287 : Nat.Prime 6287 := by norm_num
private theorem prime6299 : Nat.Prime 6299 := by norm_num
private theorem prime6301 : Nat.Prime 6301 := by norm_num
private theorem prime6311 : Nat.Prime 6311 := by norm_num
private theorem prime6317 : Nat.Prime 6317 := by norm_num
private theorem prime6323 : Nat.Prime 6323 := by norm_num
private theorem prime6329 : Nat.Prime 6329 := by norm_num
private theorem prime6337 : Nat.Prime 6337 := by norm_num
private theorem prime6343 : Nat.Prime 6343 := by norm_num
private theorem prime6353 : Nat.Prime 6353 := by norm_num
private theorem prime6359 : Nat.Prime 6359 := by norm_num
private theorem prime6361 : Nat.Prime 6361 := by norm_num
private theorem prime6367 : Nat.Prime 6367 := by norm_num
private theorem prime6373 : Nat.Prime 6373 := by norm_num
private theorem prime6379 : Nat.Prime 6379 := by norm_num
private theorem prime6389 : Nat.Prime 6389 := by norm_num
private theorem prime6397 : Nat.Prime 6397 := by norm_num
private theorem prime6421 : Nat.Prime 6421 := by norm_num
private theorem prime6427 : Nat.Prime 6427 := by norm_num
private theorem prime6449 : Nat.Prime 6449 := by norm_num
private theorem prime6451 : Nat.Prime 6451 := by norm_num
private theorem prime6469 : Nat.Prime 6469 := by norm_num
private theorem prime6473 : Nat.Prime 6473 := by norm_num
private theorem prime6481 : Nat.Prime 6481 := by norm_num
private theorem prime6491 : Nat.Prime 6491 := by norm_num
private theorem prime6521 : Nat.Prime 6521 := by norm_num
private theorem prime6529 : Nat.Prime 6529 := by norm_num
private theorem prime6547 : Nat.Prime 6547 := by norm_num
private theorem prime6551 : Nat.Prime 6551 := by norm_num
private theorem prime6553 : Nat.Prime 6553 := by norm_num
private theorem prime6563 : Nat.Prime 6563 := by norm_num
private theorem prime6569 : Nat.Prime 6569 := by norm_num
private theorem prime6571 : Nat.Prime 6571 := by norm_num
private theorem prime6577 : Nat.Prime 6577 := by norm_num
private theorem prime6581 : Nat.Prime 6581 := by norm_num
private theorem prime6599 : Nat.Prime 6599 := by norm_num
private theorem prime6607 : Nat.Prime 6607 := by norm_num
private theorem prime6619 : Nat.Prime 6619 := by norm_num
private theorem prime6637 : Nat.Prime 6637 := by norm_num
private theorem prime6653 : Nat.Prime 6653 := by norm_num
private theorem prime6659 : Nat.Prime 6659 := by norm_num
private theorem prime6661 : Nat.Prime 6661 := by norm_num
private theorem prime6673 : Nat.Prime 6673 := by norm_num
private theorem prime6679 : Nat.Prime 6679 := by norm_num
private theorem prime6689 : Nat.Prime 6689 := by norm_num
private theorem prime6691 : Nat.Prime 6691 := by norm_num
private theorem prime6701 : Nat.Prime 6701 := by norm_num
private theorem prime6703 : Nat.Prime 6703 := by norm_num
private theorem prime6709 : Nat.Prime 6709 := by norm_num
private theorem prime6719 : Nat.Prime 6719 := by norm_num
private theorem prime6733 : Nat.Prime 6733 := by norm_num
private theorem prime6737 : Nat.Prime 6737 := by norm_num
private theorem prime6761 : Nat.Prime 6761 := by norm_num
private theorem prime6763 : Nat.Prime 6763 := by norm_num
private theorem prime6779 : Nat.Prime 6779 := by norm_num
private theorem prime6781 : Nat.Prime 6781 := by norm_num
private theorem prime6791 : Nat.Prime 6791 := by norm_num
private theorem prime6793 : Nat.Prime 6793 := by norm_num
private theorem prime6803 : Nat.Prime 6803 := by norm_num
private theorem prime6823 : Nat.Prime 6823 := by norm_num
private theorem prime6827 : Nat.Prime 6827 := by norm_num
private theorem prime6829 : Nat.Prime 6829 := by norm_num
private theorem prime6833 : Nat.Prime 6833 := by norm_num
private theorem prime6841 : Nat.Prime 6841 := by norm_num
private theorem prime6857 : Nat.Prime 6857 := by norm_num
private theorem prime6863 : Nat.Prime 6863 := by norm_num
private theorem prime6869 : Nat.Prime 6869 := by norm_num
private theorem prime6871 : Nat.Prime 6871 := by norm_num
private theorem prime6883 : Nat.Prime 6883 := by norm_num
private theorem prime6899 : Nat.Prime 6899 := by norm_num
private theorem prime6907 : Nat.Prime 6907 := by norm_num
private theorem prime6911 : Nat.Prime 6911 := by norm_num
private theorem prime6917 : Nat.Prime 6917 := by norm_num
private theorem prime6947 : Nat.Prime 6947 := by norm_num
private theorem prime6949 : Nat.Prime 6949 := by norm_num
private theorem prime6959 : Nat.Prime 6959 := by norm_num
private theorem prime6961 : Nat.Prime 6961 := by norm_num
private theorem prime6967 : Nat.Prime 6967 := by norm_num
private theorem prime6971 : Nat.Prime 6971 := by norm_num
private theorem prime6977 : Nat.Prime 6977 := by norm_num
private theorem prime6983 : Nat.Prime 6983 := by norm_num
private theorem prime6991 : Nat.Prime 6991 := by norm_num
private theorem prime6997 : Nat.Prime 6997 := by norm_num
private theorem prime7001 : Nat.Prime 7001 := by norm_num
private theorem prime7013 : Nat.Prime 7013 := by norm_num
private theorem prime7019 : Nat.Prime 7019 := by norm_num
private theorem prime7027 : Nat.Prime 7027 := by norm_num
private theorem prime7039 : Nat.Prime 7039 := by norm_num
private theorem prime7043 : Nat.Prime 7043 := by norm_num
private theorem prime7057 : Nat.Prime 7057 := by norm_num
private theorem prime7069 : Nat.Prime 7069 := by norm_num
private theorem prime7079 : Nat.Prime 7079 := by norm_num
private theorem prime7103 : Nat.Prime 7103 := by norm_num
private theorem prime7109 : Nat.Prime 7109 := by norm_num
private theorem prime7121 : Nat.Prime 7121 := by norm_num
private theorem prime7127 : Nat.Prime 7127 := by norm_num
private theorem prime7129 : Nat.Prime 7129 := by norm_num
private theorem prime7151 : Nat.Prime 7151 := by norm_num
private theorem prime7159 : Nat.Prime 7159 := by norm_num
private theorem prime7177 : Nat.Prime 7177 := by norm_num
private theorem prime7187 : Nat.Prime 7187 := by norm_num
private theorem prime7193 : Nat.Prime 7193 := by norm_num
private theorem prime7207 : Nat.Prime 7207 := by norm_num
private theorem prime7211 : Nat.Prime 7211 := by norm_num
private theorem prime7213 : Nat.Prime 7213 := by norm_num
private theorem prime7219 : Nat.Prime 7219 := by norm_num
private theorem prime7229 : Nat.Prime 7229 := by norm_num
private theorem prime7237 : Nat.Prime 7237 := by norm_num
private theorem prime7243 : Nat.Prime 7243 := by norm_num
private theorem prime7247 : Nat.Prime 7247 := by norm_num
private theorem prime7253 : Nat.Prime 7253 := by norm_num
private theorem prime7283 : Nat.Prime 7283 := by norm_num
private theorem prime7297 : Nat.Prime 7297 := by norm_num
private theorem prime7307 : Nat.Prime 7307 := by norm_num
private theorem prime7309 : Nat.Prime 7309 := by norm_num
private theorem prime7321 : Nat.Prime 7321 := by norm_num
private theorem prime7331 : Nat.Prime 7331 := by norm_num
private theorem prime7333 : Nat.Prime 7333 := by norm_num
private theorem prime7349 : Nat.Prime 7349 := by norm_num
private theorem prime7351 : Nat.Prime 7351 := by norm_num
private theorem prime7369 : Nat.Prime 7369 := by norm_num
private theorem prime7393 : Nat.Prime 7393 := by norm_num
private theorem prime7411 : Nat.Prime 7411 := by norm_num
private theorem prime7417 : Nat.Prime 7417 := by norm_num
private theorem prime7433 : Nat.Prime 7433 := by norm_num
private theorem prime7451 : Nat.Prime 7451 := by norm_num
private theorem prime7457 : Nat.Prime 7457 := by norm_num
private theorem prime7459 : Nat.Prime 7459 := by norm_num
private theorem prime7477 : Nat.Prime 7477 := by norm_num
private theorem prime7481 : Nat.Prime 7481 := by norm_num
private theorem prime7487 : Nat.Prime 7487 := by norm_num
private theorem prime7489 : Nat.Prime 7489 := by norm_num
private theorem prime7499 : Nat.Prime 7499 := by norm_num
private theorem prime7507 : Nat.Prime 7507 := by norm_num
private theorem prime7517 : Nat.Prime 7517 := by norm_num
private theorem prime7523 : Nat.Prime 7523 := by norm_num
private theorem prime7529 : Nat.Prime 7529 := by norm_num
private theorem prime7537 : Nat.Prime 7537 := by norm_num
private theorem prime7541 : Nat.Prime 7541 := by norm_num
private theorem prime7547 : Nat.Prime 7547 := by norm_num
private theorem prime7549 : Nat.Prime 7549 := by norm_num
private theorem prime7559 : Nat.Prime 7559 := by norm_num
private theorem prime7561 : Nat.Prime 7561 := by norm_num
private theorem prime7573 : Nat.Prime 7573 := by norm_num
private theorem prime7577 : Nat.Prime 7577 := by norm_num
private theorem prime7583 : Nat.Prime 7583 := by norm_num
private theorem prime7589 : Nat.Prime 7589 := by norm_num
private theorem prime7591 : Nat.Prime 7591 := by norm_num
private theorem prime7603 : Nat.Prime 7603 := by norm_num
private theorem prime7607 : Nat.Prime 7607 := by norm_num
private theorem prime7621 : Nat.Prime 7621 := by norm_num
private theorem prime7639 : Nat.Prime 7639 := by norm_num
private theorem prime7643 : Nat.Prime 7643 := by norm_num
private theorem prime7649 : Nat.Prime 7649 := by norm_num
private theorem prime7669 : Nat.Prime 7669 := by norm_num
private theorem prime7673 : Nat.Prime 7673 := by norm_num
private theorem prime7681 : Nat.Prime 7681 := by norm_num
private theorem prime7687 : Nat.Prime 7687 := by norm_num
private theorem prime7691 : Nat.Prime 7691 := by norm_num
private theorem prime7699 : Nat.Prime 7699 := by norm_num
private theorem prime7703 : Nat.Prime 7703 := by norm_num
private theorem prime7717 : Nat.Prime 7717 := by norm_num
private theorem prime7723 : Nat.Prime 7723 := by norm_num
private theorem prime7727 : Nat.Prime 7727 := by norm_num
private theorem prime7741 : Nat.Prime 7741 := by norm_num
private theorem prime7753 : Nat.Prime 7753 := by norm_num
private theorem prime7757 : Nat.Prime 7757 := by norm_num
private theorem prime7759 : Nat.Prime 7759 := by norm_num
private theorem prime7789 : Nat.Prime 7789 := by norm_num
private theorem prime7793 : Nat.Prime 7793 := by norm_num
private theorem prime7817 : Nat.Prime 7817 := by norm_num
private theorem prime7823 : Nat.Prime 7823 := by norm_num
private theorem prime7829 : Nat.Prime 7829 := by norm_num
private theorem prime7841 : Nat.Prime 7841 := by norm_num
private theorem prime7853 : Nat.Prime 7853 := by norm_num
private theorem prime7867 : Nat.Prime 7867 := by norm_num
private theorem prime7873 : Nat.Prime 7873 := by norm_num
private theorem prime7877 : Nat.Prime 7877 := by norm_num
private theorem prime7879 : Nat.Prime 7879 := by norm_num
private theorem prime7883 : Nat.Prime 7883 := by norm_num
private theorem prime7901 : Nat.Prime 7901 := by norm_num
private theorem prime7907 : Nat.Prime 7907 := by norm_num
private theorem prime7919 : Nat.Prime 7919 := by norm_num
private theorem prime7927 : Nat.Prime 7927 := by norm_num
private theorem prime7933 : Nat.Prime 7933 := by norm_num
private theorem prime7937 : Nat.Prime 7937 := by norm_num
private theorem prime7949 : Nat.Prime 7949 := by norm_num
private theorem prime7951 : Nat.Prime 7951 := by norm_num
private theorem prime7963 : Nat.Prime 7963 := by norm_num
private theorem prime7993 : Nat.Prime 7993 := by norm_num
private theorem prime8009 : Nat.Prime 8009 := by norm_num
private theorem prime8011 : Nat.Prime 8011 := by norm_num
private theorem prime8017 : Nat.Prime 8017 := by norm_num
private theorem prime8039 : Nat.Prime 8039 := by norm_num
private theorem prime8053 : Nat.Prime 8053 := by norm_num
private theorem prime8059 : Nat.Prime 8059 := by norm_num
private theorem prime8069 : Nat.Prime 8069 := by norm_num
private theorem prime8081 : Nat.Prime 8081 := by norm_num
private theorem prime8087 : Nat.Prime 8087 := by norm_num
private theorem prime8089 : Nat.Prime 8089 := by norm_num
private theorem prime8093 : Nat.Prime 8093 := by norm_num
private theorem prime8101 : Nat.Prime 8101 := by norm_num
private theorem prime8111 : Nat.Prime 8111 := by norm_num
private theorem prime8117 : Nat.Prime 8117 := by norm_num
private theorem prime8123 : Nat.Prime 8123 := by norm_num
private theorem prime8147 : Nat.Prime 8147 := by norm_num
private theorem prime8161 : Nat.Prime 8161 := by norm_num
private theorem prime8167 : Nat.Prime 8167 := by norm_num
private theorem prime8171 : Nat.Prime 8171 := by norm_num
private theorem prime8179 : Nat.Prime 8179 := by norm_num
private theorem prime8191 : Nat.Prime 8191 := by norm_num
private theorem prime8209 : Nat.Prime 8209 := by norm_num
private theorem prime8219 : Nat.Prime 8219 := by norm_num
private theorem prime8221 : Nat.Prime 8221 := by norm_num
private theorem prime8231 : Nat.Prime 8231 := by norm_num
private theorem prime8233 : Nat.Prime 8233 := by norm_num
private theorem prime8237 : Nat.Prime 8237 := by norm_num
private theorem prime8243 : Nat.Prime 8243 := by norm_num
private theorem prime8263 : Nat.Prime 8263 := by norm_num
private theorem prime8269 : Nat.Prime 8269 := by norm_num
private theorem prime8273 : Nat.Prime 8273 := by norm_num
private theorem prime8287 : Nat.Prime 8287 := by norm_num
private theorem prime8291 : Nat.Prime 8291 := by norm_num
private theorem prime8293 : Nat.Prime 8293 := by norm_num
private theorem prime8297 : Nat.Prime 8297 := by norm_num
private theorem prime8311 : Nat.Prime 8311 := by norm_num
private theorem prime8317 : Nat.Prime 8317 := by norm_num
private theorem prime8329 : Nat.Prime 8329 := by norm_num
private theorem prime8353 : Nat.Prime 8353 := by norm_num
private theorem prime8363 : Nat.Prime 8363 := by norm_num
private theorem prime8369 : Nat.Prime 8369 := by norm_num
private theorem prime8377 : Nat.Prime 8377 := by norm_num
private theorem prime8387 : Nat.Prime 8387 := by norm_num
private theorem prime8389 : Nat.Prime 8389 := by norm_num
private theorem prime8419 : Nat.Prime 8419 := by norm_num
private theorem prime8423 : Nat.Prime 8423 := by norm_num
private theorem prime8429 : Nat.Prime 8429 := by norm_num
private theorem prime8431 : Nat.Prime 8431 := by norm_num
private theorem prime8443 : Nat.Prime 8443 := by norm_num
private theorem prime8447 : Nat.Prime 8447 := by norm_num
private theorem prime8461 : Nat.Prime 8461 := by norm_num
private theorem prime8467 : Nat.Prime 8467 := by norm_num
private theorem prime8501 : Nat.Prime 8501 := by norm_num
private theorem prime8513 : Nat.Prime 8513 := by norm_num
private theorem prime8521 : Nat.Prime 8521 := by norm_num
private theorem prime8527 : Nat.Prime 8527 := by norm_num
private theorem prime8537 : Nat.Prime 8537 := by norm_num
private theorem prime8539 : Nat.Prime 8539 := by norm_num
private theorem prime8543 : Nat.Prime 8543 := by norm_num
private theorem prime8563 : Nat.Prime 8563 := by norm_num
private theorem prime8573 : Nat.Prime 8573 := by norm_num
private theorem prime8581 : Nat.Prime 8581 := by norm_num
private theorem prime8597 : Nat.Prime 8597 := by norm_num
private theorem prime8599 : Nat.Prime 8599 := by norm_num
private theorem prime8609 : Nat.Prime 8609 := by norm_num
private theorem prime8623 : Nat.Prime 8623 := by norm_num
private theorem prime8627 : Nat.Prime 8627 := by norm_num
private theorem prime8629 : Nat.Prime 8629 := by norm_num
private theorem prime8641 : Nat.Prime 8641 := by norm_num
private theorem prime8647 : Nat.Prime 8647 := by norm_num
private theorem prime8663 : Nat.Prime 8663 := by norm_num
private theorem prime8669 : Nat.Prime 8669 := by norm_num
private theorem prime8677 : Nat.Prime 8677 := by norm_num
private theorem prime8681 : Nat.Prime 8681 := by norm_num
private theorem prime8689 : Nat.Prime 8689 := by norm_num
private theorem prime8693 : Nat.Prime 8693 := by norm_num
private theorem prime8699 : Nat.Prime 8699 := by norm_num
private theorem prime8707 : Nat.Prime 8707 := by norm_num
private theorem prime8713 : Nat.Prime 8713 := by norm_num
private theorem prime8719 : Nat.Prime 8719 := by norm_num
private theorem prime8731 : Nat.Prime 8731 := by norm_num
private theorem prime8737 : Nat.Prime 8737 := by norm_num
private theorem prime8741 : Nat.Prime 8741 := by norm_num
private theorem prime8747 : Nat.Prime 8747 := by norm_num
private theorem prime8753 : Nat.Prime 8753 := by norm_num
private theorem prime8761 : Nat.Prime 8761 := by norm_num
private theorem prime8779 : Nat.Prime 8779 := by norm_num
private theorem prime8783 : Nat.Prime 8783 := by norm_num
private theorem prime8803 : Nat.Prime 8803 := by norm_num
private theorem prime8807 : Nat.Prime 8807 := by norm_num
private theorem prime8819 : Nat.Prime 8819 := by norm_num
private theorem prime8821 : Nat.Prime 8821 := by norm_num
private theorem prime8831 : Nat.Prime 8831 := by norm_num
private theorem prime8837 : Nat.Prime 8837 := by norm_num
private theorem prime8839 : Nat.Prime 8839 := by norm_num
private theorem prime8849 : Nat.Prime 8849 := by norm_num
private theorem prime8861 : Nat.Prime 8861 := by norm_num
private theorem prime8863 : Nat.Prime 8863 := by norm_num
private theorem prime8867 : Nat.Prime 8867 := by norm_num
private theorem prime8887 : Nat.Prime 8887 := by norm_num
private theorem prime8893 : Nat.Prime 8893 := by norm_num
private theorem prime8923 : Nat.Prime 8923 := by norm_num
private theorem prime8929 : Nat.Prime 8929 := by norm_num
private theorem prime8933 : Nat.Prime 8933 := by norm_num
private theorem prime8941 : Nat.Prime 8941 := by norm_num
private theorem prime8951 : Nat.Prime 8951 := by norm_num
private theorem prime8963 : Nat.Prime 8963 := by norm_num
private theorem prime8969 : Nat.Prime 8969 := by norm_num
private theorem prime8971 : Nat.Prime 8971 := by norm_num
private theorem prime8999 : Nat.Prime 8999 := by norm_num
private theorem prime9001 : Nat.Prime 9001 := by norm_num
private theorem prime9007 : Nat.Prime 9007 := by norm_num
private theorem prime9011 : Nat.Prime 9011 := by norm_num
private theorem prime9013 : Nat.Prime 9013 := by norm_num
private theorem prime9029 : Nat.Prime 9029 := by norm_num
private theorem prime9041 : Nat.Prime 9041 := by norm_num
private theorem prime9043 : Nat.Prime 9043 := by norm_num
private theorem prime9049 : Nat.Prime 9049 := by norm_num
private theorem prime9059 : Nat.Prime 9059 := by norm_num
private theorem prime9067 : Nat.Prime 9067 := by norm_num
private theorem prime9091 : Nat.Prime 9091 := by norm_num
private theorem prime9103 : Nat.Prime 9103 := by norm_num
private theorem prime9109 : Nat.Prime 9109 := by norm_num
private theorem prime9127 : Nat.Prime 9127 := by norm_num
private theorem prime9133 : Nat.Prime 9133 := by norm_num
private theorem prime9137 : Nat.Prime 9137 := by norm_num
private theorem prime9151 : Nat.Prime 9151 := by norm_num
private theorem prime9157 : Nat.Prime 9157 := by norm_num
private theorem prime9161 : Nat.Prime 9161 := by norm_num
private theorem prime9173 : Nat.Prime 9173 := by norm_num
private theorem prime9181 : Nat.Prime 9181 := by norm_num
private theorem prime9187 : Nat.Prime 9187 := by norm_num
private theorem prime9199 : Nat.Prime 9199 := by norm_num
private theorem prime9203 : Nat.Prime 9203 := by norm_num
private theorem prime9209 : Nat.Prime 9209 := by norm_num
private theorem prime9221 : Nat.Prime 9221 := by norm_num
private theorem prime9227 : Nat.Prime 9227 := by norm_num
private theorem prime9239 : Nat.Prime 9239 := by norm_num
private theorem prime9241 : Nat.Prime 9241 := by norm_num
private theorem prime9257 : Nat.Prime 9257 := by norm_num
private theorem prime9277 : Nat.Prime 9277 := by norm_num
private theorem prime9281 : Nat.Prime 9281 := by norm_num
private theorem prime9283 : Nat.Prime 9283 := by norm_num
private theorem prime9293 : Nat.Prime 9293 := by norm_num
private theorem prime9311 : Nat.Prime 9311 := by norm_num
private theorem prime9319 : Nat.Prime 9319 := by norm_num
private theorem prime9323 : Nat.Prime 9323 := by norm_num
private theorem prime9337 : Nat.Prime 9337 := by norm_num
private theorem prime9341 : Nat.Prime 9341 := by norm_num
private theorem prime9343 : Nat.Prime 9343 := by norm_num
private theorem prime9349 : Nat.Prime 9349 := by norm_num
private theorem prime9371 : Nat.Prime 9371 := by norm_num
private theorem prime9377 : Nat.Prime 9377 := by norm_num
private theorem prime9391 : Nat.Prime 9391 := by norm_num
private theorem prime9397 : Nat.Prime 9397 := by norm_num
private theorem prime9403 : Nat.Prime 9403 := by norm_num
private theorem prime9413 : Nat.Prime 9413 := by norm_num
private theorem prime9419 : Nat.Prime 9419 := by norm_num
private theorem prime9421 : Nat.Prime 9421 := by norm_num
private theorem prime9431 : Nat.Prime 9431 := by norm_num
private theorem prime9433 : Nat.Prime 9433 := by norm_num
private theorem prime9437 : Nat.Prime 9437 := by norm_num
private theorem prime9439 : Nat.Prime 9439 := by norm_num
private theorem prime9461 : Nat.Prime 9461 := by norm_num
private theorem prime9463 : Nat.Prime 9463 := by norm_num
private theorem prime9467 : Nat.Prime 9467 := by norm_num
private theorem prime9473 : Nat.Prime 9473 := by norm_num
private theorem prime9479 : Nat.Prime 9479 := by norm_num
private theorem prime9491 : Nat.Prime 9491 := by norm_num
private theorem prime9497 : Nat.Prime 9497 := by norm_num
private theorem prime9511 : Nat.Prime 9511 := by norm_num
private theorem prime9521 : Nat.Prime 9521 := by norm_num
private theorem prime9533 : Nat.Prime 9533 := by norm_num
private theorem prime9539 : Nat.Prime 9539 := by norm_num
private theorem prime9547 : Nat.Prime 9547 := by norm_num
private theorem prime9551 : Nat.Prime 9551 := by norm_num
private theorem prime9587 : Nat.Prime 9587 := by norm_num
private theorem prime9601 : Nat.Prime 9601 := by norm_num
private theorem prime9613 : Nat.Prime 9613 := by norm_num
private theorem prime9619 : Nat.Prime 9619 := by norm_num
private theorem prime9623 : Nat.Prime 9623 := by norm_num
private theorem prime9629 : Nat.Prime 9629 := by norm_num
private theorem prime9631 : Nat.Prime 9631 := by norm_num
private theorem prime9643 : Nat.Prime 9643 := by norm_num
private theorem prime9649 : Nat.Prime 9649 := by norm_num
private theorem prime9661 : Nat.Prime 9661 := by norm_num
private theorem prime9677 : Nat.Prime 9677 := by norm_num
private theorem prime9679 : Nat.Prime 9679 := by norm_num
private theorem prime9689 : Nat.Prime 9689 := by norm_num
private theorem prime9697 : Nat.Prime 9697 := by norm_num
private theorem prime9719 : Nat.Prime 9719 := by norm_num
private theorem prime9721 : Nat.Prime 9721 := by norm_num
private theorem prime9733 : Nat.Prime 9733 := by norm_num
private theorem prime9739 : Nat.Prime 9739 := by norm_num
private theorem prime9743 : Nat.Prime 9743 := by norm_num
private theorem prime9749 : Nat.Prime 9749 := by norm_num
private theorem prime9767 : Nat.Prime 9767 := by norm_num
private theorem prime9769 : Nat.Prime 9769 := by norm_num
private theorem prime9781 : Nat.Prime 9781 := by norm_num
private theorem prime9787 : Nat.Prime 9787 := by norm_num
private theorem prime9791 : Nat.Prime 9791 := by norm_num
private theorem prime9803 : Nat.Prime 9803 := by norm_num
private theorem prime9811 : Nat.Prime 9811 := by norm_num
private theorem prime9817 : Nat.Prime 9817 := by norm_num
private theorem prime9829 : Nat.Prime 9829 := by norm_num
private theorem prime9833 : Nat.Prime 9833 := by norm_num
private theorem prime9839 : Nat.Prime 9839 := by norm_num
private theorem prime9851 : Nat.Prime 9851 := by norm_num
private theorem prime9857 : Nat.Prime 9857 := by norm_num
private theorem prime9859 : Nat.Prime 9859 := by norm_num
private theorem prime9871 : Nat.Prime 9871 := by norm_num
private theorem prime9883 : Nat.Prime 9883 := by norm_num
private theorem prime9887 : Nat.Prime 9887 := by norm_num
private theorem prime9901 : Nat.Prime 9901 := by norm_num
private theorem prime9907 : Nat.Prime 9907 := by norm_num
private theorem prime9923 : Nat.Prime 9923 := by norm_num
private theorem prime9929 : Nat.Prime 9929 := by norm_num
private theorem prime9931 : Nat.Prime 9931 := by norm_num
private theorem prime9941 : Nat.Prime 9941 := by norm_num
private theorem prime9949 : Nat.Prime 9949 := by norm_num
private theorem prime9967 : Nat.Prime 9967 := by norm_num
private theorem prime9973 : Nat.Prime 9973 := by norm_num

private theorem shard0 (n : ℕ) (hl : 2501 ≤ n) (hu : n ≤ 2532) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 4999, prime3, prime4999, rfl⟩
  · exact ⟨5, 4999, prime5, prime4999, rfl⟩
  · exact ⟨3, 5003, prime3, prime5003, rfl⟩
  · exact ⟨5, 5003, prime5, prime5003, rfl⟩
  · exact ⟨7, 5003, prime7, prime5003, rfl⟩
  · exact ⟨3, 5009, prime3, prime5009, rfl⟩
  · exact ⟨3, 5011, prime3, prime5011, rfl⟩
  · exact ⟨5, 5011, prime5, prime5011, rfl⟩
  · exact ⟨7, 5011, prime7, prime5011, rfl⟩
  · exact ⟨11, 5009, prime11, prime5009, rfl⟩
  · exact ⟨11, 5011, prime11, prime5011, rfl⟩
  · exact ⟨3, 5021, prime3, prime5021, rfl⟩
  · exact ⟨3, 5023, prime3, prime5023, rfl⟩
  · exact ⟨5, 5023, prime5, prime5023, rfl⟩
  · exact ⟨7, 5023, prime7, prime5023, rfl⟩
  · exact ⟨11, 5021, prime11, prime5021, rfl⟩
  · exact ⟨11, 5023, prime11, prime5023, rfl⟩
  · exact ⟨13, 5023, prime13, prime5023, rfl⟩
  · exact ⟨17, 5021, prime17, prime5021, rfl⟩
  · exact ⟨17, 5023, prime17, prime5023, rfl⟩
  · exact ⟨3, 5039, prime3, prime5039, rfl⟩
  · exact ⟨5, 5039, prime5, prime5039, rfl⟩
  · exact ⟨7, 5039, prime7, prime5039, rfl⟩
  · exact ⟨37, 5011, prime37, prime5011, rfl⟩
  · exact ⟨11, 5039, prime11, prime5039, rfl⟩
  · exact ⟨13, 5039, prime13, prime5039, rfl⟩
  · exact ⟨3, 5051, prime3, prime5051, rfl⟩
  · exact ⟨5, 5051, prime5, prime5051, rfl⟩
  · exact ⟨7, 5051, prime7, prime5051, rfl⟩
  · exact ⟨37, 5023, prime37, prime5023, rfl⟩
  · exact ⟨3, 5059, prime3, prime5059, rfl⟩
  · exact ⟨5, 5059, prime5, prime5059, rfl⟩

private theorem shard1 (n : ℕ) (hl : 2533 ≤ n) (hu : n ≤ 2564) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨7, 5059, prime7, prime5059, rfl⟩
  · exact ⟨17, 5051, prime17, prime5051, rfl⟩
  · exact ⟨11, 5059, prime11, prime5059, rfl⟩
  · exact ⟨13, 5059, prime13, prime5059, rfl⟩
  · exact ⟨23, 5051, prime23, prime5051, rfl⟩
  · exact ⟨17, 5059, prime17, prime5059, rfl⟩
  · exact ⟨19, 5059, prime19, prime5059, rfl⟩
  · exact ⟨3, 5077, prime3, prime5077, rfl⟩
  · exact ⟨5, 5077, prime5, prime5077, rfl⟩
  · exact ⟨3, 5081, prime3, prime5081, rfl⟩
  · exact ⟨5, 5081, prime5, prime5081, rfl⟩
  · exact ⟨7, 5081, prime7, prime5081, rfl⟩
  · exact ⟨3, 5087, prime3, prime5087, rfl⟩
  · exact ⟨5, 5087, prime5, prime5087, rfl⟩
  · exact ⟨7, 5087, prime7, prime5087, rfl⟩
  · exact ⟨19, 5077, prime19, prime5077, rfl⟩
  · exact ⟨11, 5087, prime11, prime5087, rfl⟩
  · exact ⟨13, 5087, prime13, prime5087, rfl⟩
  · exact ⟨3, 5099, prime3, prime5099, rfl⟩
  · exact ⟨3, 5101, prime3, prime5101, rfl⟩
  · exact ⟨5, 5101, prime5, prime5101, rfl⟩
  · exact ⟨7, 5101, prime7, prime5101, rfl⟩
  · exact ⟨3, 5107, prime3, prime5107, rfl⟩
  · exact ⟨5, 5107, prime5, prime5107, rfl⟩
  · exact ⟨7, 5107, prime7, prime5107, rfl⟩
  · exact ⟨3, 5113, prime3, prime5113, rfl⟩
  · exact ⟨5, 5113, prime5, prime5113, rfl⟩
  · exact ⟨7, 5113, prime7, prime5113, rfl⟩
  · exact ⟨3, 5119, prime3, prime5119, rfl⟩
  · exact ⟨5, 5119, prime5, prime5119, rfl⟩
  · exact ⟨7, 5119, prime7, prime5119, rfl⟩
  · exact ⟨29, 5099, prime29, prime5099, rfl⟩

private theorem shard2 (n : ℕ) (hl : 2565 ≤ n) (hu : n ≤ 2596) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨11, 5119, prime11, prime5119, rfl⟩
  · exact ⟨13, 5119, prime13, prime5119, rfl⟩
  · exact ⟨47, 5087, prime47, prime5087, rfl⟩
  · exact ⟨17, 5119, prime17, prime5119, rfl⟩
  · exact ⟨19, 5119, prime19, prime5119, rfl⟩
  · exact ⟨41, 5099, prime41, prime5099, rfl⟩
  · exact ⟨23, 5119, prime23, prime5119, rfl⟩
  · exact ⟨31, 5113, prime31, prime5113, rfl⟩
  · exact ⟨47, 5099, prime47, prime5099, rfl⟩
  · exact ⟨29, 5119, prime29, prime5119, rfl⟩
  · exact ⟨3, 5147, prime3, prime5147, rfl⟩
  · exact ⟨5, 5147, prime5, prime5147, rfl⟩
  · exact ⟨7, 5147, prime7, prime5147, rfl⟩
  · exact ⟨3, 5153, prime3, prime5153, rfl⟩
  · exact ⟨5, 5153, prime5, prime5153, rfl⟩
  · exact ⟨7, 5153, prime7, prime5153, rfl⟩
  · exact ⟨43, 5119, prime43, prime5119, rfl⟩
  · exact ⟨11, 5153, prime11, prime5153, rfl⟩
  · exact ⟨13, 5153, prime13, prime5153, rfl⟩
  · exact ⟨61, 5107, prime61, prime5107, rfl⟩
  · exact ⟨3, 5167, prime3, prime5167, rfl⟩
  · exact ⟨5, 5167, prime5, prime5167, rfl⟩
  · exact ⟨3, 5171, prime3, prime5171, rfl⟩
  · exact ⟨5, 5171, prime5, prime5171, rfl⟩
  · exact ⟨7, 5171, prime7, prime5171, rfl⟩
  · exact ⟨13, 5167, prime13, prime5167, rfl⟩
  · exact ⟨3, 5179, prime3, prime5179, rfl⟩
  · exact ⟨5, 5179, prime5, prime5179, rfl⟩
  · exact ⟨7, 5179, prime7, prime5179, rfl⟩
  · exact ⟨17, 5171, prime17, prime5171, rfl⟩
  · exact ⟨11, 5179, prime11, prime5179, rfl⟩
  · exact ⟨3, 5189, prime3, prime5189, rfl⟩

private theorem shard3 (n : ℕ) (hl : 2597 ≤ n) (hu : n ≤ 2628) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 5189, prime5, prime5189, rfl⟩
  · exact ⟨7, 5189, prime7, prime5189, rfl⟩
  · exact ⟨19, 5179, prime19, prime5179, rfl⟩
  · exact ⟨3, 5197, prime3, prime5197, rfl⟩
  · exact ⟨5, 5197, prime5, prime5197, rfl⟩
  · exact ⟨7, 5197, prime7, prime5197, rfl⟩
  · exact ⟨17, 5189, prime17, prime5189, rfl⟩
  · exact ⟨11, 5197, prime11, prime5197, rfl⟩
  · exact ⟨13, 5197, prime13, prime5197, rfl⟩
  · exact ⟨3, 5209, prime3, prime5209, rfl⟩
  · exact ⟨5, 5209, prime5, prime5209, rfl⟩
  · exact ⟨7, 5209, prime7, prime5209, rfl⟩
  · exact ⟨29, 5189, prime29, prime5189, rfl⟩
  · exact ⟨11, 5209, prime11, prime5209, rfl⟩
  · exact ⟨13, 5209, prime13, prime5209, rfl⟩
  · exact ⟨53, 5171, prime53, prime5171, rfl⟩
  · exact ⟨17, 5209, prime17, prime5209, rfl⟩
  · exact ⟨19, 5209, prime19, prime5209, rfl⟩
  · exact ⟨3, 5227, prime3, prime5227, rfl⟩
  · exact ⟨5, 5227, prime5, prime5227, rfl⟩
  · exact ⟨3, 5231, prime3, prime5231, rfl⟩
  · exact ⟨3, 5233, prime3, prime5233, rfl⟩
  · exact ⟨5, 5233, prime5, prime5233, rfl⟩
  · exact ⟨3, 5237, prime3, prime5237, rfl⟩
  · exact ⟨5, 5237, prime5, prime5237, rfl⟩
  · exact ⟨7, 5237, prime7, prime5237, rfl⟩
  · exact ⟨13, 5233, prime13, prime5233, rfl⟩
  · exact ⟨11, 5237, prime11, prime5237, rfl⟩
  · exact ⟨13, 5237, prime13, prime5237, rfl⟩
  · exact ⟨19, 5233, prime19, prime5233, rfl⟩
  · exact ⟨17, 5237, prime17, prime5237, rfl⟩
  · exact ⟨19, 5237, prime19, prime5237, rfl⟩

private theorem shard4 (n : ℕ) (hl : 2629 ≤ n) (hu : n ≤ 2660) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨31, 5227, prime31, prime5227, rfl⟩
  · exact ⟨23, 5237, prime23, prime5237, rfl⟩
  · exact ⟨29, 5233, prime29, prime5233, rfl⟩
  · exact ⟨3, 5261, prime3, prime5261, rfl⟩
  · exact ⟨5, 5261, prime5, prime5261, rfl⟩
  · exact ⟨7, 5261, prime7, prime5261, rfl⟩
  · exact ⟨37, 5233, prime37, prime5233, rfl⟩
  · exact ⟨11, 5261, prime11, prime5261, rfl⟩
  · exact ⟨13, 5261, prime13, prime5261, rfl⟩
  · exact ⟨3, 5273, prime3, prime5273, rfl⟩
  · exact ⟨5, 5273, prime5, prime5273, rfl⟩
  · exact ⟨7, 5273, prime7, prime5273, rfl⟩
  · exact ⟨3, 5279, prime3, prime5279, rfl⟩
  · exact ⟨3, 5281, prime3, prime5281, rfl⟩
  · exact ⟨5, 5281, prime5, prime5281, rfl⟩
  · exact ⟨7, 5281, prime7, prime5281, rfl⟩
  · exact ⟨11, 5279, prime11, prime5279, rfl⟩
  · exact ⟨11, 5281, prime11, prime5281, rfl⟩
  · exact ⟨13, 5281, prime13, prime5281, rfl⟩
  · exact ⟨17, 5279, prime17, prime5279, rfl⟩
  · exact ⟨17, 5281, prime17, prime5281, rfl⟩
  · exact ⟨3, 5297, prime3, prime5297, rfl⟩
  · exact ⟨5, 5297, prime5, prime5297, rfl⟩
  · exact ⟨7, 5297, prime7, prime5297, rfl⟩
  · exact ⟨3, 5303, prime3, prime5303, rfl⟩
  · exact ⟨5, 5303, prime5, prime5303, rfl⟩
  · exact ⟨7, 5303, prime7, prime5303, rfl⟩
  · exact ⟨3, 5309, prime3, prime5309, rfl⟩
  · exact ⟨5, 5309, prime5, prime5309, rfl⟩
  · exact ⟨7, 5309, prime7, prime5309, rfl⟩
  · exact ⟨37, 5281, prime37, prime5281, rfl⟩
  · exact ⟨11, 5309, prime11, prime5309, rfl⟩

private theorem shard5 (n : ℕ) (hl : 2661 ≤ n) (hu : n ≤ 2692) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨13, 5309, prime13, prime5309, rfl⟩
  · exact ⟨43, 5281, prime43, prime5281, rfl⟩
  · exact ⟨3, 5323, prime3, prime5323, rfl⟩
  · exact ⟨5, 5323, prime5, prime5323, rfl⟩
  · exact ⟨7, 5323, prime7, prime5323, rfl⟩
  · exact ⟨23, 5309, prime23, prime5309, rfl⟩
  · exact ⟨11, 5323, prime11, prime5323, rfl⟩
  · exact ⟨3, 5333, prime3, prime5333, rfl⟩
  · exact ⟨5, 5333, prime5, prime5333, rfl⟩
  · exact ⟨7, 5333, prime7, prime5333, rfl⟩
  · exact ⟨19, 5323, prime19, prime5323, rfl⟩
  · exact ⟨11, 5333, prime11, prime5333, rfl⟩
  · exact ⟨13, 5333, prime13, prime5333, rfl⟩
  · exact ⟨67, 5281, prime67, prime5281, rfl⟩
  · exact ⟨3, 5347, prime3, prime5347, rfl⟩
  · exact ⟨5, 5347, prime5, prime5347, rfl⟩
  · exact ⟨3, 5351, prime3, prime5351, rfl⟩
  · exact ⟨5, 5351, prime5, prime5351, rfl⟩
  · exact ⟨7, 5351, prime7, prime5351, rfl⟩
  · exact ⟨13, 5347, prime13, prime5347, rfl⟩
  · exact ⟨11, 5351, prime11, prime5351, rfl⟩
  · exact ⟨13, 5351, prime13, prime5351, rfl⟩
  · exact ⟨19, 5347, prime19, prime5347, rfl⟩
  · exact ⟨17, 5351, prime17, prime5351, rfl⟩
  · exact ⟨19, 5351, prime19, prime5351, rfl⟩
  · exact ⟨139, 5233, prime139, prime5233, rfl⟩
  · exact ⟨23, 5351, prime23, prime5351, rfl⟩
  · exact ⟨29, 5347, prime29, prime5347, rfl⟩
  · exact ⟨31, 5347, prime31, prime5347, rfl⟩
  · exact ⟨29, 5351, prime29, prime5351, rfl⟩
  · exact ⟨31, 5351, prime31, prime5351, rfl⟩
  · exact ⟨3, 5381, prime3, prime5381, rfl⟩

private theorem shard6 (n : ℕ) (hl : 2693 ≤ n) (hu : n ≤ 2724) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 5381, prime5, prime5381, rfl⟩
  · exact ⟨7, 5381, prime7, prime5381, rfl⟩
  · exact ⟨3, 5387, prime3, prime5387, rfl⟩
  · exact ⟨5, 5387, prime5, prime5387, rfl⟩
  · exact ⟨7, 5387, prime7, prime5387, rfl⟩
  · exact ⟨3, 5393, prime3, prime5393, rfl⟩
  · exact ⟨5, 5393, prime5, prime5393, rfl⟩
  · exact ⟨7, 5393, prime7, prime5393, rfl⟩
  · exact ⟨3, 5399, prime3, prime5399, rfl⟩
  · exact ⟨5, 5399, prime5, prime5399, rfl⟩
  · exact ⟨7, 5399, prime7, prime5399, rfl⟩
  · exact ⟨61, 5347, prime61, prime5347, rfl⟩
  · exact ⟨3, 5407, prime3, prime5407, rfl⟩
  · exact ⟨5, 5407, prime5, prime5407, rfl⟩
  · exact ⟨7, 5407, prime7, prime5407, rfl⟩
  · exact ⟨3, 5413, prime3, prime5413, rfl⟩
  · exact ⟨5, 5413, prime5, prime5413, rfl⟩
  · exact ⟨3, 5417, prime3, prime5417, rfl⟩
  · exact ⟨3, 5419, prime3, prime5419, rfl⟩
  · exact ⟨5, 5419, prime5, prime5419, rfl⟩
  · exact ⟨7, 5419, prime7, prime5419, rfl⟩
  · exact ⟨11, 5417, prime11, prime5417, rfl⟩
  · exact ⟨11, 5419, prime11, prime5419, rfl⟩
  · exact ⟨13, 5419, prime13, prime5419, rfl⟩
  · exact ⟨3, 5431, prime3, prime5431, rfl⟩
  · exact ⟨5, 5431, prime5, prime5431, rfl⟩
  · exact ⟨7, 5431, prime7, prime5431, rfl⟩
  · exact ⟨3, 5437, prime3, prime5437, rfl⟩
  · exact ⟨5, 5437, prime5, prime5437, rfl⟩
  · exact ⟨3, 5441, prime3, prime5441, rfl⟩
  · exact ⟨3, 5443, prime3, prime5443, rfl⟩
  · exact ⟨5, 5443, prime5, prime5443, rfl⟩

private theorem shard7 (n : ℕ) (hl : 2725 ≤ n) (hu : n ≤ 2756) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨7, 5443, prime7, prime5443, rfl⟩
  · exact ⟨3, 5449, prime3, prime5449, rfl⟩
  · exact ⟨5, 5449, prime5, prime5449, rfl⟩
  · exact ⟨7, 5449, prime7, prime5449, rfl⟩
  · exact ⟨17, 5441, prime17, prime5441, rfl⟩
  · exact ⟨11, 5449, prime11, prime5449, rfl⟩
  · exact ⟨13, 5449, prime13, prime5449, rfl⟩
  · exact ⟨23, 5441, prime23, prime5441, rfl⟩
  · exact ⟨17, 5449, prime17, prime5449, rfl⟩
  · exact ⟨19, 5449, prime19, prime5449, rfl⟩
  · exact ⟨29, 5441, prime29, prime5441, rfl⟩
  · exact ⟨23, 5449, prime23, prime5449, rfl⟩
  · exact ⟨3, 5471, prime3, prime5471, rfl⟩
  · exact ⟨5, 5471, prime5, prime5471, rfl⟩
  · exact ⟨7, 5471, prime7, prime5471, rfl⟩
  · exact ⟨3, 5477, prime3, prime5477, rfl⟩
  · exact ⟨3, 5479, prime3, prime5479, rfl⟩
  · exact ⟨5, 5479, prime5, prime5479, rfl⟩
  · exact ⟨3, 5483, prime3, prime5483, rfl⟩
  · exact ⟨5, 5483, prime5, prime5483, rfl⟩
  · exact ⟨7, 5483, prime7, prime5483, rfl⟩
  · exact ⟨13, 5479, prime13, prime5479, rfl⟩
  · exact ⟨11, 5483, prime11, prime5483, rfl⟩
  · exact ⟨13, 5483, prime13, prime5483, rfl⟩
  · exact ⟨19, 5479, prime19, prime5479, rfl⟩
  · exact ⟨17, 5483, prime17, prime5483, rfl⟩
  · exact ⟨19, 5483, prime19, prime5483, rfl⟩
  · exact ⟨3, 5501, prime3, prime5501, rfl⟩
  · exact ⟨3, 5503, prime3, prime5503, rfl⟩
  · exact ⟨5, 5503, prime5, prime5503, rfl⟩
  · exact ⟨3, 5507, prime3, prime5507, rfl⟩
  · exact ⟨5, 5507, prime5, prime5507, rfl⟩

private theorem shard8 (n : ℕ) (hl : 2757 ≤ n) (hu : n ≤ 2788) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨7, 5507, prime7, prime5507, rfl⟩
  · exact ⟨13, 5503, prime13, prime5503, rfl⟩
  · exact ⟨11, 5507, prime11, prime5507, rfl⟩
  · exact ⟨13, 5507, prime13, prime5507, rfl⟩
  · exact ⟨3, 5519, prime3, prime5519, rfl⟩
  · exact ⟨3, 5521, prime3, prime5521, rfl⟩
  · exact ⟨5, 5521, prime5, prime5521, rfl⟩
  · exact ⟨7, 5521, prime7, prime5521, rfl⟩
  · exact ⟨3, 5527, prime3, prime5527, rfl⟩
  · exact ⟨5, 5527, prime5, prime5527, rfl⟩
  · exact ⟨3, 5531, prime3, prime5531, rfl⟩
  · exact ⟨5, 5531, prime5, prime5531, rfl⟩
  · exact ⟨7, 5531, prime7, prime5531, rfl⟩
  · exact ⟨13, 5527, prime13, prime5527, rfl⟩
  · exact ⟨11, 5531, prime11, prime5531, rfl⟩
  · exact ⟨13, 5531, prime13, prime5531, rfl⟩
  · exact ⟨19, 5527, prime19, prime5527, rfl⟩
  · exact ⟨17, 5531, prime17, prime5531, rfl⟩
  · exact ⟨19, 5531, prime19, prime5531, rfl⟩
  · exact ⟨31, 5521, prime31, prime5521, rfl⟩
  · exact ⟨23, 5531, prime23, prime5531, rfl⟩
  · exact ⟨29, 5527, prime29, prime5527, rfl⟩
  · exact ⟨31, 5527, prime31, prime5527, rfl⟩
  · exact ⟨3, 5557, prime3, prime5557, rfl⟩
  · exact ⟨5, 5557, prime5, prime5557, rfl⟩
  · exact ⟨7, 5557, prime7, prime5557, rfl⟩
  · exact ⟨3, 5563, prime3, prime5563, rfl⟩
  · exact ⟨5, 5563, prime5, prime5563, rfl⟩
  · exact ⟨7, 5563, prime7, prime5563, rfl⟩
  · exact ⟨3, 5569, prime3, prime5569, rfl⟩
  · exact ⟨5, 5569, prime5, prime5569, rfl⟩
  · exact ⟨3, 5573, prime3, prime5573, rfl⟩

private theorem shard9 (n : ℕ) (hl : 2789 ≤ n) (hu : n ≤ 2820) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 5573, prime5, prime5573, rfl⟩
  · exact ⟨7, 5573, prime7, prime5573, rfl⟩
  · exact ⟨13, 5569, prime13, prime5569, rfl⟩
  · exact ⟨3, 5581, prime3, prime5581, rfl⟩
  · exact ⟨5, 5581, prime5, prime5581, rfl⟩
  · exact ⟨7, 5581, prime7, prime5581, rfl⟩
  · exact ⟨17, 5573, prime17, prime5573, rfl⟩
  · exact ⟨11, 5581, prime11, prime5581, rfl⟩
  · exact ⟨3, 5591, prime3, prime5591, rfl⟩
  · exact ⟨5, 5591, prime5, prime5591, rfl⟩
  · exact ⟨7, 5591, prime7, prime5591, rfl⟩
  · exact ⟨19, 5581, prime19, prime5581, rfl⟩
  · exact ⟨11, 5591, prime11, prime5591, rfl⟩
  · exact ⟨13, 5591, prime13, prime5591, rfl⟩
  · exact ⟨37, 5569, prime37, prime5569, rfl⟩
  · exact ⟨17, 5591, prime17, prime5591, rfl⟩
  · exact ⟨19, 5591, prime19, prime5591, rfl⟩
  · exact ⟨31, 5581, prime31, prime5581, rfl⟩
  · exact ⟨23, 5591, prime23, prime5591, rfl⟩
  · exact ⟨43, 5573, prime43, prime5573, rfl⟩
  · exact ⟨37, 5581, prime37, prime5581, rfl⟩
  · exact ⟨29, 5591, prime29, prime5591, rfl⟩
  · exact ⟨31, 5591, prime31, prime5591, rfl⟩
  · exact ⟨43, 5581, prime43, prime5581, rfl⟩
  · exact ⟨3, 5623, prime3, prime5623, rfl⟩
  · exact ⟨5, 5623, prime5, prime5623, rfl⟩
  · exact ⟨7, 5623, prime7, prime5623, rfl⟩
  · exact ⟨41, 5591, prime41, prime5591, rfl⟩
  · exact ⟨11, 5623, prime11, prime5623, rfl⟩
  · exact ⟨13, 5623, prime13, prime5623, rfl⟩
  · exact ⟨47, 5591, prime47, prime5591, rfl⟩
  · exact ⟨17, 5623, prime17, prime5623, rfl⟩

private theorem shard10 (n : ℕ) (hl : 2821 ≤ n) (hu : n ≤ 2852) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 5639, prime3, prime5639, rfl⟩
  · exact ⟨3, 5641, prime3, prime5641, rfl⟩
  · exact ⟨5, 5641, prime5, prime5641, rfl⟩
  · exact ⟨7, 5641, prime7, prime5641, rfl⟩
  · exact ⟨3, 5647, prime3, prime5647, rfl⟩
  · exact ⟨5, 5647, prime5, prime5647, rfl⟩
  · exact ⟨3, 5651, prime3, prime5651, rfl⟩
  · exact ⟨3, 5653, prime3, prime5653, rfl⟩
  · exact ⟨5, 5653, prime5, prime5653, rfl⟩
  · exact ⟨3, 5657, prime3, prime5657, rfl⟩
  · exact ⟨3, 5659, prime3, prime5659, rfl⟩
  · exact ⟨5, 5659, prime5, prime5659, rfl⟩
  · exact ⟨7, 5659, prime7, prime5659, rfl⟩
  · exact ⟨11, 5657, prime11, prime5657, rfl⟩
  · exact ⟨11, 5659, prime11, prime5659, rfl⟩
  · exact ⟨3, 5669, prime3, prime5669, rfl⟩
  · exact ⟨5, 5669, prime5, prime5669, rfl⟩
  · exact ⟨7, 5669, prime7, prime5669, rfl⟩
  · exact ⟨19, 5659, prime19, prime5659, rfl⟩
  · exact ⟨11, 5669, prime11, prime5669, rfl⟩
  · exact ⟨13, 5669, prime13, prime5669, rfl⟩
  · exact ⟨31, 5653, prime31, prime5653, rfl⟩
  · exact ⟨3, 5683, prime3, prime5683, rfl⟩
  · exact ⟨5, 5683, prime5, prime5683, rfl⟩
  · exact ⟨7, 5683, prime7, prime5683, rfl⟩
  · exact ⟨3, 5689, prime3, prime5689, rfl⟩
  · exact ⟨5, 5689, prime5, prime5689, rfl⟩
  · exact ⟨3, 5693, prime3, prime5693, rfl⟩
  · exact ⟨5, 5693, prime5, prime5693, rfl⟩
  · exact ⟨7, 5693, prime7, prime5693, rfl⟩
  · exact ⟨13, 5689, prime13, prime5689, rfl⟩
  · exact ⟨3, 5701, prime3, prime5701, rfl⟩

private theorem shard11 (n : ℕ) (hl : 2853 ≤ n) (hu : n ≤ 2884) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 5701, prime5, prime5701, rfl⟩
  · exact ⟨7, 5701, prime7, prime5701, rfl⟩
  · exact ⟨17, 5693, prime17, prime5693, rfl⟩
  · exact ⟨11, 5701, prime11, prime5701, rfl⟩
  · exact ⟨3, 5711, prime3, prime5711, rfl⟩
  · exact ⟨5, 5711, prime5, prime5711, rfl⟩
  · exact ⟨7, 5711, prime7, prime5711, rfl⟩
  · exact ⟨3, 5717, prime3, prime5717, rfl⟩
  · exact ⟨5, 5717, prime5, prime5717, rfl⟩
  · exact ⟨7, 5717, prime7, prime5717, rfl⟩
  · exact ⟨37, 5689, prime37, prime5689, rfl⟩
  · exact ⟨11, 5717, prime11, prime5717, rfl⟩
  · exact ⟨13, 5717, prime13, prime5717, rfl⟩
  · exact ⟨31, 5701, prime31, prime5701, rfl⟩
  · exact ⟨17, 5717, prime17, prime5717, rfl⟩
  · exact ⟨19, 5717, prime19, prime5717, rfl⟩
  · exact ⟨37, 5701, prime37, prime5701, rfl⟩
  · exact ⟨3, 5737, prime3, prime5737, rfl⟩
  · exact ⟨5, 5737, prime5, prime5737, rfl⟩
  · exact ⟨3, 5741, prime3, prime5741, rfl⟩
  · exact ⟨3, 5743, prime3, prime5743, rfl⟩
  · exact ⟨5, 5743, prime5, prime5743, rfl⟩
  · exact ⟨7, 5743, prime7, prime5743, rfl⟩
  · exact ⟨3, 5749, prime3, prime5749, rfl⟩
  · exact ⟨5, 5749, prime5, prime5749, rfl⟩
  · exact ⟨7, 5749, prime7, prime5749, rfl⟩
  · exact ⟨17, 5741, prime17, prime5741, rfl⟩
  · exact ⟨11, 5749, prime11, prime5749, rfl⟩
  · exact ⟨13, 5749, prime13, prime5749, rfl⟩
  · exact ⟨23, 5741, prime23, prime5741, rfl⟩
  · exact ⟨17, 5749, prime17, prime5749, rfl⟩
  · exact ⟨19, 5749, prime19, prime5749, rfl⟩

private theorem shard12 (n : ℕ) (hl : 2885 ≤ n) (hu : n ≤ 2916) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨29, 5741, prime29, prime5741, rfl⟩
  · exact ⟨23, 5749, prime23, prime5749, rfl⟩
  · exact ⟨31, 5743, prime31, prime5743, rfl⟩
  · exact ⟨59, 5717, prime59, prime5717, rfl⟩
  · exact ⟨29, 5749, prime29, prime5749, rfl⟩
  · exact ⟨31, 5749, prime31, prime5749, rfl⟩
  · exact ⟨3, 5779, prime3, prime5779, rfl⟩
  · exact ⟨5, 5779, prime5, prime5779, rfl⟩
  · exact ⟨3, 5783, prime3, prime5783, rfl⟩
  · exact ⟨5, 5783, prime5, prime5783, rfl⟩
  · exact ⟨7, 5783, prime7, prime5783, rfl⟩
  · exact ⟨13, 5779, prime13, prime5779, rfl⟩
  · exact ⟨3, 5791, prime3, prime5791, rfl⟩
  · exact ⟨5, 5791, prime5, prime5791, rfl⟩
  · exact ⟨7, 5791, prime7, prime5791, rfl⟩
  · exact ⟨17, 5783, prime17, prime5783, rfl⟩
  · exact ⟨11, 5791, prime11, prime5791, rfl⟩
  · exact ⟨3, 5801, prime3, prime5801, rfl⟩
  · exact ⟨5, 5801, prime5, prime5801, rfl⟩
  · exact ⟨7, 5801, prime7, prime5801, rfl⟩
  · exact ⟨3, 5807, prime3, prime5807, rfl⟩
  · exact ⟨5, 5807, prime5, prime5807, rfl⟩
  · exact ⟨7, 5807, prime7, prime5807, rfl⟩
  · exact ⟨3, 5813, prime3, prime5813, rfl⟩
  · exact ⟨5, 5813, prime5, prime5813, rfl⟩
  · exact ⟨7, 5813, prime7, prime5813, rfl⟩
  · exact ⟨31, 5791, prime31, prime5791, rfl⟩
  · exact ⟨3, 5821, prime3, prime5821, rfl⟩
  · exact ⟨5, 5821, prime5, prime5821, rfl⟩
  · exact ⟨7, 5821, prime7, prime5821, rfl⟩
  · exact ⟨3, 5827, prime3, prime5827, rfl⟩
  · exact ⟨5, 5827, prime5, prime5827, rfl⟩

private theorem shard13 (n : ℕ) (hl : 2917 ≤ n) (hu : n ≤ 2948) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨7, 5827, prime7, prime5827, rfl⟩
  · exact ⟨23, 5813, prime23, prime5813, rfl⟩
  · exact ⟨11, 5827, prime11, prime5827, rfl⟩
  · exact ⟨13, 5827, prime13, prime5827, rfl⟩
  · exact ⟨3, 5839, prime3, prime5839, rfl⟩
  · exact ⟨5, 5839, prime5, prime5839, rfl⟩
  · exact ⟨3, 5843, prime3, prime5843, rfl⟩
  · exact ⟨5, 5843, prime5, prime5843, rfl⟩
  · exact ⟨7, 5843, prime7, prime5843, rfl⟩
  · exact ⟨3, 5849, prime3, prime5849, rfl⟩
  · exact ⟨3, 5851, prime3, prime5851, rfl⟩
  · exact ⟨5, 5851, prime5, prime5851, rfl⟩
  · exact ⟨7, 5851, prime7, prime5851, rfl⟩
  · exact ⟨3, 5857, prime3, prime5857, rfl⟩
  · exact ⟨5, 5857, prime5, prime5857, rfl⟩
  · exact ⟨3, 5861, prime3, prime5861, rfl⟩
  · exact ⟨5, 5861, prime5, prime5861, rfl⟩
  · exact ⟨7, 5861, prime7, prime5861, rfl⟩
  · exact ⟨3, 5867, prime3, prime5867, rfl⟩
  · exact ⟨3, 5869, prime3, prime5869, rfl⟩
  · exact ⟨5, 5869, prime5, prime5869, rfl⟩
  · exact ⟨7, 5869, prime7, prime5869, rfl⟩
  · exact ⟨11, 5867, prime11, prime5867, rfl⟩
  · exact ⟨11, 5869, prime11, prime5869, rfl⟩
  · exact ⟨3, 5879, prime3, prime5879, rfl⟩
  · exact ⟨3, 5881, prime3, prime5881, rfl⟩
  · exact ⟨5, 5881, prime5, prime5881, rfl⟩
  · exact ⟨7, 5881, prime7, prime5881, rfl⟩
  · exact ⟨11, 5879, prime11, prime5879, rfl⟩
  · exact ⟨11, 5881, prime11, prime5881, rfl⟩
  · exact ⟨13, 5881, prime13, prime5881, rfl⟩
  · exact ⟨17, 5879, prime17, prime5879, rfl⟩

private theorem shard14 (n : ℕ) (hl : 2949 ≤ n) (hu : n ≤ 2980) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨17, 5881, prime17, prime5881, rfl⟩
  · exact ⟨3, 5897, prime3, prime5897, rfl⟩
  · exact ⟨5, 5897, prime5, prime5897, rfl⟩
  · exact ⟨7, 5897, prime7, prime5897, rfl⟩
  · exact ⟨3, 5903, prime3, prime5903, rfl⟩
  · exact ⟨5, 5903, prime5, prime5903, rfl⟩
  · exact ⟨7, 5903, prime7, prime5903, rfl⟩
  · exact ⟨31, 5881, prime31, prime5881, rfl⟩
  · exact ⟨11, 5903, prime11, prime5903, rfl⟩
  · exact ⟨13, 5903, prime13, prime5903, rfl⟩
  · exact ⟨37, 5881, prime37, prime5881, rfl⟩
  · exact ⟨17, 5903, prime17, prime5903, rfl⟩
  · exact ⟨19, 5903, prime19, prime5903, rfl⟩
  · exact ⟨43, 5881, prime43, prime5881, rfl⟩
  · exact ⟨3, 5923, prime3, prime5923, rfl⟩
  · exact ⟨5, 5923, prime5, prime5923, rfl⟩
  · exact ⟨3, 5927, prime3, prime5927, rfl⟩
  · exact ⟨5, 5927, prime5, prime5927, rfl⟩
  · exact ⟨7, 5927, prime7, prime5927, rfl⟩
  · exact ⟨13, 5923, prime13, prime5923, rfl⟩
  · exact ⟨11, 5927, prime11, prime5927, rfl⟩
  · exact ⟨13, 5927, prime13, prime5927, rfl⟩
  · exact ⟨3, 5939, prime3, prime5939, rfl⟩
  · exact ⟨5, 5939, prime5, prime5939, rfl⟩
  · exact ⟨7, 5939, prime7, prime5939, rfl⟩
  · exact ⟨67, 5881, prime67, prime5881, rfl⟩
  · exact ⟨11, 5939, prime11, prime5939, rfl⟩
  · exact ⟨13, 5939, prime13, prime5939, rfl⟩
  · exact ⟨31, 5923, prime31, prime5923, rfl⟩
  · exact ⟨3, 5953, prime3, prime5953, rfl⟩
  · exact ⟨5, 5953, prime5, prime5953, rfl⟩
  · exact ⟨7, 5953, prime7, prime5953, rfl⟩

private theorem shard15 (n : ℕ) (hl : 2981 ≤ n) (hu : n ≤ 3012) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨23, 5939, prime23, prime5939, rfl⟩
  · exact ⟨11, 5953, prime11, prime5953, rfl⟩
  · exact ⟨13, 5953, prime13, prime5953, rfl⟩
  · exact ⟨29, 5939, prime29, prime5939, rfl⟩
  · exact ⟨17, 5953, prime17, prime5953, rfl⟩
  · exact ⟨19, 5953, prime19, prime5953, rfl⟩
  · exact ⟨47, 5927, prime47, prime5927, rfl⟩
  · exact ⟨23, 5953, prime23, prime5953, rfl⟩
  · exact ⟨97, 5881, prime97, prime5881, rfl⟩
  · exact ⟨41, 5939, prime41, prime5939, rfl⟩
  · exact ⟨29, 5953, prime29, prime5953, rfl⟩
  · exact ⟨3, 5981, prime3, prime5981, rfl⟩
  · exact ⟨5, 5981, prime5, prime5981, rfl⟩
  · exact ⟨7, 5981, prime7, prime5981, rfl⟩
  · exact ⟨3, 5987, prime3, prime5987, rfl⟩
  · exact ⟨5, 5987, prime5, prime5987, rfl⟩
  · exact ⟨7, 5987, prime7, prime5987, rfl⟩
  · exact ⟨43, 5953, prime43, prime5953, rfl⟩
  · exact ⟨11, 5987, prime11, prime5987, rfl⟩
  · exact ⟨13, 5987, prime13, prime5987, rfl⟩
  · exact ⟨79, 5923, prime79, prime5923, rfl⟩
  · exact ⟨17, 5987, prime17, prime5987, rfl⟩
  · exact ⟨19, 5987, prime19, prime5987, rfl⟩
  · exact ⟨127, 5881, prime127, prime5881, rfl⟩
  · exact ⟨3, 6007, prime3, prime6007, rfl⟩
  · exact ⟨5, 6007, prime5, prime6007, rfl⟩
  · exact ⟨3, 6011, prime3, prime6011, rfl⟩
  · exact ⟨5, 6011, prime5, prime6011, rfl⟩
  · exact ⟨7, 6011, prime7, prime6011, rfl⟩
  · exact ⟨13, 6007, prime13, prime6007, rfl⟩
  · exact ⟨11, 6011, prime11, prime6011, rfl⟩
  · exact ⟨13, 6011, prime13, prime6011, rfl⟩

private theorem shard16 (n : ℕ) (hl : 3013 ≤ n) (hu : n ≤ 3044) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨19, 6007, prime19, prime6007, rfl⟩
  · exact ⟨17, 6011, prime17, prime6011, rfl⟩
  · exact ⟨19, 6011, prime19, prime6011, rfl⟩
  · exact ⟨3, 6029, prime3, prime6029, rfl⟩
  · exact ⟨5, 6029, prime5, prime6029, rfl⟩
  · exact ⟨7, 6029, prime7, prime6029, rfl⟩
  · exact ⟨31, 6007, prime31, prime6007, rfl⟩
  · exact ⟨3, 6037, prime3, prime6037, rfl⟩
  · exact ⟨5, 6037, prime5, prime6037, rfl⟩
  · exact ⟨7, 6037, prime7, prime6037, rfl⟩
  · exact ⟨3, 6043, prime3, prime6043, rfl⟩
  · exact ⟨5, 6043, prime5, prime6043, rfl⟩
  · exact ⟨3, 6047, prime3, prime6047, rfl⟩
  · exact ⟨5, 6047, prime5, prime6047, rfl⟩
  · exact ⟨7, 6047, prime7, prime6047, rfl⟩
  · exact ⟨3, 6053, prime3, prime6053, rfl⟩
  · exact ⟨5, 6053, prime5, prime6053, rfl⟩
  · exact ⟨7, 6053, prime7, prime6053, rfl⟩
  · exact ⟨19, 6043, prime19, prime6043, rfl⟩
  · exact ⟨11, 6053, prime11, prime6053, rfl⟩
  · exact ⟨13, 6053, prime13, prime6053, rfl⟩
  · exact ⟨31, 6037, prime31, prime6037, rfl⟩
  · exact ⟨3, 6067, prime3, prime6067, rfl⟩
  · exact ⟨5, 6067, prime5, prime6067, rfl⟩
  · exact ⟨7, 6067, prime7, prime6067, rfl⟩
  · exact ⟨3, 6073, prime3, prime6073, rfl⟩
  · exact ⟨5, 6073, prime5, prime6073, rfl⟩
  · exact ⟨7, 6073, prime7, prime6073, rfl⟩
  · exact ⟨3, 6079, prime3, prime6079, rfl⟩
  · exact ⟨5, 6079, prime5, prime6079, rfl⟩
  · exact ⟨7, 6079, prime7, prime6079, rfl⟩
  · exact ⟨41, 6047, prime41, prime6047, rfl⟩

private theorem shard17 (n : ℕ) (hl : 3045 ≤ n) (hu : n ≤ 3076) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨11, 6079, prime11, prime6079, rfl⟩
  · exact ⟨3, 6089, prime3, prime6089, rfl⟩
  · exact ⟨3, 6091, prime3, prime6091, rfl⟩
  · exact ⟨5, 6091, prime5, prime6091, rfl⟩
  · exact ⟨7, 6091, prime7, prime6091, rfl⟩
  · exact ⟨11, 6089, prime11, prime6089, rfl⟩
  · exact ⟨11, 6091, prime11, prime6091, rfl⟩
  · exact ⟨3, 6101, prime3, prime6101, rfl⟩
  · exact ⟨5, 6101, prime5, prime6101, rfl⟩
  · exact ⟨7, 6101, prime7, prime6101, rfl⟩
  · exact ⟨19, 6091, prime19, prime6091, rfl⟩
  · exact ⟨11, 6101, prime11, prime6101, rfl⟩
  · exact ⟨13, 6101, prime13, prime6101, rfl⟩
  · exact ⟨3, 6113, prime3, prime6113, rfl⟩
  · exact ⟨5, 6113, prime5, prime6113, rfl⟩
  · exact ⟨7, 6113, prime7, prime6113, rfl⟩
  · exact ⟨31, 6091, prime31, prime6091, rfl⟩
  · exact ⟨3, 6121, prime3, prime6121, rfl⟩
  · exact ⟨5, 6121, prime5, prime6121, rfl⟩
  · exact ⟨7, 6121, prime7, prime6121, rfl⟩
  · exact ⟨17, 6113, prime17, prime6113, rfl⟩
  · exact ⟨11, 6121, prime11, prime6121, rfl⟩
  · exact ⟨3, 6131, prime3, prime6131, rfl⟩
  · exact ⟨3, 6133, prime3, prime6133, rfl⟩
  · exact ⟨5, 6133, prime5, prime6133, rfl⟩
  · exact ⟨7, 6133, prime7, prime6133, rfl⟩
  · exact ⟨11, 6131, prime11, prime6131, rfl⟩
  · exact ⟨11, 6133, prime11, prime6133, rfl⟩
  · exact ⟨3, 6143, prime3, prime6143, rfl⟩
  · exact ⟨5, 6143, prime5, prime6143, rfl⟩
  · exact ⟨7, 6143, prime7, prime6143, rfl⟩
  · exact ⟨19, 6133, prime19, prime6133, rfl⟩

private theorem shard18 (n : ℕ) (hl : 3077 ≤ n) (hu : n ≤ 3108) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 6151, prime3, prime6151, rfl⟩
  · exact ⟨5, 6151, prime5, prime6151, rfl⟩
  · exact ⟨7, 6151, prime7, prime6151, rfl⟩
  · exact ⟨17, 6143, prime17, prime6143, rfl⟩
  · exact ⟨11, 6151, prime11, prime6151, rfl⟩
  · exact ⟨13, 6151, prime13, prime6151, rfl⟩
  · exact ⟨3, 6163, prime3, prime6163, rfl⟩
  · exact ⟨5, 6163, prime5, prime6163, rfl⟩
  · exact ⟨7, 6163, prime7, prime6163, rfl⟩
  · exact ⟨29, 6143, prime29, prime6143, rfl⟩
  · exact ⟨11, 6163, prime11, prime6163, rfl⟩
  · exact ⟨3, 6173, prime3, prime6173, rfl⟩
  · exact ⟨5, 6173, prime5, prime6173, rfl⟩
  · exact ⟨7, 6173, prime7, prime6173, rfl⟩
  · exact ⟨19, 6163, prime19, prime6163, rfl⟩
  · exact ⟨11, 6173, prime11, prime6173, rfl⟩
  · exact ⟨13, 6173, prime13, prime6173, rfl⟩
  · exact ⟨37, 6151, prime37, prime6151, rfl⟩
  · exact ⟨17, 6173, prime17, prime6173, rfl⟩
  · exact ⟨19, 6173, prime19, prime6173, rfl⟩
  · exact ⟨31, 6163, prime31, prime6163, rfl⟩
  · exact ⟨23, 6173, prime23, prime6173, rfl⟩
  · exact ⟨47, 6151, prime47, prime6151, rfl⟩
  · exact ⟨3, 6197, prime3, prime6197, rfl⟩
  · exact ⟨3, 6199, prime3, prime6199, rfl⟩
  · exact ⟨5, 6199, prime5, prime6199, rfl⟩
  · exact ⟨3, 6203, prime3, prime6203, rfl⟩
  · exact ⟨5, 6203, prime5, prime6203, rfl⟩
  · exact ⟨7, 6203, prime7, prime6203, rfl⟩
  · exact ⟨13, 6199, prime13, prime6199, rfl⟩
  · exact ⟨3, 6211, prime3, prime6211, rfl⟩
  · exact ⟨5, 6211, prime5, prime6211, rfl⟩

private theorem shard19 (n : ℕ) (hl : 3109 ≤ n) (hu : n ≤ 3140) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨7, 6211, prime7, prime6211, rfl⟩
  · exact ⟨3, 6217, prime3, prime6217, rfl⟩
  · exact ⟨5, 6217, prime5, prime6217, rfl⟩
  · exact ⟨3, 6221, prime3, prime6221, rfl⟩
  · exact ⟨5, 6221, prime5, prime6221, rfl⟩
  · exact ⟨7, 6221, prime7, prime6221, rfl⟩
  · exact ⟨13, 6217, prime13, prime6217, rfl⟩
  · exact ⟨3, 6229, prime3, prime6229, rfl⟩
  · exact ⟨5, 6229, prime5, prime6229, rfl⟩
  · exact ⟨7, 6229, prime7, prime6229, rfl⟩
  · exact ⟨17, 6221, prime17, prime6221, rfl⟩
  · exact ⟨11, 6229, prime11, prime6229, rfl⟩
  · exact ⟨13, 6229, prime13, prime6229, rfl⟩
  · exact ⟨23, 6221, prime23, prime6221, rfl⟩
  · exact ⟨17, 6229, prime17, prime6229, rfl⟩
  · exact ⟨19, 6229, prime19, prime6229, rfl⟩
  · exact ⟨3, 6247, prime3, prime6247, rfl⟩
  · exact ⟨5, 6247, prime5, prime6247, rfl⟩
  · exact ⟨7, 6247, prime7, prime6247, rfl⟩
  · exact ⟨53, 6203, prime53, prime6203, rfl⟩
  · exact ⟨11, 6247, prime11, prime6247, rfl⟩
  · exact ⟨3, 6257, prime3, prime6257, rfl⟩
  · exact ⟨5, 6257, prime5, prime6257, rfl⟩
  · exact ⟨7, 6257, prime7, prime6257, rfl⟩
  · exact ⟨3, 6263, prime3, prime6263, rfl⟩
  · exact ⟨5, 6263, prime5, prime6263, rfl⟩
  · exact ⟨7, 6263, prime7, prime6263, rfl⟩
  · exact ⟨3, 6269, prime3, prime6269, rfl⟩
  · exact ⟨3, 6271, prime3, prime6271, rfl⟩
  · exact ⟨5, 6271, prime5, prime6271, rfl⟩
  · exact ⟨7, 6271, prime7, prime6271, rfl⟩
  · exact ⟨3, 6277, prime3, prime6277, rfl⟩

private theorem shard20 (n : ℕ) (hl : 3141 ≤ n) (hu : n ≤ 3172) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 6277, prime5, prime6277, rfl⟩
  · exact ⟨7, 6277, prime7, prime6277, rfl⟩
  · exact ⟨17, 6269, prime17, prime6269, rfl⟩
  · exact ⟨11, 6277, prime11, prime6277, rfl⟩
  · exact ⟨3, 6287, prime3, prime6287, rfl⟩
  · exact ⟨5, 6287, prime5, prime6287, rfl⟩
  · exact ⟨7, 6287, prime7, prime6287, rfl⟩
  · exact ⟨19, 6277, prime19, prime6277, rfl⟩
  · exact ⟨11, 6287, prime11, prime6287, rfl⟩
  · exact ⟨13, 6287, prime13, prime6287, rfl⟩
  · exact ⟨3, 6299, prime3, prime6299, rfl⟩
  · exact ⟨3, 6301, prime3, prime6301, rfl⟩
  · exact ⟨5, 6301, prime5, prime6301, rfl⟩
  · exact ⟨7, 6301, prime7, prime6301, rfl⟩
  · exact ⟨11, 6299, prime11, prime6299, rfl⟩
  · exact ⟨11, 6301, prime11, prime6301, rfl⟩
  · exact ⟨3, 6311, prime3, prime6311, rfl⟩
  · exact ⟨5, 6311, prime5, prime6311, rfl⟩
  · exact ⟨7, 6311, prime7, prime6311, rfl⟩
  · exact ⟨3, 6317, prime3, prime6317, rfl⟩
  · exact ⟨5, 6317, prime5, prime6317, rfl⟩
  · exact ⟨7, 6317, prime7, prime6317, rfl⟩
  · exact ⟨3, 6323, prime3, prime6323, rfl⟩
  · exact ⟨5, 6323, prime5, prime6323, rfl⟩
  · exact ⟨7, 6323, prime7, prime6323, rfl⟩
  · exact ⟨3, 6329, prime3, prime6329, rfl⟩
  · exact ⟨5, 6329, prime5, prime6329, rfl⟩
  · exact ⟨7, 6329, prime7, prime6329, rfl⟩
  · exact ⟨37, 6301, prime37, prime6301, rfl⟩
  · exact ⟨3, 6337, prime3, prime6337, rfl⟩
  · exact ⟨5, 6337, prime5, prime6337, rfl⟩
  · exact ⟨7, 6337, prime7, prime6337, rfl⟩

private theorem shard21 (n : ℕ) (hl : 3173 ≤ n) (hu : n ≤ 3204) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 6343, prime3, prime6343, rfl⟩
  · exact ⟨5, 6343, prime5, prime6343, rfl⟩
  · exact ⟨7, 6343, prime7, prime6343, rfl⟩
  · exact ⟨23, 6329, prime23, prime6329, rfl⟩
  · exact ⟨11, 6343, prime11, prime6343, rfl⟩
  · exact ⟨3, 6353, prime3, prime6353, rfl⟩
  · exact ⟨5, 6353, prime5, prime6353, rfl⟩
  · exact ⟨7, 6353, prime7, prime6353, rfl⟩
  · exact ⟨3, 6359, prime3, prime6359, rfl⟩
  · exact ⟨3, 6361, prime3, prime6361, rfl⟩
  · exact ⟨5, 6361, prime5, prime6361, rfl⟩
  · exact ⟨7, 6361, prime7, prime6361, rfl⟩
  · exact ⟨3, 6367, prime3, prime6367, rfl⟩
  · exact ⟨5, 6367, prime5, prime6367, rfl⟩
  · exact ⟨7, 6367, prime7, prime6367, rfl⟩
  · exact ⟨3, 6373, prime3, prime6373, rfl⟩
  · exact ⟨5, 6373, prime5, prime6373, rfl⟩
  · exact ⟨7, 6373, prime7, prime6373, rfl⟩
  · exact ⟨3, 6379, prime3, prime6379, rfl⟩
  · exact ⟨5, 6379, prime5, prime6379, rfl⟩
  · exact ⟨7, 6379, prime7, prime6379, rfl⟩
  · exact ⟨29, 6359, prime29, prime6359, rfl⟩
  · exact ⟨11, 6379, prime11, prime6379, rfl⟩
  · exact ⟨3, 6389, prime3, prime6389, rfl⟩
  · exact ⟨5, 6389, prime5, prime6389, rfl⟩
  · exact ⟨7, 6389, prime7, prime6389, rfl⟩
  · exact ⟨19, 6379, prime19, prime6379, rfl⟩
  · exact ⟨3, 6397, prime3, prime6397, rfl⟩
  · exact ⟨5, 6397, prime5, prime6397, rfl⟩
  · exact ⟨7, 6397, prime7, prime6397, rfl⟩
  · exact ⟨17, 6389, prime17, prime6389, rfl⟩
  · exact ⟨11, 6397, prime11, prime6397, rfl⟩

private theorem shard22 (n : ℕ) (hl : 3205 ≤ n) (hu : n ≤ 3236) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨13, 6397, prime13, prime6397, rfl⟩
  · exact ⟨23, 6389, prime23, prime6389, rfl⟩
  · exact ⟨17, 6397, prime17, prime6397, rfl⟩
  · exact ⟨19, 6397, prime19, prime6397, rfl⟩
  · exact ⟨29, 6389, prime29, prime6389, rfl⟩
  · exact ⟨23, 6397, prime23, prime6397, rfl⟩
  · exact ⟨43, 6379, prime43, prime6379, rfl⟩
  · exact ⟨3, 6421, prime3, prime6421, rfl⟩
  · exact ⟨5, 6421, prime5, prime6421, rfl⟩
  · exact ⟨7, 6421, prime7, prime6421, rfl⟩
  · exact ⟨3, 6427, prime3, prime6427, rfl⟩
  · exact ⟨5, 6427, prime5, prime6427, rfl⟩
  · exact ⟨7, 6427, prime7, prime6427, rfl⟩
  · exact ⟨47, 6389, prime47, prime6389, rfl⟩
  · exact ⟨11, 6427, prime11, prime6427, rfl⟩
  · exact ⟨13, 6427, prime13, prime6427, rfl⟩
  · exact ⟨53, 6389, prime53, prime6389, rfl⟩
  · exact ⟨17, 6427, prime17, prime6427, rfl⟩
  · exact ⟨19, 6427, prime19, prime6427, rfl⟩
  · exact ⟨59, 6389, prime59, prime6389, rfl⟩
  · exact ⟨23, 6427, prime23, prime6427, rfl⟩
  · exact ⟨3, 6449, prime3, prime6449, rfl⟩
  · exact ⟨3, 6451, prime3, prime6451, rfl⟩
  · exact ⟨5, 6451, prime5, prime6451, rfl⟩
  · exact ⟨7, 6451, prime7, prime6451, rfl⟩
  · exact ⟨11, 6449, prime11, prime6449, rfl⟩
  · exact ⟨11, 6451, prime11, prime6451, rfl⟩
  · exact ⟨13, 6451, prime13, prime6451, rfl⟩
  · exact ⟨17, 6449, prime17, prime6449, rfl⟩
  · exact ⟨17, 6451, prime17, prime6451, rfl⟩
  · exact ⟨19, 6451, prime19, prime6451, rfl⟩
  · exact ⟨3, 6469, prime3, prime6469, rfl⟩

private theorem shard23 (n : ℕ) (hl : 3237 ≤ n) (hu : n ≤ 3268) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 6469, prime5, prime6469, rfl⟩
  · exact ⟨3, 6473, prime3, prime6473, rfl⟩
  · exact ⟨5, 6473, prime5, prime6473, rfl⟩
  · exact ⟨7, 6473, prime7, prime6473, rfl⟩
  · exact ⟨13, 6469, prime13, prime6469, rfl⟩
  · exact ⟨3, 6481, prime3, prime6481, rfl⟩
  · exact ⟨5, 6481, prime5, prime6481, rfl⟩
  · exact ⟨7, 6481, prime7, prime6481, rfl⟩
  · exact ⟨17, 6473, prime17, prime6473, rfl⟩
  · exact ⟨11, 6481, prime11, prime6481, rfl⟩
  · exact ⟨3, 6491, prime3, prime6491, rfl⟩
  · exact ⟨5, 6491, prime5, prime6491, rfl⟩
  · exact ⟨7, 6491, prime7, prime6491, rfl⟩
  · exact ⟨19, 6481, prime19, prime6481, rfl⟩
  · exact ⟨11, 6491, prime11, prime6491, rfl⟩
  · exact ⟨13, 6491, prime13, prime6491, rfl⟩
  · exact ⟨37, 6469, prime37, prime6469, rfl⟩
  · exact ⟨17, 6491, prime17, prime6491, rfl⟩
  · exact ⟨19, 6491, prime19, prime6491, rfl⟩
  · exact ⟨31, 6481, prime31, prime6481, rfl⟩
  · exact ⟨23, 6491, prime23, prime6491, rfl⟩
  · exact ⟨43, 6473, prime43, prime6473, rfl⟩
  · exact ⟨37, 6481, prime37, prime6481, rfl⟩
  · exact ⟨29, 6491, prime29, prime6491, rfl⟩
  · exact ⟨31, 6491, prime31, prime6491, rfl⟩
  · exact ⟨3, 6521, prime3, prime6521, rfl⟩
  · exact ⟨5, 6521, prime5, prime6521, rfl⟩
  · exact ⟨7, 6521, prime7, prime6521, rfl⟩
  · exact ⟨61, 6469, prime61, prime6469, rfl⟩
  · exact ⟨3, 6529, prime3, prime6529, rfl⟩
  · exact ⟨5, 6529, prime5, prime6529, rfl⟩
  · exact ⟨7, 6529, prime7, prime6529, rfl⟩

private theorem shard24 (n : ℕ) (hl : 3269 ≤ n) (hu : n ≤ 3300) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨17, 6521, prime17, prime6521, rfl⟩
  · exact ⟨11, 6529, prime11, prime6529, rfl⟩
  · exact ⟨13, 6529, prime13, prime6529, rfl⟩
  · exact ⟨23, 6521, prime23, prime6521, rfl⟩
  · exact ⟨17, 6529, prime17, prime6529, rfl⟩
  · exact ⟨19, 6529, prime19, prime6529, rfl⟩
  · exact ⟨3, 6547, prime3, prime6547, rfl⟩
  · exact ⟨5, 6547, prime5, prime6547, rfl⟩
  · exact ⟨3, 6551, prime3, prime6551, rfl⟩
  · exact ⟨3, 6553, prime3, prime6553, rfl⟩
  · exact ⟨5, 6553, prime5, prime6553, rfl⟩
  · exact ⟨7, 6553, prime7, prime6553, rfl⟩
  · exact ⟨11, 6551, prime11, prime6551, rfl⟩
  · exact ⟨11, 6553, prime11, prime6553, rfl⟩
  · exact ⟨3, 6563, prime3, prime6563, rfl⟩
  · exact ⟨5, 6563, prime5, prime6563, rfl⟩
  · exact ⟨7, 6563, prime7, prime6563, rfl⟩
  · exact ⟨3, 6569, prime3, prime6569, rfl⟩
  · exact ⟨3, 6571, prime3, prime6571, rfl⟩
  · exact ⟨5, 6571, prime5, prime6571, rfl⟩
  · exact ⟨7, 6571, prime7, prime6571, rfl⟩
  · exact ⟨3, 6577, prime3, prime6577, rfl⟩
  · exact ⟨5, 6577, prime5, prime6577, rfl⟩
  · exact ⟨3, 6581, prime3, prime6581, rfl⟩
  · exact ⟨5, 6581, prime5, prime6581, rfl⟩
  · exact ⟨7, 6581, prime7, prime6581, rfl⟩
  · exact ⟨13, 6577, prime13, prime6577, rfl⟩
  · exact ⟨11, 6581, prime11, prime6581, rfl⟩
  · exact ⟨13, 6581, prime13, prime6581, rfl⟩
  · exact ⟨19, 6577, prime19, prime6577, rfl⟩
  · exact ⟨17, 6581, prime17, prime6581, rfl⟩
  · exact ⟨19, 6581, prime19, prime6581, rfl⟩

private theorem shard25 (n : ℕ) (hl : 3301 ≤ n) (hu : n ≤ 3332) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 6599, prime3, prime6599, rfl⟩
  · exact ⟨5, 6599, prime5, prime6599, rfl⟩
  · exact ⟨7, 6599, prime7, prime6599, rfl⟩
  · exact ⟨31, 6577, prime31, prime6577, rfl⟩
  · exact ⟨3, 6607, prime3, prime6607, rfl⟩
  · exact ⟨5, 6607, prime5, prime6607, rfl⟩
  · exact ⟨7, 6607, prime7, prime6607, rfl⟩
  · exact ⟨17, 6599, prime17, prime6599, rfl⟩
  · exact ⟨11, 6607, prime11, prime6607, rfl⟩
  · exact ⟨13, 6607, prime13, prime6607, rfl⟩
  · exact ⟨3, 6619, prime3, prime6619, rfl⟩
  · exact ⟨5, 6619, prime5, prime6619, rfl⟩
  · exact ⟨7, 6619, prime7, prime6619, rfl⟩
  · exact ⟨29, 6599, prime29, prime6599, rfl⟩
  · exact ⟨11, 6619, prime11, prime6619, rfl⟩
  · exact ⟨13, 6619, prime13, prime6619, rfl⟩
  · exact ⟨53, 6581, prime53, prime6581, rfl⟩
  · exact ⟨17, 6619, prime17, prime6619, rfl⟩
  · exact ⟨19, 6619, prime19, prime6619, rfl⟩
  · exact ⟨3, 6637, prime3, prime6637, rfl⟩
  · exact ⟨5, 6637, prime5, prime6637, rfl⟩
  · exact ⟨7, 6637, prime7, prime6637, rfl⟩
  · exact ⟨47, 6599, prime47, prime6599, rfl⟩
  · exact ⟨11, 6637, prime11, prime6637, rfl⟩
  · exact ⟨13, 6637, prime13, prime6637, rfl⟩
  · exact ⟨53, 6599, prime53, prime6599, rfl⟩
  · exact ⟨17, 6637, prime17, prime6637, rfl⟩
  · exact ⟨3, 6653, prime3, prime6653, rfl⟩
  · exact ⟨5, 6653, prime5, prime6653, rfl⟩
  · exact ⟨7, 6653, prime7, prime6653, rfl⟩
  · exact ⟨3, 6659, prime3, prime6659, rfl⟩
  · exact ⟨3, 6661, prime3, prime6661, rfl⟩

private theorem shard26 (n : ℕ) (hl : 3333 ≤ n) (hu : n ≤ 3364) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 6661, prime5, prime6661, rfl⟩
  · exact ⟨7, 6661, prime7, prime6661, rfl⟩
  · exact ⟨11, 6659, prime11, prime6659, rfl⟩
  · exact ⟨11, 6661, prime11, prime6661, rfl⟩
  · exact ⟨13, 6661, prime13, prime6661, rfl⟩
  · exact ⟨3, 6673, prime3, prime6673, rfl⟩
  · exact ⟨5, 6673, prime5, prime6673, rfl⟩
  · exact ⟨7, 6673, prime7, prime6673, rfl⟩
  · exact ⟨3, 6679, prime3, prime6679, rfl⟩
  · exact ⟨5, 6679, prime5, prime6679, rfl⟩
  · exact ⟨7, 6679, prime7, prime6679, rfl⟩
  · exact ⟨29, 6659, prime29, prime6659, rfl⟩
  · exact ⟨11, 6679, prime11, prime6679, rfl⟩
  · exact ⟨3, 6689, prime3, prime6689, rfl⟩
  · exact ⟨3, 6691, prime3, prime6691, rfl⟩
  · exact ⟨5, 6691, prime5, prime6691, rfl⟩
  · exact ⟨7, 6691, prime7, prime6691, rfl⟩
  · exact ⟨11, 6689, prime11, prime6689, rfl⟩
  · exact ⟨11, 6691, prime11, prime6691, rfl⟩
  · exact ⟨3, 6701, prime3, prime6701, rfl⟩
  · exact ⟨3, 6703, prime3, prime6703, rfl⟩
  · exact ⟨5, 6703, prime5, prime6703, rfl⟩
  · exact ⟨7, 6703, prime7, prime6703, rfl⟩
  · exact ⟨3, 6709, prime3, prime6709, rfl⟩
  · exact ⟨5, 6709, prime5, prime6709, rfl⟩
  · exact ⟨7, 6709, prime7, prime6709, rfl⟩
  · exact ⟨17, 6701, prime17, prime6701, rfl⟩
  · exact ⟨11, 6709, prime11, prime6709, rfl⟩
  · exact ⟨3, 6719, prime3, prime6719, rfl⟩
  · exact ⟨5, 6719, prime5, prime6719, rfl⟩
  · exact ⟨7, 6719, prime7, prime6719, rfl⟩
  · exact ⟨19, 6709, prime19, prime6709, rfl⟩

private theorem shard27 (n : ℕ) (hl : 3365 ≤ n) (hu : n ≤ 3396) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨11, 6719, prime11, prime6719, rfl⟩
  · exact ⟨13, 6719, prime13, prime6719, rfl⟩
  · exact ⟨31, 6703, prime31, prime6703, rfl⟩
  · exact ⟨3, 6733, prime3, prime6733, rfl⟩
  · exact ⟨5, 6733, prime5, prime6733, rfl⟩
  · exact ⟨3, 6737, prime3, prime6737, rfl⟩
  · exact ⟨5, 6737, prime5, prime6737, rfl⟩
  · exact ⟨7, 6737, prime7, prime6737, rfl⟩
  · exact ⟨13, 6733, prime13, prime6733, rfl⟩
  · exact ⟨11, 6737, prime11, prime6737, rfl⟩
  · exact ⟨13, 6737, prime13, prime6737, rfl⟩
  · exact ⟨19, 6733, prime19, prime6733, rfl⟩
  · exact ⟨17, 6737, prime17, prime6737, rfl⟩
  · exact ⟨19, 6737, prime19, prime6737, rfl⟩
  · exact ⟨67, 6691, prime67, prime6691, rfl⟩
  · exact ⟨23, 6737, prime23, prime6737, rfl⟩
  · exact ⟨29, 6733, prime29, prime6733, rfl⟩
  · exact ⟨3, 6761, prime3, prime6761, rfl⟩
  · exact ⟨3, 6763, prime3, prime6763, rfl⟩
  · exact ⟨5, 6763, prime5, prime6763, rfl⟩
  · exact ⟨7, 6763, prime7, prime6763, rfl⟩
  · exact ⟨11, 6761, prime11, prime6761, rfl⟩
  · exact ⟨11, 6763, prime11, prime6763, rfl⟩
  · exact ⟨13, 6763, prime13, prime6763, rfl⟩
  · exact ⟨17, 6761, prime17, prime6761, rfl⟩
  · exact ⟨17, 6763, prime17, prime6763, rfl⟩
  · exact ⟨3, 6779, prime3, prime6779, rfl⟩
  · exact ⟨3, 6781, prime3, prime6781, rfl⟩
  · exact ⟨5, 6781, prime5, prime6781, rfl⟩
  · exact ⟨7, 6781, prime7, prime6781, rfl⟩
  · exact ⟨11, 6779, prime11, prime6779, rfl⟩
  · exact ⟨11, 6781, prime11, prime6781, rfl⟩

private theorem shard28 (n : ℕ) (hl : 3397 ≤ n) (hu : n ≤ 3428) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 6791, prime3, prime6791, rfl⟩
  · exact ⟨3, 6793, prime3, prime6793, rfl⟩
  · exact ⟨5, 6793, prime5, prime6793, rfl⟩
  · exact ⟨7, 6793, prime7, prime6793, rfl⟩
  · exact ⟨11, 6791, prime11, prime6791, rfl⟩
  · exact ⟨11, 6793, prime11, prime6793, rfl⟩
  · exact ⟨3, 6803, prime3, prime6803, rfl⟩
  · exact ⟨5, 6803, prime5, prime6803, rfl⟩
  · exact ⟨7, 6803, prime7, prime6803, rfl⟩
  · exact ⟨19, 6793, prime19, prime6793, rfl⟩
  · exact ⟨11, 6803, prime11, prime6803, rfl⟩
  · exact ⟨13, 6803, prime13, prime6803, rfl⟩
  · exact ⟨37, 6781, prime37, prime6781, rfl⟩
  · exact ⟨17, 6803, prime17, prime6803, rfl⟩
  · exact ⟨19, 6803, prime19, prime6803, rfl⟩
  · exact ⟨31, 6793, prime31, prime6793, rfl⟩
  · exact ⟨3, 6823, prime3, prime6823, rfl⟩
  · exact ⟨5, 6823, prime5, prime6823, rfl⟩
  · exact ⟨3, 6827, prime3, prime6827, rfl⟩
  · exact ⟨3, 6829, prime3, prime6829, rfl⟩
  · exact ⟨5, 6829, prime5, prime6829, rfl⟩
  · exact ⟨3, 6833, prime3, prime6833, rfl⟩
  · exact ⟨5, 6833, prime5, prime6833, rfl⟩
  · exact ⟨7, 6833, prime7, prime6833, rfl⟩
  · exact ⟨13, 6829, prime13, prime6829, rfl⟩
  · exact ⟨3, 6841, prime3, prime6841, rfl⟩
  · exact ⟨5, 6841, prime5, prime6841, rfl⟩
  · exact ⟨7, 6841, prime7, prime6841, rfl⟩
  · exact ⟨17, 6833, prime17, prime6833, rfl⟩
  · exact ⟨11, 6841, prime11, prime6841, rfl⟩
  · exact ⟨13, 6841, prime13, prime6841, rfl⟩
  · exact ⟨23, 6833, prime23, prime6833, rfl⟩

private theorem shard29 (n : ℕ) (hl : 3429 ≤ n) (hu : n ≤ 3460) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨17, 6841, prime17, prime6841, rfl⟩
  · exact ⟨3, 6857, prime3, prime6857, rfl⟩
  · exact ⟨5, 6857, prime5, prime6857, rfl⟩
  · exact ⟨7, 6857, prime7, prime6857, rfl⟩
  · exact ⟨3, 6863, prime3, prime6863, rfl⟩
  · exact ⟨5, 6863, prime5, prime6863, rfl⟩
  · exact ⟨7, 6863, prime7, prime6863, rfl⟩
  · exact ⟨3, 6869, prime3, prime6869, rfl⟩
  · exact ⟨3, 6871, prime3, prime6871, rfl⟩
  · exact ⟨5, 6871, prime5, prime6871, rfl⟩
  · exact ⟨7, 6871, prime7, prime6871, rfl⟩
  · exact ⟨11, 6869, prime11, prime6869, rfl⟩
  · exact ⟨11, 6871, prime11, prime6871, rfl⟩
  · exact ⟨13, 6871, prime13, prime6871, rfl⟩
  · exact ⟨3, 6883, prime3, prime6883, rfl⟩
  · exact ⟨5, 6883, prime5, prime6883, rfl⟩
  · exact ⟨7, 6883, prime7, prime6883, rfl⟩
  · exact ⟨23, 6869, prime23, prime6869, rfl⟩
  · exact ⟨11, 6883, prime11, prime6883, rfl⟩
  · exact ⟨13, 6883, prime13, prime6883, rfl⟩
  · exact ⟨29, 6869, prime29, prime6869, rfl⟩
  · exact ⟨17, 6883, prime17, prime6883, rfl⟩
  · exact ⟨3, 6899, prime3, prime6899, rfl⟩
  · exact ⟨5, 6899, prime5, prime6899, rfl⟩
  · exact ⟨7, 6899, prime7, prime6899, rfl⟩
  · exact ⟨37, 6871, prime37, prime6871, rfl⟩
  · exact ⟨3, 6907, prime3, prime6907, rfl⟩
  · exact ⟨5, 6907, prime5, prime6907, rfl⟩
  · exact ⟨3, 6911, prime3, prime6911, rfl⟩
  · exact ⟨5, 6911, prime5, prime6911, rfl⟩
  · exact ⟨7, 6911, prime7, prime6911, rfl⟩
  · exact ⟨3, 6917, prime3, prime6917, rfl⟩

private theorem shard30 (n : ℕ) (hl : 3461 ≤ n) (hu : n ≤ 3492) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 6917, prime5, prime6917, rfl⟩
  · exact ⟨7, 6917, prime7, prime6917, rfl⟩
  · exact ⟨19, 6907, prime19, prime6907, rfl⟩
  · exact ⟨11, 6917, prime11, prime6917, rfl⟩
  · exact ⟨13, 6917, prime13, prime6917, rfl⟩
  · exact ⟨61, 6871, prime61, prime6871, rfl⟩
  · exact ⟨17, 6917, prime17, prime6917, rfl⟩
  · exact ⟨19, 6917, prime19, prime6917, rfl⟩
  · exact ⟨31, 6907, prime31, prime6907, rfl⟩
  · exact ⟨23, 6917, prime23, prime6917, rfl⟩
  · exact ⟨31, 6911, prime31, prime6911, rfl⟩
  · exact ⟨37, 6907, prime37, prime6907, rfl⟩
  · exact ⟨29, 6917, prime29, prime6917, rfl⟩
  · exact ⟨31, 6917, prime31, prime6917, rfl⟩
  · exact ⟨3, 6947, prime3, prime6947, rfl⟩
  · exact ⟨3, 6949, prime3, prime6949, rfl⟩
  · exact ⟨5, 6949, prime5, prime6949, rfl⟩
  · exact ⟨7, 6949, prime7, prime6949, rfl⟩
  · exact ⟨11, 6947, prime11, prime6947, rfl⟩
  · exact ⟨11, 6949, prime11, prime6949, rfl⟩
  · exact ⟨3, 6959, prime3, prime6959, rfl⟩
  · exact ⟨3, 6961, prime3, prime6961, rfl⟩
  · exact ⟨5, 6961, prime5, prime6961, rfl⟩
  · exact ⟨7, 6961, prime7, prime6961, rfl⟩
  · exact ⟨3, 6967, prime3, prime6967, rfl⟩
  · exact ⟨5, 6967, prime5, prime6967, rfl⟩
  · exact ⟨3, 6971, prime3, prime6971, rfl⟩
  · exact ⟨5, 6971, prime5, prime6971, rfl⟩
  · exact ⟨7, 6971, prime7, prime6971, rfl⟩
  · exact ⟨3, 6977, prime3, prime6977, rfl⟩
  · exact ⟨5, 6977, prime5, prime6977, rfl⟩
  · exact ⟨7, 6977, prime7, prime6977, rfl⟩

private theorem shard31 (n : ℕ) (hl : 3493 ≤ n) (hu : n ≤ 3524) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 6983, prime3, prime6983, rfl⟩
  · exact ⟨5, 6983, prime5, prime6983, rfl⟩
  · exact ⟨7, 6983, prime7, prime6983, rfl⟩
  · exact ⟨31, 6961, prime31, prime6961, rfl⟩
  · exact ⟨3, 6991, prime3, prime6991, rfl⟩
  · exact ⟨5, 6991, prime5, prime6991, rfl⟩
  · exact ⟨7, 6991, prime7, prime6991, rfl⟩
  · exact ⟨3, 6997, prime3, prime6997, rfl⟩
  · exact ⟨5, 6997, prime5, prime6997, rfl⟩
  · exact ⟨3, 7001, prime3, prime7001, rfl⟩
  · exact ⟨5, 7001, prime5, prime7001, rfl⟩
  · exact ⟨7, 7001, prime7, prime7001, rfl⟩
  · exact ⟨13, 6997, prime13, prime6997, rfl⟩
  · exact ⟨11, 7001, prime11, prime7001, rfl⟩
  · exact ⟨13, 7001, prime13, prime7001, rfl⟩
  · exact ⟨3, 7013, prime3, prime7013, rfl⟩
  · exact ⟨5, 7013, prime5, prime7013, rfl⟩
  · exact ⟨7, 7013, prime7, prime7013, rfl⟩
  · exact ⟨3, 7019, prime3, prime7019, rfl⟩
  · exact ⟨5, 7019, prime5, prime7019, rfl⟩
  · exact ⟨7, 7019, prime7, prime7019, rfl⟩
  · exact ⟨31, 6997, prime31, prime6997, rfl⟩
  · exact ⟨3, 7027, prime3, prime7027, rfl⟩
  · exact ⟨5, 7027, prime5, prime7027, rfl⟩
  · exact ⟨7, 7027, prime7, prime7027, rfl⟩
  · exact ⟨17, 7019, prime17, prime7019, rfl⟩
  · exact ⟨11, 7027, prime11, prime7027, rfl⟩
  · exact ⟨13, 7027, prime13, prime7027, rfl⟩
  · exact ⟨3, 7039, prime3, prime7039, rfl⟩
  · exact ⟨5, 7039, prime5, prime7039, rfl⟩
  · exact ⟨3, 7043, prime3, prime7043, rfl⟩
  · exact ⟨5, 7043, prime5, prime7043, rfl⟩

private theorem shard32 (n : ℕ) (hl : 3525 ≤ n) (hu : n ≤ 3556) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨7, 7043, prime7, prime7043, rfl⟩
  · exact ⟨13, 7039, prime13, prime7039, rfl⟩
  · exact ⟨11, 7043, prime11, prime7043, rfl⟩
  · exact ⟨13, 7043, prime13, prime7043, rfl⟩
  · exact ⟨19, 7039, prime19, prime7039, rfl⟩
  · exact ⟨3, 7057, prime3, prime7057, rfl⟩
  · exact ⟨5, 7057, prime5, prime7057, rfl⟩
  · exact ⟨7, 7057, prime7, prime7057, rfl⟩
  · exact ⟨23, 7043, prime23, prime7043, rfl⟩
  · exact ⟨11, 7057, prime11, prime7057, rfl⟩
  · exact ⟨13, 7057, prime13, prime7057, rfl⟩
  · exact ⟨3, 7069, prime3, prime7069, rfl⟩
  · exact ⟨5, 7069, prime5, prime7069, rfl⟩
  · exact ⟨7, 7069, prime7, prime7069, rfl⟩
  · exact ⟨59, 7019, prime59, prime7019, rfl⟩
  · exact ⟨11, 7069, prime11, prime7069, rfl⟩
  · exact ⟨3, 7079, prime3, prime7079, rfl⟩
  · exact ⟨5, 7079, prime5, prime7079, rfl⟩
  · exact ⟨7, 7079, prime7, prime7079, rfl⟩
  · exact ⟨19, 7069, prime19, prime7069, rfl⟩
  · exact ⟨11, 7079, prime11, prime7079, rfl⟩
  · exact ⟨13, 7079, prime13, prime7079, rfl⟩
  · exact ⟨37, 7057, prime37, prime7057, rfl⟩
  · exact ⟨17, 7079, prime17, prime7079, rfl⟩
  · exact ⟨19, 7079, prime19, prime7079, rfl⟩
  · exact ⟨31, 7069, prime31, prime7069, rfl⟩
  · exact ⟨23, 7079, prime23, prime7079, rfl⟩
  · exact ⟨47, 7057, prime47, prime7057, rfl⟩
  · exact ⟨3, 7103, prime3, prime7103, rfl⟩
  · exact ⟨5, 7103, prime5, prime7103, rfl⟩
  · exact ⟨7, 7103, prime7, prime7103, rfl⟩
  · exact ⟨3, 7109, prime3, prime7109, rfl⟩

private theorem shard33 (n : ℕ) (hl : 3557 ≤ n) (hu : n ≤ 3588) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 7109, prime5, prime7109, rfl⟩
  · exact ⟨7, 7109, prime7, prime7109, rfl⟩
  · exact ⟨61, 7057, prime61, prime7057, rfl⟩
  · exact ⟨11, 7109, prime11, prime7109, rfl⟩
  · exact ⟨13, 7109, prime13, prime7109, rfl⟩
  · exact ⟨3, 7121, prime3, prime7121, rfl⟩
  · exact ⟨5, 7121, prime5, prime7121, rfl⟩
  · exact ⟨7, 7121, prime7, prime7121, rfl⟩
  · exact ⟨3, 7127, prime3, prime7127, rfl⟩
  · exact ⟨3, 7129, prime3, prime7129, rfl⟩
  · exact ⟨5, 7129, prime5, prime7129, rfl⟩
  · exact ⟨7, 7129, prime7, prime7129, rfl⟩
  · exact ⟨11, 7127, prime11, prime7127, rfl⟩
  · exact ⟨11, 7129, prime11, prime7129, rfl⟩
  · exact ⟨13, 7129, prime13, prime7129, rfl⟩
  · exact ⟨17, 7127, prime17, prime7127, rfl⟩
  · exact ⟨17, 7129, prime17, prime7129, rfl⟩
  · exact ⟨19, 7129, prime19, prime7129, rfl⟩
  · exact ⟨23, 7127, prime23, prime7127, rfl⟩
  · exact ⟨23, 7129, prime23, prime7129, rfl⟩
  · exact ⟨3, 7151, prime3, prime7151, rfl⟩
  · exact ⟨5, 7151, prime5, prime7151, rfl⟩
  · exact ⟨7, 7151, prime7, prime7151, rfl⟩
  · exact ⟨31, 7129, prime31, prime7129, rfl⟩
  · exact ⟨3, 7159, prime3, prime7159, rfl⟩
  · exact ⟨5, 7159, prime5, prime7159, rfl⟩
  · exact ⟨7, 7159, prime7, prime7159, rfl⟩
  · exact ⟨17, 7151, prime17, prime7151, rfl⟩
  · exact ⟨11, 7159, prime11, prime7159, rfl⟩
  · exact ⟨13, 7159, prime13, prime7159, rfl⟩
  · exact ⟨23, 7151, prime23, prime7151, rfl⟩
  · exact ⟨17, 7159, prime17, prime7159, rfl⟩

private theorem shard34 (n : ℕ) (hl : 3589 ≤ n) (hu : n ≤ 3620) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨19, 7159, prime19, prime7159, rfl⟩
  · exact ⟨3, 7177, prime3, prime7177, rfl⟩
  · exact ⟨5, 7177, prime5, prime7177, rfl⟩
  · exact ⟨7, 7177, prime7, prime7177, rfl⟩
  · exact ⟨59, 7127, prime59, prime7127, rfl⟩
  · exact ⟨11, 7177, prime11, prime7177, rfl⟩
  · exact ⟨3, 7187, prime3, prime7187, rfl⟩
  · exact ⟨5, 7187, prime5, prime7187, rfl⟩
  · exact ⟨7, 7187, prime7, prime7187, rfl⟩
  · exact ⟨3, 7193, prime3, prime7193, rfl⟩
  · exact ⟨5, 7193, prime5, prime7193, rfl⟩
  · exact ⟨7, 7193, prime7, prime7193, rfl⟩
  · exact ⟨43, 7159, prime43, prime7159, rfl⟩
  · exact ⟨11, 7193, prime11, prime7193, rfl⟩
  · exact ⟨13, 7193, prime13, prime7193, rfl⟩
  · exact ⟨31, 7177, prime31, prime7177, rfl⟩
  · exact ⟨3, 7207, prime3, prime7207, rfl⟩
  · exact ⟨5, 7207, prime5, prime7207, rfl⟩
  · exact ⟨3, 7211, prime3, prime7211, rfl⟩
  · exact ⟨3, 7213, prime3, prime7213, rfl⟩
  · exact ⟨5, 7213, prime5, prime7213, rfl⟩
  · exact ⟨7, 7213, prime7, prime7213, rfl⟩
  · exact ⟨3, 7219, prime3, prime7219, rfl⟩
  · exact ⟨5, 7219, prime5, prime7219, rfl⟩
  · exact ⟨7, 7219, prime7, prime7219, rfl⟩
  · exact ⟨17, 7211, prime17, prime7211, rfl⟩
  · exact ⟨11, 7219, prime11, prime7219, rfl⟩
  · exact ⟨3, 7229, prime3, prime7229, rfl⟩
  · exact ⟨5, 7229, prime5, prime7229, rfl⟩
  · exact ⟨7, 7229, prime7, prime7229, rfl⟩
  · exact ⟨19, 7219, prime19, prime7219, rfl⟩
  · exact ⟨3, 7237, prime3, prime7237, rfl⟩

private theorem shard35 (n : ℕ) (hl : 3621 ≤ n) (hu : n ≤ 3652) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 7237, prime5, prime7237, rfl⟩
  · exact ⟨7, 7237, prime7, prime7237, rfl⟩
  · exact ⟨3, 7243, prime3, prime7243, rfl⟩
  · exact ⟨5, 7243, prime5, prime7243, rfl⟩
  · exact ⟨3, 7247, prime3, prime7247, rfl⟩
  · exact ⟨5, 7247, prime5, prime7247, rfl⟩
  · exact ⟨7, 7247, prime7, prime7247, rfl⟩
  · exact ⟨3, 7253, prime3, prime7253, rfl⟩
  · exact ⟨5, 7253, prime5, prime7253, rfl⟩
  · exact ⟨7, 7253, prime7, prime7253, rfl⟩
  · exact ⟨19, 7243, prime19, prime7243, rfl⟩
  · exact ⟨11, 7253, prime11, prime7253, rfl⟩
  · exact ⟨13, 7253, prime13, prime7253, rfl⟩
  · exact ⟨31, 7237, prime31, prime7237, rfl⟩
  · exact ⟨17, 7253, prime17, prime7253, rfl⟩
  · exact ⟨19, 7253, prime19, prime7253, rfl⟩
  · exact ⟨31, 7243, prime31, prime7243, rfl⟩
  · exact ⟨23, 7253, prime23, prime7253, rfl⟩
  · exact ⟨31, 7247, prime31, prime7247, rfl⟩
  · exact ⟨37, 7243, prime37, prime7243, rfl⟩
  · exact ⟨29, 7253, prime29, prime7253, rfl⟩
  · exact ⟨31, 7253, prime31, prime7253, rfl⟩
  · exact ⟨3, 7283, prime3, prime7283, rfl⟩
  · exact ⟨5, 7283, prime5, prime7283, rfl⟩
  · exact ⟨7, 7283, prime7, prime7283, rfl⟩
  · exact ⟨73, 7219, prime73, prime7219, rfl⟩
  · exact ⟨11, 7283, prime11, prime7283, rfl⟩
  · exact ⟨13, 7283, prime13, prime7283, rfl⟩
  · exact ⟨61, 7237, prime61, prime7237, rfl⟩
  · exact ⟨3, 7297, prime3, prime7297, rfl⟩
  · exact ⟨5, 7297, prime5, prime7297, rfl⟩
  · exact ⟨7, 7297, prime7, prime7297, rfl⟩

private theorem shard36 (n : ℕ) (hl : 3653 ≤ n) (hu : n ≤ 3684) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨23, 7283, prime23, prime7283, rfl⟩
  · exact ⟨11, 7297, prime11, prime7297, rfl⟩
  · exact ⟨3, 7307, prime3, prime7307, rfl⟩
  · exact ⟨3, 7309, prime3, prime7309, rfl⟩
  · exact ⟨5, 7309, prime5, prime7309, rfl⟩
  · exact ⟨7, 7309, prime7, prime7309, rfl⟩
  · exact ⟨11, 7307, prime11, prime7307, rfl⟩
  · exact ⟨11, 7309, prime11, prime7309, rfl⟩
  · exact ⟨13, 7309, prime13, prime7309, rfl⟩
  · exact ⟨3, 7321, prime3, prime7321, rfl⟩
  · exact ⟨5, 7321, prime5, prime7321, rfl⟩
  · exact ⟨7, 7321, prime7, prime7321, rfl⟩
  · exact ⟨23, 7307, prime23, prime7307, rfl⟩
  · exact ⟨11, 7321, prime11, prime7321, rfl⟩
  · exact ⟨3, 7331, prime3, prime7331, rfl⟩
  · exact ⟨3, 7333, prime3, prime7333, rfl⟩
  · exact ⟨5, 7333, prime5, prime7333, rfl⟩
  · exact ⟨7, 7333, prime7, prime7333, rfl⟩
  · exact ⟨11, 7331, prime11, prime7331, rfl⟩
  · exact ⟨11, 7333, prime11, prime7333, rfl⟩
  · exact ⟨13, 7333, prime13, prime7333, rfl⟩
  · exact ⟨17, 7331, prime17, prime7331, rfl⟩
  · exact ⟨17, 7333, prime17, prime7333, rfl⟩
  · exact ⟨3, 7349, prime3, prime7349, rfl⟩
  · exact ⟨3, 7351, prime3, prime7351, rfl⟩
  · exact ⟨5, 7351, prime5, prime7351, rfl⟩
  · exact ⟨7, 7351, prime7, prime7351, rfl⟩
  · exact ⟨11, 7349, prime11, prime7349, rfl⟩
  · exact ⟨11, 7351, prime11, prime7351, rfl⟩
  · exact ⟨13, 7351, prime13, prime7351, rfl⟩
  · exact ⟨17, 7349, prime17, prime7349, rfl⟩
  · exact ⟨17, 7351, prime17, prime7351, rfl⟩

private theorem shard37 (n : ℕ) (hl : 3685 ≤ n) (hu : n ≤ 3716) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨19, 7351, prime19, prime7351, rfl⟩
  · exact ⟨3, 7369, prime3, prime7369, rfl⟩
  · exact ⟨5, 7369, prime5, prime7369, rfl⟩
  · exact ⟨7, 7369, prime7, prime7369, rfl⟩
  · exact ⟨29, 7349, prime29, prime7349, rfl⟩
  · exact ⟨11, 7369, prime11, prime7369, rfl⟩
  · exact ⟨13, 7369, prime13, prime7369, rfl⟩
  · exact ⟨53, 7331, prime53, prime7331, rfl⟩
  · exact ⟨17, 7369, prime17, prime7369, rfl⟩
  · exact ⟨19, 7369, prime19, prime7369, rfl⟩
  · exact ⟨41, 7349, prime41, prime7349, rfl⟩
  · exact ⟨23, 7369, prime23, prime7369, rfl⟩
  · exact ⟨43, 7351, prime43, prime7351, rfl⟩
  · exact ⟨3, 7393, prime3, prime7393, rfl⟩
  · exact ⟨5, 7393, prime5, prime7393, rfl⟩
  · exact ⟨7, 7393, prime7, prime7393, rfl⟩
  · exact ⟨53, 7349, prime53, prime7349, rfl⟩
  · exact ⟨11, 7393, prime11, prime7393, rfl⟩
  · exact ⟨13, 7393, prime13, prime7393, rfl⟩
  · exact ⟨59, 7349, prime59, prime7349, rfl⟩
  · exact ⟨17, 7393, prime17, prime7393, rfl⟩
  · exact ⟨19, 7393, prime19, prime7393, rfl⟩
  · exact ⟨3, 7411, prime3, prime7411, rfl⟩
  · exact ⟨5, 7411, prime5, prime7411, rfl⟩
  · exact ⟨7, 7411, prime7, prime7411, rfl⟩
  · exact ⟨3, 7417, prime3, prime7417, rfl⟩
  · exact ⟨5, 7417, prime5, prime7417, rfl⟩
  · exact ⟨7, 7417, prime7, prime7417, rfl⟩
  · exact ⟨173, 7253, prime173, prime7253, rfl⟩
  · exact ⟨11, 7417, prime11, prime7417, rfl⟩
  · exact ⟨13, 7417, prime13, prime7417, rfl⟩
  · exact ⟨83, 7349, prime83, prime7349, rfl⟩

private theorem shard38 (n : ℕ) (hl : 3717 ≤ n) (hu : n ≤ 3748) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨17, 7417, prime17, prime7417, rfl⟩
  · exact ⟨3, 7433, prime3, prime7433, rfl⟩
  · exact ⟨5, 7433, prime5, prime7433, rfl⟩
  · exact ⟨7, 7433, prime7, prime7433, rfl⟩
  · exact ⟨31, 7411, prime31, prime7411, rfl⟩
  · exact ⟨11, 7433, prime11, prime7433, rfl⟩
  · exact ⟨13, 7433, prime13, prime7433, rfl⟩
  · exact ⟨31, 7417, prime31, prime7417, rfl⟩
  · exact ⟨17, 7433, prime17, prime7433, rfl⟩
  · exact ⟨19, 7433, prime19, prime7433, rfl⟩
  · exact ⟨3, 7451, prime3, prime7451, rfl⟩
  · exact ⟨5, 7451, prime5, prime7451, rfl⟩
  · exact ⟨7, 7451, prime7, prime7451, rfl⟩
  · exact ⟨3, 7457, prime3, prime7457, rfl⟩
  · exact ⟨3, 7459, prime3, prime7459, rfl⟩
  · exact ⟨5, 7459, prime5, prime7459, rfl⟩
  · exact ⟨7, 7459, prime7, prime7459, rfl⟩
  · exact ⟨11, 7457, prime11, prime7457, rfl⟩
  · exact ⟨11, 7459, prime11, prime7459, rfl⟩
  · exact ⟨13, 7459, prime13, prime7459, rfl⟩
  · exact ⟨17, 7457, prime17, prime7457, rfl⟩
  · exact ⟨17, 7459, prime17, prime7459, rfl⟩
  · exact ⟨19, 7459, prime19, prime7459, rfl⟩
  · exact ⟨3, 7477, prime3, prime7477, rfl⟩
  · exact ⟨5, 7477, prime5, prime7477, rfl⟩
  · exact ⟨3, 7481, prime3, prime7481, rfl⟩
  · exact ⟨5, 7481, prime5, prime7481, rfl⟩
  · exact ⟨7, 7481, prime7, prime7481, rfl⟩
  · exact ⟨3, 7487, prime3, prime7487, rfl⟩
  · exact ⟨3, 7489, prime3, prime7489, rfl⟩
  · exact ⟨5, 7489, prime5, prime7489, rfl⟩
  · exact ⟨7, 7489, prime7, prime7489, rfl⟩

private theorem shard39 (n : ℕ) (hl : 3749 ≤ n) (hu : n ≤ 3780) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨11, 7487, prime11, prime7487, rfl⟩
  · exact ⟨11, 7489, prime11, prime7489, rfl⟩
  · exact ⟨3, 7499, prime3, prime7499, rfl⟩
  · exact ⟨5, 7499, prime5, prime7499, rfl⟩
  · exact ⟨7, 7499, prime7, prime7499, rfl⟩
  · exact ⟨19, 7489, prime19, prime7489, rfl⟩
  · exact ⟨3, 7507, prime3, prime7507, rfl⟩
  · exact ⟨5, 7507, prime5, prime7507, rfl⟩
  · exact ⟨7, 7507, prime7, prime7507, rfl⟩
  · exact ⟨17, 7499, prime17, prime7499, rfl⟩
  · exact ⟨11, 7507, prime11, prime7507, rfl⟩
  · exact ⟨3, 7517, prime3, prime7517, rfl⟩
  · exact ⟨5, 7517, prime5, prime7517, rfl⟩
  · exact ⟨7, 7517, prime7, prime7517, rfl⟩
  · exact ⟨3, 7523, prime3, prime7523, rfl⟩
  · exact ⟨5, 7523, prime5, prime7523, rfl⟩
  · exact ⟨7, 7523, prime7, prime7523, rfl⟩
  · exact ⟨3, 7529, prime3, prime7529, rfl⟩
  · exact ⟨5, 7529, prime5, prime7529, rfl⟩
  · exact ⟨7, 7529, prime7, prime7529, rfl⟩
  · exact ⟨31, 7507, prime31, prime7507, rfl⟩
  · exact ⟨3, 7537, prime3, prime7537, rfl⟩
  · exact ⟨5, 7537, prime5, prime7537, rfl⟩
  · exact ⟨3, 7541, prime3, prime7541, rfl⟩
  · exact ⟨5, 7541, prime5, prime7541, rfl⟩
  · exact ⟨7, 7541, prime7, prime7541, rfl⟩
  · exact ⟨3, 7547, prime3, prime7547, rfl⟩
  · exact ⟨3, 7549, prime3, prime7549, rfl⟩
  · exact ⟨5, 7549, prime5, prime7549, rfl⟩
  · exact ⟨7, 7549, prime7, prime7549, rfl⟩
  · exact ⟨11, 7547, prime11, prime7547, rfl⟩
  · exact ⟨11, 7549, prime11, prime7549, rfl⟩

private theorem shard40 (n : ℕ) (hl : 3781 ≤ n) (hu : n ≤ 3812) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 7559, prime3, prime7559, rfl⟩
  · exact ⟨3, 7561, prime3, prime7561, rfl⟩
  · exact ⟨5, 7561, prime5, prime7561, rfl⟩
  · exact ⟨7, 7561, prime7, prime7561, rfl⟩
  · exact ⟨11, 7559, prime11, prime7559, rfl⟩
  · exact ⟨11, 7561, prime11, prime7561, rfl⟩
  · exact ⟨13, 7561, prime13, prime7561, rfl⟩
  · exact ⟨3, 7573, prime3, prime7573, rfl⟩
  · exact ⟨5, 7573, prime5, prime7573, rfl⟩
  · exact ⟨3, 7577, prime3, prime7577, rfl⟩
  · exact ⟨5, 7577, prime5, prime7577, rfl⟩
  · exact ⟨7, 7577, prime7, prime7577, rfl⟩
  · exact ⟨3, 7583, prime3, prime7583, rfl⟩
  · exact ⟨5, 7583, prime5, prime7583, rfl⟩
  · exact ⟨7, 7583, prime7, prime7583, rfl⟩
  · exact ⟨3, 7589, prime3, prime7589, rfl⟩
  · exact ⟨3, 7591, prime3, prime7591, rfl⟩
  · exact ⟨5, 7591, prime5, prime7591, rfl⟩
  · exact ⟨7, 7591, prime7, prime7591, rfl⟩
  · exact ⟨11, 7589, prime11, prime7589, rfl⟩
  · exact ⟨11, 7591, prime11, prime7591, rfl⟩
  · exact ⟨13, 7591, prime13, prime7591, rfl⟩
  · exact ⟨3, 7603, prime3, prime7603, rfl⟩
  · exact ⟨5, 7603, prime5, prime7603, rfl⟩
  · exact ⟨3, 7607, prime3, prime7607, rfl⟩
  · exact ⟨5, 7607, prime5, prime7607, rfl⟩
  · exact ⟨7, 7607, prime7, prime7607, rfl⟩
  · exact ⟨13, 7603, prime13, prime7603, rfl⟩
  · exact ⟨11, 7607, prime11, prime7607, rfl⟩
  · exact ⟨13, 7607, prime13, prime7607, rfl⟩
  · exact ⟨19, 7603, prime19, prime7603, rfl⟩
  · exact ⟨3, 7621, prime3, prime7621, rfl⟩

private theorem shard41 (n : ℕ) (hl : 3813 ≤ n) (hu : n ≤ 3844) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 7621, prime5, prime7621, rfl⟩
  · exact ⟨7, 7621, prime7, prime7621, rfl⟩
  · exact ⟨23, 7607, prime23, prime7607, rfl⟩
  · exact ⟨11, 7621, prime11, prime7621, rfl⟩
  · exact ⟨13, 7621, prime13, prime7621, rfl⟩
  · exact ⟨29, 7607, prime29, prime7607, rfl⟩
  · exact ⟨17, 7621, prime17, prime7621, rfl⟩
  · exact ⟨19, 7621, prime19, prime7621, rfl⟩
  · exact ⟨3, 7639, prime3, prime7639, rfl⟩
  · exact ⟨5, 7639, prime5, prime7639, rfl⟩
  · exact ⟨3, 7643, prime3, prime7643, rfl⟩
  · exact ⟨5, 7643, prime5, prime7643, rfl⟩
  · exact ⟨7, 7643, prime7, prime7643, rfl⟩
  · exact ⟨3, 7649, prime3, prime7649, rfl⟩
  · exact ⟨5, 7649, prime5, prime7649, rfl⟩
  · exact ⟨7, 7649, prime7, prime7649, rfl⟩
  · exact ⟨19, 7639, prime19, prime7639, rfl⟩
  · exact ⟨11, 7649, prime11, prime7649, rfl⟩
  · exact ⟨13, 7649, prime13, prime7649, rfl⟩
  · exact ⟨43, 7621, prime43, prime7621, rfl⟩
  · exact ⟨17, 7649, prime17, prime7649, rfl⟩
  · exact ⟨19, 7649, prime19, prime7649, rfl⟩
  · exact ⟨31, 7639, prime31, prime7639, rfl⟩
  · exact ⟨3, 7669, prime3, prime7669, rfl⟩
  · exact ⟨5, 7669, prime5, prime7669, rfl⟩
  · exact ⟨3, 7673, prime3, prime7673, rfl⟩
  · exact ⟨5, 7673, prime5, prime7673, rfl⟩
  · exact ⟨7, 7673, prime7, prime7673, rfl⟩
  · exact ⟨13, 7669, prime13, prime7669, rfl⟩
  · exact ⟨3, 7681, prime3, prime7681, rfl⟩
  · exact ⟨5, 7681, prime5, prime7681, rfl⟩
  · exact ⟨7, 7681, prime7, prime7681, rfl⟩

private theorem shard42 (n : ℕ) (hl : 3845 ≤ n) (hu : n ≤ 3876) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 7687, prime3, prime7687, rfl⟩
  · exact ⟨5, 7687, prime5, prime7687, rfl⟩
  · exact ⟨3, 7691, prime3, prime7691, rfl⟩
  · exact ⟨5, 7691, prime5, prime7691, rfl⟩
  · exact ⟨7, 7691, prime7, prime7691, rfl⟩
  · exact ⟨13, 7687, prime13, prime7687, rfl⟩
  · exact ⟨3, 7699, prime3, prime7699, rfl⟩
  · exact ⟨5, 7699, prime5, prime7699, rfl⟩
  · exact ⟨3, 7703, prime3, prime7703, rfl⟩
  · exact ⟨5, 7703, prime5, prime7703, rfl⟩
  · exact ⟨7, 7703, prime7, prime7703, rfl⟩
  · exact ⟨13, 7699, prime13, prime7699, rfl⟩
  · exact ⟨11, 7703, prime11, prime7703, rfl⟩
  · exact ⟨13, 7703, prime13, prime7703, rfl⟩
  · exact ⟨19, 7699, prime19, prime7699, rfl⟩
  · exact ⟨3, 7717, prime3, prime7717, rfl⟩
  · exact ⟨5, 7717, prime5, prime7717, rfl⟩
  · exact ⟨7, 7717, prime7, prime7717, rfl⟩
  · exact ⟨3, 7723, prime3, prime7723, rfl⟩
  · exact ⟨5, 7723, prime5, prime7723, rfl⟩
  · exact ⟨3, 7727, prime3, prime7727, rfl⟩
  · exact ⟨5, 7727, prime5, prime7727, rfl⟩
  · exact ⟨7, 7727, prime7, prime7727, rfl⟩
  · exact ⟨13, 7723, prime13, prime7723, rfl⟩
  · exact ⟨11, 7727, prime11, prime7727, rfl⟩
  · exact ⟨13, 7727, prime13, prime7727, rfl⟩
  · exact ⟨19, 7723, prime19, prime7723, rfl⟩
  · exact ⟨3, 7741, prime3, prime7741, rfl⟩
  · exact ⟨5, 7741, prime5, prime7741, rfl⟩
  · exact ⟨7, 7741, prime7, prime7741, rfl⟩
  · exact ⟨23, 7727, prime23, prime7727, rfl⟩
  · exact ⟨11, 7741, prime11, prime7741, rfl⟩

private theorem shard43 (n : ℕ) (hl : 3877 ≤ n) (hu : n ≤ 3908) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨13, 7741, prime13, prime7741, rfl⟩
  · exact ⟨3, 7753, prime3, prime7753, rfl⟩
  · exact ⟨5, 7753, prime5, prime7753, rfl⟩
  · exact ⟨3, 7757, prime3, prime7757, rfl⟩
  · exact ⟨3, 7759, prime3, prime7759, rfl⟩
  · exact ⟨5, 7759, prime5, prime7759, rfl⟩
  · exact ⟨7, 7759, prime7, prime7759, rfl⟩
  · exact ⟨11, 7757, prime11, prime7757, rfl⟩
  · exact ⟨11, 7759, prime11, prime7759, rfl⟩
  · exact ⟨13, 7759, prime13, prime7759, rfl⟩
  · exact ⟨17, 7757, prime17, prime7757, rfl⟩
  · exact ⟨17, 7759, prime17, prime7759, rfl⟩
  · exact ⟨19, 7759, prime19, prime7759, rfl⟩
  · exact ⟨23, 7757, prime23, prime7757, rfl⟩
  · exact ⟨23, 7759, prime23, prime7759, rfl⟩
  · exact ⟨31, 7753, prime31, prime7753, rfl⟩
  · exact ⟨29, 7757, prime29, prime7757, rfl⟩
  · exact ⟨29, 7759, prime29, prime7759, rfl⟩
  · exact ⟨31, 7759, prime31, prime7759, rfl⟩
  · exact ⟨3, 7789, prime3, prime7789, rfl⟩
  · exact ⟨5, 7789, prime5, prime7789, rfl⟩
  · exact ⟨3, 7793, prime3, prime7793, rfl⟩
  · exact ⟨5, 7793, prime5, prime7793, rfl⟩
  · exact ⟨7, 7793, prime7, prime7793, rfl⟩
  · exact ⟨13, 7789, prime13, prime7789, rfl⟩
  · exact ⟨11, 7793, prime11, prime7793, rfl⟩
  · exact ⟨13, 7793, prime13, prime7793, rfl⟩
  · exact ⟨19, 7789, prime19, prime7789, rfl⟩
  · exact ⟨17, 7793, prime17, prime7793, rfl⟩
  · exact ⟨19, 7793, prime19, prime7793, rfl⟩
  · exact ⟨61, 7753, prime61, prime7753, rfl⟩
  · exact ⟨23, 7793, prime23, prime7793, rfl⟩

private theorem shard44 (n : ℕ) (hl : 3909 ≤ n) (hu : n ≤ 3940) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨29, 7789, prime29, prime7789, rfl⟩
  · exact ⟨3, 7817, prime3, prime7817, rfl⟩
  · exact ⟨5, 7817, prime5, prime7817, rfl⟩
  · exact ⟨7, 7817, prime7, prime7817, rfl⟩
  · exact ⟨3, 7823, prime3, prime7823, rfl⟩
  · exact ⟨5, 7823, prime5, prime7823, rfl⟩
  · exact ⟨7, 7823, prime7, prime7823, rfl⟩
  · exact ⟨3, 7829, prime3, prime7829, rfl⟩
  · exact ⟨5, 7829, prime5, prime7829, rfl⟩
  · exact ⟨7, 7829, prime7, prime7829, rfl⟩
  · exact ⟨79, 7759, prime79, prime7759, rfl⟩
  · exact ⟨11, 7829, prime11, prime7829, rfl⟩
  · exact ⟨13, 7829, prime13, prime7829, rfl⟩
  · exact ⟨3, 7841, prime3, prime7841, rfl⟩
  · exact ⟨5, 7841, prime5, prime7841, rfl⟩
  · exact ⟨7, 7841, prime7, prime7841, rfl⟩
  · exact ⟨61, 7789, prime61, prime7789, rfl⟩
  · exact ⟨11, 7841, prime11, prime7841, rfl⟩
  · exact ⟨13, 7841, prime13, prime7841, rfl⟩
  · exact ⟨3, 7853, prime3, prime7853, rfl⟩
  · exact ⟨5, 7853, prime5, prime7853, rfl⟩
  · exact ⟨7, 7853, prime7, prime7853, rfl⟩
  · exact ⟨73, 7789, prime73, prime7789, rfl⟩
  · exact ⟨11, 7853, prime11, prime7853, rfl⟩
  · exact ⟨13, 7853, prime13, prime7853, rfl⟩
  · exact ⟨79, 7789, prime79, prime7789, rfl⟩
  · exact ⟨3, 7867, prime3, prime7867, rfl⟩
  · exact ⟨5, 7867, prime5, prime7867, rfl⟩
  · exact ⟨7, 7867, prime7, prime7867, rfl⟩
  · exact ⟨3, 7873, prime3, prime7873, rfl⟩
  · exact ⟨5, 7873, prime5, prime7873, rfl⟩
  · exact ⟨3, 7877, prime3, prime7877, rfl⟩

private theorem shard45 (n : ℕ) (hl : 3941 ≤ n) (hu : n ≤ 3972) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 7879, prime3, prime7879, rfl⟩
  · exact ⟨5, 7879, prime5, prime7879, rfl⟩
  · exact ⟨3, 7883, prime3, prime7883, rfl⟩
  · exact ⟨5, 7883, prime5, prime7883, rfl⟩
  · exact ⟨7, 7883, prime7, prime7883, rfl⟩
  · exact ⟨13, 7879, prime13, prime7879, rfl⟩
  · exact ⟨11, 7883, prime11, prime7883, rfl⟩
  · exact ⟨13, 7883, prime13, prime7883, rfl⟩
  · exact ⟨19, 7879, prime19, prime7879, rfl⟩
  · exact ⟨17, 7883, prime17, prime7883, rfl⟩
  · exact ⟨19, 7883, prime19, prime7883, rfl⟩
  · exact ⟨3, 7901, prime3, prime7901, rfl⟩
  · exact ⟨5, 7901, prime5, prime7901, rfl⟩
  · exact ⟨7, 7901, prime7, prime7901, rfl⟩
  · exact ⟨3, 7907, prime3, prime7907, rfl⟩
  · exact ⟨5, 7907, prime5, prime7907, rfl⟩
  · exact ⟨7, 7907, prime7, prime7907, rfl⟩
  · exact ⟨37, 7879, prime37, prime7879, rfl⟩
  · exact ⟨11, 7907, prime11, prime7907, rfl⟩
  · exact ⟨13, 7907, prime13, prime7907, rfl⟩
  · exact ⟨3, 7919, prime3, prime7919, rfl⟩
  · exact ⟨5, 7919, prime5, prime7919, rfl⟩
  · exact ⟨7, 7919, prime7, prime7919, rfl⟩
  · exact ⟨61, 7867, prime61, prime7867, rfl⟩
  · exact ⟨3, 7927, prime3, prime7927, rfl⟩
  · exact ⟨5, 7927, prime5, prime7927, rfl⟩
  · exact ⟨7, 7927, prime7, prime7927, rfl⟩
  · exact ⟨3, 7933, prime3, prime7933, rfl⟩
  · exact ⟨5, 7933, prime5, prime7933, rfl⟩
  · exact ⟨3, 7937, prime3, prime7937, rfl⟩
  · exact ⟨5, 7937, prime5, prime7937, rfl⟩
  · exact ⟨7, 7937, prime7, prime7937, rfl⟩

private theorem shard46 (n : ℕ) (hl : 3973 ≤ n) (hu : n ≤ 4004) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨13, 7933, prime13, prime7933, rfl⟩
  · exact ⟨11, 7937, prime11, prime7937, rfl⟩
  · exact ⟨13, 7937, prime13, prime7937, rfl⟩
  · exact ⟨3, 7949, prime3, prime7949, rfl⟩
  · exact ⟨3, 7951, prime3, prime7951, rfl⟩
  · exact ⟨5, 7951, prime5, prime7951, rfl⟩
  · exact ⟨7, 7951, prime7, prime7951, rfl⟩
  · exact ⟨11, 7949, prime11, prime7949, rfl⟩
  · exact ⟨11, 7951, prime11, prime7951, rfl⟩
  · exact ⟨13, 7951, prime13, prime7951, rfl⟩
  · exact ⟨3, 7963, prime3, prime7963, rfl⟩
  · exact ⟨5, 7963, prime5, prime7963, rfl⟩
  · exact ⟨7, 7963, prime7, prime7963, rfl⟩
  · exact ⟨23, 7949, prime23, prime7949, rfl⟩
  · exact ⟨11, 7963, prime11, prime7963, rfl⟩
  · exact ⟨13, 7963, prime13, prime7963, rfl⟩
  · exact ⟨29, 7949, prime29, prime7949, rfl⟩
  · exact ⟨17, 7963, prime17, prime7963, rfl⟩
  · exact ⟨19, 7963, prime19, prime7963, rfl⟩
  · exact ⟨47, 7937, prime47, prime7937, rfl⟩
  · exact ⟨23, 7963, prime23, prime7963, rfl⟩
  · exact ⟨37, 7951, prime37, prime7951, rfl⟩
  · exact ⟨41, 7949, prime41, prime7949, rfl⟩
  · exact ⟨29, 7963, prime29, prime7963, rfl⟩
  · exact ⟨31, 7963, prime31, prime7963, rfl⟩
  · exact ⟨3, 7993, prime3, prime7993, rfl⟩
  · exact ⟨5, 7993, prime5, prime7993, rfl⟩
  · exact ⟨7, 7993, prime7, prime7993, rfl⟩
  · exact ⟨53, 7949, prime53, prime7949, rfl⟩
  · exact ⟨11, 7993, prime11, prime7993, rfl⟩
  · exact ⟨13, 7993, prime13, prime7993, rfl⟩
  · exact ⟨59, 7949, prime59, prime7949, rfl⟩

private theorem shard47 (n : ℕ) (hl : 4005 ≤ n) (hu : n ≤ 4036) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨17, 7993, prime17, prime7993, rfl⟩
  · exact ⟨3, 8009, prime3, prime8009, rfl⟩
  · exact ⟨3, 8011, prime3, prime8011, rfl⟩
  · exact ⟨5, 8011, prime5, prime8011, rfl⟩
  · exact ⟨7, 8011, prime7, prime8011, rfl⟩
  · exact ⟨3, 8017, prime3, prime8017, rfl⟩
  · exact ⟨5, 8017, prime5, prime8017, rfl⟩
  · exact ⟨7, 8017, prime7, prime8017, rfl⟩
  · exact ⟨17, 8009, prime17, prime8009, rfl⟩
  · exact ⟨11, 8017, prime11, prime8017, rfl⟩
  · exact ⟨13, 8017, prime13, prime8017, rfl⟩
  · exact ⟨23, 8009, prime23, prime8009, rfl⟩
  · exact ⟨17, 8017, prime17, prime8017, rfl⟩
  · exact ⟨19, 8017, prime19, prime8017, rfl⟩
  · exact ⟨29, 8009, prime29, prime8009, rfl⟩
  · exact ⟨23, 8017, prime23, prime8017, rfl⟩
  · exact ⟨3, 8039, prime3, prime8039, rfl⟩
  · exact ⟨5, 8039, prime5, prime8039, rfl⟩
  · exact ⟨7, 8039, prime7, prime8039, rfl⟩
  · exact ⟨31, 8017, prime31, prime8017, rfl⟩
  · exact ⟨11, 8039, prime11, prime8039, rfl⟩
  · exact ⟨13, 8039, prime13, prime8039, rfl⟩
  · exact ⟨37, 8017, prime37, prime8017, rfl⟩
  · exact ⟨3, 8053, prime3, prime8053, rfl⟩
  · exact ⟨5, 8053, prime5, prime8053, rfl⟩
  · exact ⟨7, 8053, prime7, prime8053, rfl⟩
  · exact ⟨3, 8059, prime3, prime8059, rfl⟩
  · exact ⟨5, 8059, prime5, prime8059, rfl⟩
  · exact ⟨7, 8059, prime7, prime8059, rfl⟩
  · exact ⟨29, 8039, prime29, prime8039, rfl⟩
  · exact ⟨11, 8059, prime11, prime8059, rfl⟩
  · exact ⟨3, 8069, prime3, prime8069, rfl⟩

private theorem shard48 (n : ℕ) (hl : 4037 ≤ n) (hu : n ≤ 4068) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 8069, prime5, prime8069, rfl⟩
  · exact ⟨7, 8069, prime7, prime8069, rfl⟩
  · exact ⟨19, 8059, prime19, prime8059, rfl⟩
  · exact ⟨11, 8069, prime11, prime8069, rfl⟩
  · exact ⟨13, 8069, prime13, prime8069, rfl⟩
  · exact ⟨3, 8081, prime3, prime8081, rfl⟩
  · exact ⟨5, 8081, prime5, prime8081, rfl⟩
  · exact ⟨7, 8081, prime7, prime8081, rfl⟩
  · exact ⟨3, 8087, prime3, prime8087, rfl⟩
  · exact ⟨3, 8089, prime3, prime8089, rfl⟩
  · exact ⟨5, 8089, prime5, prime8089, rfl⟩
  · exact ⟨3, 8093, prime3, prime8093, rfl⟩
  · exact ⟨5, 8093, prime5, prime8093, rfl⟩
  · exact ⟨7, 8093, prime7, prime8093, rfl⟩
  · exact ⟨13, 8089, prime13, prime8089, rfl⟩
  · exact ⟨3, 8101, prime3, prime8101, rfl⟩
  · exact ⟨5, 8101, prime5, prime8101, rfl⟩
  · exact ⟨7, 8101, prime7, prime8101, rfl⟩
  · exact ⟨17, 8093, prime17, prime8093, rfl⟩
  · exact ⟨11, 8101, prime11, prime8101, rfl⟩
  · exact ⟨3, 8111, prime3, prime8111, rfl⟩
  · exact ⟨5, 8111, prime5, prime8111, rfl⟩
  · exact ⟨7, 8111, prime7, prime8111, rfl⟩
  · exact ⟨3, 8117, prime3, prime8117, rfl⟩
  · exact ⟨5, 8117, prime5, prime8117, rfl⟩
  · exact ⟨7, 8117, prime7, prime8117, rfl⟩
  · exact ⟨3, 8123, prime3, prime8123, rfl⟩
  · exact ⟨5, 8123, prime5, prime8123, rfl⟩
  · exact ⟨7, 8123, prime7, prime8123, rfl⟩
  · exact ⟨31, 8101, prime31, prime8101, rfl⟩
  · exact ⟨11, 8123, prime11, prime8123, rfl⟩
  · exact ⟨13, 8123, prime13, prime8123, rfl⟩

private theorem shard49 (n : ℕ) (hl : 4069 ≤ n) (hu : n ≤ 4100) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨37, 8101, prime37, prime8101, rfl⟩
  · exact ⟨17, 8123, prime17, prime8123, rfl⟩
  · exact ⟨19, 8123, prime19, prime8123, rfl⟩
  · exact ⟨43, 8101, prime43, prime8101, rfl⟩
  · exact ⟨23, 8123, prime23, prime8123, rfl⟩
  · exact ⟨31, 8117, prime31, prime8117, rfl⟩
  · exact ⟨3, 8147, prime3, prime8147, rfl⟩
  · exact ⟨5, 8147, prime5, prime8147, rfl⟩
  · exact ⟨7, 8147, prime7, prime8147, rfl⟩
  · exact ⟨67, 8089, prime67, prime8089, rfl⟩
  · exact ⟨11, 8147, prime11, prime8147, rfl⟩
  · exact ⟨13, 8147, prime13, prime8147, rfl⟩
  · exact ⟨61, 8101, prime61, prime8101, rfl⟩
  · exact ⟨3, 8161, prime3, prime8161, rfl⟩
  · exact ⟨5, 8161, prime5, prime8161, rfl⟩
  · exact ⟨7, 8161, prime7, prime8161, rfl⟩
  · exact ⟨3, 8167, prime3, prime8167, rfl⟩
  · exact ⟨5, 8167, prime5, prime8167, rfl⟩
  · exact ⟨3, 8171, prime3, prime8171, rfl⟩
  · exact ⟨5, 8171, prime5, prime8171, rfl⟩
  · exact ⟨7, 8171, prime7, prime8171, rfl⟩
  · exact ⟨13, 8167, prime13, prime8167, rfl⟩
  · exact ⟨3, 8179, prime3, prime8179, rfl⟩
  · exact ⟨5, 8179, prime5, prime8179, rfl⟩
  · exact ⟨7, 8179, prime7, prime8179, rfl⟩
  · exact ⟨17, 8171, prime17, prime8171, rfl⟩
  · exact ⟨11, 8179, prime11, prime8179, rfl⟩
  · exact ⟨13, 8179, prime13, prime8179, rfl⟩
  · exact ⟨3, 8191, prime3, prime8191, rfl⟩
  · exact ⟨5, 8191, prime5, prime8191, rfl⟩
  · exact ⟨7, 8191, prime7, prime8191, rfl⟩
  · exact ⟨29, 8171, prime29, prime8171, rfl⟩

private theorem shard50 (n : ℕ) (hl : 4101 ≤ n) (hu : n ≤ 4132) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨11, 8191, prime11, prime8191, rfl⟩
  · exact ⟨13, 8191, prime13, prime8191, rfl⟩
  · exact ⟨59, 8147, prime59, prime8147, rfl⟩
  · exact ⟨17, 8191, prime17, prime8191, rfl⟩
  · exact ⟨19, 8191, prime19, prime8191, rfl⟩
  · exact ⟨3, 8209, prime3, prime8209, rfl⟩
  · exact ⟨5, 8209, prime5, prime8209, rfl⟩
  · exact ⟨7, 8209, prime7, prime8209, rfl⟩
  · exact ⟨47, 8171, prime47, prime8171, rfl⟩
  · exact ⟨11, 8209, prime11, prime8209, rfl⟩
  · exact ⟨3, 8219, prime3, prime8219, rfl⟩
  · exact ⟨3, 8221, prime3, prime8221, rfl⟩
  · exact ⟨5, 8221, prime5, prime8221, rfl⟩
  · exact ⟨7, 8221, prime7, prime8221, rfl⟩
  · exact ⟨11, 8219, prime11, prime8219, rfl⟩
  · exact ⟨11, 8221, prime11, prime8221, rfl⟩
  · exact ⟨3, 8231, prime3, prime8231, rfl⟩
  · exact ⟨3, 8233, prime3, prime8233, rfl⟩
  · exact ⟨5, 8233, prime5, prime8233, rfl⟩
  · exact ⟨3, 8237, prime3, prime8237, rfl⟩
  · exact ⟨5, 8237, prime5, prime8237, rfl⟩
  · exact ⟨7, 8237, prime7, prime8237, rfl⟩
  · exact ⟨3, 8243, prime3, prime8243, rfl⟩
  · exact ⟨5, 8243, prime5, prime8243, rfl⟩
  · exact ⟨7, 8243, prime7, prime8243, rfl⟩
  · exact ⟨19, 8233, prime19, prime8233, rfl⟩
  · exact ⟨11, 8243, prime11, prime8243, rfl⟩
  · exact ⟨13, 8243, prime13, prime8243, rfl⟩
  · exact ⟨37, 8221, prime37, prime8221, rfl⟩
  · exact ⟨17, 8243, prime17, prime8243, rfl⟩
  · exact ⟨19, 8243, prime19, prime8243, rfl⟩
  · exact ⟨31, 8233, prime31, prime8233, rfl⟩

private theorem shard51 (n : ℕ) (hl : 4133 ≤ n) (hu : n ≤ 4164) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 8263, prime3, prime8263, rfl⟩
  · exact ⟨5, 8263, prime5, prime8263, rfl⟩
  · exact ⟨7, 8263, prime7, prime8263, rfl⟩
  · exact ⟨3, 8269, prime3, prime8269, rfl⟩
  · exact ⟨5, 8269, prime5, prime8269, rfl⟩
  · exact ⟨3, 8273, prime3, prime8273, rfl⟩
  · exact ⟨5, 8273, prime5, prime8273, rfl⟩
  · exact ⟨7, 8273, prime7, prime8273, rfl⟩
  · exact ⟨13, 8269, prime13, prime8269, rfl⟩
  · exact ⟨11, 8273, prime11, prime8273, rfl⟩
  · exact ⟨13, 8273, prime13, prime8273, rfl⟩
  · exact ⟨19, 8269, prime19, prime8269, rfl⟩
  · exact ⟨3, 8287, prime3, prime8287, rfl⟩
  · exact ⟨5, 8287, prime5, prime8287, rfl⟩
  · exact ⟨3, 8291, prime3, prime8291, rfl⟩
  · exact ⟨3, 8293, prime3, prime8293, rfl⟩
  · exact ⟨5, 8293, prime5, prime8293, rfl⟩
  · exact ⟨3, 8297, prime3, prime8297, rfl⟩
  · exact ⟨5, 8297, prime5, prime8297, rfl⟩
  · exact ⟨7, 8297, prime7, prime8297, rfl⟩
  · exact ⟨13, 8293, prime13, prime8293, rfl⟩
  · exact ⟨11, 8297, prime11, prime8297, rfl⟩
  · exact ⟨13, 8297, prime13, prime8297, rfl⟩
  · exact ⟨19, 8293, prime19, prime8293, rfl⟩
  · exact ⟨3, 8311, prime3, prime8311, rfl⟩
  · exact ⟨5, 8311, prime5, prime8311, rfl⟩
  · exact ⟨7, 8311, prime7, prime8311, rfl⟩
  · exact ⟨3, 8317, prime3, prime8317, rfl⟩
  · exact ⟨5, 8317, prime5, prime8317, rfl⟩
  · exact ⟨7, 8317, prime7, prime8317, rfl⟩
  · exact ⟨29, 8297, prime29, prime8297, rfl⟩
  · exact ⟨11, 8317, prime11, prime8317, rfl⟩

private theorem shard52 (n : ℕ) (hl : 4165 ≤ n) (hu : n ≤ 4196) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨13, 8317, prime13, prime8317, rfl⟩
  · exact ⟨3, 8329, prime3, prime8329, rfl⟩
  · exact ⟨5, 8329, prime5, prime8329, rfl⟩
  · exact ⟨7, 8329, prime7, prime8329, rfl⟩
  · exact ⟨41, 8297, prime41, prime8297, rfl⟩
  · exact ⟨11, 8329, prime11, prime8329, rfl⟩
  · exact ⟨13, 8329, prime13, prime8329, rfl⟩
  · exact ⟨47, 8297, prime47, prime8297, rfl⟩
  · exact ⟨17, 8329, prime17, prime8329, rfl⟩
  · exact ⟨19, 8329, prime19, prime8329, rfl⟩
  · exact ⟨53, 8297, prime53, prime8297, rfl⟩
  · exact ⟨23, 8329, prime23, prime8329, rfl⟩
  · exact ⟨37, 8317, prime37, prime8317, rfl⟩
  · exact ⟨3, 8353, prime3, prime8353, rfl⟩
  · exact ⟨5, 8353, prime5, prime8353, rfl⟩
  · exact ⟨7, 8353, prime7, prime8353, rfl⟩
  · exact ⟨71, 8291, prime71, prime8291, rfl⟩
  · exact ⟨11, 8353, prime11, prime8353, rfl⟩
  · exact ⟨3, 8363, prime3, prime8363, rfl⟩
  · exact ⟨5, 8363, prime5, prime8363, rfl⟩
  · exact ⟨7, 8363, prime7, prime8363, rfl⟩
  · exact ⟨3, 8369, prime3, prime8369, rfl⟩
  · exact ⟨5, 8369, prime5, prime8369, rfl⟩
  · exact ⟨7, 8369, prime7, prime8369, rfl⟩
  · exact ⟨61, 8317, prime61, prime8317, rfl⟩
  · exact ⟨3, 8377, prime3, prime8377, rfl⟩
  · exact ⟨5, 8377, prime5, prime8377, rfl⟩
  · exact ⟨7, 8377, prime7, prime8377, rfl⟩
  · exact ⟨17, 8369, prime17, prime8369, rfl⟩
  · exact ⟨11, 8377, prime11, prime8377, rfl⟩
  · exact ⟨3, 8387, prime3, prime8387, rfl⟩
  · exact ⟨3, 8389, prime3, prime8389, rfl⟩

private theorem shard53 (n : ℕ) (hl : 4197 ≤ n) (hu : n ≤ 4228) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 8389, prime5, prime8389, rfl⟩
  · exact ⟨7, 8389, prime7, prime8389, rfl⟩
  · exact ⟨11, 8387, prime11, prime8387, rfl⟩
  · exact ⟨11, 8389, prime11, prime8389, rfl⟩
  · exact ⟨13, 8389, prime13, prime8389, rfl⟩
  · exact ⟨17, 8387, prime17, prime8387, rfl⟩
  · exact ⟨17, 8389, prime17, prime8389, rfl⟩
  · exact ⟨19, 8389, prime19, prime8389, rfl⟩
  · exact ⟨23, 8387, prime23, prime8387, rfl⟩
  · exact ⟨23, 8389, prime23, prime8389, rfl⟩
  · exact ⟨37, 8377, prime37, prime8377, rfl⟩
  · exact ⟨29, 8387, prime29, prime8387, rfl⟩
  · exact ⟨29, 8389, prime29, prime8389, rfl⟩
  · exact ⟨31, 8389, prime31, prime8389, rfl⟩
  · exact ⟨3, 8419, prime3, prime8419, rfl⟩
  · exact ⟨5, 8419, prime5, prime8419, rfl⟩
  · exact ⟨3, 8423, prime3, prime8423, rfl⟩
  · exact ⟨5, 8423, prime5, prime8423, rfl⟩
  · exact ⟨7, 8423, prime7, prime8423, rfl⟩
  · exact ⟨3, 8429, prime3, prime8429, rfl⟩
  · exact ⟨3, 8431, prime3, prime8431, rfl⟩
  · exact ⟨5, 8431, prime5, prime8431, rfl⟩
  · exact ⟨7, 8431, prime7, prime8431, rfl⟩
  · exact ⟨11, 8429, prime11, prime8429, rfl⟩
  · exact ⟨11, 8431, prime11, prime8431, rfl⟩
  · exact ⟨13, 8431, prime13, prime8431, rfl⟩
  · exact ⟨3, 8443, prime3, prime8443, rfl⟩
  · exact ⟨5, 8443, prime5, prime8443, rfl⟩
  · exact ⟨3, 8447, prime3, prime8447, rfl⟩
  · exact ⟨5, 8447, prime5, prime8447, rfl⟩
  · exact ⟨7, 8447, prime7, prime8447, rfl⟩
  · exact ⟨13, 8443, prime13, prime8443, rfl⟩

private theorem shard54 (n : ℕ) (hl : 4229 ≤ n) (hu : n ≤ 4260) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨11, 8447, prime11, prime8447, rfl⟩
  · exact ⟨13, 8447, prime13, prime8447, rfl⟩
  · exact ⟨19, 8443, prime19, prime8443, rfl⟩
  · exact ⟨3, 8461, prime3, prime8461, rfl⟩
  · exact ⟨5, 8461, prime5, prime8461, rfl⟩
  · exact ⟨7, 8461, prime7, prime8461, rfl⟩
  · exact ⟨3, 8467, prime3, prime8467, rfl⟩
  · exact ⟨5, 8467, prime5, prime8467, rfl⟩
  · exact ⟨7, 8467, prime7, prime8467, rfl⟩
  · exact ⟨29, 8447, prime29, prime8447, rfl⟩
  · exact ⟨11, 8467, prime11, prime8467, rfl⟩
  · exact ⟨13, 8467, prime13, prime8467, rfl⟩
  · exact ⟨53, 8429, prime53, prime8429, rfl⟩
  · exact ⟨17, 8467, prime17, prime8467, rfl⟩
  · exact ⟨19, 8467, prime19, prime8467, rfl⟩
  · exact ⟨41, 8447, prime41, prime8447, rfl⟩
  · exact ⟨23, 8467, prime23, prime8467, rfl⟩
  · exact ⟨31, 8461, prime31, prime8461, rfl⟩
  · exact ⟨47, 8447, prime47, prime8447, rfl⟩
  · exact ⟨29, 8467, prime29, prime8467, rfl⟩
  · exact ⟨31, 8467, prime31, prime8467, rfl⟩
  · exact ⟨53, 8447, prime53, prime8447, rfl⟩
  · exact ⟨41, 8461, prime41, prime8461, rfl⟩
  · exact ⟨3, 8501, prime3, prime8501, rfl⟩
  · exact ⟨5, 8501, prime5, prime8501, rfl⟩
  · exact ⟨7, 8501, prime7, prime8501, rfl⟩
  · exact ⟨43, 8467, prime43, prime8467, rfl⟩
  · exact ⟨11, 8501, prime11, prime8501, rfl⟩
  · exact ⟨13, 8501, prime13, prime8501, rfl⟩
  · exact ⟨3, 8513, prime3, prime8513, rfl⟩
  · exact ⟨5, 8513, prime5, prime8513, rfl⟩
  · exact ⟨7, 8513, prime7, prime8513, rfl⟩

private theorem shard55 (n : ℕ) (hl : 4261 ≤ n) (hu : n ≤ 4292) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨61, 8461, prime61, prime8461, rfl⟩
  · exact ⟨3, 8521, prime3, prime8521, rfl⟩
  · exact ⟨5, 8521, prime5, prime8521, rfl⟩
  · exact ⟨7, 8521, prime7, prime8521, rfl⟩
  · exact ⟨3, 8527, prime3, prime8527, rfl⟩
  · exact ⟨5, 8527, prime5, prime8527, rfl⟩
  · exact ⟨7, 8527, prime7, prime8527, rfl⟩
  · exact ⟨23, 8513, prime23, prime8513, rfl⟩
  · exact ⟨11, 8527, prime11, prime8527, rfl⟩
  · exact ⟨3, 8537, prime3, prime8537, rfl⟩
  · exact ⟨3, 8539, prime3, prime8539, rfl⟩
  · exact ⟨5, 8539, prime5, prime8539, rfl⟩
  · exact ⟨3, 8543, prime3, prime8543, rfl⟩
  · exact ⟨5, 8543, prime5, prime8543, rfl⟩
  · exact ⟨7, 8543, prime7, prime8543, rfl⟩
  · exact ⟨13, 8539, prime13, prime8539, rfl⟩
  · exact ⟨11, 8543, prime11, prime8543, rfl⟩
  · exact ⟨13, 8543, prime13, prime8543, rfl⟩
  · exact ⟨19, 8539, prime19, prime8539, rfl⟩
  · exact ⟨17, 8543, prime17, prime8543, rfl⟩
  · exact ⟨19, 8543, prime19, prime8543, rfl⟩
  · exact ⟨37, 8527, prime37, prime8527, rfl⟩
  · exact ⟨3, 8563, prime3, prime8563, rfl⟩
  · exact ⟨5, 8563, prime5, prime8563, rfl⟩
  · exact ⟨7, 8563, prime7, prime8563, rfl⟩
  · exact ⟨29, 8543, prime29, prime8543, rfl⟩
  · exact ⟨11, 8563, prime11, prime8563, rfl⟩
  · exact ⟨3, 8573, prime3, prime8573, rfl⟩
  · exact ⟨5, 8573, prime5, prime8573, rfl⟩
  · exact ⟨7, 8573, prime7, prime8573, rfl⟩
  · exact ⟨19, 8563, prime19, prime8563, rfl⟩
  · exact ⟨3, 8581, prime3, prime8581, rfl⟩

private theorem shard56 (n : ℕ) (hl : 4293 ≤ n) (hu : n ≤ 4324) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 8581, prime5, prime8581, rfl⟩
  · exact ⟨7, 8581, prime7, prime8581, rfl⟩
  · exact ⟨17, 8573, prime17, prime8573, rfl⟩
  · exact ⟨11, 8581, prime11, prime8581, rfl⟩
  · exact ⟨13, 8581, prime13, prime8581, rfl⟩
  · exact ⟨23, 8573, prime23, prime8573, rfl⟩
  · exact ⟨17, 8581, prime17, prime8581, rfl⟩
  · exact ⟨3, 8597, prime3, prime8597, rfl⟩
  · exact ⟨3, 8599, prime3, prime8599, rfl⟩
  · exact ⟨5, 8599, prime5, prime8599, rfl⟩
  · exact ⟨7, 8599, prime7, prime8599, rfl⟩
  · exact ⟨11, 8597, prime11, prime8597, rfl⟩
  · exact ⟨11, 8599, prime11, prime8599, rfl⟩
  · exact ⟨3, 8609, prime3, prime8609, rfl⟩
  · exact ⟨5, 8609, prime5, prime8609, rfl⟩
  · exact ⟨7, 8609, prime7, prime8609, rfl⟩
  · exact ⟨19, 8599, prime19, prime8599, rfl⟩
  · exact ⟨11, 8609, prime11, prime8609, rfl⟩
  · exact ⟨13, 8609, prime13, prime8609, rfl⟩
  · exact ⟨43, 8581, prime43, prime8581, rfl⟩
  · exact ⟨3, 8623, prime3, prime8623, rfl⟩
  · exact ⟨5, 8623, prime5, prime8623, rfl⟩
  · exact ⟨3, 8627, prime3, prime8627, rfl⟩
  · exact ⟨3, 8629, prime3, prime8629, rfl⟩
  · exact ⟨5, 8629, prime5, prime8629, rfl⟩
  · exact ⟨7, 8629, prime7, prime8629, rfl⟩
  · exact ⟨11, 8627, prime11, prime8627, rfl⟩
  · exact ⟨11, 8629, prime11, prime8629, rfl⟩
  · exact ⟨13, 8629, prime13, prime8629, rfl⟩
  · exact ⟨3, 8641, prime3, prime8641, rfl⟩
  · exact ⟨5, 8641, prime5, prime8641, rfl⟩
  · exact ⟨7, 8641, prime7, prime8641, rfl⟩

private theorem shard57 (n : ℕ) (hl : 4325 ≤ n) (hu : n ≤ 4356) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 8647, prime3, prime8647, rfl⟩
  · exact ⟨5, 8647, prime5, prime8647, rfl⟩
  · exact ⟨7, 8647, prime7, prime8647, rfl⟩
  · exact ⟨29, 8627, prime29, prime8627, rfl⟩
  · exact ⟨11, 8647, prime11, prime8647, rfl⟩
  · exact ⟨13, 8647, prime13, prime8647, rfl⟩
  · exact ⟨53, 8609, prime53, prime8609, rfl⟩
  · exact ⟨17, 8647, prime17, prime8647, rfl⟩
  · exact ⟨3, 8663, prime3, prime8663, rfl⟩
  · exact ⟨5, 8663, prime5, prime8663, rfl⟩
  · exact ⟨7, 8663, prime7, prime8663, rfl⟩
  · exact ⟨3, 8669, prime3, prime8669, rfl⟩
  · exact ⟨5, 8669, prime5, prime8669, rfl⟩
  · exact ⟨7, 8669, prime7, prime8669, rfl⟩
  · exact ⟨31, 8647, prime31, prime8647, rfl⟩
  · exact ⟨3, 8677, prime3, prime8677, rfl⟩
  · exact ⟨5, 8677, prime5, prime8677, rfl⟩
  · exact ⟨3, 8681, prime3, prime8681, rfl⟩
  · exact ⟨5, 8681, prime5, prime8681, rfl⟩
  · exact ⟨7, 8681, prime7, prime8681, rfl⟩
  · exact ⟨13, 8677, prime13, prime8677, rfl⟩
  · exact ⟨3, 8689, prime3, prime8689, rfl⟩
  · exact ⟨5, 8689, prime5, prime8689, rfl⟩
  · exact ⟨3, 8693, prime3, prime8693, rfl⟩
  · exact ⟨5, 8693, prime5, prime8693, rfl⟩
  · exact ⟨7, 8693, prime7, prime8693, rfl⟩
  · exact ⟨3, 8699, prime3, prime8699, rfl⟩
  · exact ⟨5, 8699, prime5, prime8699, rfl⟩
  · exact ⟨7, 8699, prime7, prime8699, rfl⟩
  · exact ⟨19, 8689, prime19, prime8689, rfl⟩
  · exact ⟨3, 8707, prime3, prime8707, rfl⟩
  · exact ⟨5, 8707, prime5, prime8707, rfl⟩

private theorem shard58 (n : ℕ) (hl : 4357 ≤ n) (hu : n ≤ 4388) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨7, 8707, prime7, prime8707, rfl⟩
  · exact ⟨3, 8713, prime3, prime8713, rfl⟩
  · exact ⟨5, 8713, prime5, prime8713, rfl⟩
  · exact ⟨7, 8713, prime7, prime8713, rfl⟩
  · exact ⟨3, 8719, prime3, prime8719, rfl⟩
  · exact ⟨5, 8719, prime5, prime8719, rfl⟩
  · exact ⟨7, 8719, prime7, prime8719, rfl⟩
  · exact ⟨29, 8699, prime29, prime8699, rfl⟩
  · exact ⟨11, 8719, prime11, prime8719, rfl⟩
  · exact ⟨13, 8719, prime13, prime8719, rfl⟩
  · exact ⟨3, 8731, prime3, prime8731, rfl⟩
  · exact ⟨5, 8731, prime5, prime8731, rfl⟩
  · exact ⟨7, 8731, prime7, prime8731, rfl⟩
  · exact ⟨3, 8737, prime3, prime8737, rfl⟩
  · exact ⟨5, 8737, prime5, prime8737, rfl⟩
  · exact ⟨3, 8741, prime3, prime8741, rfl⟩
  · exact ⟨5, 8741, prime5, prime8741, rfl⟩
  · exact ⟨7, 8741, prime7, prime8741, rfl⟩
  · exact ⟨3, 8747, prime3, prime8747, rfl⟩
  · exact ⟨5, 8747, prime5, prime8747, rfl⟩
  · exact ⟨7, 8747, prime7, prime8747, rfl⟩
  · exact ⟨3, 8753, prime3, prime8753, rfl⟩
  · exact ⟨5, 8753, prime5, prime8753, rfl⟩
  · exact ⟨7, 8753, prime7, prime8753, rfl⟩
  · exact ⟨31, 8731, prime31, prime8731, rfl⟩
  · exact ⟨3, 8761, prime3, prime8761, rfl⟩
  · exact ⟨5, 8761, prime5, prime8761, rfl⟩
  · exact ⟨7, 8761, prime7, prime8761, rfl⟩
  · exact ⟨17, 8753, prime17, prime8753, rfl⟩
  · exact ⟨11, 8761, prime11, prime8761, rfl⟩
  · exact ⟨13, 8761, prime13, prime8761, rfl⟩
  · exact ⟨23, 8753, prime23, prime8753, rfl⟩

private theorem shard59 (n : ℕ) (hl : 4389 ≤ n) (hu : n ≤ 4420) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨17, 8761, prime17, prime8761, rfl⟩
  · exact ⟨19, 8761, prime19, prime8761, rfl⟩
  · exact ⟨3, 8779, prime3, prime8779, rfl⟩
  · exact ⟨5, 8779, prime5, prime8779, rfl⟩
  · exact ⟨3, 8783, prime3, prime8783, rfl⟩
  · exact ⟨5, 8783, prime5, prime8783, rfl⟩
  · exact ⟨7, 8783, prime7, prime8783, rfl⟩
  · exact ⟨13, 8779, prime13, prime8779, rfl⟩
  · exact ⟨11, 8783, prime11, prime8783, rfl⟩
  · exact ⟨13, 8783, prime13, prime8783, rfl⟩
  · exact ⟨19, 8779, prime19, prime8779, rfl⟩
  · exact ⟨17, 8783, prime17, prime8783, rfl⟩
  · exact ⟨19, 8783, prime19, prime8783, rfl⟩
  · exact ⟨43, 8761, prime43, prime8761, rfl⟩
  · exact ⟨3, 8803, prime3, prime8803, rfl⟩
  · exact ⟨5, 8803, prime5, prime8803, rfl⟩
  · exact ⟨3, 8807, prime3, prime8807, rfl⟩
  · exact ⟨5, 8807, prime5, prime8807, rfl⟩
  · exact ⟨7, 8807, prime7, prime8807, rfl⟩
  · exact ⟨13, 8803, prime13, prime8803, rfl⟩
  · exact ⟨11, 8807, prime11, prime8807, rfl⟩
  · exact ⟨13, 8807, prime13, prime8807, rfl⟩
  · exact ⟨3, 8819, prime3, prime8819, rfl⟩
  · exact ⟨3, 8821, prime3, prime8821, rfl⟩
  · exact ⟨5, 8821, prime5, prime8821, rfl⟩
  · exact ⟨7, 8821, prime7, prime8821, rfl⟩
  · exact ⟨11, 8819, prime11, prime8819, rfl⟩
  · exact ⟨11, 8821, prime11, prime8821, rfl⟩
  · exact ⟨3, 8831, prime3, prime8831, rfl⟩
  · exact ⟨5, 8831, prime5, prime8831, rfl⟩
  · exact ⟨7, 8831, prime7, prime8831, rfl⟩
  · exact ⟨3, 8837, prime3, prime8837, rfl⟩

private theorem shard60 (n : ℕ) (hl : 4421 ≤ n) (hu : n ≤ 4452) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 8839, prime3, prime8839, rfl⟩
  · exact ⟨5, 8839, prime5, prime8839, rfl⟩
  · exact ⟨7, 8839, prime7, prime8839, rfl⟩
  · exact ⟨11, 8837, prime11, prime8837, rfl⟩
  · exact ⟨11, 8839, prime11, prime8839, rfl⟩
  · exact ⟨3, 8849, prime3, prime8849, rfl⟩
  · exact ⟨5, 8849, prime5, prime8849, rfl⟩
  · exact ⟨7, 8849, prime7, prime8849, rfl⟩
  · exact ⟨19, 8839, prime19, prime8839, rfl⟩
  · exact ⟨11, 8849, prime11, prime8849, rfl⟩
  · exact ⟨13, 8849, prime13, prime8849, rfl⟩
  · exact ⟨3, 8861, prime3, prime8861, rfl⟩
  · exact ⟨3, 8863, prime3, prime8863, rfl⟩
  · exact ⟨5, 8863, prime5, prime8863, rfl⟩
  · exact ⟨3, 8867, prime3, prime8867, rfl⟩
  · exact ⟨5, 8867, prime5, prime8867, rfl⟩
  · exact ⟨7, 8867, prime7, prime8867, rfl⟩
  · exact ⟨13, 8863, prime13, prime8863, rfl⟩
  · exact ⟨11, 8867, prime11, prime8867, rfl⟩
  · exact ⟨13, 8867, prime13, prime8867, rfl⟩
  · exact ⟨19, 8863, prime19, prime8863, rfl⟩
  · exact ⟨17, 8867, prime17, prime8867, rfl⟩
  · exact ⟨19, 8867, prime19, prime8867, rfl⟩
  · exact ⟨67, 8821, prime67, prime8821, rfl⟩
  · exact ⟨3, 8887, prime3, prime8887, rfl⟩
  · exact ⟨5, 8887, prime5, prime8887, rfl⟩
  · exact ⟨7, 8887, prime7, prime8887, rfl⟩
  · exact ⟨3, 8893, prime3, prime8893, rfl⟩
  · exact ⟨5, 8893, prime5, prime8893, rfl⟩
  · exact ⟨7, 8893, prime7, prime8893, rfl⟩
  · exact ⟨41, 8861, prime41, prime8861, rfl⟩
  · exact ⟨11, 8893, prime11, prime8893, rfl⟩

private theorem shard61 (n : ℕ) (hl : 4453 ≤ n) (hu : n ≤ 4484) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨13, 8893, prime13, prime8893, rfl⟩
  · exact ⟨41, 8867, prime41, prime8867, rfl⟩
  · exact ⟨17, 8893, prime17, prime8893, rfl⟩
  · exact ⟨19, 8893, prime19, prime8893, rfl⟩
  · exact ⟨47, 8867, prime47, prime8867, rfl⟩
  · exact ⟨23, 8893, prime23, prime8893, rfl⟩
  · exact ⟨31, 8887, prime31, prime8887, rfl⟩
  · exact ⟨53, 8867, prime53, prime8867, rfl⟩
  · exact ⟨29, 8893, prime29, prime8893, rfl⟩
  · exact ⟨31, 8893, prime31, prime8893, rfl⟩
  · exact ⟨3, 8923, prime3, prime8923, rfl⟩
  · exact ⟨5, 8923, prime5, prime8923, rfl⟩
  · exact ⟨7, 8923, prime7, prime8923, rfl⟩
  · exact ⟨3, 8929, prime3, prime8929, rfl⟩
  · exact ⟨5, 8929, prime5, prime8929, rfl⟩
  · exact ⟨3, 8933, prime3, prime8933, rfl⟩
  · exact ⟨5, 8933, prime5, prime8933, rfl⟩
  · exact ⟨7, 8933, prime7, prime8933, rfl⟩
  · exact ⟨13, 8929, prime13, prime8929, rfl⟩
  · exact ⟨3, 8941, prime3, prime8941, rfl⟩
  · exact ⟨5, 8941, prime5, prime8941, rfl⟩
  · exact ⟨7, 8941, prime7, prime8941, rfl⟩
  · exact ⟨17, 8933, prime17, prime8933, rfl⟩
  · exact ⟨11, 8941, prime11, prime8941, rfl⟩
  · exact ⟨3, 8951, prime3, prime8951, rfl⟩
  · exact ⟨5, 8951, prime5, prime8951, rfl⟩
  · exact ⟨7, 8951, prime7, prime8951, rfl⟩
  · exact ⟨19, 8941, prime19, prime8941, rfl⟩
  · exact ⟨11, 8951, prime11, prime8951, rfl⟩
  · exact ⟨13, 8951, prime13, prime8951, rfl⟩
  · exact ⟨3, 8963, prime3, prime8963, rfl⟩
  · exact ⟨5, 8963, prime5, prime8963, rfl⟩

private theorem shard62 (n : ℕ) (hl : 4485 ≤ n) (hu : n ≤ 4516) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨7, 8963, prime7, prime8963, rfl⟩
  · exact ⟨3, 8969, prime3, prime8969, rfl⟩
  · exact ⟨3, 8971, prime3, prime8971, rfl⟩
  · exact ⟨5, 8971, prime5, prime8971, rfl⟩
  · exact ⟨7, 8971, prime7, prime8971, rfl⟩
  · exact ⟨11, 8969, prime11, prime8969, rfl⟩
  · exact ⟨11, 8971, prime11, prime8971, rfl⟩
  · exact ⟨13, 8971, prime13, prime8971, rfl⟩
  · exact ⟨17, 8969, prime17, prime8969, rfl⟩
  · exact ⟨17, 8971, prime17, prime8971, rfl⟩
  · exact ⟨19, 8971, prime19, prime8971, rfl⟩
  · exact ⟨23, 8969, prime23, prime8969, rfl⟩
  · exact ⟨23, 8971, prime23, prime8971, rfl⟩
  · exact ⟨67, 8929, prime67, prime8929, rfl⟩
  · exact ⟨29, 8969, prime29, prime8969, rfl⟩
  · exact ⟨29, 8971, prime29, prime8971, rfl⟩
  · exact ⟨3, 8999, prime3, prime8999, rfl⟩
  · exact ⟨3, 9001, prime3, prime9001, rfl⟩
  · exact ⟨5, 9001, prime5, prime9001, rfl⟩
  · exact ⟨7, 9001, prime7, prime9001, rfl⟩
  · exact ⟨3, 9007, prime3, prime9007, rfl⟩
  · exact ⟨5, 9007, prime5, prime9007, rfl⟩
  · exact ⟨3, 9011, prime3, prime9011, rfl⟩
  · exact ⟨3, 9013, prime3, prime9013, rfl⟩
  · exact ⟨5, 9013, prime5, prime9013, rfl⟩
  · exact ⟨7, 9013, prime7, prime9013, rfl⟩
  · exact ⟨11, 9011, prime11, prime9011, rfl⟩
  · exact ⟨11, 9013, prime11, prime9013, rfl⟩
  · exact ⟨13, 9013, prime13, prime9013, rfl⟩
  · exact ⟨17, 9011, prime17, prime9011, rfl⟩
  · exact ⟨17, 9013, prime17, prime9013, rfl⟩
  · exact ⟨3, 9029, prime3, prime9029, rfl⟩

private theorem shard63 (n : ℕ) (hl : 4517 ≤ n) (hu : n ≤ 4548) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 9029, prime5, prime9029, rfl⟩
  · exact ⟨7, 9029, prime7, prime9029, rfl⟩
  · exact ⟨31, 9007, prime31, prime9007, rfl⟩
  · exact ⟨11, 9029, prime11, prime9029, rfl⟩
  · exact ⟨13, 9029, prime13, prime9029, rfl⟩
  · exact ⟨3, 9041, prime3, prime9041, rfl⟩
  · exact ⟨3, 9043, prime3, prime9043, rfl⟩
  · exact ⟨5, 9043, prime5, prime9043, rfl⟩
  · exact ⟨7, 9043, prime7, prime9043, rfl⟩
  · exact ⟨3, 9049, prime3, prime9049, rfl⟩
  · exact ⟨5, 9049, prime5, prime9049, rfl⟩
  · exact ⟨7, 9049, prime7, prime9049, rfl⟩
  · exact ⟨17, 9041, prime17, prime9041, rfl⟩
  · exact ⟨11, 9049, prime11, prime9049, rfl⟩
  · exact ⟨3, 9059, prime3, prime9059, rfl⟩
  · exact ⟨5, 9059, prime5, prime9059, rfl⟩
  · exact ⟨7, 9059, prime7, prime9059, rfl⟩
  · exact ⟨19, 9049, prime19, prime9049, rfl⟩
  · exact ⟨3, 9067, prime3, prime9067, rfl⟩
  · exact ⟨5, 9067, prime5, prime9067, rfl⟩
  · exact ⟨7, 9067, prime7, prime9067, rfl⟩
  · exact ⟨17, 9059, prime17, prime9059, rfl⟩
  · exact ⟨11, 9067, prime11, prime9067, rfl⟩
  · exact ⟨13, 9067, prime13, prime9067, rfl⟩
  · exact ⟨23, 9059, prime23, prime9059, rfl⟩
  · exact ⟨17, 9067, prime17, prime9067, rfl⟩
  · exact ⟨19, 9067, prime19, prime9067, rfl⟩
  · exact ⟨29, 9059, prime29, prime9059, rfl⟩
  · exact ⟨23, 9067, prime23, prime9067, rfl⟩
  · exact ⟨43, 9049, prime43, prime9049, rfl⟩
  · exact ⟨3, 9091, prime3, prime9091, rfl⟩
  · exact ⟨5, 9091, prime5, prime9091, rfl⟩

private theorem shard64 (n : ℕ) (hl : 4549 ≤ n) (hu : n ≤ 4580) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨7, 9091, prime7, prime9091, rfl⟩
  · exact ⟨41, 9059, prime41, prime9059, rfl⟩
  · exact ⟨11, 9091, prime11, prime9091, rfl⟩
  · exact ⟨13, 9091, prime13, prime9091, rfl⟩
  · exact ⟨3, 9103, prime3, prime9103, rfl⟩
  · exact ⟨5, 9103, prime5, prime9103, rfl⟩
  · exact ⟨7, 9103, prime7, prime9103, rfl⟩
  · exact ⟨3, 9109, prime3, prime9109, rfl⟩
  · exact ⟨5, 9109, prime5, prime9109, rfl⟩
  · exact ⟨7, 9109, prime7, prime9109, rfl⟩
  · exact ⟨59, 9059, prime59, prime9059, rfl⟩
  · exact ⟨11, 9109, prime11, prime9109, rfl⟩
  · exact ⟨13, 9109, prime13, prime9109, rfl⟩
  · exact ⟨83, 9041, prime83, prime9041, rfl⟩
  · exact ⟨17, 9109, prime17, prime9109, rfl⟩
  · exact ⟨19, 9109, prime19, prime9109, rfl⟩
  · exact ⟨3, 9127, prime3, prime9127, rfl⟩
  · exact ⟨5, 9127, prime5, prime9127, rfl⟩
  · exact ⟨7, 9127, prime7, prime9127, rfl⟩
  · exact ⟨3, 9133, prime3, prime9133, rfl⟩
  · exact ⟨5, 9133, prime5, prime9133, rfl⟩
  · exact ⟨3, 9137, prime3, prime9137, rfl⟩
  · exact ⟨5, 9137, prime5, prime9137, rfl⟩
  · exact ⟨7, 9137, prime7, prime9137, rfl⟩
  · exact ⟨13, 9133, prime13, prime9133, rfl⟩
  · exact ⟨11, 9137, prime11, prime9137, rfl⟩
  · exact ⟨13, 9137, prime13, prime9137, rfl⟩
  · exact ⟨19, 9133, prime19, prime9133, rfl⟩
  · exact ⟨3, 9151, prime3, prime9151, rfl⟩
  · exact ⟨5, 9151, prime5, prime9151, rfl⟩
  · exact ⟨7, 9151, prime7, prime9151, rfl⟩
  · exact ⟨3, 9157, prime3, prime9157, rfl⟩

private theorem shard65 (n : ℕ) (hl : 4581 ≤ n) (hu : n ≤ 4612) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 9157, prime5, prime9157, rfl⟩
  · exact ⟨3, 9161, prime3, prime9161, rfl⟩
  · exact ⟨5, 9161, prime5, prime9161, rfl⟩
  · exact ⟨7, 9161, prime7, prime9161, rfl⟩
  · exact ⟨13, 9157, prime13, prime9157, rfl⟩
  · exact ⟨11, 9161, prime11, prime9161, rfl⟩
  · exact ⟨13, 9161, prime13, prime9161, rfl⟩
  · exact ⟨3, 9173, prime3, prime9173, rfl⟩
  · exact ⟨5, 9173, prime5, prime9173, rfl⟩
  · exact ⟨7, 9173, prime7, prime9173, rfl⟩
  · exact ⟨31, 9151, prime31, prime9151, rfl⟩
  · exact ⟨3, 9181, prime3, prime9181, rfl⟩
  · exact ⟨5, 9181, prime5, prime9181, rfl⟩
  · exact ⟨7, 9181, prime7, prime9181, rfl⟩
  · exact ⟨3, 9187, prime3, prime9187, rfl⟩
  · exact ⟨5, 9187, prime5, prime9187, rfl⟩
  · exact ⟨7, 9187, prime7, prime9187, rfl⟩
  · exact ⟨23, 9173, prime23, prime9173, rfl⟩
  · exact ⟨11, 9187, prime11, prime9187, rfl⟩
  · exact ⟨13, 9187, prime13, prime9187, rfl⟩
  · exact ⟨3, 9199, prime3, prime9199, rfl⟩
  · exact ⟨5, 9199, prime5, prime9199, rfl⟩
  · exact ⟨3, 9203, prime3, prime9203, rfl⟩
  · exact ⟨5, 9203, prime5, prime9203, rfl⟩
  · exact ⟨7, 9203, prime7, prime9203, rfl⟩
  · exact ⟨3, 9209, prime3, prime9209, rfl⟩
  · exact ⟨5, 9209, prime5, prime9209, rfl⟩
  · exact ⟨7, 9209, prime7, prime9209, rfl⟩
  · exact ⟨19, 9199, prime19, prime9199, rfl⟩
  · exact ⟨11, 9209, prime11, prime9209, rfl⟩
  · exact ⟨13, 9209, prime13, prime9209, rfl⟩
  · exact ⟨3, 9221, prime3, prime9221, rfl⟩

private theorem shard66 (n : ℕ) (hl : 4613 ≤ n) (hu : n ≤ 4644) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 9221, prime5, prime9221, rfl⟩
  · exact ⟨7, 9221, prime7, prime9221, rfl⟩
  · exact ⟨3, 9227, prime3, prime9227, rfl⟩
  · exact ⟨5, 9227, prime5, prime9227, rfl⟩
  · exact ⟨7, 9227, prime7, prime9227, rfl⟩
  · exact ⟨37, 9199, prime37, prime9199, rfl⟩
  · exact ⟨11, 9227, prime11, prime9227, rfl⟩
  · exact ⟨13, 9227, prime13, prime9227, rfl⟩
  · exact ⟨3, 9239, prime3, prime9239, rfl⟩
  · exact ⟨3, 9241, prime3, prime9241, rfl⟩
  · exact ⟨5, 9241, prime5, prime9241, rfl⟩
  · exact ⟨7, 9241, prime7, prime9241, rfl⟩
  · exact ⟨11, 9239, prime11, prime9239, rfl⟩
  · exact ⟨11, 9241, prime11, prime9241, rfl⟩
  · exact ⟨13, 9241, prime13, prime9241, rfl⟩
  · exact ⟨17, 9239, prime17, prime9239, rfl⟩
  · exact ⟨17, 9241, prime17, prime9241, rfl⟩
  · exact ⟨3, 9257, prime3, prime9257, rfl⟩
  · exact ⟨5, 9257, prime5, prime9257, rfl⟩
  · exact ⟨7, 9257, prime7, prime9257, rfl⟩
  · exact ⟨67, 9199, prime67, prime9199, rfl⟩
  · exact ⟨11, 9257, prime11, prime9257, rfl⟩
  · exact ⟨13, 9257, prime13, prime9257, rfl⟩
  · exact ⟨31, 9241, prime31, prime9241, rfl⟩
  · exact ⟨17, 9257, prime17, prime9257, rfl⟩
  · exact ⟨19, 9257, prime19, prime9257, rfl⟩
  · exact ⟨37, 9241, prime37, prime9241, rfl⟩
  · exact ⟨3, 9277, prime3, prime9277, rfl⟩
  · exact ⟨5, 9277, prime5, prime9277, rfl⟩
  · exact ⟨3, 9281, prime3, prime9281, rfl⟩
  · exact ⟨3, 9283, prime3, prime9283, rfl⟩
  · exact ⟨5, 9283, prime5, prime9283, rfl⟩

private theorem shard67 (n : ℕ) (hl : 4645 ≤ n) (hu : n ≤ 4676) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨7, 9283, prime7, prime9283, rfl⟩
  · exact ⟨11, 9281, prime11, prime9281, rfl⟩
  · exact ⟨11, 9283, prime11, prime9283, rfl⟩
  · exact ⟨3, 9293, prime3, prime9293, rfl⟩
  · exact ⟨5, 9293, prime5, prime9293, rfl⟩
  · exact ⟨7, 9293, prime7, prime9293, rfl⟩
  · exact ⟨19, 9283, prime19, prime9283, rfl⟩
  · exact ⟨11, 9293, prime11, prime9293, rfl⟩
  · exact ⟨13, 9293, prime13, prime9293, rfl⟩
  · exact ⟨31, 9277, prime31, prime9277, rfl⟩
  · exact ⟨17, 9293, prime17, prime9293, rfl⟩
  · exact ⟨19, 9293, prime19, prime9293, rfl⟩
  · exact ⟨3, 9311, prime3, prime9311, rfl⟩
  · exact ⟨5, 9311, prime5, prime9311, rfl⟩
  · exact ⟨7, 9311, prime7, prime9311, rfl⟩
  · exact ⟨37, 9283, prime37, prime9283, rfl⟩
  · exact ⟨3, 9319, prime3, prime9319, rfl⟩
  · exact ⟨5, 9319, prime5, prime9319, rfl⟩
  · exact ⟨3, 9323, prime3, prime9323, rfl⟩
  · exact ⟨5, 9323, prime5, prime9323, rfl⟩
  · exact ⟨7, 9323, prime7, prime9323, rfl⟩
  · exact ⟨13, 9319, prime13, prime9319, rfl⟩
  · exact ⟨11, 9323, prime11, prime9323, rfl⟩
  · exact ⟨13, 9323, prime13, prime9323, rfl⟩
  · exact ⟨19, 9319, prime19, prime9319, rfl⟩
  · exact ⟨3, 9337, prime3, prime9337, rfl⟩
  · exact ⟨5, 9337, prime5, prime9337, rfl⟩
  · exact ⟨3, 9341, prime3, prime9341, rfl⟩
  · exact ⟨3, 9343, prime3, prime9343, rfl⟩
  · exact ⟨5, 9343, prime5, prime9343, rfl⟩
  · exact ⟨7, 9343, prime7, prime9343, rfl⟩
  · exact ⟨3, 9349, prime3, prime9349, rfl⟩

private theorem shard68 (n : ℕ) (hl : 4677 ≤ n) (hu : n ≤ 4708) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 9349, prime5, prime9349, rfl⟩
  · exact ⟨7, 9349, prime7, prime9349, rfl⟩
  · exact ⟨17, 9341, prime17, prime9341, rfl⟩
  · exact ⟨11, 9349, prime11, prime9349, rfl⟩
  · exact ⟨13, 9349, prime13, prime9349, rfl⟩
  · exact ⟨23, 9341, prime23, prime9341, rfl⟩
  · exact ⟨17, 9349, prime17, prime9349, rfl⟩
  · exact ⟨19, 9349, prime19, prime9349, rfl⟩
  · exact ⟨29, 9341, prime29, prime9341, rfl⟩
  · exact ⟨23, 9349, prime23, prime9349, rfl⟩
  · exact ⟨3, 9371, prime3, prime9371, rfl⟩
  · exact ⟨5, 9371, prime5, prime9371, rfl⟩
  · exact ⟨7, 9371, prime7, prime9371, rfl⟩
  · exact ⟨3, 9377, prime3, prime9377, rfl⟩
  · exact ⟨5, 9377, prime5, prime9377, rfl⟩
  · exact ⟨7, 9377, prime7, prime9377, rfl⟩
  · exact ⟨37, 9349, prime37, prime9349, rfl⟩
  · exact ⟨11, 9377, prime11, prime9377, rfl⟩
  · exact ⟨13, 9377, prime13, prime9377, rfl⟩
  · exact ⟨43, 9349, prime43, prime9349, rfl⟩
  · exact ⟨3, 9391, prime3, prime9391, rfl⟩
  · exact ⟨5, 9391, prime5, prime9391, rfl⟩
  · exact ⟨7, 9391, prime7, prime9391, rfl⟩
  · exact ⟨3, 9397, prime3, prime9397, rfl⟩
  · exact ⟨5, 9397, prime5, prime9397, rfl⟩
  · exact ⟨7, 9397, prime7, prime9397, rfl⟩
  · exact ⟨3, 9403, prime3, prime9403, rfl⟩
  · exact ⟨5, 9403, prime5, prime9403, rfl⟩
  · exact ⟨7, 9403, prime7, prime9403, rfl⟩
  · exact ⟨41, 9371, prime41, prime9371, rfl⟩
  · exact ⟨11, 9403, prime11, prime9403, rfl⟩
  · exact ⟨3, 9413, prime3, prime9413, rfl⟩

private theorem shard69 (n : ℕ) (hl : 4709 ≤ n) (hu : n ≤ 4740) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 9413, prime5, prime9413, rfl⟩
  · exact ⟨7, 9413, prime7, prime9413, rfl⟩
  · exact ⟨3, 9419, prime3, prime9419, rfl⟩
  · exact ⟨3, 9421, prime3, prime9421, rfl⟩
  · exact ⟨5, 9421, prime5, prime9421, rfl⟩
  · exact ⟨7, 9421, prime7, prime9421, rfl⟩
  · exact ⟨11, 9419, prime11, prime9419, rfl⟩
  · exact ⟨11, 9421, prime11, prime9421, rfl⟩
  · exact ⟨3, 9431, prime3, prime9431, rfl⟩
  · exact ⟨3, 9433, prime3, prime9433, rfl⟩
  · exact ⟨5, 9433, prime5, prime9433, rfl⟩
  · exact ⟨3, 9437, prime3, prime9437, rfl⟩
  · exact ⟨3, 9439, prime3, prime9439, rfl⟩
  · exact ⟨5, 9439, prime5, prime9439, rfl⟩
  · exact ⟨7, 9439, prime7, prime9439, rfl⟩
  · exact ⟨11, 9437, prime11, prime9437, rfl⟩
  · exact ⟨11, 9439, prime11, prime9439, rfl⟩
  · exact ⟨13, 9439, prime13, prime9439, rfl⟩
  · exact ⟨17, 9437, prime17, prime9437, rfl⟩
  · exact ⟨17, 9439, prime17, prime9439, rfl⟩
  · exact ⟨19, 9439, prime19, prime9439, rfl⟩
  · exact ⟨23, 9437, prime23, prime9437, rfl⟩
  · exact ⟨23, 9439, prime23, prime9439, rfl⟩
  · exact ⟨3, 9461, prime3, prime9461, rfl⟩
  · exact ⟨3, 9463, prime3, prime9463, rfl⟩
  · exact ⟨5, 9463, prime5, prime9463, rfl⟩
  · exact ⟨3, 9467, prime3, prime9467, rfl⟩
  · exact ⟨5, 9467, prime5, prime9467, rfl⟩
  · exact ⟨7, 9467, prime7, prime9467, rfl⟩
  · exact ⟨3, 9473, prime3, prime9473, rfl⟩
  · exact ⟨5, 9473, prime5, prime9473, rfl⟩
  · exact ⟨7, 9473, prime7, prime9473, rfl⟩

private theorem shard70 (n : ℕ) (hl : 4741 ≤ n) (hu : n ≤ 4772) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨3, 9479, prime3, prime9479, rfl⟩
  · exact ⟨5, 9479, prime5, prime9479, rfl⟩
  · exact ⟨7, 9479, prime7, prime9479, rfl⟩
  · exact ⟨67, 9421, prime67, prime9421, rfl⟩
  · exact ⟨11, 9479, prime11, prime9479, rfl⟩
  · exact ⟨13, 9479, prime13, prime9479, rfl⟩
  · exact ⟨3, 9491, prime3, prime9491, rfl⟩
  · exact ⟨5, 9491, prime5, prime9491, rfl⟩
  · exact ⟨7, 9491, prime7, prime9491, rfl⟩
  · exact ⟨3, 9497, prime3, prime9497, rfl⟩
  · exact ⟨5, 9497, prime5, prime9497, rfl⟩
  · exact ⟨7, 9497, prime7, prime9497, rfl⟩
  · exact ⟨43, 9463, prime43, prime9463, rfl⟩
  · exact ⟨11, 9497, prime11, prime9497, rfl⟩
  · exact ⟨13, 9497, prime13, prime9497, rfl⟩
  · exact ⟨73, 9439, prime73, prime9439, rfl⟩
  · exact ⟨3, 9511, prime3, prime9511, rfl⟩
  · exact ⟨5, 9511, prime5, prime9511, rfl⟩
  · exact ⟨7, 9511, prime7, prime9511, rfl⟩
  · exact ⟨23, 9497, prime23, prime9497, rfl⟩
  · exact ⟨11, 9511, prime11, prime9511, rfl⟩
  · exact ⟨3, 9521, prime3, prime9521, rfl⟩
  · exact ⟨5, 9521, prime5, prime9521, rfl⟩
  · exact ⟨7, 9521, prime7, prime9521, rfl⟩
  · exact ⟨19, 9511, prime19, prime9511, rfl⟩
  · exact ⟨11, 9521, prime11, prime9521, rfl⟩
  · exact ⟨13, 9521, prime13, prime9521, rfl⟩
  · exact ⟨3, 9533, prime3, prime9533, rfl⟩
  · exact ⟨5, 9533, prime5, prime9533, rfl⟩
  · exact ⟨7, 9533, prime7, prime9533, rfl⟩
  · exact ⟨3, 9539, prime3, prime9539, rfl⟩
  · exact ⟨5, 9539, prime5, prime9539, rfl⟩

private theorem shard71 (n : ℕ) (hl : 4773 ≤ n) (hu : n ≤ 4804) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨7, 9539, prime7, prime9539, rfl⟩
  · exact ⟨37, 9511, prime37, prime9511, rfl⟩
  · exact ⟨3, 9547, prime3, prime9547, rfl⟩
  · exact ⟨5, 9547, prime5, prime9547, rfl⟩
  · exact ⟨3, 9551, prime3, prime9551, rfl⟩
  · exact ⟨5, 9551, prime5, prime9551, rfl⟩
  · exact ⟨7, 9551, prime7, prime9551, rfl⟩
  · exact ⟨13, 9547, prime13, prime9547, rfl⟩
  · exact ⟨11, 9551, prime11, prime9551, rfl⟩
  · exact ⟨13, 9551, prime13, prime9551, rfl⟩
  · exact ⟨19, 9547, prime19, prime9547, rfl⟩
  · exact ⟨17, 9551, prime17, prime9551, rfl⟩
  · exact ⟨19, 9551, prime19, prime9551, rfl⟩
  · exact ⟨61, 9511, prime61, prime9511, rfl⟩
  · exact ⟨23, 9551, prime23, prime9551, rfl⟩
  · exact ⟨29, 9547, prime29, prime9547, rfl⟩
  · exact ⟨31, 9547, prime31, prime9547, rfl⟩
  · exact ⟨29, 9551, prime29, prime9551, rfl⟩
  · exact ⟨31, 9551, prime31, prime9551, rfl⟩
  · exact ⟨37, 9547, prime37, prime9547, rfl⟩
  · exact ⟨47, 9539, prime47, prime9539, rfl⟩
  · exact ⟨37, 9551, prime37, prime9551, rfl⟩
  · exact ⟨3, 9587, prime3, prime9587, rfl⟩
  · exact ⟨5, 9587, prime5, prime9587, rfl⟩
  · exact ⟨7, 9587, prime7, prime9587, rfl⟩
  · exact ⟨157, 9439, prime157, prime9439, rfl⟩
  · exact ⟨11, 9587, prime11, prime9587, rfl⟩
  · exact ⟨13, 9587, prime13, prime9587, rfl⟩
  · exact ⟨139, 9463, prime139, prime9463, rfl⟩
  · exact ⟨3, 9601, prime3, prime9601, rfl⟩
  · exact ⟨5, 9601, prime5, prime9601, rfl⟩
  · exact ⟨7, 9601, prime7, prime9601, rfl⟩

private theorem shard72 (n : ℕ) (hl : 4805 ≤ n) (hu : n ≤ 4836) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨23, 9587, prime23, prime9587, rfl⟩
  · exact ⟨11, 9601, prime11, prime9601, rfl⟩
  · exact ⟨13, 9601, prime13, prime9601, rfl⟩
  · exact ⟨3, 9613, prime3, prime9613, rfl⟩
  · exact ⟨5, 9613, prime5, prime9613, rfl⟩
  · exact ⟨7, 9613, prime7, prime9613, rfl⟩
  · exact ⟨3, 9619, prime3, prime9619, rfl⟩
  · exact ⟨5, 9619, prime5, prime9619, rfl⟩
  · exact ⟨3, 9623, prime3, prime9623, rfl⟩
  · exact ⟨5, 9623, prime5, prime9623, rfl⟩
  · exact ⟨7, 9623, prime7, prime9623, rfl⟩
  · exact ⟨3, 9629, prime3, prime9629, rfl⟩
  · exact ⟨3, 9631, prime3, prime9631, rfl⟩
  · exact ⟨5, 9631, prime5, prime9631, rfl⟩
  · exact ⟨7, 9631, prime7, prime9631, rfl⟩
  · exact ⟨11, 9629, prime11, prime9629, rfl⟩
  · exact ⟨11, 9631, prime11, prime9631, rfl⟩
  · exact ⟨13, 9631, prime13, prime9631, rfl⟩
  · exact ⟨3, 9643, prime3, prime9643, rfl⟩
  · exact ⟨5, 9643, prime5, prime9643, rfl⟩
  · exact ⟨7, 9643, prime7, prime9643, rfl⟩
  · exact ⟨3, 9649, prime3, prime9649, rfl⟩
  · exact ⟨5, 9649, prime5, prime9649, rfl⟩
  · exact ⟨7, 9649, prime7, prime9649, rfl⟩
  · exact ⟨29, 9629, prime29, prime9629, rfl⟩
  · exact ⟨11, 9649, prime11, prime9649, rfl⟩
  · exact ⟨13, 9649, prime13, prime9649, rfl⟩
  · exact ⟨3, 9661, prime3, prime9661, rfl⟩
  · exact ⟨5, 9661, prime5, prime9661, rfl⟩
  · exact ⟨7, 9661, prime7, prime9661, rfl⟩
  · exact ⟨41, 9629, prime41, prime9629, rfl⟩
  · exact ⟨11, 9661, prime11, prime9661, rfl⟩

private theorem shard73 (n : ℕ) (hl : 4837 ≤ n) (hu : n ≤ 4868) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨13, 9661, prime13, prime9661, rfl⟩
  · exact ⟨47, 9629, prime47, prime9629, rfl⟩
  · exact ⟨17, 9661, prime17, prime9661, rfl⟩
  · exact ⟨3, 9677, prime3, prime9677, rfl⟩
  · exact ⟨3, 9679, prime3, prime9679, rfl⟩
  · exact ⟨5, 9679, prime5, prime9679, rfl⟩
  · exact ⟨7, 9679, prime7, prime9679, rfl⟩
  · exact ⟨11, 9677, prime11, prime9677, rfl⟩
  · exact ⟨11, 9679, prime11, prime9679, rfl⟩
  · exact ⟨3, 9689, prime3, prime9689, rfl⟩
  · exact ⟨5, 9689, prime5, prime9689, rfl⟩
  · exact ⟨7, 9689, prime7, prime9689, rfl⟩
  · exact ⟨19, 9679, prime19, prime9679, rfl⟩
  · exact ⟨3, 9697, prime3, prime9697, rfl⟩
  · exact ⟨5, 9697, prime5, prime9697, rfl⟩
  · exact ⟨7, 9697, prime7, prime9697, rfl⟩
  · exact ⟨17, 9689, prime17, prime9689, rfl⟩
  · exact ⟨11, 9697, prime11, prime9697, rfl⟩
  · exact ⟨13, 9697, prime13, prime9697, rfl⟩
  · exact ⟨23, 9689, prime23, prime9689, rfl⟩
  · exact ⟨17, 9697, prime17, prime9697, rfl⟩
  · exact ⟨19, 9697, prime19, prime9697, rfl⟩
  · exact ⟨29, 9689, prime29, prime9689, rfl⟩
  · exact ⟨23, 9697, prime23, prime9697, rfl⟩
  · exact ⟨3, 9719, prime3, prime9719, rfl⟩
  · exact ⟨3, 9721, prime3, prime9721, rfl⟩
  · exact ⟨5, 9721, prime5, prime9721, rfl⟩
  · exact ⟨7, 9721, prime7, prime9721, rfl⟩
  · exact ⟨11, 9719, prime11, prime9719, rfl⟩
  · exact ⟨11, 9721, prime11, prime9721, rfl⟩
  · exact ⟨13, 9721, prime13, prime9721, rfl⟩
  · exact ⟨3, 9733, prime3, prime9733, rfl⟩

private theorem shard74 (n : ℕ) (hl : 4869 ≤ n) (hu : n ≤ 4900) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨5, 9733, prime5, prime9733, rfl⟩
  · exact ⟨7, 9733, prime7, prime9733, rfl⟩
  · exact ⟨3, 9739, prime3, prime9739, rfl⟩
  · exact ⟨5, 9739, prime5, prime9739, rfl⟩
  · exact ⟨3, 9743, prime3, prime9743, rfl⟩
  · exact ⟨5, 9743, prime5, prime9743, rfl⟩
  · exact ⟨7, 9743, prime7, prime9743, rfl⟩
  · exact ⟨3, 9749, prime3, prime9749, rfl⟩
  · exact ⟨5, 9749, prime5, prime9749, rfl⟩
  · exact ⟨7, 9749, prime7, prime9749, rfl⟩
  · exact ⟨19, 9739, prime19, prime9739, rfl⟩
  · exact ⟨11, 9749, prime11, prime9749, rfl⟩
  · exact ⟨13, 9749, prime13, prime9749, rfl⟩
  · exact ⟨31, 9733, prime31, prime9733, rfl⟩
  · exact ⟨17, 9749, prime17, prime9749, rfl⟩
  · exact ⟨19, 9749, prime19, prime9749, rfl⟩
  · exact ⟨3, 9767, prime3, prime9767, rfl⟩
  · exact ⟨3, 9769, prime3, prime9769, rfl⟩
  · exact ⟨5, 9769, prime5, prime9769, rfl⟩
  · exact ⟨7, 9769, prime7, prime9769, rfl⟩
  · exact ⟨11, 9767, prime11, prime9767, rfl⟩
  · exact ⟨11, 9769, prime11, prime9769, rfl⟩
  · exact ⟨13, 9769, prime13, prime9769, rfl⟩
  · exact ⟨3, 9781, prime3, prime9781, rfl⟩
  · exact ⟨5, 9781, prime5, prime9781, rfl⟩
  · exact ⟨7, 9781, prime7, prime9781, rfl⟩
  · exact ⟨3, 9787, prime3, prime9787, rfl⟩
  · exact ⟨5, 9787, prime5, prime9787, rfl⟩
  · exact ⟨3, 9791, prime3, prime9791, rfl⟩
  · exact ⟨5, 9791, prime5, prime9791, rfl⟩
  · exact ⟨7, 9791, prime7, prime9791, rfl⟩
  · exact ⟨13, 9787, prime13, prime9787, rfl⟩

private theorem shard75 (n : ℕ) (hl : 4901 ≤ n) (hu : n ≤ 4932) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨11, 9791, prime11, prime9791, rfl⟩
  · exact ⟨13, 9791, prime13, prime9791, rfl⟩
  · exact ⟨3, 9803, prime3, prime9803, rfl⟩
  · exact ⟨5, 9803, prime5, prime9803, rfl⟩
  · exact ⟨7, 9803, prime7, prime9803, rfl⟩
  · exact ⟨31, 9781, prime31, prime9781, rfl⟩
  · exact ⟨3, 9811, prime3, prime9811, rfl⟩
  · exact ⟨5, 9811, prime5, prime9811, rfl⟩
  · exact ⟨7, 9811, prime7, prime9811, rfl⟩
  · exact ⟨3, 9817, prime3, prime9817, rfl⟩
  · exact ⟨5, 9817, prime5, prime9817, rfl⟩
  · exact ⟨7, 9817, prime7, prime9817, rfl⟩
  · exact ⟨23, 9803, prime23, prime9803, rfl⟩
  · exact ⟨11, 9817, prime11, prime9817, rfl⟩
  · exact ⟨13, 9817, prime13, prime9817, rfl⟩
  · exact ⟨3, 9829, prime3, prime9829, rfl⟩
  · exact ⟨5, 9829, prime5, prime9829, rfl⟩
  · exact ⟨3, 9833, prime3, prime9833, rfl⟩
  · exact ⟨5, 9833, prime5, prime9833, rfl⟩
  · exact ⟨7, 9833, prime7, prime9833, rfl⟩
  · exact ⟨3, 9839, prime3, prime9839, rfl⟩
  · exact ⟨5, 9839, prime5, prime9839, rfl⟩
  · exact ⟨7, 9839, prime7, prime9839, rfl⟩
  · exact ⟨19, 9829, prime19, prime9829, rfl⟩
  · exact ⟨11, 9839, prime11, prime9839, rfl⟩
  · exact ⟨13, 9839, prime13, prime9839, rfl⟩
  · exact ⟨3, 9851, prime3, prime9851, rfl⟩
  · exact ⟨5, 9851, prime5, prime9851, rfl⟩
  · exact ⟨7, 9851, prime7, prime9851, rfl⟩
  · exact ⟨3, 9857, prime3, prime9857, rfl⟩
  · exact ⟨3, 9859, prime3, prime9859, rfl⟩
  · exact ⟨5, 9859, prime5, prime9859, rfl⟩

private theorem shard76 (n : ℕ) (hl : 4933 ≤ n) (hu : n ≤ 4964) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨7, 9859, prime7, prime9859, rfl⟩
  · exact ⟨11, 9857, prime11, prime9857, rfl⟩
  · exact ⟨11, 9859, prime11, prime9859, rfl⟩
  · exact ⟨13, 9859, prime13, prime9859, rfl⟩
  · exact ⟨3, 9871, prime3, prime9871, rfl⟩
  · exact ⟨5, 9871, prime5, prime9871, rfl⟩
  · exact ⟨7, 9871, prime7, prime9871, rfl⟩
  · exact ⟨23, 9857, prime23, prime9857, rfl⟩
  · exact ⟨11, 9871, prime11, prime9871, rfl⟩
  · exact ⟨13, 9871, prime13, prime9871, rfl⟩
  · exact ⟨3, 9883, prime3, prime9883, rfl⟩
  · exact ⟨5, 9883, prime5, prime9883, rfl⟩
  · exact ⟨3, 9887, prime3, prime9887, rfl⟩
  · exact ⟨5, 9887, prime5, prime9887, rfl⟩
  · exact ⟨7, 9887, prime7, prime9887, rfl⟩
  · exact ⟨13, 9883, prime13, prime9883, rfl⟩
  · exact ⟨11, 9887, prime11, prime9887, rfl⟩
  · exact ⟨13, 9887, prime13, prime9887, rfl⟩
  · exact ⟨19, 9883, prime19, prime9883, rfl⟩
  · exact ⟨3, 9901, prime3, prime9901, rfl⟩
  · exact ⟨5, 9901, prime5, prime9901, rfl⟩
  · exact ⟨7, 9901, prime7, prime9901, rfl⟩
  · exact ⟨3, 9907, prime3, prime9907, rfl⟩
  · exact ⟨5, 9907, prime5, prime9907, rfl⟩
  · exact ⟨7, 9907, prime7, prime9907, rfl⟩
  · exact ⟨29, 9887, prime29, prime9887, rfl⟩
  · exact ⟨11, 9907, prime11, prime9907, rfl⟩
  · exact ⟨13, 9907, prime13, prime9907, rfl⟩
  · exact ⟨71, 9851, prime71, prime9851, rfl⟩
  · exact ⟨17, 9907, prime17, prime9907, rfl⟩
  · exact ⟨3, 9923, prime3, prime9923, rfl⟩
  · exact ⟨5, 9923, prime5, prime9923, rfl⟩

private theorem shard77 (n : ℕ) (hl : 4965 ≤ n) (hu : n ≤ 4996) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨7, 9923, prime7, prime9923, rfl⟩
  · exact ⟨3, 9929, prime3, prime9929, rfl⟩
  · exact ⟨3, 9931, prime3, prime9931, rfl⟩
  · exact ⟨5, 9931, prime5, prime9931, rfl⟩
  · exact ⟨7, 9931, prime7, prime9931, rfl⟩
  · exact ⟨11, 9929, prime11, prime9929, rfl⟩
  · exact ⟨11, 9931, prime11, prime9931, rfl⟩
  · exact ⟨3, 9941, prime3, prime9941, rfl⟩
  · exact ⟨5, 9941, prime5, prime9941, rfl⟩
  · exact ⟨7, 9941, prime7, prime9941, rfl⟩
  · exact ⟨19, 9931, prime19, prime9931, rfl⟩
  · exact ⟨3, 9949, prime3, prime9949, rfl⟩
  · exact ⟨5, 9949, prime5, prime9949, rfl⟩
  · exact ⟨7, 9949, prime7, prime9949, rfl⟩
  · exact ⟨17, 9941, prime17, prime9941, rfl⟩
  · exact ⟨11, 9949, prime11, prime9949, rfl⟩
  · exact ⟨13, 9949, prime13, prime9949, rfl⟩
  · exact ⟨23, 9941, prime23, prime9941, rfl⟩
  · exact ⟨17, 9949, prime17, prime9949, rfl⟩
  · exact ⟨19, 9949, prime19, prime9949, rfl⟩
  · exact ⟨3, 9967, prime3, prime9967, rfl⟩
  · exact ⟨5, 9967, prime5, prime9967, rfl⟩
  · exact ⟨7, 9967, prime7, prime9967, rfl⟩
  · exact ⟨3, 9973, prime3, prime9973, rfl⟩
  · exact ⟨5, 9973, prime5, prime9973, rfl⟩
  · exact ⟨7, 9973, prime7, prime9973, rfl⟩
  · exact ⟨41, 9941, prime41, prime9941, rfl⟩
  · exact ⟨11, 9973, prime11, prime9973, rfl⟩
  · exact ⟨13, 9973, prime13, prime9973, rfl⟩
  · exact ⟨47, 9941, prime47, prime9941, rfl⟩
  · exact ⟨17, 9973, prime17, prime9973, rfl⟩
  · exact ⟨19, 9973, prime19, prime9973, rfl⟩

private theorem shard78 (n : ℕ) (hl : 4997 ≤ n) (hu : n ≤ 5000) :
    Specs.HasGoldbachPartition n := by
  interval_cases n
  · exact ⟨53, 9941, prime53, prime9941, rfl⟩
  · exact ⟨23, 9973, prime23, prime9973, rfl⟩
  · exact ⟨31, 9967, prime31, prime9967, rfl⟩
  · exact ⟨59, 9941, prime59, prime9941, rfl⟩

theorem goldbach_even_shard2_ok : BinaryGoldbachDag.Specs.GoldbachEvenShard2Spec := by
  intro n hl hu
  by_cases hs0_78 : n ≤ 3780
  · by_cases hs0_39 : n ≤ 3140
    · by_cases hs0_19 : n ≤ 2820
      · by_cases hs0_9 : n ≤ 2660
        · by_cases hs0_4 : n ≤ 2596
          · by_cases hs0_2 : n ≤ 2564
            · by_cases hs0_1 : n ≤ 2532
              · exact shard0 n (by omega) (by omega)
              · exact shard1 n (by omega) (by omega)
            · exact shard2 n (by omega) (by omega)
          · by_cases hs3_4 : n ≤ 2628
            · exact shard3 n (by omega) (by omega)
            · exact shard4 n (by omega) (by omega)
        · by_cases hs5_9 : n ≤ 2756
          · by_cases hs5_7 : n ≤ 2724
            · by_cases hs5_6 : n ≤ 2692
              · exact shard5 n (by omega) (by omega)
              · exact shard6 n (by omega) (by omega)
            · exact shard7 n (by omega) (by omega)
          · by_cases hs8_9 : n ≤ 2788
            · exact shard8 n (by omega) (by omega)
            · exact shard9 n (by omega) (by omega)
      · by_cases hs10_19 : n ≤ 2980
        · by_cases hs10_14 : n ≤ 2916
          · by_cases hs10_12 : n ≤ 2884
            · by_cases hs10_11 : n ≤ 2852
              · exact shard10 n (by omega) (by omega)
              · exact shard11 n (by omega) (by omega)
            · exact shard12 n (by omega) (by omega)
          · by_cases hs13_14 : n ≤ 2948
            · exact shard13 n (by omega) (by omega)
            · exact shard14 n (by omega) (by omega)
        · by_cases hs15_19 : n ≤ 3076
          · by_cases hs15_17 : n ≤ 3044
            · by_cases hs15_16 : n ≤ 3012
              · exact shard15 n (by omega) (by omega)
              · exact shard16 n (by omega) (by omega)
            · exact shard17 n (by omega) (by omega)
          · by_cases hs18_19 : n ≤ 3108
            · exact shard18 n (by omega) (by omega)
            · exact shard19 n (by omega) (by omega)
    · by_cases hs20_39 : n ≤ 3460
      · by_cases hs20_29 : n ≤ 3300
        · by_cases hs20_24 : n ≤ 3236
          · by_cases hs20_22 : n ≤ 3204
            · by_cases hs20_21 : n ≤ 3172
              · exact shard20 n (by omega) (by omega)
              · exact shard21 n (by omega) (by omega)
            · exact shard22 n (by omega) (by omega)
          · by_cases hs23_24 : n ≤ 3268
            · exact shard23 n (by omega) (by omega)
            · exact shard24 n (by omega) (by omega)
        · by_cases hs25_29 : n ≤ 3396
          · by_cases hs25_27 : n ≤ 3364
            · by_cases hs25_26 : n ≤ 3332
              · exact shard25 n (by omega) (by omega)
              · exact shard26 n (by omega) (by omega)
            · exact shard27 n (by omega) (by omega)
          · by_cases hs28_29 : n ≤ 3428
            · exact shard28 n (by omega) (by omega)
            · exact shard29 n (by omega) (by omega)
      · by_cases hs30_39 : n ≤ 3620
        · by_cases hs30_34 : n ≤ 3556
          · by_cases hs30_32 : n ≤ 3524
            · by_cases hs30_31 : n ≤ 3492
              · exact shard30 n (by omega) (by omega)
              · exact shard31 n (by omega) (by omega)
            · exact shard32 n (by omega) (by omega)
          · by_cases hs33_34 : n ≤ 3588
            · exact shard33 n (by omega) (by omega)
            · exact shard34 n (by omega) (by omega)
        · by_cases hs35_39 : n ≤ 3716
          · by_cases hs35_37 : n ≤ 3684
            · by_cases hs35_36 : n ≤ 3652
              · exact shard35 n (by omega) (by omega)
              · exact shard36 n (by omega) (by omega)
            · exact shard37 n (by omega) (by omega)
          · by_cases hs38_39 : n ≤ 3748
            · exact shard38 n (by omega) (by omega)
            · exact shard39 n (by omega) (by omega)
  · by_cases hs40_78 : n ≤ 4420
    · by_cases hs40_59 : n ≤ 4100
      · by_cases hs40_49 : n ≤ 3940
        · by_cases hs40_44 : n ≤ 3876
          · by_cases hs40_42 : n ≤ 3844
            · by_cases hs40_41 : n ≤ 3812
              · exact shard40 n (by omega) (by omega)
              · exact shard41 n (by omega) (by omega)
            · exact shard42 n (by omega) (by omega)
          · by_cases hs43_44 : n ≤ 3908
            · exact shard43 n (by omega) (by omega)
            · exact shard44 n (by omega) (by omega)
        · by_cases hs45_49 : n ≤ 4036
          · by_cases hs45_47 : n ≤ 4004
            · by_cases hs45_46 : n ≤ 3972
              · exact shard45 n (by omega) (by omega)
              · exact shard46 n (by omega) (by omega)
            · exact shard47 n (by omega) (by omega)
          · by_cases hs48_49 : n ≤ 4068
            · exact shard48 n (by omega) (by omega)
            · exact shard49 n (by omega) (by omega)
      · by_cases hs50_59 : n ≤ 4260
        · by_cases hs50_54 : n ≤ 4196
          · by_cases hs50_52 : n ≤ 4164
            · by_cases hs50_51 : n ≤ 4132
              · exact shard50 n (by omega) (by omega)
              · exact shard51 n (by omega) (by omega)
            · exact shard52 n (by omega) (by omega)
          · by_cases hs53_54 : n ≤ 4228
            · exact shard53 n (by omega) (by omega)
            · exact shard54 n (by omega) (by omega)
        · by_cases hs55_59 : n ≤ 4356
          · by_cases hs55_57 : n ≤ 4324
            · by_cases hs55_56 : n ≤ 4292
              · exact shard55 n (by omega) (by omega)
              · exact shard56 n (by omega) (by omega)
            · exact shard57 n (by omega) (by omega)
          · by_cases hs58_59 : n ≤ 4388
            · exact shard58 n (by omega) (by omega)
            · exact shard59 n (by omega) (by omega)
    · by_cases hs60_78 : n ≤ 4740
      · by_cases hs60_69 : n ≤ 4580
        · by_cases hs60_64 : n ≤ 4516
          · by_cases hs60_62 : n ≤ 4484
            · by_cases hs60_61 : n ≤ 4452
              · exact shard60 n (by omega) (by omega)
              · exact shard61 n (by omega) (by omega)
            · exact shard62 n (by omega) (by omega)
          · by_cases hs63_64 : n ≤ 4548
            · exact shard63 n (by omega) (by omega)
            · exact shard64 n (by omega) (by omega)
        · by_cases hs65_69 : n ≤ 4676
          · by_cases hs65_67 : n ≤ 4644
            · by_cases hs65_66 : n ≤ 4612
              · exact shard65 n (by omega) (by omega)
              · exact shard66 n (by omega) (by omega)
            · exact shard67 n (by omega) (by omega)
          · by_cases hs68_69 : n ≤ 4708
            · exact shard68 n (by omega) (by omega)
            · exact shard69 n (by omega) (by omega)
      · by_cases hs70_78 : n ≤ 4900
        · by_cases hs70_74 : n ≤ 4836
          · by_cases hs70_72 : n ≤ 4804
            · by_cases hs70_71 : n ≤ 4772
              · exact shard70 n (by omega) (by omega)
              · exact shard71 n (by omega) (by omega)
            · exact shard72 n (by omega) (by omega)
          · by_cases hs73_74 : n ≤ 4868
            · exact shard73 n (by omega) (by omega)
            · exact shard74 n (by omega) (by omega)
        · by_cases hs75_78 : n ≤ 4964
          · by_cases hs75_76 : n ≤ 4932
            · exact shard75 n (by omega) (by omega)
            · exact shard76 n (by omega) (by omega)
          · by_cases hs77_78 : n ≤ 4996
            · exact shard77 n (by omega) (by omega)
            · exact shard78 n (by omega) (by omega)

end BinaryGoldbachDag.GoldbachEvenShard2
