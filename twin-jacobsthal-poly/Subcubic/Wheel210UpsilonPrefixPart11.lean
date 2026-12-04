import Subcubic.Wheel210UpsilonPrefixPart09

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.Wheel210.UpsilonFinite

theorem block_table_11 :
    wheelUpsilonUpperBlock 100000000 1824 32 = 660017505 ∧
    wheelUpsilonUpperBlock 100000000 1856 32 = 600641606 ∧
    wheelUpsilonUpperBlock 100000000 1888 32 = 857123301 ∧
    wheelUpsilonUpperBlock 100000000 1920 32 = 853119384 ∧
    wheelUpsilonUpperBlock 100000000 1952 32 = 662678217 ∧
    wheelUpsilonUpperBlock 100000000 1984 32 = 721934147 ∧
    wheelUpsilonUpperBlock 100000000 2016 32 = 852651641 ∧
    wheelUpsilonUpperBlock 100000000 2048 32 = 633562969 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1825 : wheelUpsilonUpperTerm 100000000 1825 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1826 : wheelUpsilonUpperTerm 100000000 1826 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1827 : wheelUpsilonUpperTerm 100000000 1827 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1828 : wheelUpsilonUpperTerm 100000000 1828 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1829 : wheelUpsilonUpperTerm 100000000 1829 = 110344828 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [31,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1830 : wheelUpsilonUpperTerm 100000000 1830 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1831 : wheelUpsilonUpperTerm 100000000 1831 = 100109290 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1831] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1832 : wheelUpsilonUpperTerm 100000000 1832 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1833 : wheelUpsilonUpperTerm 100000000 1833 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1834 : wheelUpsilonUpperTerm 100000000 1834 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1835 : wheelUpsilonUpperTerm 100000000 1835 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1836 : wheelUpsilonUpperTerm 100000000 1836 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1837 : wheelUpsilonUpperTerm 100000000 1837 = 121445784 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1838 : wheelUpsilonUpperTerm 100000000 1838 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1839 : wheelUpsilonUpperTerm 100000000 1839 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1840 : wheelUpsilonUpperTerm 100000000 1840 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1841 : wheelUpsilonUpperTerm 100000000 1841 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1842 : wheelUpsilonUpperTerm 100000000 1842 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1843 : wheelUpsilonUpperTerm 100000000 1843 = 113425926 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1844 : wheelUpsilonUpperTerm 100000000 1844 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1845 : wheelUpsilonUpperTerm 100000000 1845 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1846 : wheelUpsilonUpperTerm 100000000 1846 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1847 : wheelUpsilonUpperTerm 100000000 1847 = 100108343 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1847] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1848 : wheelUpsilonUpperTerm 100000000 1848 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1849 : wheelUpsilonUpperTerm 100000000 1849 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [43,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1850 : wheelUpsilonUpperTerm 100000000 1850 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1851 : wheelUpsilonUpperTerm 100000000 1851 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1852 : wheelUpsilonUpperTerm 100000000 1852 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1853 : wheelUpsilonUpperTerm 100000000 1853 = 114583334 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1854 : wheelUpsilonUpperTerm 100000000 1854 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1855 : wheelUpsilonUpperTerm 100000000 1855 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1856 : wheelUpsilonUpperTerm 100000000 1856 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1824 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1824 1 = 0 := wheelUpsilonUpperBlock_step b0 h1825
    have b2 : wheelUpsilonUpperBlock 100000000 1824 2 = 0 := wheelUpsilonUpperBlock_step b1 h1826
    have b3 : wheelUpsilonUpperBlock 100000000 1824 3 = 0 := wheelUpsilonUpperBlock_step b2 h1827
    have b4 : wheelUpsilonUpperBlock 100000000 1824 4 = 0 := wheelUpsilonUpperBlock_step b3 h1828
    have b5 : wheelUpsilonUpperBlock 100000000 1824 5 = 110344828 := wheelUpsilonUpperBlock_step b4 h1829
    have b6 : wheelUpsilonUpperBlock 100000000 1824 6 = 110344828 := wheelUpsilonUpperBlock_step b5 h1830
    have b7 : wheelUpsilonUpperBlock 100000000 1824 7 = 210454118 := wheelUpsilonUpperBlock_step b6 h1831
    have b8 : wheelUpsilonUpperBlock 100000000 1824 8 = 210454118 := wheelUpsilonUpperBlock_step b7 h1832
    have b9 : wheelUpsilonUpperBlock 100000000 1824 9 = 210454118 := wheelUpsilonUpperBlock_step b8 h1833
    have b10 : wheelUpsilonUpperBlock 100000000 1824 10 = 210454118 := wheelUpsilonUpperBlock_step b9 h1834
    have b11 : wheelUpsilonUpperBlock 100000000 1824 11 = 210454118 := wheelUpsilonUpperBlock_step b10 h1835
    have b12 : wheelUpsilonUpperBlock 100000000 1824 12 = 210454118 := wheelUpsilonUpperBlock_step b11 h1836
    have b13 : wheelUpsilonUpperBlock 100000000 1824 13 = 331899902 := wheelUpsilonUpperBlock_step b12 h1837
    have b14 : wheelUpsilonUpperBlock 100000000 1824 14 = 331899902 := wheelUpsilonUpperBlock_step b13 h1838
    have b15 : wheelUpsilonUpperBlock 100000000 1824 15 = 331899902 := wheelUpsilonUpperBlock_step b14 h1839
    have b16 : wheelUpsilonUpperBlock 100000000 1824 16 = 331899902 := wheelUpsilonUpperBlock_step b15 h1840
    have b17 : wheelUpsilonUpperBlock 100000000 1824 17 = 331899902 := wheelUpsilonUpperBlock_step b16 h1841
    have b18 : wheelUpsilonUpperBlock 100000000 1824 18 = 331899902 := wheelUpsilonUpperBlock_step b17 h1842
    have b19 : wheelUpsilonUpperBlock 100000000 1824 19 = 445325828 := wheelUpsilonUpperBlock_step b18 h1843
    have b20 : wheelUpsilonUpperBlock 100000000 1824 20 = 445325828 := wheelUpsilonUpperBlock_step b19 h1844
    have b21 : wheelUpsilonUpperBlock 100000000 1824 21 = 445325828 := wheelUpsilonUpperBlock_step b20 h1845
    have b22 : wheelUpsilonUpperBlock 100000000 1824 22 = 445325828 := wheelUpsilonUpperBlock_step b21 h1846
    have b23 : wheelUpsilonUpperBlock 100000000 1824 23 = 545434171 := wheelUpsilonUpperBlock_step b22 h1847
    have b24 : wheelUpsilonUpperBlock 100000000 1824 24 = 545434171 := wheelUpsilonUpperBlock_step b23 h1848
    have b25 : wheelUpsilonUpperBlock 100000000 1824 25 = 545434171 := wheelUpsilonUpperBlock_step b24 h1849
    have b26 : wheelUpsilonUpperBlock 100000000 1824 26 = 545434171 := wheelUpsilonUpperBlock_step b25 h1850
    have b27 : wheelUpsilonUpperBlock 100000000 1824 27 = 545434171 := wheelUpsilonUpperBlock_step b26 h1851
    have b28 : wheelUpsilonUpperBlock 100000000 1824 28 = 545434171 := wheelUpsilonUpperBlock_step b27 h1852
    have b29 : wheelUpsilonUpperBlock 100000000 1824 29 = 660017505 := wheelUpsilonUpperBlock_step b28 h1853
    have b30 : wheelUpsilonUpperBlock 100000000 1824 30 = 660017505 := wheelUpsilonUpperBlock_step b29 h1854
    have b31 : wheelUpsilonUpperBlock 100000000 1824 31 = 660017505 := wheelUpsilonUpperBlock_step b30 h1855
    have b32 : wheelUpsilonUpperBlock 100000000 1824 32 = 660017505 := wheelUpsilonUpperBlock_step b31 h1856
    exact b32
  ·
    have h1857 : wheelUpsilonUpperTerm 100000000 1857 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1858 : wheelUpsilonUpperTerm 100000000 1858 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1859 : wheelUpsilonUpperTerm 100000000 1859 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1860 : wheelUpsilonUpperTerm 100000000 1860 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1861 : wheelUpsilonUpperTerm 100000000 1861 = 100107527 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1861] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1862 : wheelUpsilonUpperTerm 100000000 1862 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1863 : wheelUpsilonUpperTerm 100000000 1863 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1864 : wheelUpsilonUpperTerm 100000000 1864 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1865 : wheelUpsilonUpperTerm 100000000 1865 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1866 : wheelUpsilonUpperTerm 100000000 1866 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1867 : wheelUpsilonUpperTerm 100000000 1867 = 100107182 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1867] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1868 : wheelUpsilonUpperTerm 100000000 1868 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1869 : wheelUpsilonUpperTerm 100000000 1869 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1870 : wheelUpsilonUpperTerm 100000000 1870 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1871 : wheelUpsilonUpperTerm 100000000 1871 = 100106952 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1871] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1872 : wheelUpsilonUpperTerm 100000000 1872 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1873 : wheelUpsilonUpperTerm 100000000 1873 = 100106838 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1873] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1874 : wheelUpsilonUpperTerm 100000000 1874 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1875 : wheelUpsilonUpperTerm 100000000 1875 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1876 : wheelUpsilonUpperTerm 100000000 1876 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1877 : wheelUpsilonUpperTerm 100000000 1877 = 100106610 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1877] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1878 : wheelUpsilonUpperTerm 100000000 1878 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1879 : wheelUpsilonUpperTerm 100000000 1879 = 100106497 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1879] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1880 : wheelUpsilonUpperTerm 100000000 1880 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1881 : wheelUpsilonUpperTerm 100000000 1881 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1882 : wheelUpsilonUpperTerm 100000000 1882 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1883 : wheelUpsilonUpperTerm 100000000 1883 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1884 : wheelUpsilonUpperTerm 100000000 1884 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1885 : wheelUpsilonUpperTerm 100000000 1885 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1886 : wheelUpsilonUpperTerm 100000000 1886 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1887 : wheelUpsilonUpperTerm 100000000 1887 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1888 : wheelUpsilonUpperTerm 100000000 1888 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1856 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1856 1 = 0 := wheelUpsilonUpperBlock_step b0 h1857
    have b2 : wheelUpsilonUpperBlock 100000000 1856 2 = 0 := wheelUpsilonUpperBlock_step b1 h1858
    have b3 : wheelUpsilonUpperBlock 100000000 1856 3 = 0 := wheelUpsilonUpperBlock_step b2 h1859
    have b4 : wheelUpsilonUpperBlock 100000000 1856 4 = 0 := wheelUpsilonUpperBlock_step b3 h1860
    have b5 : wheelUpsilonUpperBlock 100000000 1856 5 = 100107527 := wheelUpsilonUpperBlock_step b4 h1861
    have b6 : wheelUpsilonUpperBlock 100000000 1856 6 = 100107527 := wheelUpsilonUpperBlock_step b5 h1862
    have b7 : wheelUpsilonUpperBlock 100000000 1856 7 = 100107527 := wheelUpsilonUpperBlock_step b6 h1863
    have b8 : wheelUpsilonUpperBlock 100000000 1856 8 = 100107527 := wheelUpsilonUpperBlock_step b7 h1864
    have b9 : wheelUpsilonUpperBlock 100000000 1856 9 = 100107527 := wheelUpsilonUpperBlock_step b8 h1865
    have b10 : wheelUpsilonUpperBlock 100000000 1856 10 = 100107527 := wheelUpsilonUpperBlock_step b9 h1866
    have b11 : wheelUpsilonUpperBlock 100000000 1856 11 = 200214709 := wheelUpsilonUpperBlock_step b10 h1867
    have b12 : wheelUpsilonUpperBlock 100000000 1856 12 = 200214709 := wheelUpsilonUpperBlock_step b11 h1868
    have b13 : wheelUpsilonUpperBlock 100000000 1856 13 = 200214709 := wheelUpsilonUpperBlock_step b12 h1869
    have b14 : wheelUpsilonUpperBlock 100000000 1856 14 = 200214709 := wheelUpsilonUpperBlock_step b13 h1870
    have b15 : wheelUpsilonUpperBlock 100000000 1856 15 = 300321661 := wheelUpsilonUpperBlock_step b14 h1871
    have b16 : wheelUpsilonUpperBlock 100000000 1856 16 = 300321661 := wheelUpsilonUpperBlock_step b15 h1872
    have b17 : wheelUpsilonUpperBlock 100000000 1856 17 = 400428499 := wheelUpsilonUpperBlock_step b16 h1873
    have b18 : wheelUpsilonUpperBlock 100000000 1856 18 = 400428499 := wheelUpsilonUpperBlock_step b17 h1874
    have b19 : wheelUpsilonUpperBlock 100000000 1856 19 = 400428499 := wheelUpsilonUpperBlock_step b18 h1875
    have b20 : wheelUpsilonUpperBlock 100000000 1856 20 = 400428499 := wheelUpsilonUpperBlock_step b19 h1876
    have b21 : wheelUpsilonUpperBlock 100000000 1856 21 = 500535109 := wheelUpsilonUpperBlock_step b20 h1877
    have b22 : wheelUpsilonUpperBlock 100000000 1856 22 = 500535109 := wheelUpsilonUpperBlock_step b21 h1878
    have b23 : wheelUpsilonUpperBlock 100000000 1856 23 = 600641606 := wheelUpsilonUpperBlock_step b22 h1879
    have b24 : wheelUpsilonUpperBlock 100000000 1856 24 = 600641606 := wheelUpsilonUpperBlock_step b23 h1880
    have b25 : wheelUpsilonUpperBlock 100000000 1856 25 = 600641606 := wheelUpsilonUpperBlock_step b24 h1881
    have b26 : wheelUpsilonUpperBlock 100000000 1856 26 = 600641606 := wheelUpsilonUpperBlock_step b25 h1882
    have b27 : wheelUpsilonUpperBlock 100000000 1856 27 = 600641606 := wheelUpsilonUpperBlock_step b26 h1883
    have b28 : wheelUpsilonUpperBlock 100000000 1856 28 = 600641606 := wheelUpsilonUpperBlock_step b27 h1884
    have b29 : wheelUpsilonUpperBlock 100000000 1856 29 = 600641606 := wheelUpsilonUpperBlock_step b28 h1885
    have b30 : wheelUpsilonUpperBlock 100000000 1856 30 = 600641606 := wheelUpsilonUpperBlock_step b29 h1886
    have b31 : wheelUpsilonUpperBlock 100000000 1856 31 = 600641606 := wheelUpsilonUpperBlock_step b30 h1887
    have b32 : wheelUpsilonUpperBlock 100000000 1856 32 = 600641606 := wheelUpsilonUpperBlock_step b31 h1888
    exact b32
  ·
    have h1889 : wheelUpsilonUpperTerm 100000000 1889 = 100105933 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1889] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1890 : wheelUpsilonUpperTerm 100000000 1890 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1891 : wheelUpsilonUpperTerm 100000000 1891 = 110222223 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [31,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1892 : wheelUpsilonUpperTerm 100000000 1892 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1893 : wheelUpsilonUpperTerm 100000000 1893 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1894 : wheelUpsilonUpperTerm 100000000 1894 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1895 : wheelUpsilonUpperTerm 100000000 1895 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1896 : wheelUpsilonUpperTerm 100000000 1896 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1897 : wheelUpsilonUpperTerm 100000000 1897 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1898 : wheelUpsilonUpperTerm 100000000 1898 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1899 : wheelUpsilonUpperTerm 100000000 1899 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1900 : wheelUpsilonUpperTerm 100000000 1900 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1901 : wheelUpsilonUpperTerm 100000000 1901 = 100105264 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1901] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1902 : wheelUpsilonUpperTerm 100000000 1902 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1903 : wheelUpsilonUpperTerm 100000000 1903 = 121395349 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1904 : wheelUpsilonUpperTerm 100000000 1904 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1905 : wheelUpsilonUpperTerm 100000000 1905 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1906 : wheelUpsilonUpperTerm 100000000 1906 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1907 : wheelUpsilonUpperTerm 100000000 1907 = 100104932 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1907] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1908 : wheelUpsilonUpperTerm 100000000 1908 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1909 : wheelUpsilonUpperTerm 100000000 1909 = 111751663 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1910 : wheelUpsilonUpperTerm 100000000 1910 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1911 : wheelUpsilonUpperTerm 100000000 1911 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1912 : wheelUpsilonUpperTerm 100000000 1912 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1913 : wheelUpsilonUpperTerm 100000000 1913 = 100104603 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1913] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1914 : wheelUpsilonUpperTerm 100000000 1914 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1915 : wheelUpsilonUpperTerm 100000000 1915 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1916 : wheelUpsilonUpperTerm 100000000 1916 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1917 : wheelUpsilonUpperTerm 100000000 1917 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1918 : wheelUpsilonUpperTerm 100000000 1918 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1919 : wheelUpsilonUpperTerm 100000000 1919 = 113333334 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1920 : wheelUpsilonUpperTerm 100000000 1920 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1888 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1888 1 = 100105933 := wheelUpsilonUpperBlock_step b0 h1889
    have b2 : wheelUpsilonUpperBlock 100000000 1888 2 = 100105933 := wheelUpsilonUpperBlock_step b1 h1890
    have b3 : wheelUpsilonUpperBlock 100000000 1888 3 = 210328156 := wheelUpsilonUpperBlock_step b2 h1891
    have b4 : wheelUpsilonUpperBlock 100000000 1888 4 = 210328156 := wheelUpsilonUpperBlock_step b3 h1892
    have b5 : wheelUpsilonUpperBlock 100000000 1888 5 = 210328156 := wheelUpsilonUpperBlock_step b4 h1893
    have b6 : wheelUpsilonUpperBlock 100000000 1888 6 = 210328156 := wheelUpsilonUpperBlock_step b5 h1894
    have b7 : wheelUpsilonUpperBlock 100000000 1888 7 = 210328156 := wheelUpsilonUpperBlock_step b6 h1895
    have b8 : wheelUpsilonUpperBlock 100000000 1888 8 = 210328156 := wheelUpsilonUpperBlock_step b7 h1896
    have b9 : wheelUpsilonUpperBlock 100000000 1888 9 = 210328156 := wheelUpsilonUpperBlock_step b8 h1897
    have b10 : wheelUpsilonUpperBlock 100000000 1888 10 = 210328156 := wheelUpsilonUpperBlock_step b9 h1898
    have b11 : wheelUpsilonUpperBlock 100000000 1888 11 = 210328156 := wheelUpsilonUpperBlock_step b10 h1899
    have b12 : wheelUpsilonUpperBlock 100000000 1888 12 = 210328156 := wheelUpsilonUpperBlock_step b11 h1900
    have b13 : wheelUpsilonUpperBlock 100000000 1888 13 = 310433420 := wheelUpsilonUpperBlock_step b12 h1901
    have b14 : wheelUpsilonUpperBlock 100000000 1888 14 = 310433420 := wheelUpsilonUpperBlock_step b13 h1902
    have b15 : wheelUpsilonUpperBlock 100000000 1888 15 = 431828769 := wheelUpsilonUpperBlock_step b14 h1903
    have b16 : wheelUpsilonUpperBlock 100000000 1888 16 = 431828769 := wheelUpsilonUpperBlock_step b15 h1904
    have b17 : wheelUpsilonUpperBlock 100000000 1888 17 = 431828769 := wheelUpsilonUpperBlock_step b16 h1905
    have b18 : wheelUpsilonUpperBlock 100000000 1888 18 = 431828769 := wheelUpsilonUpperBlock_step b17 h1906
    have b19 : wheelUpsilonUpperBlock 100000000 1888 19 = 531933701 := wheelUpsilonUpperBlock_step b18 h1907
    have b20 : wheelUpsilonUpperBlock 100000000 1888 20 = 531933701 := wheelUpsilonUpperBlock_step b19 h1908
    have b21 : wheelUpsilonUpperBlock 100000000 1888 21 = 643685364 := wheelUpsilonUpperBlock_step b20 h1909
    have b22 : wheelUpsilonUpperBlock 100000000 1888 22 = 643685364 := wheelUpsilonUpperBlock_step b21 h1910
    have b23 : wheelUpsilonUpperBlock 100000000 1888 23 = 643685364 := wheelUpsilonUpperBlock_step b22 h1911
    have b24 : wheelUpsilonUpperBlock 100000000 1888 24 = 643685364 := wheelUpsilonUpperBlock_step b23 h1912
    have b25 : wheelUpsilonUpperBlock 100000000 1888 25 = 743789967 := wheelUpsilonUpperBlock_step b24 h1913
    have b26 : wheelUpsilonUpperBlock 100000000 1888 26 = 743789967 := wheelUpsilonUpperBlock_step b25 h1914
    have b27 : wheelUpsilonUpperBlock 100000000 1888 27 = 743789967 := wheelUpsilonUpperBlock_step b26 h1915
    have b28 : wheelUpsilonUpperBlock 100000000 1888 28 = 743789967 := wheelUpsilonUpperBlock_step b27 h1916
    have b29 : wheelUpsilonUpperBlock 100000000 1888 29 = 743789967 := wheelUpsilonUpperBlock_step b28 h1917
    have b30 : wheelUpsilonUpperBlock 100000000 1888 30 = 743789967 := wheelUpsilonUpperBlock_step b29 h1918
    have b31 : wheelUpsilonUpperBlock 100000000 1888 31 = 857123301 := wheelUpsilonUpperBlock_step b30 h1919
    have b32 : wheelUpsilonUpperBlock 100000000 1888 32 = 857123301 := wheelUpsilonUpperBlock_step b31 h1920
    exact b32
  ·
    have h1921 : wheelUpsilonUpperTerm 100000000 1921 = 114508929 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1922 : wheelUpsilonUpperTerm 100000000 1922 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1923 : wheelUpsilonUpperTerm 100000000 1923 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1924 : wheelUpsilonUpperTerm 100000000 1924 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1925 : wheelUpsilonUpperTerm 100000000 1925 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1926 : wheelUpsilonUpperTerm 100000000 1926 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1927 : wheelUpsilonUpperTerm 100000000 1927 = 109565218 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [41,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1928 : wheelUpsilonUpperTerm 100000000 1928 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1929 : wheelUpsilonUpperTerm 100000000 1929 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1930 : wheelUpsilonUpperTerm 100000000 1930 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1931 : wheelUpsilonUpperTerm 100000000 1931 = 100103627 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1931] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1932 : wheelUpsilonUpperTerm 100000000 1932 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1933 : wheelUpsilonUpperTerm 100000000 1933 = 100103520 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1933] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1934 : wheelUpsilonUpperTerm 100000000 1934 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1935 : wheelUpsilonUpperTerm 100000000 1935 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1936 : wheelUpsilonUpperTerm 100000000 1936 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1937 : wheelUpsilonUpperTerm 100000000 1937 = 118243244 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1938 : wheelUpsilonUpperTerm 100000000 1938 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1939 : wheelUpsilonUpperTerm 100000000 1939 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1940 : wheelUpsilonUpperTerm 100000000 1940 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1941 : wheelUpsilonUpperTerm 100000000 1941 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1942 : wheelUpsilonUpperTerm 100000000 1942 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1943 : wheelUpsilonUpperTerm 100000000 1943 = 110389611 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1944 : wheelUpsilonUpperTerm 100000000 1944 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1945 : wheelUpsilonUpperTerm 100000000 1945 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1946 : wheelUpsilonUpperTerm 100000000 1946 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1947 : wheelUpsilonUpperTerm 100000000 1947 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1948 : wheelUpsilonUpperTerm 100000000 1948 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1949 : wheelUpsilonUpperTerm 100000000 1949 = 100102670 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1949] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1950 : wheelUpsilonUpperTerm 100000000 1950 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1951 : wheelUpsilonUpperTerm 100000000 1951 = 100102565 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1951] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1952 : wheelUpsilonUpperTerm 100000000 1952 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1920 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1920 1 = 114508929 := wheelUpsilonUpperBlock_step b0 h1921
    have b2 : wheelUpsilonUpperBlock 100000000 1920 2 = 114508929 := wheelUpsilonUpperBlock_step b1 h1922
    have b3 : wheelUpsilonUpperBlock 100000000 1920 3 = 114508929 := wheelUpsilonUpperBlock_step b2 h1923
    have b4 : wheelUpsilonUpperBlock 100000000 1920 4 = 114508929 := wheelUpsilonUpperBlock_step b3 h1924
    have b5 : wheelUpsilonUpperBlock 100000000 1920 5 = 114508929 := wheelUpsilonUpperBlock_step b4 h1925
    have b6 : wheelUpsilonUpperBlock 100000000 1920 6 = 114508929 := wheelUpsilonUpperBlock_step b5 h1926
    have b7 : wheelUpsilonUpperBlock 100000000 1920 7 = 224074147 := wheelUpsilonUpperBlock_step b6 h1927
    have b8 : wheelUpsilonUpperBlock 100000000 1920 8 = 224074147 := wheelUpsilonUpperBlock_step b7 h1928
    have b9 : wheelUpsilonUpperBlock 100000000 1920 9 = 224074147 := wheelUpsilonUpperBlock_step b8 h1929
    have b10 : wheelUpsilonUpperBlock 100000000 1920 10 = 224074147 := wheelUpsilonUpperBlock_step b9 h1930
    have b11 : wheelUpsilonUpperBlock 100000000 1920 11 = 324177774 := wheelUpsilonUpperBlock_step b10 h1931
    have b12 : wheelUpsilonUpperBlock 100000000 1920 12 = 324177774 := wheelUpsilonUpperBlock_step b11 h1932
    have b13 : wheelUpsilonUpperBlock 100000000 1920 13 = 424281294 := wheelUpsilonUpperBlock_step b12 h1933
    have b14 : wheelUpsilonUpperBlock 100000000 1920 14 = 424281294 := wheelUpsilonUpperBlock_step b13 h1934
    have b15 : wheelUpsilonUpperBlock 100000000 1920 15 = 424281294 := wheelUpsilonUpperBlock_step b14 h1935
    have b16 : wheelUpsilonUpperBlock 100000000 1920 16 = 424281294 := wheelUpsilonUpperBlock_step b15 h1936
    have b17 : wheelUpsilonUpperBlock 100000000 1920 17 = 542524538 := wheelUpsilonUpperBlock_step b16 h1937
    have b18 : wheelUpsilonUpperBlock 100000000 1920 18 = 542524538 := wheelUpsilonUpperBlock_step b17 h1938
    have b19 : wheelUpsilonUpperBlock 100000000 1920 19 = 542524538 := wheelUpsilonUpperBlock_step b18 h1939
    have b20 : wheelUpsilonUpperBlock 100000000 1920 20 = 542524538 := wheelUpsilonUpperBlock_step b19 h1940
    have b21 : wheelUpsilonUpperBlock 100000000 1920 21 = 542524538 := wheelUpsilonUpperBlock_step b20 h1941
    have b22 : wheelUpsilonUpperBlock 100000000 1920 22 = 542524538 := wheelUpsilonUpperBlock_step b21 h1942
    have b23 : wheelUpsilonUpperBlock 100000000 1920 23 = 652914149 := wheelUpsilonUpperBlock_step b22 h1943
    have b24 : wheelUpsilonUpperBlock 100000000 1920 24 = 652914149 := wheelUpsilonUpperBlock_step b23 h1944
    have b25 : wheelUpsilonUpperBlock 100000000 1920 25 = 652914149 := wheelUpsilonUpperBlock_step b24 h1945
    have b26 : wheelUpsilonUpperBlock 100000000 1920 26 = 652914149 := wheelUpsilonUpperBlock_step b25 h1946
    have b27 : wheelUpsilonUpperBlock 100000000 1920 27 = 652914149 := wheelUpsilonUpperBlock_step b26 h1947
    have b28 : wheelUpsilonUpperBlock 100000000 1920 28 = 652914149 := wheelUpsilonUpperBlock_step b27 h1948
    have b29 : wheelUpsilonUpperBlock 100000000 1920 29 = 753016819 := wheelUpsilonUpperBlock_step b28 h1949
    have b30 : wheelUpsilonUpperBlock 100000000 1920 30 = 753016819 := wheelUpsilonUpperBlock_step b29 h1950
    have b31 : wheelUpsilonUpperBlock 100000000 1920 31 = 853119384 := wheelUpsilonUpperBlock_step b30 h1951
    have b32 : wheelUpsilonUpperBlock 100000000 1920 32 = 853119384 := wheelUpsilonUpperBlock_step b31 h1952
    exact b32
  ·
    have h1953 : wheelUpsilonUpperTerm 100000000 1953 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1954 : wheelUpsilonUpperTerm 100000000 1954 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1955 : wheelUpsilonUpperTerm 100000000 1955 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1956 : wheelUpsilonUpperTerm 100000000 1956 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1957 : wheelUpsilonUpperTerm 100000000 1957 = 113289761 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1958 : wheelUpsilonUpperTerm 100000000 1958 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1959 : wheelUpsilonUpperTerm 100000000 1959 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1960 : wheelUpsilonUpperTerm 100000000 1960 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1961 : wheelUpsilonUpperTerm 100000000 1961 = 109615385 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [37,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1962 : wheelUpsilonUpperTerm 100000000 1962 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1963 : wheelUpsilonUpperTerm 100000000 1963 = 118222223 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1964 : wheelUpsilonUpperTerm 100000000 1964 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1965 : wheelUpsilonUpperTerm 100000000 1965 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1966 : wheelUpsilonUpperTerm 100000000 1966 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1967 : wheelUpsilonUpperTerm 100000000 1967 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1968 : wheelUpsilonUpperTerm 100000000 1968 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1969 : wheelUpsilonUpperTerm 100000000 1969 = 121348315 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1970 : wheelUpsilonUpperTerm 100000000 1970 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1971 : wheelUpsilonUpperTerm 100000000 1971 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1972 : wheelUpsilonUpperTerm 100000000 1972 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1973 : wheelUpsilonUpperTerm 100000000 1973 = 100101420 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1973] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1974 : wheelUpsilonUpperTerm 100000000 1974 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1975 : wheelUpsilonUpperTerm 100000000 1975 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1976 : wheelUpsilonUpperTerm 100000000 1976 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1977 : wheelUpsilonUpperTerm 100000000 1977 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1978 : wheelUpsilonUpperTerm 100000000 1978 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1979 : wheelUpsilonUpperTerm 100000000 1979 = 100101113 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1979] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1980 : wheelUpsilonUpperTerm 100000000 1980 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1981 : wheelUpsilonUpperTerm 100000000 1981 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1982 : wheelUpsilonUpperTerm 100000000 1982 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1983 : wheelUpsilonUpperTerm 100000000 1983 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1984 : wheelUpsilonUpperTerm 100000000 1984 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1952 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1952 1 = 0 := wheelUpsilonUpperBlock_step b0 h1953
    have b2 : wheelUpsilonUpperBlock 100000000 1952 2 = 0 := wheelUpsilonUpperBlock_step b1 h1954
    have b3 : wheelUpsilonUpperBlock 100000000 1952 3 = 0 := wheelUpsilonUpperBlock_step b2 h1955
    have b4 : wheelUpsilonUpperBlock 100000000 1952 4 = 0 := wheelUpsilonUpperBlock_step b3 h1956
    have b5 : wheelUpsilonUpperBlock 100000000 1952 5 = 113289761 := wheelUpsilonUpperBlock_step b4 h1957
    have b6 : wheelUpsilonUpperBlock 100000000 1952 6 = 113289761 := wheelUpsilonUpperBlock_step b5 h1958
    have b7 : wheelUpsilonUpperBlock 100000000 1952 7 = 113289761 := wheelUpsilonUpperBlock_step b6 h1959
    have b8 : wheelUpsilonUpperBlock 100000000 1952 8 = 113289761 := wheelUpsilonUpperBlock_step b7 h1960
    have b9 : wheelUpsilonUpperBlock 100000000 1952 9 = 222905146 := wheelUpsilonUpperBlock_step b8 h1961
    have b10 : wheelUpsilonUpperBlock 100000000 1952 10 = 222905146 := wheelUpsilonUpperBlock_step b9 h1962
    have b11 : wheelUpsilonUpperBlock 100000000 1952 11 = 341127369 := wheelUpsilonUpperBlock_step b10 h1963
    have b12 : wheelUpsilonUpperBlock 100000000 1952 12 = 341127369 := wheelUpsilonUpperBlock_step b11 h1964
    have b13 : wheelUpsilonUpperBlock 100000000 1952 13 = 341127369 := wheelUpsilonUpperBlock_step b12 h1965
    have b14 : wheelUpsilonUpperBlock 100000000 1952 14 = 341127369 := wheelUpsilonUpperBlock_step b13 h1966
    have b15 : wheelUpsilonUpperBlock 100000000 1952 15 = 341127369 := wheelUpsilonUpperBlock_step b14 h1967
    have b16 : wheelUpsilonUpperBlock 100000000 1952 16 = 341127369 := wheelUpsilonUpperBlock_step b15 h1968
    have b17 : wheelUpsilonUpperBlock 100000000 1952 17 = 462475684 := wheelUpsilonUpperBlock_step b16 h1969
    have b18 : wheelUpsilonUpperBlock 100000000 1952 18 = 462475684 := wheelUpsilonUpperBlock_step b17 h1970
    have b19 : wheelUpsilonUpperBlock 100000000 1952 19 = 462475684 := wheelUpsilonUpperBlock_step b18 h1971
    have b20 : wheelUpsilonUpperBlock 100000000 1952 20 = 462475684 := wheelUpsilonUpperBlock_step b19 h1972
    have b21 : wheelUpsilonUpperBlock 100000000 1952 21 = 562577104 := wheelUpsilonUpperBlock_step b20 h1973
    have b22 : wheelUpsilonUpperBlock 100000000 1952 22 = 562577104 := wheelUpsilonUpperBlock_step b21 h1974
    have b23 : wheelUpsilonUpperBlock 100000000 1952 23 = 562577104 := wheelUpsilonUpperBlock_step b22 h1975
    have b24 : wheelUpsilonUpperBlock 100000000 1952 24 = 562577104 := wheelUpsilonUpperBlock_step b23 h1976
    have b25 : wheelUpsilonUpperBlock 100000000 1952 25 = 562577104 := wheelUpsilonUpperBlock_step b24 h1977
    have b26 : wheelUpsilonUpperBlock 100000000 1952 26 = 562577104 := wheelUpsilonUpperBlock_step b25 h1978
    have b27 : wheelUpsilonUpperBlock 100000000 1952 27 = 662678217 := wheelUpsilonUpperBlock_step b26 h1979
    have b28 : wheelUpsilonUpperBlock 100000000 1952 28 = 662678217 := wheelUpsilonUpperBlock_step b27 h1980
    have b29 : wheelUpsilonUpperBlock 100000000 1952 29 = 662678217 := wheelUpsilonUpperBlock_step b28 h1981
    have b30 : wheelUpsilonUpperBlock 100000000 1952 30 = 662678217 := wheelUpsilonUpperBlock_step b29 h1982
    have b31 : wheelUpsilonUpperBlock 100000000 1952 31 = 662678217 := wheelUpsilonUpperBlock_step b30 h1983
    have b32 : wheelUpsilonUpperBlock 100000000 1952 32 = 662678217 := wheelUpsilonUpperBlock_step b31 h1984
    exact b32
  ·
    have h1985 : wheelUpsilonUpperTerm 100000000 1985 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1986 : wheelUpsilonUpperTerm 100000000 1986 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1987 : wheelUpsilonUpperTerm 100000000 1987 = 100100705 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1987] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1988 : wheelUpsilonUpperTerm 100000000 1988 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1989 : wheelUpsilonUpperTerm 100000000 1989 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1990 : wheelUpsilonUpperTerm 100000000 1990 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1991 : wheelUpsilonUpperTerm 100000000 1991 = 121333334 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1992 : wheelUpsilonUpperTerm 100000000 1992 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1993 : wheelUpsilonUpperTerm 100000000 1993 = 100100402 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1993] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1994 : wheelUpsilonUpperTerm 100000000 1994 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1995 : wheelUpsilonUpperTerm 100000000 1995 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1996 : wheelUpsilonUpperTerm 100000000 1996 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1997 : wheelUpsilonUpperTerm 100000000 1997 = 100100201 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1997] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1998 : wheelUpsilonUpperTerm 100000000 1998 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1999 : wheelUpsilonUpperTerm 100000000 1999 = 100100101 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1999] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2000 : wheelUpsilonUpperTerm 100000000 2000 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2001 : wheelUpsilonUpperTerm 100000000 2001 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2002 : wheelUpsilonUpperTerm 100000000 2002 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2003 : wheelUpsilonUpperTerm 100000000 2003 = 100099901 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2003] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2004 : wheelUpsilonUpperTerm 100000000 2004 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2005 : wheelUpsilonUpperTerm 100000000 2005 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2006 : wheelUpsilonUpperTerm 100000000 2006 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2007 : wheelUpsilonUpperTerm 100000000 2007 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2008 : wheelUpsilonUpperTerm 100000000 2008 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2009 : wheelUpsilonUpperTerm 100000000 2009 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2010 : wheelUpsilonUpperTerm 100000000 2010 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2011 : wheelUpsilonUpperTerm 100000000 2011 = 100099503 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2011] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2012 : wheelUpsilonUpperTerm 100000000 2012 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2013 : wheelUpsilonUpperTerm 100000000 2013 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2014 : wheelUpsilonUpperTerm 100000000 2014 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2015 : wheelUpsilonUpperTerm 100000000 2015 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2016 : wheelUpsilonUpperTerm 100000000 2016 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1984 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1984 1 = 0 := wheelUpsilonUpperBlock_step b0 h1985
    have b2 : wheelUpsilonUpperBlock 100000000 1984 2 = 0 := wheelUpsilonUpperBlock_step b1 h1986
    have b3 : wheelUpsilonUpperBlock 100000000 1984 3 = 100100705 := wheelUpsilonUpperBlock_step b2 h1987
    have b4 : wheelUpsilonUpperBlock 100000000 1984 4 = 100100705 := wheelUpsilonUpperBlock_step b3 h1988
    have b5 : wheelUpsilonUpperBlock 100000000 1984 5 = 100100705 := wheelUpsilonUpperBlock_step b4 h1989
    have b6 : wheelUpsilonUpperBlock 100000000 1984 6 = 100100705 := wheelUpsilonUpperBlock_step b5 h1990
    have b7 : wheelUpsilonUpperBlock 100000000 1984 7 = 221434039 := wheelUpsilonUpperBlock_step b6 h1991
    have b8 : wheelUpsilonUpperBlock 100000000 1984 8 = 221434039 := wheelUpsilonUpperBlock_step b7 h1992
    have b9 : wheelUpsilonUpperBlock 100000000 1984 9 = 321534441 := wheelUpsilonUpperBlock_step b8 h1993
    have b10 : wheelUpsilonUpperBlock 100000000 1984 10 = 321534441 := wheelUpsilonUpperBlock_step b9 h1994
    have b11 : wheelUpsilonUpperBlock 100000000 1984 11 = 321534441 := wheelUpsilonUpperBlock_step b10 h1995
    have b12 : wheelUpsilonUpperBlock 100000000 1984 12 = 321534441 := wheelUpsilonUpperBlock_step b11 h1996
    have b13 : wheelUpsilonUpperBlock 100000000 1984 13 = 421634642 := wheelUpsilonUpperBlock_step b12 h1997
    have b14 : wheelUpsilonUpperBlock 100000000 1984 14 = 421634642 := wheelUpsilonUpperBlock_step b13 h1998
    have b15 : wheelUpsilonUpperBlock 100000000 1984 15 = 521734743 := wheelUpsilonUpperBlock_step b14 h1999
    have b16 : wheelUpsilonUpperBlock 100000000 1984 16 = 521734743 := wheelUpsilonUpperBlock_step b15 h2000
    have b17 : wheelUpsilonUpperBlock 100000000 1984 17 = 521734743 := wheelUpsilonUpperBlock_step b16 h2001
    have b18 : wheelUpsilonUpperBlock 100000000 1984 18 = 521734743 := wheelUpsilonUpperBlock_step b17 h2002
    have b19 : wheelUpsilonUpperBlock 100000000 1984 19 = 621834644 := wheelUpsilonUpperBlock_step b18 h2003
    have b20 : wheelUpsilonUpperBlock 100000000 1984 20 = 621834644 := wheelUpsilonUpperBlock_step b19 h2004
    have b21 : wheelUpsilonUpperBlock 100000000 1984 21 = 621834644 := wheelUpsilonUpperBlock_step b20 h2005
    have b22 : wheelUpsilonUpperBlock 100000000 1984 22 = 621834644 := wheelUpsilonUpperBlock_step b21 h2006
    have b23 : wheelUpsilonUpperBlock 100000000 1984 23 = 621834644 := wheelUpsilonUpperBlock_step b22 h2007
    have b24 : wheelUpsilonUpperBlock 100000000 1984 24 = 621834644 := wheelUpsilonUpperBlock_step b23 h2008
    have b25 : wheelUpsilonUpperBlock 100000000 1984 25 = 621834644 := wheelUpsilonUpperBlock_step b24 h2009
    have b26 : wheelUpsilonUpperBlock 100000000 1984 26 = 621834644 := wheelUpsilonUpperBlock_step b25 h2010
    have b27 : wheelUpsilonUpperBlock 100000000 1984 27 = 721934147 := wheelUpsilonUpperBlock_step b26 h2011
    have b28 : wheelUpsilonUpperBlock 100000000 1984 28 = 721934147 := wheelUpsilonUpperBlock_step b27 h2012
    have b29 : wheelUpsilonUpperBlock 100000000 1984 29 = 721934147 := wheelUpsilonUpperBlock_step b28 h2013
    have b30 : wheelUpsilonUpperBlock 100000000 1984 30 = 721934147 := wheelUpsilonUpperBlock_step b29 h2014
    have b31 : wheelUpsilonUpperBlock 100000000 1984 31 = 721934147 := wheelUpsilonUpperBlock_step b30 h2015
    have b32 : wheelUpsilonUpperBlock 100000000 1984 32 = 721934147 := wheelUpsilonUpperBlock_step b31 h2016
    exact b32
  ·
    have h2017 : wheelUpsilonUpperTerm 100000000 2017 = 100099207 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2017] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2018 : wheelUpsilonUpperTerm 100000000 2018 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2019 : wheelUpsilonUpperTerm 100000000 2019 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2020 : wheelUpsilonUpperTerm 100000000 2020 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2021 : wheelUpsilonUpperTerm 100000000 2021 = 109316771 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [43,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2022 : wheelUpsilonUpperTerm 100000000 2022 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2023 : wheelUpsilonUpperTerm 100000000 2023 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2024 : wheelUpsilonUpperTerm 100000000 2024 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2025 : wheelUpsilonUpperTerm 100000000 2025 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2026 : wheelUpsilonUpperTerm 100000000 2026 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2027 : wheelUpsilonUpperTerm 100000000 2027 = 100098717 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2027] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2028 : wheelUpsilonUpperTerm 100000000 2028 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2029 : wheelUpsilonUpperTerm 100000000 2029 = 100098620 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2029] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2030 : wheelUpsilonUpperTerm 100000000 2030 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2031 : wheelUpsilonUpperTerm 100000000 2031 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2032 : wheelUpsilonUpperTerm 100000000 2032 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2033 : wheelUpsilonUpperTerm 100000000 2033 = 113207548 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2034 : wheelUpsilonUpperTerm 100000000 2034 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2035 : wheelUpsilonUpperTerm 100000000 2035 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2036 : wheelUpsilonUpperTerm 100000000 2036 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2037 : wheelUpsilonUpperTerm 100000000 2037 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2038 : wheelUpsilonUpperTerm 100000000 2038 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2039 : wheelUpsilonUpperTerm 100000000 2039 = 100098136 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2039] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2040 : wheelUpsilonUpperTerm 100000000 2040 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2041 : wheelUpsilonUpperTerm 100000000 2041 = 118162394 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2042 : wheelUpsilonUpperTerm 100000000 2042 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2043 : wheelUpsilonUpperTerm 100000000 2043 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2044 : wheelUpsilonUpperTerm 100000000 2044 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2045 : wheelUpsilonUpperTerm 100000000 2045 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2046 : wheelUpsilonUpperTerm 100000000 2046 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2047 : wheelUpsilonUpperTerm 100000000 2047 = 111570248 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2048 : wheelUpsilonUpperTerm 100000000 2048 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2016 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2016 1 = 100099207 := wheelUpsilonUpperBlock_step b0 h2017
    have b2 : wheelUpsilonUpperBlock 100000000 2016 2 = 100099207 := wheelUpsilonUpperBlock_step b1 h2018
    have b3 : wheelUpsilonUpperBlock 100000000 2016 3 = 100099207 := wheelUpsilonUpperBlock_step b2 h2019
    have b4 : wheelUpsilonUpperBlock 100000000 2016 4 = 100099207 := wheelUpsilonUpperBlock_step b3 h2020
    have b5 : wheelUpsilonUpperBlock 100000000 2016 5 = 209415978 := wheelUpsilonUpperBlock_step b4 h2021
    have b6 : wheelUpsilonUpperBlock 100000000 2016 6 = 209415978 := wheelUpsilonUpperBlock_step b5 h2022
    have b7 : wheelUpsilonUpperBlock 100000000 2016 7 = 209415978 := wheelUpsilonUpperBlock_step b6 h2023
    have b8 : wheelUpsilonUpperBlock 100000000 2016 8 = 209415978 := wheelUpsilonUpperBlock_step b7 h2024
    have b9 : wheelUpsilonUpperBlock 100000000 2016 9 = 209415978 := wheelUpsilonUpperBlock_step b8 h2025
    have b10 : wheelUpsilonUpperBlock 100000000 2016 10 = 209415978 := wheelUpsilonUpperBlock_step b9 h2026
    have b11 : wheelUpsilonUpperBlock 100000000 2016 11 = 309514695 := wheelUpsilonUpperBlock_step b10 h2027
    have b12 : wheelUpsilonUpperBlock 100000000 2016 12 = 309514695 := wheelUpsilonUpperBlock_step b11 h2028
    have b13 : wheelUpsilonUpperBlock 100000000 2016 13 = 409613315 := wheelUpsilonUpperBlock_step b12 h2029
    have b14 : wheelUpsilonUpperBlock 100000000 2016 14 = 409613315 := wheelUpsilonUpperBlock_step b13 h2030
    have b15 : wheelUpsilonUpperBlock 100000000 2016 15 = 409613315 := wheelUpsilonUpperBlock_step b14 h2031
    have b16 : wheelUpsilonUpperBlock 100000000 2016 16 = 409613315 := wheelUpsilonUpperBlock_step b15 h2032
    have b17 : wheelUpsilonUpperBlock 100000000 2016 17 = 522820863 := wheelUpsilonUpperBlock_step b16 h2033
    have b18 : wheelUpsilonUpperBlock 100000000 2016 18 = 522820863 := wheelUpsilonUpperBlock_step b17 h2034
    have b19 : wheelUpsilonUpperBlock 100000000 2016 19 = 522820863 := wheelUpsilonUpperBlock_step b18 h2035
    have b20 : wheelUpsilonUpperBlock 100000000 2016 20 = 522820863 := wheelUpsilonUpperBlock_step b19 h2036
    have b21 : wheelUpsilonUpperBlock 100000000 2016 21 = 522820863 := wheelUpsilonUpperBlock_step b20 h2037
    have b22 : wheelUpsilonUpperBlock 100000000 2016 22 = 522820863 := wheelUpsilonUpperBlock_step b21 h2038
    have b23 : wheelUpsilonUpperBlock 100000000 2016 23 = 622918999 := wheelUpsilonUpperBlock_step b22 h2039
    have b24 : wheelUpsilonUpperBlock 100000000 2016 24 = 622918999 := wheelUpsilonUpperBlock_step b23 h2040
    have b25 : wheelUpsilonUpperBlock 100000000 2016 25 = 741081393 := wheelUpsilonUpperBlock_step b24 h2041
    have b26 : wheelUpsilonUpperBlock 100000000 2016 26 = 741081393 := wheelUpsilonUpperBlock_step b25 h2042
    have b27 : wheelUpsilonUpperBlock 100000000 2016 27 = 741081393 := wheelUpsilonUpperBlock_step b26 h2043
    have b28 : wheelUpsilonUpperBlock 100000000 2016 28 = 741081393 := wheelUpsilonUpperBlock_step b27 h2044
    have b29 : wheelUpsilonUpperBlock 100000000 2016 29 = 741081393 := wheelUpsilonUpperBlock_step b28 h2045
    have b30 : wheelUpsilonUpperBlock 100000000 2016 30 = 741081393 := wheelUpsilonUpperBlock_step b29 h2046
    have b31 : wheelUpsilonUpperBlock 100000000 2016 31 = 852651641 := wheelUpsilonUpperBlock_step b30 h2047
    have b32 : wheelUpsilonUpperBlock 100000000 2016 32 = 852651641 := wheelUpsilonUpperBlock_step b31 h2048
    exact b32
  ·
    have h2049 : wheelUpsilonUpperTerm 100000000 2049 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2050 : wheelUpsilonUpperTerm 100000000 2050 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2051 : wheelUpsilonUpperTerm 100000000 2051 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2052 : wheelUpsilonUpperTerm 100000000 2052 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2053 : wheelUpsilonUpperTerm 100000000 2053 = 100097466 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2053] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2054 : wheelUpsilonUpperTerm 100000000 2054 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2055 : wheelUpsilonUpperTerm 100000000 2055 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2056 : wheelUpsilonUpperTerm 100000000 2056 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2057 : wheelUpsilonUpperTerm 100000000 2057 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2058 : wheelUpsilonUpperTerm 100000000 2058 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2059 : wheelUpsilonUpperTerm 100000000 2059 = 110204082 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2060 : wheelUpsilonUpperTerm 100000000 2060 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2061 : wheelUpsilonUpperTerm 100000000 2061 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2062 : wheelUpsilonUpperTerm 100000000 2062 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2063 : wheelUpsilonUpperTerm 100000000 2063 = 100096994 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2063] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2064 : wheelUpsilonUpperTerm 100000000 2064 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2065 : wheelUpsilonUpperTerm 100000000 2065 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2066 : wheelUpsilonUpperTerm 100000000 2066 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2067 : wheelUpsilonUpperTerm 100000000 2067 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2068 : wheelUpsilonUpperTerm 100000000 2068 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2069 : wheelUpsilonUpperTerm 100000000 2069 = 100096712 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2069] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2070 : wheelUpsilonUpperTerm 100000000 2070 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2071 : wheelUpsilonUpperTerm 100000000 2071 = 113168725 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2072 : wheelUpsilonUpperTerm 100000000 2072 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2073 : wheelUpsilonUpperTerm 100000000 2073 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2074 : wheelUpsilonUpperTerm 100000000 2074 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2075 : wheelUpsilonUpperTerm 100000000 2075 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2076 : wheelUpsilonUpperTerm 100000000 2076 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2077 : wheelUpsilonUpperTerm 100000000 2077 = 109898990 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [31,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2078 : wheelUpsilonUpperTerm 100000000 2078 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2079 : wheelUpsilonUpperTerm 100000000 2079 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2080 : wheelUpsilonUpperTerm 100000000 2080 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2048 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2048 1 = 0 := wheelUpsilonUpperBlock_step b0 h2049
    have b2 : wheelUpsilonUpperBlock 100000000 2048 2 = 0 := wheelUpsilonUpperBlock_step b1 h2050
    have b3 : wheelUpsilonUpperBlock 100000000 2048 3 = 0 := wheelUpsilonUpperBlock_step b2 h2051
    have b4 : wheelUpsilonUpperBlock 100000000 2048 4 = 0 := wheelUpsilonUpperBlock_step b3 h2052
    have b5 : wheelUpsilonUpperBlock 100000000 2048 5 = 100097466 := wheelUpsilonUpperBlock_step b4 h2053
    have b6 : wheelUpsilonUpperBlock 100000000 2048 6 = 100097466 := wheelUpsilonUpperBlock_step b5 h2054
    have b7 : wheelUpsilonUpperBlock 100000000 2048 7 = 100097466 := wheelUpsilonUpperBlock_step b6 h2055
    have b8 : wheelUpsilonUpperBlock 100000000 2048 8 = 100097466 := wheelUpsilonUpperBlock_step b7 h2056
    have b9 : wheelUpsilonUpperBlock 100000000 2048 9 = 100097466 := wheelUpsilonUpperBlock_step b8 h2057
    have b10 : wheelUpsilonUpperBlock 100000000 2048 10 = 100097466 := wheelUpsilonUpperBlock_step b9 h2058
    have b11 : wheelUpsilonUpperBlock 100000000 2048 11 = 210301548 := wheelUpsilonUpperBlock_step b10 h2059
    have b12 : wheelUpsilonUpperBlock 100000000 2048 12 = 210301548 := wheelUpsilonUpperBlock_step b11 h2060
    have b13 : wheelUpsilonUpperBlock 100000000 2048 13 = 210301548 := wheelUpsilonUpperBlock_step b12 h2061
    have b14 : wheelUpsilonUpperBlock 100000000 2048 14 = 210301548 := wheelUpsilonUpperBlock_step b13 h2062
    have b15 : wheelUpsilonUpperBlock 100000000 2048 15 = 310398542 := wheelUpsilonUpperBlock_step b14 h2063
    have b16 : wheelUpsilonUpperBlock 100000000 2048 16 = 310398542 := wheelUpsilonUpperBlock_step b15 h2064
    have b17 : wheelUpsilonUpperBlock 100000000 2048 17 = 310398542 := wheelUpsilonUpperBlock_step b16 h2065
    have b18 : wheelUpsilonUpperBlock 100000000 2048 18 = 310398542 := wheelUpsilonUpperBlock_step b17 h2066
    have b19 : wheelUpsilonUpperBlock 100000000 2048 19 = 310398542 := wheelUpsilonUpperBlock_step b18 h2067
    have b20 : wheelUpsilonUpperBlock 100000000 2048 20 = 310398542 := wheelUpsilonUpperBlock_step b19 h2068
    have b21 : wheelUpsilonUpperBlock 100000000 2048 21 = 410495254 := wheelUpsilonUpperBlock_step b20 h2069
    have b22 : wheelUpsilonUpperBlock 100000000 2048 22 = 410495254 := wheelUpsilonUpperBlock_step b21 h2070
    have b23 : wheelUpsilonUpperBlock 100000000 2048 23 = 523663979 := wheelUpsilonUpperBlock_step b22 h2071
    have b24 : wheelUpsilonUpperBlock 100000000 2048 24 = 523663979 := wheelUpsilonUpperBlock_step b23 h2072
    have b25 : wheelUpsilonUpperBlock 100000000 2048 25 = 523663979 := wheelUpsilonUpperBlock_step b24 h2073
    have b26 : wheelUpsilonUpperBlock 100000000 2048 26 = 523663979 := wheelUpsilonUpperBlock_step b25 h2074
    have b27 : wheelUpsilonUpperBlock 100000000 2048 27 = 523663979 := wheelUpsilonUpperBlock_step b26 h2075
    have b28 : wheelUpsilonUpperBlock 100000000 2048 28 = 523663979 := wheelUpsilonUpperBlock_step b27 h2076
    have b29 : wheelUpsilonUpperBlock 100000000 2048 29 = 633562969 := wheelUpsilonUpperBlock_step b28 h2077
    have b30 : wheelUpsilonUpperBlock 100000000 2048 30 = 633562969 := wheelUpsilonUpperBlock_step b29 h2078
    have b31 : wheelUpsilonUpperBlock 100000000 2048 31 = 633562969 := wheelUpsilonUpperBlock_step b30 h2079
    have b32 : wheelUpsilonUpperBlock 100000000 2048 32 = 633562969 := wheelUpsilonUpperBlock_step b31 h2080
    exact b32

end Subcubic.Wheel210.UpsilonFinite
