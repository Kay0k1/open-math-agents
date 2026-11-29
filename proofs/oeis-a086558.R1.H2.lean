import OMAReductions.R_oeis_a086558_R1

/-!
# Step oeis-a086558.R1.H2

Every number in the list is prime. Numbers below `10 ^ 7` are checked by `norm_num`; each larger one by Lucas'
test (`lucas_primality` in Mathlib) with an explicit primitive root and the full factorization of `p - 1`, whose
large prime factors are certified the same way (a Pratt certificate). The certificates were computed with PARI/GP.
-/

namespace OMA.P_oeis_a086558_H2

/-- If a prime divides the product of a list of primes, it is one of them. -/
theorem prime_dvd_prod_of_forall {q : ℕ} (hq : q.Prime) :
    ∀ l : List ℕ, l.Forall Nat.Prime → q ∣ l.prod → q ∈ l
  | [], _, h => absurd (Nat.le_of_dvd one_pos h) (by have := hq.two_le; omega)
  | x :: t, hl, h => by
    rw [List.forall_cons] at hl
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hl.1).mp h))
    · exact List.mem_cons_of_mem _ (prime_dvd_prod_of_forall hq t hl.2 h)

/-- Lucas' test, with the prime factors of `p - 1` given as a list (with repetitions). -/
theorem lucas_list {p : ℕ} (a : ZMod p) (l : List ℕ) (hl : l.Forall Nat.Prime) (hprod : l.prod = p - 1)
    (ha : a ^ (p - 1) = 1) (hd : l.Forall (fun q => a ^ ((p - 1) / q) ≠ 1)) : p.Prime :=
  lucas_primality p a ha (fun q hq hqd =>
    List.forall_iff_forall_mem.mp hd q (prime_dvd_prod_of_forall hq l hl (hprod ▸ hqd)))

theorem prime_200000033 : (200000033 : ℕ).Prime :=
  lucas_list (p := 200000033) 3 [2, 2, 2, 2, 2, 97, 64433]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_550000001 : (550000001 : ℕ).Prime :=
  lucas_list (p := 550000001) 7 [2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 11]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_11000000021 : (11000000021 : ℕ).Prime :=
  lucas_list (p := 11000000021) 2 [2, 2, 5, 550000001]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, prime_550000001⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_503875969 : (503875969 : ℕ).Prime :=
  lucas_list (p := 503875969) 23 [2, 2, 2, 2, 2, 2, 2, 3, 1312177]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_1300000000021 : (1300000000021 : ℕ).Prime :=
  lucas_list (p := 1300000000021) 13 [2, 2, 3, 5, 43, 503875969]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_503875969⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_99990001 : (99990001 : ℕ).Prime :=
  lucas_list (p := 99990001) 13 [2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 11, 101]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_2000000000003 : (2000000000003 : ℕ).Prime :=
  lucas_list (p := 2000000000003) 2 [2, 73, 137, 99990001]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, prime_99990001⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_44776119403 : (44776119403 : ℕ).Prime :=
  lucas_list (p := 44776119403) 5 [2, 3, 3, 7, 59, 6023153]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_30000000000011 : (30000000000011 : ℕ).Prime :=
  lucas_list (p := 30000000000011) 10 [2, 5, 67, 44776119403]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, prime_44776119403⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_46181623 : (46181623 : ℕ).Prime :=
  lucas_list (p := 46181623) 3 [2, 3, 17, 17, 26633]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_10678391959799 : (10678391959799 : ℕ).Prime :=
  lucas_list (p := 10678391959799) 7 [2, 115613, 46181623]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, prime_46181623⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_17000000000000009 : (17000000000000009 : ℕ).Prime :=
  lucas_list (p := 17000000000000009) 3 [2, 2, 2, 199, 10678391959799]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_10678391959799⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_20000000000000003 : (20000000000000003 : ℕ).Prime :=
  lucas_list (p := 20000000000000003) 2 [2, 353, 449, 641, 1409, 69857]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_6817384543 : (6817384543 : ℕ).Prime :=
  lucas_list (p := 6817384543) 3 [2, 3, 151, 7524707]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_1900000000000000009 : (1900000000000000009 : ℕ).Prime :=
  lucas_list (p := 1900000000000000009) 7 [2, 2, 2, 3, 3, 11, 293, 1201, 6817384543]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_6817384543⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_66666667 : (66666667 : ℕ).Prime :=
  lucas_list (p := 66666667) 3 [2, 3, 11, 73, 101, 137]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_2000000011 : (2000000011 : ℕ).Prime :=
  lucas_list (p := 2000000011) 2 [2, 3, 5, 66666667]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, prime_66666667⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_177676801 : (177676801 : ℕ).Prime :=
  lucas_list (p := 177676801) 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 661]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_49038797077 : (49038797077 : ℕ).Prime :=
  lucas_list (p := 49038797077) 2 [2, 2, 3, 23, 177676801]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_177676801⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_30000000000000000041 : (30000000000000000041 : ℕ).Prime :=
  lucas_list (p := 30000000000000000041) 3 [2, 2, 2, 5, 7, 2184859, 49038797077]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_49038797077⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_13788887533 : (13788887533 : ℕ).Prime :=
  lucas_list (p := 13788887533) 5 [2, 2, 3, 7, 7, 37, 633797]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_201450463 : (201450463 : ℕ).Prime :=
  lucas_list (p := 201450463) 3 [2, 3, 31, 83, 13049]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_200000000000000000089 : (200000000000000000089 : ℕ).Prime :=
  lucas_list (p := 200000000000000000089) 34 [2, 2, 2, 3, 3, 201450463, 13788887533]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_201450463, prime_13788887533⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_7087795205191 : (7087795205191 : ℕ).Prime :=
  lucas_list (p := 7087795205191) 7 [2, 3, 5, 7, 257, 379, 419, 827]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_85053542462293 : (85053542462293 : ℕ).Prime :=
  lucas_list (p := 85053542462293) 5 [2, 2, 3, 7087795205191]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, prime_7087795205191⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_340214169849173 : (340214169849173 : ℕ).Prime :=
  lucas_list (p := 340214169849173) 2 [2, 2, 85053542462293]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, prime_85053542462293⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_23000000000000000000003 : (23000000000000000000003 : ℕ).Prime :=
  lucas_list (p := 23000000000000000000003) 2 [2, 7, 67, 72073, 340214169849173]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_340214169849173⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_43088699 : (43088699 : ℕ).Prime :=
  lucas_list (p := 43088699) 2 [2, 31, 694979]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_790569415043 : (790569415043 : ℕ).Prime :=
  lucas_list (p := 790569415043) 2 [2, 11, 103, 107, 3260591]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_1581138830087 : (1581138830087 : ℕ).Prime :=
  lucas_list (p := 1581138830087) 5 [2, 790569415043]
    (by simp only [List.Forall]; exact ⟨by norm_num, prime_790569415043⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_9999999900000001 : (9999999900000001 : ℕ).Prime :=
  lucas_list (p := 9999999900000001) 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 11, 73, 101, 137]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_2000000000000000000000003 : (2000000000000000000000003 : ℕ).Prime :=
  lucas_list (p := 2000000000000000000000003) 2 [2, 17, 5882353, 9999999900000001]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, prime_9999999900000001⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_646330423 : (646330423 : ℕ).Prime :=
  lucas_list (p := 646330423) 3 [2, 3, 173, 622669]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_20000000000021 : (20000000000021 : ℕ).Prime :=
  lucas_list (p := 20000000000021) 2 [2, 2, 5, 73, 137, 99990001]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_99990001⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_1822410991 : (1822410991 : ℕ).Prime :=
  lucas_list (p := 1822410991) 3 [2, 3, 3, 5, 61, 137, 2423]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_378880611391237201 : (378880611391237201 : ℕ).Prime :=
  lucas_list (p := 378880611391237201) 17 [2, 2, 2, 2, 3, 5, 5, 7, 71, 193, 277, 1039, 11437]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_29000000000000000000000000023 : (29000000000000000000000000023 : ℕ).Prime :=
  lucas_list (p := 29000000000000000000000000023) 3 [2, 3, 7, 1822410991, 378880611391237201]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1822410991, prime_378880611391237201⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_642507497 : (642507497 : ℕ).Prime :=
  lucas_list (p := 642507497) 3 [2, 2, 2, 19, 4227023]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_45403639 : (45403639 : ℕ).Prime :=
  lucas_list (p := 45403639) 6 [2, 3, 7, 593, 1823]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_145342678490237 : (145342678490237 : ℕ).Prime :=
  lucas_list (p := 145342678490237) 2 [2, 2, 800281, 45403639]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, prime_45403639⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_20000000000000000000000000131 : (20000000000000000000000000131 : ℕ).Prime :=
  lucas_list (p := 20000000000000000000000000131) 2 [2, 3, 5, 11, 11, 59, 642507497, 145342678490237]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_642507497, prime_145342678490237⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_10245462533 : (10245462533 : ℕ).Prime :=
  lucas_list (p := 10245462533) 2 [2, 2, 24061, 106453]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_2547279793 : (2547279793 : ℕ).Prime :=
  lucas_list (p := 2547279793) 5 [2, 2, 2, 2, 3, 3, 3, 79, 101, 739]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_234552687831667897 : (234552687831667897 : ℕ).Prime :=
  lucas_list (p := 234552687831667897) 5 [2, 2, 2, 3, 23, 31, 5381, 2547279793]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_2547279793⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

theorem prime_3100000000000000000000000000291 : (3100000000000000000000000000291 : ℕ).Prime :=
  lucas_list (p := 3100000000000000000000000000291) 3 [2, 3, 5, 43, 10245462533, 234552687831667897]
    (by simp only [List.Forall]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_10245462533, prime_234552687831667897⟩)
    (by norm_num) (by norm_num; reduce_mod_char)
    (by simp only [List.Forall]; exact ⟨by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide, by norm_num; reduce_mod_char; decide⟩)

end OMA.P_oeis_a086558_H2

open OMA.P_oeis_a086558_H2 in
theorem OMA.solution : OMA.R_oeis_a086558_R1.H2 := by
  unfold OMA.R_oeis_a086558_R1.H2
  refine List.forall_iff_forall_mem.mp ?_
  simp only [List.Forall]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_200000033, prime_11000000021, by norm_num, prime_1300000000021, prime_2000000000003, prime_30000000000011, by norm_num, prime_17000000000000009, prime_20000000000000003, prime_1900000000000000009, prime_2000000011, prime_30000000000000000041, prime_200000000000000000089, prime_23000000000000000000003, prime_43088699, prime_1581138830087, prime_2000000000000000000000003, prime_646330423, prime_20000000000021, prime_29000000000000000000000000023, prime_20000000000000000000000000131, prime_3100000000000000000000000000291⟩
