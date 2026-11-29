import OMAReductions.R_Erdos1145_erdos_1145_R1

open Set Filter Pointwise Topology AdditiveCombinatorics

open scoped Classical

namespace Racer1145

theorem ratio_bound (u v : ℕ → ℕ) (rv : StrictMono v)
    (h : Tendsto (fun n ↦ (u n : ℝ)/(v n : ℝ)) atTop (𝓝 1))
    (k : ℕ) (hk : 1≤k) : ∀ᶠ n in atTop, k*u n ≤ (k+1)*v n := by
  have pk : (0 : ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hh := (tendsto_order.1 h).2 (((k:ℝ)+1)/k) ((lt_div_iff₀ pk).2 (by linarith))
  filter_upwards [hh,eventually_ge_atTop 1] with n hcap hn
  have pos : 0<v n := lt_of_le_of_lt (Nat.zero_le _) (rv (by omega : 0<n))
  have hp : (0:ℝ)<v n := by exact_mod_cast pos
  have hc := (div_lt_iff₀ hp).1 hcap
  field_simp at hc
  exact_mod_cast (show (k:ℝ)*u n ≤ ((k:ℝ)+1)*v n by linarith only [hc])

theorem count_le (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite) (n : ℕ) :
    ((Finset.range (n+1)).filter (fun i => ∃ j, Nat.nth (· ∈ A) i + Nat.nth (· ∈ B) j = n)).card ≤
      ((𝟙_A ∗ 𝟙_B : ℕ → ℕ) n) := by
  classical
  have eqc : ((𝟙_A ∗ 𝟙_B : ℕ → ℕ) n) =
      ((Finset.HasAntidiagonal.antidiagonal n).filter (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ B)).card := by
    simp only [sumConv,indicatorOne,indicator,mul_ite,mul_one,mul_zero]
    push_cast [← ite_and,Finset.card_filter,and_comm]
    congr!
  rw [eqc]
  apply Finset.card_le_card_of_injOn (fun i => (Nat.nth (· ∈ A) i,n-Nat.nth (· ∈ A) i))
  · intro i hi
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
    have he : n-Nat.nth (· ∈ A) i = Nat.nth (· ∈ B) j := by omega
    apply Finset.mem_filter.mpr
    change ((Nat.nth (· ∈ A) i, n-Nat.nth (· ∈ A) i) ∈ Finset.HasAntidiagonal.antidiagonal n) ∧
      Nat.nth (· ∈ A) i ∈ A ∧ n-Nat.nth (· ∈ A) i ∈ B
    rw [he]
    exact ⟨by simpa using hj,Nat.nth_mem_of_infinite (p:=(· ∈ A)) hA i,
      Nat.nth_mem_of_infinite (p:=(· ∈ B)) hB j⟩
  · intro i _ j _ eq
    exact (Nat.nth_strictMono (p:=(· ∈ A)) hA).injective (congrArg Prod.fst eq)

end Racer1145

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1145_erdos_1145_R1.H1 := by
  classical
  intro hyp A B hA hB ratio basis
  let a := Nat.nth (· ∈ A)
  let b := Nat.nth (· ∈ B)
  have sa : StrictMono a := Nat.nth_strictMono hA
  have sb : StrictMono b := Nat.nth_strictMono hB
  have reverse : Tendsto (fun n => (b n:ℝ)/(a n:ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using ratio.inv₀ (by norm_num : (1:ℝ)≠0)
  have rat (k : ℕ) (hk : 1≤k) : ∃ N, ∀ n≥N, k*a n ≤ (k+1)*b n ∧ k*b n ≤ (k+1)*a n :=
    eventually_atTop.1 ((Racer1145.ratio_bound a b sb ratio k hk).and (Racer1145.ratio_bound b a sa reverse k hk))
  obtain ⟨N,hN⟩ := eventually_atTop.1 basis
  have sums : ∃ M, ∀ n≥M, ∃ i j, a i+b j=n := by
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨p,hp,q,hq,he⟩ := Set.mem_add.mp (hN n hn)
    obtain ⟨i,hi⟩ := Nat.subset_range_nth (p:=(· ∈ A)) hp
    obtain ⟨j,hj⟩ := Nat.subset_range_nth (p:=(· ∈ B)) hq
    exact ⟨i,j,by simpa only [a,b,hi,hj] using he⟩
  have unb := hyp a b (fun n => sa (Nat.lt_succ_self n)) (fun n => sb (Nat.lt_succ_self n)) rat sums
  apply ENat.eq_top_iff_forall_ge.2
  intro M
  apply le_limsup_of_frequently_le'
  apply frequently_atTop.2
  intro K
  obtain ⟨n,hn,h⟩ := unb M K
  refine ⟨n,hn,?_⟩
  exact_mod_cast h.trans (Racer1145.count_le A B hA hB n)
