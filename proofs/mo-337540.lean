import OMAStatements.S_mo_337540

open OMA.S_mo_337540
open Set
open scoped Matrix NNReal

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def horiz (m : ℕ) : E (m+1) →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 (fun i : Fin m => p i.castSucc)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

private def snocReal {m : ℕ} (u : Fin m → ℝ) (t : ℝ) : Fin (m+1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) u t

@[simp] private theorem snocReal_castSucc {m : ℕ} (u : Fin m → ℝ) (t : ℝ) (i : Fin m) :
    snocReal u t i.castSucc = u i := by simp [snocReal]

@[simp] private theorem snocReal_last {m : ℕ} (u : Fin m → ℝ) (t : ℝ) :
    snocReal u t (Fin.last m) = t := by simp [snocReal]

@[simp] private theorem snocReal_zero {m : ℕ} [NeZero m] (u : Fin m → ℝ) (t : ℝ) :
    snocReal u t 0 = u 0 := by simp [snocReal]

private def liftPoint {m : ℕ} (u : E m) (t : ℝ) : E (m+1) :=
  WithLp.toLp 2 (snocReal (WithLp.ofLp u) t)

private noncomputable def flat (m : ℕ) : E m →L[ℝ] E (m+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => liftPoint p 0
      map_add' := by
        intro u v
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · change snocReal (WithLp.ofLp (u+v)) 0 (Fin.last m) =
            snocReal (WithLp.ofLp u) 0 (Fin.last m) + snocReal (WithLp.ofLp v) 0 (Fin.last m)
          simp
        · change snocReal (WithLp.ofLp (u+v)) 0 j.castSucc =
            snocReal (WithLp.ofLp u) 0 j.castSucc + snocReal (WithLp.ofLp v) 0 j.castSucc
          simp
      map_smul' := by
        intro a u
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · change snocReal (WithLp.ofLp (a • u)) 0 (Fin.last m) =
            a * snocReal (WithLp.ofLp u) 0 (Fin.last m)
          simp
        · change snocReal (WithLp.ofLp (a • u)) 0 j.castSucc =
            a * snocReal (WithLp.ofLp u) 0 j.castSucc
          simp }

private def vertical (m : ℕ) : E (m+1) := PiLp.single 2 (Fin.last m) 1

private theorem vertical_norm (m : ℕ) : ‖vertical m‖ = 1 := by simp [vertical, PiLp.norm_single]

private theorem split_point {m : ℕ} (z : E (m+1)) :
    z = flat m (horiz m z) + z (Fin.last m) • vertical m := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change z (Fin.last m) = snocReal _ 0 (Fin.last m) + z (Fin.last m) *
      (vertical m) (Fin.last m)
    simp [vertical]
  · change z j.castSucc = snocReal (fun j : Fin m => z j.castSucc) 0 j.castSucc +
      z (Fin.last m) * (vertical m) j.castSucc
    simp [vertical]

private theorem affine_chart (v : E 4) (hv : ‖v‖ = 1)
    (L₀ L₁ L₂ : E 4 →L[ℝ] ℝ) (a₀ a₁ a₂ : ℝ)
    (hv₀ : L₀ v = 1/2) (hv₁ : L₁ v = 1/2) (hv₂ : L₂ v = 1/2) :
    ∃ (F : E 3 → ℝ) (K : ℝ≥0), LipschitzWith K F ∧
      ∃ Q : E 4 ≃ₗᵢ[ℝ] E 4, ∀ p : E 4,
        (a₀ < L₀ p ∨ (a₁ < L₁ p ∧ a₂ < L₂ p)) ↔ F (horiz 3 (Q p)) < (Q p) (Fin.last 3) := by
  let Q : E 4 ≃ₗᵢ[ℝ] E 4 := (ℝ ∙ (v - vertical 3))ᗮ.reflection
  have hQ : Q v = vertical 3 := Submodule.reflection_sub (hv.trans (vertical_norm 3).symm)
  have he : Q.symm (vertical 3) = v := by rw [← hQ, Q.symm_apply_apply]
  let affine (L : E 4 →L[ℝ] ℝ) (a : ℝ) (u : E 3) : ℝ := 2*(a-L (Q.symm (flat 3 u)))
  have ha (L : E 4 →L[ℝ] ℝ) (a : ℝ) : ∃ K : ℝ≥0, LipschitzWith K (affine L a) := by
    let G : E 3 →L[ℝ] ℝ := (-2 : ℝ) • L.comp (Q.symm.toContinuousLinearMap.comp (flat 3))
    refine ⟨‖G‖₊, ?_⟩
    have hh := (LipschitzWith.const (α := E 3) (2*a)).add G.lipschitz
    have hfun : (fun u : E 3 => 2*a + G u) = affine L a := by
      funext u
      change 2*a + (-2)*L (Q.symm (flat 3 u)) = 2*(a-L (Q.symm (flat 3 u)))
      ring
    simpa [hfun] using hh
  obtain ⟨K₀,hK₀⟩ := ha L₀ a₀
  obtain ⟨K₁,hK₁⟩ := ha L₁ a₁
  obtain ⟨K₂,hK₂⟩ := ha L₂ a₂
  refine ⟨fun u => min (affine L₀ a₀ u) (max (affine L₁ a₁ u) (affine L₂ a₂ u)), _,
    hK₀.min (hK₁.max hK₂), Q, ?_⟩
  intro p
  have hsplit := congrArg Q.symm (split_point (Q p))
  rw [Q.symm_apply_apply, map_add, map_smul, he] at hsplit
  have hform (L : E 4 →L[ℝ] ℝ) (a : ℝ) (hL : L v = 1/2) :
      a < L p ↔ affine L a (horiz 3 (Q p)) < (Q p) (Fin.last 3) := by
    have hp := congrArg L hsplit
    rw [map_add, map_smul, hL, smul_eq_mul] at hp
    change a < L p ↔ 2*(a-L (Q.symm (flat 3 (horiz 3 (Q p))))) < (Q p) (Fin.last 3)
    constructor <;> intro H <;> linarith
  rw [hform L₀ a₀ hv₀, hform L₁ a₁ hv₁, hform L₂ a₂ hv₂, min_lt_iff, max_lt_iff]

private noncomputable def proj {n : ℕ} (i : Fin n) : E n →L[ℝ] ℝ := PiLp.proj 2 _ i

private def lower : Set (E 4) := {p | p 0 < 0 ∧ p 3 < 0}
private def upper : Set (E 4) := {p | 0 < p 0 ∧ 1 < p 3}
private def bridge : Set (E 4) := {p | 1 < p 1}
private def domain : Set (E 4) := bridge ∪ (lower ∪ upper)

private theorem lower_upper_property :
    IsOpen lower ∧ IsOpen upper ∧ IsOpen bridge ∧
      IsConnected lower ∧ IsConnected upper ∧ IsConnected bridge ∧
      (bridge ∩ lower).Nonempty ∧ (bridge ∩ upper).Nonempty := by
  have hL : (bridge ∩ lower).Nonempty := by
    refine ⟨WithLp.toLp 2 ![-1,2,0,-1], ?_⟩
    change (1:ℝ)<2 ∧ ((-1:ℝ)<0 ∧ (-1:ℝ)<0)
    norm_num
  have hU : (bridge ∩ upper).Nonempty := by
    refine ⟨WithLp.toLp 2 ![1,2,0,2], ?_⟩
    change (1:ℝ)<2 ∧ ((0:ℝ)<1 ∧ (1:ℝ)<2)
    norm_num
  have hoL : IsOpen lower :=
    (isOpen_lt (proj 0).continuous continuous_const).inter
      (isOpen_lt (proj 3).continuous continuous_const)
  have hoU : IsOpen upper :=
    (isOpen_lt continuous_const (proj 0).continuous).inter
      (isOpen_lt continuous_const (proj 3).continuous)
  have hoB : IsOpen bridge := isOpen_lt continuous_const (proj 1).continuous
  have hcL : Convex ℝ lower := (convex_halfSpace_lt (proj 0).toLinearMap.isLinear 0).inter
    (convex_halfSpace_lt (proj 3).toLinearMap.isLinear 0)
  have hcU : Convex ℝ upper := (convex_halfSpace_gt (proj 0).toLinearMap.isLinear 0).inter
    (convex_halfSpace_gt (proj 3).toLinearMap.isLinear 1)
  have hcB : Convex ℝ bridge := convex_halfSpace_gt (proj 1).toLinearMap.isLinear 1
  exact ⟨hoL,hoU,hoB, hcL.isConnected (hL.mono inter_subset_right),
    hcU.isConnected (hU.mono inter_subset_right), hcB.isConnected (hU.mono inter_subset_left), hL,hU⟩

private theorem unit_direction (b : Bool) :
    let v : E 4 := WithLp.toLp 2 ![if b then (1:ℝ)/2 else -1/2, 1/2, 1/2, if b then 1/2 else -1/2]
    ‖v‖ = 1 ∧ proj 1 v = 1/2 ∧ (if b then proj 0 else -proj 0) v = 1/2 ∧
      (if b then proj 3 else -proj 3) v = 1/2 := by
  dsimp only
  constructor
  · have hs : ‖(WithLp.toLp 2 ![if b then (1:ℝ)/2 else -1/2, 1/2, 1/2,
          if b then 1/2 else -1/2] : E 4)‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_one]
      cases b <;> norm_num [Fin.succ]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![if b then (1:ℝ)/2 else -1/2, 1/2, 1/2,
          if b then 1/2 else -1/2] : E 4)]
  · have hlast : (3 : Fin 4) = (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))) := by decide
    cases b
    · simp [proj, PiLp.proj_apply, hlast]
      norm_num
    · simp [proj, PiLp.proj_apply, hlast]

private theorem domain_lipschitz : IsLipschitzDomain (m := 3) domain := by
  obtain ⟨hoL,hoU,hoB,hcL,hcU,hcB,hL,hU⟩ := lower_upper_property
  refine ⟨hoB.union (hoL.union hoU), ?_, ?_⟩
  · rw [domain, ← union_assoc]
    exact IsConnected.union (hU.mono (by intro x hx; exact ⟨Or.inl hx.1, hx.2⟩))
      (IsConnected.union hL hcB hcL) hcU
  intro p _
  let b := decide (1/2 < p 3)
  let v : E 4 := WithLp.toLp 2 ![if b then (1:ℝ)/2 else -1/2, 1/2, 1/2, if b then 1/2 else -1/2]
  let L₁ : E 4 →L[ℝ] ℝ := if b then proj 0 else -proj 0
  let L₂ : E 4 →L[ℝ] ℝ := if b then proj 3 else -proj 3
  let a := if b then (1:ℝ) else 0
  obtain ⟨hv,hv₀,hv₁,hv₂⟩ := unit_direction b
  obtain ⟨F,K,hF,Q,hchart⟩ := affine_chart v hv (proj 1) L₁ L₂ 1 0 a hv₀ hv₁ hv₂
  refine ⟨1/4,by norm_num,F,K,hF,Q,?_⟩
  ext q
  change (q ∈ domain ∧ q ∈ Metric.ball p (1/4)) ↔
    (F (horiz 3 (Q q)) < (Q q) (Fin.last 3) ∧ q ∈ Metric.ball p (1/4))
  by_cases hq : q ∈ Metric.ball p (1/4)
  · rw [and_iff_left hq, and_iff_left hq, ← hchart q]
    have hdist : |q 3-p 3| ≤ dist q p := by
      rw [dist_eq_norm]
      exact PiLp.norm_apply_le (q-p) (3 : Fin 4)
    have hlt : |q 3-p 3| < 1/4 := hdist.trans_lt hq
    have hs := abs_lt.mp hlt
    by_cases h : 1/2 < p 3
    · have hnot : ¬ q 3 < 0 := by linarith
      have hb : b = true := by exact decide_eq_true h
      simp only [L₁, L₂, a, hb, if_true]
      change (1 < q 1 ∨ (q 0 < 0 ∧ q 3 < 0) ∨ (0 < q 0 ∧ 1 < q 3)) ↔
        (1 < q 1 ∨ (0 < q 0 ∧ 1 < q 3))
      simp [hnot]
    · have hnot : ¬ 1 < q 3 := by linarith
      have hb : b = false := by exact decide_eq_false h
      simp only [L₁, L₂, a, hb, Bool.false_eq_true, if_false]
      change (1 < q 1 ∨ (q 0 < 0 ∧ q 3 < 0) ∨ (0 < q 0 ∧ 1 < q 3)) ↔
        (1 < q 1 ∨ (0 < -q 0 ∧ 0 < -q 3))
      simp [hnot]
  · exact ⟨fun h => False.elim (hq h.2), fun h => False.elim (hq h.2)⟩

private def coordinateMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  fun i j => if i = j.castSucc then 1 else 0

private theorem coordinateMatrix_isometry :
    coordinateMatrix.transpose * coordinateMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [coordinateMatrix, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_succ]

private theorem forget_last (p : E 4) :
    (WithLp.toLp 2 (coordinateMatrix.transpose.mulVec (WithLp.ofLp p)) : E 3) = horiz 3 p := by
  ext i
  change (∑ j : Fin 4, (if j = i.castSucc then 1 else 0) * p j) = p i.castSucc
  simp [ite_mul]

private def projected : Set (E 3) := {p | p 0 ≠ 0 ∨ 1 < p 1}

private theorem image_domain : (horiz 3) '' domain = projected := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    change (1 < p 1 ∨ (p 0 < 0 ∧ p 3 < 0) ∨ (0 < p 0 ∧ 1 < p 3)) at hp
    change p 0 ≠ 0 ∨ 1 < p 1
    rcases hp with h | h | h
    · exact Or.inr h
    · exact Or.inl h.1.ne
    · exact Or.inl h.1.ne'
  · intro hx
    change x 0 ≠ 0 ∨ 1 < x 1 at hx
    have hflat (t : ℝ) : horiz 3 (liftPoint x t) = x := by
      ext i
      exact snocReal_castSucc (WithLp.ofLp x) t i
    rcases hx with hx | hx
    · rcases lt_or_gt_of_ne hx with hn | hp
      · refine ⟨liftPoint x (-1), Or.inr (Or.inl ?_), hflat (-1)⟩
        change snocReal (WithLp.ofLp x) (-1) 0 < 0 ∧ snocReal (WithLp.ofLp x) (-1) (Fin.last 3) < 0
        rw [snocReal_zero, snocReal_last]
        exact ⟨hn, by norm_num⟩
      · refine ⟨liftPoint x 2, Or.inr (Or.inr ?_), hflat 2⟩
        change 0 < snocReal (WithLp.ofLp x) 2 0 ∧ 1 < snocReal (WithLp.ofLp x) 2 (Fin.last 3)
        rw [snocReal_zero, snocReal_last]
        exact ⟨hp, by norm_num⟩
    · refine ⟨liftPoint x 0, Or.inl ?_, hflat 0⟩
      change 1 < snocReal (WithLp.ofLp x) 0 (1 : Fin 3).castSucc
      rw [snocReal_castSucc]
      exact hx

private theorem dense_projected : Dense projected := by
  intro p
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hz : p 0 = 0
  · let q : E 3 := p + PiLp.single 2 0 (ε/2)
    have hq : q ∈ projected := by
      left
      change p 0 + (PiLp.single 2 (0 : Fin 3) (ε/2) : E 3) 0 ≠ 0
      simp [hz, hε.ne']
    refine ⟨q,hq,?_⟩
    rw [dist_comm, dist_eq_norm]
    change ‖p + PiLp.single 2 (0 : Fin 3) (ε/2) - p‖ < ε
    rw [add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  · exact ⟨p,Or.inl hz,by simpa using hε⟩

private theorem projection_not_lipschitz : ¬ IsLipschitzDomain (m := 2) projected := by
  intro h
  have hn : (0 : E 3) ∉ projected := by simp [projected]
  have hb : (0 : E 3) ∈ frontier projected :=
    ⟨dense_projected 0, fun h₀ => hn (interior_subset h₀)⟩
  obtain ⟨r,hr,F,K,hF,Q,hQ⟩ := h.2.2 0 hb
  have hball : (0 : E 3) ∈ Metric.ball 0 r := by simpa using hr
  have hF₀ : 0 ≤ F (0 : E 2) := by
    by_contra! hneg
    apply hn
    have hp : (0 : E 3) ∈ projected ∩ Metric.ball 0 r := by
      rw [hQ]
      refine ⟨?_, hball⟩
      change F (horiz 2 (Q 0)) < (Q 0) (Fin.last 2)
      simpa using hneg
    exact hp.1
  let U : Set (E 3) :=
    {q | (Q q) (Fin.last 2) < F (horiz 2 (Q q))} ∩ Metric.ball 0 r
  have hU : IsOpen U := by
    apply IsOpen.inter _ Metric.isOpen_ball
    exact isOpen_lt ((proj (Fin.last 2)).continuous.comp Q.continuous)
      (hF.continuous.comp ((horiz 2).continuous.comp Q.continuous))
  let q := Q.symm ((-r/2) • vertical 2)
  have hq : q ∈ U := by
    have hp : Q q = (-r/2) • vertical 2 := Q.apply_symm_apply _
    constructor
    · change (Q q) (Fin.last 2) < F (horiz 2 (Q q))
      rw [hp, map_smul]
      have hzero : horiz 2 (vertical 2) = 0 := by
        ext j
        exact PiLp.single_eq_of_ne 2 (Fin.castSucc_ne_last j) 1
      rw [hzero, smul_zero]
      have hval : ((-r/2) • vertical 2) (Fin.last 2) = -r/2 := by simp [vertical]
      rw [hval]
      linarith
    · change dist q 0 < r
      rw [dist_zero_right]
      dsimp [q]
      rw [Q.symm.norm_map, norm_smul, vertical_norm, mul_one, Real.norm_eq_abs]
      rw [abs_of_neg (by linarith : -r/2 < 0)]
      linarith
  obtain ⟨x,hxU,hxp⟩ := dense_projected.inter_open_nonempty U hU ⟨q,hq⟩
  have hx : x ∈ projected ∩ Metric.ball 0 r := ⟨hxp,hxU.2⟩
  rw [hQ] at hx
  have hbelow : (Q x) (Fin.last 2) < F (horiz 2 (Q x)) := hxU.1
  have habove : F (horiz 2 (Q x)) < (Q x) (Fin.last 2) := hx.1
  exact (not_lt_of_ge hbelow.le) habove

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337540.main) := by
  intro h
  have hx := h 3 2 (by decide) (by decide) domain domain_lipschitz coordinateMatrix
    coordinateMatrix_isometry
  have hproject :
      (fun p : E 4 => (WithLp.toLp 2 (coordinateMatrix.transpose.mulVec (WithLp.ofLp p)) : E 3)) =
        (horiz 3 : E 4 → E 3) := funext forget_last
  rw [hproject, image_domain] at hx
  exact projection_not_lipschitz hx
