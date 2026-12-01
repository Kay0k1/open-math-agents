import OMAStatements.S_mo_134361
/-! Euler's finite Gamma products give the digamma partial sums. Their uniform
convergence in right half-plane strips follows by bounding the error in the
Euler integral simultaneously for all real parts in the strip. -/
namespace DigammaZeros
open Complex Filter Set MeasureTheory
open scoped Topology BigOperators Real

private noncomputable def cut (n : ℕ) (x : ℝ) :=
  (Ioc (0:ℝ) n).indicator (fun t => (1-t/n)^n) x
private theorem cutMeas (n : ℕ) : Measurable (cut n) :=
  (by fun_prop : Measurable (fun t : ℝ => (1-t/n)^n)).indicator measurableSet_Ioc

private theorem cutBound (n : ℕ) (x : ℝ) (hx : 0<x) :
    0≤cut n x ∧ cut n x≤Real.exp (-x) := by
  by_cases h : x≤n
  · rw [cut,indicator_of_mem (show x ∈ Ioc (0:ℝ) n from ⟨hx,h⟩)]
    exact ⟨pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ h (by positivity))) _,Real.one_sub_div_pow_le_exp_neg h⟩
  · rw [cut,indicator_of_notMem (notMem_Ioc_of_gt (lt_of_not_ge h))]
    exact ⟨le_rfl,(Real.exp_pos _).le⟩

private theorem cutLim (x : ℝ) (hx : 0<x) : Tendsto (fun n => cut n x) atTop (𝓝 (Real.exp (-x))) := by
  apply (Real.tendsto_one_add_div_pow_exp (-x)).congr'
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
  rw [cut,indicator_of_mem (show x ∈ Ioc (0:ℝ) n from ⟨hx,Nat.ceil_le.mp hn⟩)]; simp [sub_eq_add_neg,neg_div]

private theorem errInt (n : ℕ) (a : ℝ) (ha : 0<a) :
    IntegrableOn (fun x : ℝ => (Real.exp (-x)-cut n x)*x^(a-1)) (Ioi 0) := by
  apply (Real.GammaIntegral_convergent ha).mono'
  · exact ((Real.measurable_exp.comp measurable_neg).sub (cutMeas n) |>.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have H := cutBound n x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr H.2) (Real.rpow_nonneg hx.le _))]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ H.1) (Real.rpow_nonneg hx.le _)

private noncomputable def err (n : ℕ) (a : ℝ) :=
  ∫ x in Ioi (0:ℝ), (Real.exp (-x)-cut n x)*x^(a-1)

private theorem errLim (a : ℝ) (ha : 0<a) : Tendsto (fun n => err n a) atTop (𝓝 0) := by
  have E := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ)))
    (F:=fun n x => (Real.exp (-x)-cut n x)*x^(a-1)) (f:=fun _ => (0:ℝ))
    (fun x => Real.exp (-x)*x^(a-1)) (fun n => (errInt n a ha).1)
    (Real.GammaIntegral_convergent ha) (fun n => ?_) ?_
  · simpa [err] using E
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have H := cutBound n x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr H.2) (Real.rpow_nonneg hx.le _))]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ H.1) (Real.rpow_nonneg hx.le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa using ((tendsto_const_nhds (x:=Real.exp (-x))).sub (cutLim x hx)).mul_const (x^(a-1))

private theorem cutComplexInt (n : ℕ) (z : ℂ) (hz : 0<z.re) :
    IntegrableOn (fun x : ℝ => (cut n x : ℂ)*(x:ℂ)^(z-1)) (Ioi 0) := by
  apply (Real.GammaIntegral_convergent hz).mono'
  · apply AEStronglyMeasurable.mul
    · exact (continuous_ofReal.measurable.comp (cutMeas n)).aestronglyMeasurable
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      exact continuousOn_of_forall_continuousAt fun t ht =>
        (continuousAt_cpow_const (ofReal_mem_slitPlane.2 ht)).comp continuous_ofReal.continuousAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have H := cutBound n x hx
    rw [norm_mul,Complex.norm_of_nonneg H.1,Complex.norm_cpow_eq_rpow_re_of_pos hx,sub_re,one_re]
    exact mul_le_mul_of_nonneg_right H.2 (Real.rpow_nonneg hx.le _)

private theorem cutEq (n : ℕ) (hn : n≠0) (z : ℂ) (hz : 0<z.re) :
    GammaSeq z n=∫ x in Ioi (0:ℝ), (cut n x:ℂ)*(x:ℂ)^(z-1) := by
  rw [GammaSeq_eq_approx_Gamma_integral hz hn,intervalIntegral.integral_of_le (by positivity)]
  have e (x : ℝ) : (cut n x:ℂ)*(x:ℂ)^(z-1) =
      (Ioc (0:ℝ) n).indicator (fun t : ℝ => (((1-t/n)^n:ℝ):ℂ)*(t:ℂ)^(z-1)) x := by
    by_cases h : x∈Ioc (0:ℝ) n <;> simp [cut,h]
  simp_rw [e]; rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

private theorem gammaBound (n : ℕ) (hn : n≠0) (a b : ℝ) (ha : 0<a)
    (z : ℂ) (hz : a≤z.re) (zb : z.re≤b) : ‖Gamma z-GammaSeq z n‖≤err n a+err n b := by
  have hb := ha.trans_le (hz.trans zb)
  rw [Gamma_eq_integral (ha.trans_le hz), GammaIntegral,cutEq n hn z (ha.trans_le hz),
    ←integral_sub (Complex.GammaIntegral_convergent (ha.trans_le hz)) (cutComplexInt n z (ha.trans_le hz))]
  unfold err
  rw [←integral_add (errInt n a ha) (errInt n b hb)]
  apply norm_integral_le_of_norm_le ((errInt n a ha).add (errInt n b hb))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have h := (cutBound n x hx).2
  rw [←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr h),
    Complex.norm_cpow_eq_rpow_re_of_pos hx,sub_re,one_re,Pi.add_apply,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
  rcases le_total x 1 with h1|h1
  · exact (Real.rpow_le_rpow_of_exponent_ge hx h1 (by linarith)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
  · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))

private theorem gammaLocal : TendstoLocallyUniformlyOn (fun n z => GammaSeq z n) Gamma atTop {z : ℂ | 0<z.re} := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]; intro ε he z hz
  change 0<z.re at hz
  let a := z.re/2; let b := z.re+1
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 0<b := by dsimp [b]; linarith
  refine ⟨{w : ℂ | a<w.re ∧ w.re<b},mem_nhdsWithin_of_mem_nhds ?_,?_⟩
  · exact ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)).mem_nhds
      ⟨by dsimp [a]; linarith,by dsimp [b]; linarith⟩
  · have L := (errLim a ha).add (errLim b hb)
    have L' : ∀ᶠ n in atTop, err n a+err n b<ε := L.eventually_lt_const (by simpa using he)
    filter_upwards [L',eventually_ne_atTop 0] with n h hn w hw
    rw [dist_eq_norm]; exact (gammaBound n hn a b ha w hw.1.le hw.2.le).trans_lt h

private noncomputable def L (z : ℂ) (n : ℕ) :=
  (Real.log n:ℝ) - ∑ j ∈ Finset.range (n+1), (z+(j:ℂ))⁻¹

private theorem finiteDeriv (z : ℂ) (n : ℕ) (hn : n≠0) (nz : ∀ j : ℕ, z+(j:ℂ)≠0) :
    logDeriv (fun w => GammaSeq w n) z = L z n := by
  let f (w : ℂ) := (n:ℂ)^w * (n.factorial:ℂ)
  let g (w : ℂ) := ∏ j ∈ Finset.range (n+1), (w+(j:ℂ))
  have ne : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn
  have pos : (n.factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have nf : f z≠0 := mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl ne)) pos
  have ng : g z≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => nz j)
  have df : DifferentiableAt ℂ f z := (differentiableAt_id.const_cpow (.inl ne)).mul_const _
  have dg : DifferentiableAt ℂ g z := by dsimp [g]; fun_prop
  change logDeriv (fun w => f w / g w) z=_
  rw [logDeriv_div z nf ng df dg]
  have F : logDeriv f z=(Real.log n:ℝ) := by
    have D : deriv (fun w : ℂ => (n:ℂ)^w) z = Complex.log n * (n:ℂ)^z := by
      simpa using (Complex.deriv_const_cpow (x:=z) (f:=id) differentiableAt_id (n:ℂ))
    rw [show f=(fun w : ℂ => (n:ℂ)^w * (n.factorial:ℂ)) from rfl,logDeriv_mul_const _ _ pos,logDeriv_apply,
      D,mul_div_cancel_right₀ _ (Complex.cpow_ne_zero_iff.mpr (.inl ne))]
    exact (Complex.ofReal_log (Nat.cast_nonneg n)).symm
  have G : logDeriv g z=∑ j ∈ Finset.range (n+1), (z+(j:ℂ))⁻¹ := by
    dsimp only [g]; rw [logDeriv_prod (fun j _ => nz j) (by fun_prop)]
    apply Finset.sum_congr rfl; intro j _
    simp [logDeriv_apply,one_div]
  rw [F,G]; rfl

private theorem positiveLimit (z : ℂ) (hz : 0<z.re) : Tendsto (L z) atTop (𝓝 (digamma z)) := by
  have nz (w : ℂ) (hw : 0<w.re) (j : ℕ) : w+(j:ℂ)≠0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have U : IsOpen {w : ℂ | 0<w.re} := isOpen_lt continuous_const continuous_re
  apply (Complex.logDeriv_tendsto U hz gammaLocal ?_ (Gamma_ne_zero_of_re_pos hz)).congr'
  · filter_upwards [eventually_ne_atTop 0] with n hn
    exact finiteDeriv z n hn (nz _ hz)
  · filter_upwards [eventually_ne_atTop 0] with n hn
    intro w hw; apply DifferentiableAt.differentiableWithinAt
    unfold GammaSeq
    apply DifferentiableAt.div
    · exact (differentiableAt_id.const_cpow (.inl (Nat.cast_ne_zero.mpr hn))).mul_const _
    · fun_prop
    · exact Finset.prod_ne_zero_iff.mpr (fun j _ => nz _ hw j)


private theorem nonpole {z : ℂ} (h : z.im≠0) (n : ℕ) : z≠-n := by
  intro e; exact h (by simp [e])

private theorem lowerLimit (z : ℂ) (hz : z.im≠0)
    (H : Tendsto (L (z+1)) atTop (𝓝 (digamma (z+1)))) : Tendsto (L z) atTop (𝓝 (digamma z)) := by
  have E (n : ℕ) : L z n = L (z+1) n-z⁻¹+(z+(n+1:ℕ))⁻¹ := by
    unfold L
    rw [Finset.sum_range_succ (f:=fun j : ℕ => (z+1+(j:ℂ))⁻¹),Finset.sum_range_succ' (f:=fun j : ℕ => (z+(j:ℂ))⁻¹)]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
    simp_rw [show ∀ j : ℕ, z+(j+1:ℂ)=z+1+j by intro j; ring]
    ring
  have Z : Tendsto (fun n : ℕ => (z+(n+1:ℕ))⁻¹) atTop (𝓝 0) := by
    have H := tendsto_add_mul_div_add_mul_atTop_nhds (𝕜:=ℂ) 1 (z+1) 0 (d:=1) one_ne_zero
    simpa [one_div,add_assoc,add_comm,add_left_comm] using H
  rw [show L z = (fun n => L (z+1) n-z⁻¹+(z+(n+1:ℕ))⁻¹) from funext E]; simpa [digamma_apply_add_one z (nonpole hz)] using (H.sub_const z⁻¹).add Z

private theorem allLimit (z : ℂ) (hz : z.im≠0) : Tendsto (L z) atTop (𝓝 (digamma z)) := by
  have A (m : ℕ) : ∀ w : ℂ, w.im≠0 → 0<w.re+m → Tendsto (L w) atTop (𝓝 (digamma w)) := by
    induction m with
    | zero => intro w _ hw; exact positiveLimit w (by simpa using hw)
    | succ m ih =>
      intro w hw hm
      apply lowerLimit w hw; apply ih
      · simpa using hw
      · simpa [add_re,Nat.cast_succ,add_assoc,add_comm,add_left_comm] using hm
  obtain ⟨m,hm⟩ := exists_nat_gt (-z.re)
  exact A m z hz (by linarith)

private theorem reflection (z : ℂ) (hz : z.im≠0) :
    digamma z-digamma (1-z) = -(Real.pi:ℂ)*Complex.cot (Real.pi*z) := by
  let p := (Real.pi:ℂ)
  have hp : p≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : (1-z).im≠0 := by simpa using hz
  have n0 := Gamma_ne_zero (nonpole hz)
  have n1 := Gamma_ne_zero (nonpole h1)
  have d0 := differentiableAt_Gamma z (nonpole hz)
  have d1 := differentiableAt_Gamma (1-z) (nonpole h1)
  have sin0 : sin (p*z)≠0 := by
    intro h
    obtain ⟨k,E⟩ := Complex.sin_eq_zero_iff.mp h
    have H := congrArg Complex.im E
    simp [p,Complex.mul_im] at H
    exact hz H
  have E := congrArg (fun F : ℂ→ℂ => logDeriv F z) (funext Complex.Gamma_mul_Gamma_one_sub)
  have dg : DifferentiableAt ℂ (fun w : ℂ => Gamma (1-w)) z :=
    d1.comp z ((differentiableAt_const (1:ℂ)).sub differentiableAt_id)
  have D : logDeriv (fun w : ℂ => Gamma (1-w)) z= -digamma (1-z) := by
    change logDeriv (Gamma ∘ fun w : ℂ => 1-w) z=_
    rw [logDeriv_comp d1 ((differentiableAt_const (1:ℂ)).sub differentiableAt_id),deriv_const_sub_id]
    simp [digamma]
  have C : logDeriv (fun w : ℂ => sin (p*w)) z=cot (p*z)*p := by
    change logDeriv (sin ∘ fun w : ℂ => p*w) z=_
    rw [logDeriv_comp differentiableAt_sin (by fun_prop),Complex.logDeriv_sin,deriv_const_mul_id]
  change logDeriv (fun w : ℂ => Gamma w*Gamma (1-w)) z=logDeriv (fun w : ℂ => p/sin (p*w)) z at E
  rw [logDeriv_mul _ n0 n1 d0 dg,D,logDeriv_div (f:=fun _ => p) (g:=fun w => sin (p*w)) z hp sin0 (differentiableAt_const p) (by fun_prop),
    logDeriv_const,C] at E
  change digamma z + -digamma (1-z) = 0-cot (p*z)*p at E
  change _ = -p*cot (p*z)
  linear_combination E

private theorem reflectExpr (s : ℂ) (hs : s.im≠0) :
    OMA.S_mo_134361.expression s=(Real.log Real.pi:ℝ)-(digamma (s/2)+digamma ((1-s)/2))/2 := by
  have h : ((1-s)/2).im≠0 := by simpa [Complex.div_ofNat_im] using hs
  have H := reflection ((1-s)/2) h
  rw [show 1-(1-s)/2=(1+s)/2 by ring,
      show (Real.pi:ℂ)*((1-s)/2)=Real.pi/2-Real.pi*s/2 by ring,Complex.cot,
      Complex.cos_pi_div_two_sub,Complex.sin_pi_div_two_sub,←Complex.tan] at H
  unfold OMA.S_mo_134361.expression
  linear_combination H/2

private noncomputable def term (s : ℂ) (j : ℕ) :=
  ((s/2+(j:ℂ))⁻¹ + ((1-s)/2+(j:ℂ))⁻¹)/2
private noncomputable def approxExpr (s : ℂ) (n : ℕ) : ℂ :=
  (Real.log Real.pi:ℝ)-(Real.log n:ℝ) + ∑ j ∈ Finset.range (n+1), term s j

private theorem exprLimit (s : ℂ) (hs : s.im≠0) :
    Tendsto (approxExpr s) atTop (𝓝 (OMA.S_mo_134361.expression s)) := by
  have h : (s/2).im≠0 := by simpa [Complex.div_ofNat_im] using hs
  have h' : ((1-s)/2).im≠0 := by simpa [Complex.div_ofNat_im] using hs
  rw [reflectExpr s hs]
  apply (tendsto_const_nhds.sub (((allLimit _ h).add (allLimit _ h')).div_const 2)).congr
  intro n
  simp only [approxExpr,L,term,←Finset.sum_div,Finset.sum_add_distrib,Complex.ofReal_sub]
  ring

private noncomputable def offset (s : ℂ) := s.re/2-1/4
private noncomputable def height (s : ℂ) := s.im/2
private noncomputable def center (n : ℕ) : ℝ := n+1/4
private noncomputable def den (a x y : ℝ) := (a+x)^2+y^2

private theorem termCoords (s : ℂ) (j : ℕ) :
    let a := center j
    let x := offset s
    let y := height s
    (term s j).im=(y/2)*(1/den a (-x) y-1/den a x y) ∧
    (term s j).re=((a+x)/den a x y+(a-x)/den a (-x) y)/2 := by
  dsimp only
  have re0 : (s/2+(j:ℂ)).re = center j+offset s := by simp [center,offset,Complex.div_ofNat_re]; ring
  have re1 : ((1-s)/2+(j:ℂ)).re = center j-offset s := by simp [center,offset,Complex.div_ofNat_re]; ring
  have im0 : (s/2+(j:ℂ)).im=height s := by simp [height,Complex.div_ofNat_im]
  have im1 : ((1-s)/2+(j:ℂ)).im= -height s := by simp [height,Complex.div_ofNat_im]; ring
  have coords (u v : ℂ) :
      ((u⁻¹+v⁻¹)/2).im=(-u.im/(u.re*u.re+u.im*u.im)-v.im/(v.re*v.re+v.im*v.im))/2 ∧
      ((u⁻¹+v⁻¹)/2).re=(u.re/(u.re*u.re+u.im*u.im)+v.re/(v.re*v.re+v.im*v.im))/2 := by
    simp [Complex.div_ofNat_im,Complex.div_ofNat_re,Complex.inv_im,Complex.inv_re,Complex.normSq_apply]; ring
  obtain ⟨A,B⟩ := coords (s/2+(j:ℂ)) ((1-s)/2+(j:ℂ))
  rw [im0,im1,re0,re1] at A B
  unfold term; rw [A,B]
  unfold den; constructor <;> ring

private theorem termSign (s : ℂ) (j : ℕ) (h : offset s*height s≠0) :
    0 < offset s*height s*(term s j).im := by
  let a := center j; let x := offset s; let y := height s
  have ha : 0<a := by dsimp [a,center]; positivity
  have hx : x≠0 := (mul_ne_zero_iff.mp h).1
  have hy : y≠0 := (mul_ne_zero_iff.mp h).2
  have dm : 0<den a (-x) y := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  have dp : 0<den a x y := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  rw [(termCoords s j).1]
  change 0<x*y*((y/2)*(1/den a (-x) y-1/den a x y))
  have E : x*y*((y/2)*(1/den a (-x) y-1/den a x y))=2*a*x^2*y^2/(den a (-x) y*den a x y) := by
    field_simp [dm.ne',dp.ne']; unfold den; ring
  rw [E]; positivity

private theorem onLine (s : ℂ) (hs : s.im≠0) (h0 : OMA.S_mo_134361.expression s=0) :
    offset s=0 := by
  by_contra x
  have H : offset s*height s≠0 := mul_ne_zero x (div_ne_zero hs two_ne_zero)
  let c := offset s*height s
  have L := (continuous_im.tendsto _).comp (exprLimit s hs)
  rw [h0] at L
  have lim : Tendsto (fun n => c*(approxExpr s n).im) atTop (𝓝 0) := by
    simpa [Function.comp_def] using L.const_mul c
  have bound (n : ℕ) : c*(term s 0).im ≤ c*(approxExpr s n).im := by
    simp only [approxExpr,Complex.add_im,Complex.ofReal_im,Complex.sub_im,sub_self,zero_add,
      Complex.im_sum,Finset.mul_sum]
    exact Finset.single_le_sum (f:=fun j => c*(term s j).im) (fun j _ => (termSign s j H).le) (by simp : 0∈Finset.range (n+1))
  exact (not_lt_of_ge (ge_of_tendsto' lim bound)) (termSign s 0 H)

private theorem lineRe {s : ℂ} (h : offset s=0) (j : ℕ) :
    (term s j).re=center j/((center j)^2+(height s)^2) := by
  rw [(termCoords s j).2,h]; simp [den]

private theorem ordered {s t : ℂ} (hs : offset s=0) (ht : offset t=0)
    (lt : (height s)^2<(height t)^2) (j : ℕ) : (term t j).re<(term s j).re := by
  rw [lineRe hs,lineRe ht]
  have ha : 0<center j := by unfold center; positivity
  exact div_lt_div_of_pos_left ha (by positivity) (by linarith)

private theorem uniqueHeight {s t : ℂ} (hs : s.im≠0) (ht : t.im≠0)
    (es : OMA.S_mo_134361.expression s=0) (et : OMA.S_mo_134361.expression t=0) :
    ¬ (height s)^2<(height t)^2 := by
  intro lt
  have h := ordered (onLine s hs es) (onLine t ht et) lt
  have L0 := (continuous_re.tendsto _).comp (exprLimit s hs)
  have L1 := (continuous_re.tendsto _).comp (exprLimit t ht)
  rw [es] at L0; rw [et] at L1
  have lim : Tendsto (fun n => (approxExpr s n).re-(approxExpr t n).re) atTop (𝓝 0) := by
    simpa [Function.comp_def] using L0.sub L1
  have B (n : ℕ) : (term s 0).re-(term t 0).re≤(approxExpr s n).re-(approxExpr t n).re := by
    simp only [approxExpr,Complex.add_re,Complex.re_sum,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
    exact Finset.single_le_sum (f:=fun j => (term s j).re-(term t j).re) (fun j _ => sub_nonneg.mpr (h j).le)
      (by simp : 0∈Finset.range (n+1))
  exact (not_lt_of_ge (ge_of_tendsto' lim B)) (sub_pos.mpr (h 0))

end DigammaZeros
open DigammaZeros in
theorem OMA.solution : type_of% @OMA.S_mo_134361.main := by
  intro s t hs ht _ _ es et
  have A := onLine s hs es; have B := onLine t ht et
  have C := le_antisymm (le_of_not_gt (uniqueHeight ht hs et es)) (le_of_not_gt (uniqueHeight hs ht es et))
  have R : t.re=s.re := by unfold offset at A B; linarith
  unfold height at C
  have E : (t.im-s.im)*(t.im+s.im)=0 := by nlinarith
  rcases mul_eq_zero.mp E with e|e
  · left; exact Complex.ext R (by linarith)
  · right; exact Complex.ext R (by simp; linarith)

