import OMAStatements.S_mo_207649

namespace OMA.S_mo_207649

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open Set Function

private noncomputable def density (t x y : ℝ) : ℝ≥0∞ :=
  gaussianPDF 0 1 t * gaussianPDF (t / Real.sqrt 2) (1 / 2) x *
    gaussianPDF (t / Real.sqrt 2) (1 / 2) y

private lemma density_measurable :
    Measurable (fun p : ℝ × (ℝ × ℝ) => density p.1 p.2.1 p.2.2) := by
  unfold density gaussianPDF gaussianPDFReal
  fun_prop

private lemma gaussian_tail (t h : ℝ) :
    gaussianReal 0 1 (Iio (t - Real.sqrt 2 * h)) =
      ∫⁻ x in Ioi h, gaussianPDF (t / Real.sqrt 2) (1 / 2) x := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hLaw := gaussianReal_div_const
    (gaussianReal_const_sub (HasLaw.id (μ := gaussianReal 0 1)) t) (Real.sqrt 2)
  have hv : NNReal.mk ((Real.sqrt 2)^2) (sq_nonneg _) = 2 := by
    apply NNReal.eq
    norm_num
  simp only [sub_zero, id_eq, hv] at hLaw
  have he := hLaw.measure_eq (p := fun x => h < x) measurableSet_Ioi
  have hsets : {x : ℝ | h < (t - x) / Real.sqrt 2} = Iio (t - Real.sqrt 2 * h) := by
    ext x
    change h < (t - x) / Real.sqrt 2 ↔ x < t - Real.sqrt 2 * h
    rw [lt_div_iff₀ hs, mul_comm h]
    constructor <;> intro hh <;> linarith
  rw [hsets, gaussianReal_apply _ (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)] at he
  exact he

private lemma probability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Fin 3 → Ω → ℝ)
    (hind : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P)
    (h k : ℝ) :
    P {w | Y 1 w < Y 0 w - Real.sqrt 2 * h ∧ Y 2 w < Y 0 w - Real.sqrt 2 * k} =
      ∫⁻ t : ℝ, ∫⁻ x in Ioi h, ∫⁻ y in Ioi k, density t x y := by
  let s : Set (ℝ × (ℝ × ℝ)) :=
    {p | p.2.1 < p.1 - Real.sqrt 2 * h ∧ p.2.2 < p.1 - Real.sqrt 2 * k}
  have hs₁ : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.2.1 < p.1 - Real.sqrt 2 * h} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hs₂ : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.2.2 < p.1 - Real.sqrt 2 * k} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hs : MeasurableSet s := hs₁.inter hs₂
  have hmeas (i : Fin 3) := (hlaw i).aemeasurable
  have hp := hmeas 1 |>.prodMk (hmeas 2)
  have h₁₂ := (hind.indepFun (by decide : (1 : Fin 3) ≠ 2)).map_prod_eq_prod_map_map
    (hmeas 1) (hmeas 2)
  have h₀₁₂ := (hind.indepFun_prodMk₀ hmeas 1 2 0 (by decide) (by decide)).symm
    |>.map_prod_eq_prod_map_map (hmeas 0) hp
  rw [h₁₂, (hlaw 0).map_eq, (hlaw 1).map_eq, (hlaw 2).map_eq] at h₀₁₂
  have hl : HasLaw (fun w => (Y 0 w, (Y 1 w, Y 2 w)))
      ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) P :=
    ⟨(hmeas 0).prodMk hp, h₀₁₂⟩
  change P {w | (Y 0 w, Y 1 w, Y 2 w) ∈ s} = _
  rw [hl.measure_eq (p := fun p => p ∈ s) hs]
  change ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) s = _
  rw [Measure.prod_apply hs]
  have hslices (t : ℝ) :
      Prod.mk t ⁻¹' s = Iio (t - Real.sqrt 2 * h) ×ˢ Iio (t - Real.sqrt 2 * k) := rfl
  simp_rw [hslices, Measure.prod_prod, gaussian_tail]
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  apply lintegral_congr
  intro t
  let μ := (volume : Measure ℝ).restrict (Ioi h)
  let ν := (volume : Measure ℝ).restrict (Ioi k)
  let g := gaussianPDF (t / Real.sqrt 2) (1 / 2)
  let a := gaussianPDF 0 1 t
  change a * ((∫⁻ x, g x ∂μ) * (∫⁻ y, g y ∂ν)) =
    ∫⁻ x, ∫⁻ y, (a * g x) * g y ∂ν ∂μ
  have hg : Measurable g := measurable_gaussianPDF _ _
  have hi (x : ℝ) : (∫⁻ y, (a * g x) * g y ∂ν) = (a * g x) * ∫⁻ y, g y ∂ν :=
    lintegral_const_mul (a * g x) hg
  simp only [hi]
  simp only [mul_assoc]
  have hga : Measurable (fun x => g x * (∫⁻ y, g y ∂ν)) := hg.mul measurable_const
  rw [lintegral_const_mul (μ := μ) a hga, lintegral_mul_const (μ := μ) _ hg]

private lemma density_factor (t x y : ℝ) :
    density t x y =
      ENNReal.ofReal ((1 / (Real.pi * Real.sqrt 3)) *
        Real.exp (-(x^2 - x*y + y^2) / (3/2))) *
      gaussianPDF (Real.sqrt 2 * (x+y) / 3) (1/3) t := by
  have hπ := Real.pi_pos
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : Real.sqrt (2 * Real.pi * (1 / 3)) * Real.sqrt 3 =
      Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  simp only [density, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (gaussianPDFReal_nonneg _ _ _)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat,
    mul_one, sub_zero]
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  have he : -(t ^ 2) / (2 : ℝ) + -(x - t / Real.sqrt 2) ^ 2 / (2 * (1 / 2)) +
      -(y - t / Real.sqrt 2) ^ 2 / (2 * (1 / 2)) =
      -(x ^ 2 - x*y + y ^ 2) / (3/2) +
      -(t - Real.sqrt 2 * (x+y) / 3) ^ 2 / (2 * (1 / 3)) := by
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]
    have hcube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq]
    have hfour : Real.sqrt 2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq]
      norm_num
    ring_nf
    rw [hcube, hfour, hsq]
    ring
  have hcoef : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt Real.pi)⁻¹ *
      (Real.sqrt Real.pi)⁻¹ =
      1 / (Real.pi * Real.sqrt 3) * (Real.sqrt (2 * Real.pi * (1 / 3)))⁻¹ := by
    have hp : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hπ.le
    simp only [div_eq_mul_inv, one_mul, ← mul_inv]
    congr 1
    calc
      Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi * Real.sqrt Real.pi =
        Real.pi * Real.sqrt (2 * Real.pi) := by rw [mul_assoc, hp, mul_comm]
      _ = Real.pi * Real.sqrt 3 * Real.sqrt (2 * Real.pi * 3⁻¹) := by
        have hc' : Real.sqrt (2 * Real.pi * 3⁻¹) * Real.sqrt 3 =
            Real.sqrt (2 * Real.pi) := by simpa only [one_div] using hc
        rw [mul_assoc, mul_comm (Real.sqrt 3), hc']
  calc
    _ = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt Real.pi)⁻¹ *
      (Real.sqrt Real.pi)⁻¹) *
        Real.exp (-(t ^ 2) / (2 : ℝ) + -(x - t / Real.sqrt 2) ^ 2 / (2 * (1 / 2)) +
          -(y - t / Real.sqrt 2) ^ 2 / (2 * (1 / 2))) := by
      simp only [Real.exp_add, show (2 : ℝ) * (1/2) = 1 by norm_num, div_one]
      ring
    _ = _ := by rw [hcoef, he, Real.exp_add]; ring

set_option maxHeartbeats 1200000 in
private lemma density_integral (h k : ℝ) :
    (∫⁻ t : ℝ, ∫⁻ x in Ioi h, ∫⁻ y in Ioi k, density t x y) =
      correlatedTail h k := by
  let μ : Measure ℝ := volume.restrict (Ioi h)
  let ν : Measure ℝ := volume.restrict (Ioi k)
  change (∫⁻ t : ℝ, ∫⁻ x, ∫⁻ y, density t x y ∂ν ∂μ) = _
  have hm (t : ℝ) : Measurable (fun p : ℝ × ℝ => density t p.1 p.2) := by
    unfold density gaussianPDF gaussianPDFReal
    fun_prop
  have hpair (t : ℝ) :
      (∫⁻ x, ∫⁻ y, density t x y ∂ν ∂μ) =
        ∫⁻ p : ℝ × ℝ, density t p.1 p.2 ∂μ.prod ν :=
    lintegral_lintegral (f := density t) (hm t).aemeasurable
  simp only [hpair]
  rw [lintegral_lintegral_swap (f := fun t (p : ℝ × ℝ) => density t p.1 p.2)
    density_measurable.aemeasurable]
  unfold correlatedTail
  change _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((1 / (Real.pi * Real.sqrt 3)) *
        Real.exp (-(x ^ 2 - x*y + y^2) / (3/2))) ∂ν ∂μ
  let f (x y : ℝ) := ENNReal.ofReal ((1 / (Real.pi * Real.sqrt 3)) *
        Real.exp (-(x ^ 2 - x*y + y^2) / (3/2)))
  have hf : Measurable (uncurry f) := by
    unfold uncurry f
    fun_prop
  change _ = ∫⁻ x, ∫⁻ y, f x y ∂ν ∂μ
  rw [lintegral_lintegral (μ := μ) (ν := ν) (f := f) hf.aemeasurable]
  apply lintegral_congr
  intro p
  simp_rw [density_factor]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  unfold gaussianPDF
  rw [lintegral_gaussianPDFReal_eq_one _ (by norm_num : (1 / 3 : ℝ≥0) ≠ 0), mul_one]

private theorem gaussian_maximum : type_of% @OMA.S_mo_207649.main := by
  intro Ω _ P _ m σ hσ X hind hlaw
  let Y (i : Fin 3) (w : Ω) := (X i w - m i) / σ
  have hLaw (i : Fin 3) : HasLaw (Y i) (gaussianReal 0 1) P := by
    have hv : (σ^2).toNNReal = NNReal.mk (σ^2) (sq_nonneg _) := by
      exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
    have hpos : NNReal.mk (σ^2) (sq_nonneg _) ≠ 0 := by
      intro he
      exact (pow_ne_zero 2 hσ.ne') (congrArg NNReal.toReal he)
    have he := gaussianReal_div_const (gaussianReal_sub_const (hlaw i) (m i)) σ
    rw [hv, div_self hpos, sub_self, zero_div] at he
    exact he
  have hInd : iIndepFun Y P := hind.comp (fun i x => (x - m i) / σ) (by intro i; fun_prop)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  let cut (i : Fin 3) := (m i - m 0) / (Real.sqrt 2 * σ)
  have hc (i : Fin 3) (w : Ω) :
      X i w < X 0 w ↔ Y i w < Y 0 w - Real.sqrt 2 * cut i := by
    have he : Real.sqrt 2 * cut i = (m i - m 0) / σ := by
      unfold cut
      field_simp [hs.ne', hσ.ne']
    rw [he]
    change X i w < X 0 w ↔ (X i w - m i) / σ <
      (X 0 w - m 0) / σ - (m i - m 0) / σ
    rw [← sub_div, div_lt_div_iff_of_pos_right hσ]
    constructor <;> intro hw <;> linarith
  have he : {w | X 1 w < X 0 w ∧ X 2 w < X 0 w} =
      {w | Y 1 w < Y 0 w - Real.sqrt 2 * cut 1 ∧ Y 2 w < Y 0 w - Real.sqrt 2 * cut 2} := by
    ext w
    exact and_congr (hc 1 w) (hc 2 w)
  rw [he, probability P Y hInd hLaw, density_integral]

end OMA.S_mo_207649

theorem OMA.solution : type_of% @OMA.S_mo_207649.main :=
  OMA.S_mo_207649.gaussian_maximum
