import OMAStatements.S_mo_486401

open MeasureTheory Set SchwartzMap LineDeriv FourierTransform
open scoped FourierTransform Convolution ComplexConjugate Topology

namespace OMA.S_mo_486401

private noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private noncomputable def ψ : 𝓢(ℝ, ℂ) :=
  (bump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

private theorem ψ_support : Function.support (ψ : ℝ → ℂ) ⊆ Metric.ball 0 (1 / 4) := by
  intro x hx
  change (bump x : ℂ) ≠ 0 at hx
  change x ∈ Metric.ball 0 bump.rOut
  rw [← bump.support_eq]
  exact fun h => hx (by simp [h])

private theorem ψ_fourier_real (t : ℝ) : (𝓕 ψ t).im = 0 := by
  have h : conj (𝓕 ψ t) = 𝓕 ψ t := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
    let g : ℝ → ℂ := fun v => Complex.exp ((↑(-2 * Real.pi * v * t) : ℂ) * Complex.I) * ψ v
    change (∫ v : ℝ, conj (g v)) = ∫ v : ℝ, g v
    calc
      _ = ∫ v : ℝ, conj (g (-v)) := (integral_neg_eq_self (fun v => conj (g v)) volume).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with v
        change conj (Complex.exp ((↑(-2 * Real.pi * (-v) * t) : ℂ) * Complex.I) *
          (bump (-v) : ℂ)) = Complex.exp ((↑(-2 * Real.pi * v * t) : ℂ) * Complex.I) *
          (bump v : ℂ)
        rw [bump.neg, map_mul, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring_nf
  have hi := congrArg Complex.im h
  simp at hi
  linarith

private theorem ψ_fourier_pos : 0 < (𝓕 ψ 0).re := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul]
  change 0 < (∫ x : ℝ, (bump x : ℂ)).re
  rw [integral_complex_ofReal, Complex.ofReal_re]
  simpa using bump.integral_pos (μ := (volume : Measure ℝ))

private noncomputable def freq : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) ψ ψ

private noncomputable def signal : 𝓢(ℝ, ℂ) := 𝓕⁻ freq

private theorem signal_sq (t : ℝ) : signal t = (𝓕 ψ (-t)) ^ 2 := by
  change 𝓕⁻ freq t = _
  rw [SchwartzMap.fourierInv_apply_eq]
  change 𝓕 freq (-t) = _
  rw [freq, SchwartzMap.fourier_convolution]
  simp [SchwartzMap.pairing_apply_apply, pow_two]

private theorem signal_im (t : ℝ) : (signal t).im = 0 := by
  rw [signal_sq, pow_two]
  simp [Complex.mul_im, ψ_fourier_real]

private theorem signal_nonneg (t : ℝ) : 0 ≤ (signal t).re := by
  rw [signal_sq, pow_two]
  simpa only [Complex.mul_re, ψ_fourier_real, mul_zero, sub_zero] using
    mul_self_nonneg (𝓕 ψ (-t)).re

private theorem signal_pos : 0 < (signal 0).re := by
  rw [signal_sq, neg_zero, pow_two]
  simpa only [Complex.mul_re, ψ_fourier_real, mul_zero, sub_zero] using
    mul_pos ψ_fourier_pos ψ_fourier_pos

private def Band (F : 𝓢(ℝ, ℂ)) : Prop :=
  tsupport ((𝓕 F : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ⊆ Icc (-1 / 2 : ℝ) (1 / 2)

private theorem band_of_zero (F : 𝓢(ℝ, ℂ))
    (h : ∀ t ∉ Icc (-1 / 2 : ℝ) (1 / 2), 𝓕 F t = 0) : Band F := by
  exact closure_minimal (fun t ht => by by_contra ht'; exact ht (h t ht')) isClosed_Icc

private theorem band_zero {F : 𝓢(ℝ, ℂ)} (hF : Band F)
    {t : ℝ} (ht : t ∉ Icc (-1 / 2 : ℝ) (1 / 2)) : 𝓕 F t = 0 := by
  by_contra h
  exact ht (hF (subset_closure h))

private theorem band_signal : Band signal := by
  apply band_of_zero
  rw [signal, fourier_fourierInv_eq]
  intro t ht
  by_contra h
  rw [freq, SchwartzMap.convolution_apply] at h
  obtain ⟨u, hu, v, hv, rfl⟩ := MeasureTheory.support_convolution_subset
    (ContinuousLinearMap.mul ℂ ℂ) h
  have hu' := ψ_support hu
  have hv' := ψ_support hv
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hu' hv'
  exact ht ⟨by linarith [hu'.1, hv'.1], by linarith [hu'.2, hv'.2]⟩

private noncomputable def timesT : 𝓢(ℝ, ℂ) →L[ℝ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM (𝕜 := ℝ) ℂ (fun t : ℝ => t)

private theorem timesT_apply (F : 𝓢(ℝ, ℂ)) (t : ℝ) : timesT F t = (t : ℂ) * F t := by
  have hg : (fun t : ℝ => t).HasTemperateGrowth := by fun_prop
  exact (SchwartzMap.smulLeftCLM_apply_apply hg F t).trans Complex.real_smul

private theorem band_timesT {F : 𝓢(ℝ, ℂ)} (hF : Band F) : Band (timesT F) := by
  apply band_of_zero
  intro t ht
  have h := SchwartzMap.lineDerivOp_fourier_eq F (1 : ℝ)
  have hadd : (fun x : ℝ => inner ℝ x (1 : ℝ)) = fun x => x := by ext x; simp
  rw [hadd] at h
  change (∂_{(1 : ℝ)} (𝓕 F)) = 𝓕 (-(2 * (Real.pi : ℂ) * Complex.I) • timesT F) at h
  rw [fourier_smul] at h
  have hz : (∂_{(1 : ℝ)} (𝓕 F)) t = 0 := by
    by_contra hn
    exact ht (hF (SchwartzMap.tsupport_lineDerivOp_subset _ _ (subset_closure hn)))
  have ht' := DFunLike.congr_fun h t
  rw [hz] at ht'
  have hC : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  exact (smul_eq_zero.mp ht'.symm).resolve_left hC

private noncomputable def perturbed (x : ℝ) : 𝓢(ℝ, ℂ) :=
  signal + timesT (timesT signal) - (2 * (x : ℂ)) • timesT signal + (x : ℂ)^2 • signal

private theorem perturbed_apply (x t : ℝ) :
    perturbed x t = ((1 + (t - x) ^ 2 : ℝ) : ℂ) * signal t := by
  simp [perturbed, timesT_apply, smul_eq_mul]
  ring

private theorem band_perturbed (x : ℝ) : Band (perturbed x) := by
  apply band_of_zero
  intro t ht
  simp [perturbed, sub_eq_add_neg, band_zero band_signal ht,
    band_zero (band_timesT band_signal) ht, band_zero (band_timesT (band_timesT band_signal)) ht]

private theorem signal_interpolate (α : ℝ) (h : ℝ → ℝ)
    (H : ∀ f : ℝ → ℝ, Continuous f → Integrable f →
        Function.support (𝓕 (fun t : ℝ => (f t : ℂ))) ⊆ Icc (-1 / 2 : ℝ) (1 / 2) →
        ∀ x : ℝ, f x = ∑' n : ℤ, h (x - α * (n : ℝ)) * f (α * (n : ℝ)))
    (F : 𝓢(ℝ, ℂ)) (hF : Band F) (hr : ∀ t, (F t).im = 0) (x : ℝ) :
    (F x).re = ∑' n : ℤ, h (x - α * (n : ℝ)) * (F (α * (n : ℝ))).re := by
  apply H (fun t => (F t).re)
  · exact Complex.continuous_re.comp F.continuous
  · exact F.integrable.re
  · have heq : (fun t : ℝ => ((F t).re : ℂ)) = (F : ℝ → ℂ) := by
      funext t
      exact Complex.ext (by simp) (by simp [hr t])
    rw [heq, ← SchwartzMap.fourier_coe]
    exact subset_closure.trans hF

private theorem finish (α : ℝ) (hα : 0 < α) (h : ℝ → ℝ) (hh : ∀ x, 0 ≤ h x)
    (H : ∀ f : ℝ → ℝ, Continuous f → Integrable f →
        Function.support (𝓕 (fun t : ℝ => (f t : ℂ))) ⊆ Icc (-1 / 2 : ℝ) (1 / 2) →
        ∀ x : ℝ, f x = ∑' n : ℤ, h (x - α * (n : ℝ)) * f (α * (n : ℝ))) : False := by
  have hcont : Continuous fun t : ℝ => (signal t).re := Complex.continuous_re.comp signal.continuous
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (signal t).re :=
    (isOpen_lt continuous_const hcont).mem_nhds signal_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hn
  let x : ℝ := min δ α / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hxδ : x < δ := by dsimp [x]; have := min_le_left δ α; linarith
  have hxα : x < α := by dsimp [x]; have := min_le_right δ α; linarith
  have hpx : 0 < (signal x).re := hball (by simpa [Real.dist_eq, abs_of_pos hx] using hxδ)
  have hno (n : ℤ) : α * (n : ℝ) ≠ x := by
    intro he
    have hl : 0 < (n : ℝ) := pos_of_mul_pos_right (he ▸ hx) hα.le
    have hu : (n : ℝ) < 1 := by
      apply lt_of_mul_lt_mul_left _ hα.le
      rw [mul_one, he]
      exact hxα
    exact (by exact_mod_cast hu : n < 1).not_ge (by exact_mod_cast hl : 0 < n)
  let a : ℤ → ℝ := fun n => h (x - α * (n : ℝ)) * (signal (α * (n : ℝ))).re
  let b : ℤ → ℝ := fun n => (1 + (α * (n : ℝ) - x) ^ 2) * a n
  have ha : (∑' n : ℤ, a n) = (signal x).re :=
    (signal_interpolate α h H signal band_signal signal_im x).symm
  have hr (t : ℝ) : (perturbed x t).im = 0 := by
    rw [perturbed_apply]
    rw [Complex.mul_im, Complex.ofReal_im, signal_im]
    ring
  have hb : (∑' n : ℤ, b n) = (signal x).re := by
    have hB := signal_interpolate α h H (perturbed x) (band_perturbed x) hr x
    simp only [perturbed_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, one_mul, sub_self] at hB
    rw [hB]
    apply tsum_congr
    intro n
    dsimp [a, b]
    ring
  have haS : Summable a := by
    by_contra hfail
    rw [tsum_eq_zero_of_not_summable hfail] at ha
    exact hpx.ne' ha.symm
  have hbS : Summable b := by
    by_contra hfail
    rw [tsum_eq_zero_of_not_summable hfail] at hb
    exact hpx.ne' hb.symm
  have han (n : ℤ) : 0 ≤ a n := mul_nonneg (hh _) (signal_nonneg _)
  have hle (n : ℤ) : a n ≤ b n := by
    dsimp [b]
    nlinarith [mul_nonneg (sq_nonneg (α * (n : ℝ) - x)) (han n)]
  have he (n : ℤ) : a n = 0 := by
    by_contra hn
    have hlt : a n < b n := by
      dsimp [b]
      have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (hno n))) (lt_of_le_of_ne (han n) (Ne.symm hn))
      nlinarith
    have hts := Summable.tsum_lt_tsum hle hlt haS hbS
    rw [ha, hb] at hts
    exact (lt_irrefl _) hts
  simp [he] at ha
  exact hpx.ne' ha.symm

end OMA.S_mo_486401

open OMA.S_mo_486401

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486401.main) := by
  rintro ⟨α, hα, h, hh, H⟩
  exact finish α hα.1 h hh H
