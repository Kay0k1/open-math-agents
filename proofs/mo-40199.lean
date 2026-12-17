import OMAStatements.S_mo_40199

open OMA.S_mo_40199

-- The radial deformation follows Example 7.2 of Bramson, Burdzy and Kendall.
-- Scaling every polygonal sum gives the exact length even at the last slice.
theorem rubber_length_scale (γ : UnitAddCircle → Space) (b : Space)
    (r : ℝ) (hr : 0 ≤ r) :
    loopLength (fun u => b + r • γ u) = ENNReal.ofReal r * loopLength γ := by
  unfold loopLength eVariationOn
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun p => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edist_dist, edist_dist, dist_add_left, dist_smul₀, Real.norm_of_nonneg hr,
    ENNReal.ofReal_mul hr]

theorem OMA.solution : type_of% @OMA.S_mo_40199.main := by
  intro D c _hc hD γ hγ hin hlen
  let M : unitInterval → UnitAddCircle → Space :=
    fun t u => (t : ℝ) • c + (1 - (t : ℝ)) • γ u
  have hscale (t : unitInterval) :
      loopLength (M t) = ENNReal.ofReal (1 - (t : ℝ)) * loopLength γ :=
    rubber_length_scale γ _ _ (sub_nonneg.mpr t.property.2)
  have hmono : Antitone (fun t => loopLength (M t)) := by
    intro s t hst
    change loopLength (M t) ≤ loopLength (M s)
    rw [hscale, hscale]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (sub_le_sub_left (show (s : ℝ) ≤ t from hst) 1)) (by simp)
  have hzero : M 0 = γ := by funext u; simp [M]
  have hcont := hγ.continuous
  refine ⟨M, ?_, hzero, ?_, ?_, ?_, ?_, hmono, hscale⟩
  · change Continuous (fun p : unitInterval × UnitAddCircle =>
      (p.1 : ℝ) • c + (1 - (p.1 : ℝ)) • γ p.2)
    fun_prop
  · intro t u
    exact hD (hin u) t.property.1 (sub_nonneg.mpr t.property.2) (by ring)
  · intro t ht
    have hc : Continuous (M t) := by unfold M; fun_prop
    apply (hc.isClosedEmbedding _).isEmbedding
    intro x y heq
    have hr : (1 - (t : ℝ)) ≠ 0 := (sub_pos.mpr (show (t : ℝ) < 1 from ht)).ne'
    exact hγ.injective (smul_right_injective Space hr (add_left_cancel heq))
  · intro u
    simp [M]
  · intro t
    have h : loopLength (M t) ≤ loopLength (M 0) := hmono (show (0 : unitInterval) ≤ t from t.property.1)
    rw [hzero] at h
    exact h.trans_lt hlen
