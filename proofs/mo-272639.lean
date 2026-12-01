import OMAStatements.S_mo_272639

open MeasureTheory Set
namespace CountableGraphCover

abbrev J := Set.Icc (0:ℝ) 1
abbrev Slope := {m : ℚ // m ∈ Set.Ioo 0 (1/4 : ℚ)}
abbrev Code := Slope × Finset (ℚ × ℚ)

noncomputable def flip (a x : J) : J :=
  if h : x ≤ a then ⟨a.val-x.val, by
    constructor
    · exact sub_nonneg.mpr h
    · linarith [a.property.2,x.property.1]⟩ else x

theorem flip_val (a x : J) : (flip a x).val = if x ≤ a then a.val-x.val else x.val := by
  by_cases hx : x ≤ a <;> simp [flip,hx]

theorem flip_invol (a : J) : Function.Involutive (flip a) := by
  intro x
  by_cases hx : x ≤ a
  · have H : (flip a x).val = a.val-x.val := by simp [flip,hx]
    have H' : flip a x ≤ a := by change (flip a x).val ≤ a.val; rw [H]; linarith [x.property.1]
    apply Subtype.ext
    rw [flip_val,if_pos H',H]; ring
  · simp [flip,hx]

theorem flip_meas : Measurable (fun z : J × J => flip z.1 z.2) := by
  apply Measurable.subtype_mk
  change Measurable fun z : J × J => (flip z.1 z.2).val
  simp_rw [flip_val]
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) (by fun_prop) (by fun_prop)

theorem flip_mp (a : J) : MeasurePreserving (flip a) volume volume := by
  have hm : Measurable (flip a) := flip_meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm,Measure.ext_of_Iic _ _ ?_⟩
  intro z
  rw [Measure.map_apply hm measurableSet_Iic]
  by_cases hz : z ≤ a
  · let l : J := ⟨a.val-z.val,sub_nonneg.mpr hz,by linarith [a.property.2,z.property.1]⟩
    have hh : flip a ⁻¹' Set.Iic z = Set.Icc l a := by
      ext x
      by_cases hx : x ≤ a
      · change flip a x ≤ z ↔ l ≤ x ∧ x ≤ a
        simp only [hx,and_true,flip,dif_pos]
        change a.val-x.val ≤ z.val ↔ a.val-z.val ≤ x.val
        constructor <;> intro H <;> linarith
      · have hxz : ¬ x ≤ z := fun h => hx (h.trans hz)
        simp [flip,hx,hxz]
    rw [hh,unitInterval.volume_Icc,unitInterval.volume_Iic]
    congr 1; dsimp [l]; ring
  · have haz : a ≤ z := le_of_lt (lt_of_not_ge hz)
    have hh : flip a ⁻¹' Set.Iic z = Set.Iic z := by
      ext x
      by_cases hx : x ≤ a
      · have hf : flip a x ≤ a := by
          change (flip a x).val ≤ a.val; simp [flip,hx,x.property.1]
        exact iff_of_true (hf.trans haz) (hx.trans haz)
      · simp [flip,hx]
    rw [hh]

noncomputable def cap (m : Slope) (x : J) : J :=
  ⟨1 - (m.val : ℝ)*x.val, by
    have hm : (0:ℝ) ≤ m.val := by exact_mod_cast m.property.1.le
    have hm' : (m.val:ℝ) ≤ 1 := by exact_mod_cast (m.property.2.trans_le (by norm_num)).le
    constructor
    · nlinarith [mul_le_mul hm' x.property.2 x.property.1 zero_le_one]
    · linarith [mul_nonneg hm x.property.1]⟩

noncomputable def transform (m : Slope) (p : J × J) : J × J := (p.2,flip (cap m p.2) p.1)

theorem transform_bij (m : Slope) : Function.Bijective (transform m) := by
  let e : (J × J) ≃ (J × J) := {
    toFun := transform m
    invFun := fun p => (flip (cap m p.1) p.2, p.1)
    left_inv := fun p => Prod.ext (flip_invol _ _) rfl
    right_inv := fun p => Prod.ext rfl (flip_invol _ _) }
  exact e.bijective

theorem transform_mp (m : Slope) : MeasurePreserving (transform m)
    ((volume : Measure J).prod volume) ((volume : Measure J).prod volume) := by
  have hc : Measurable (cap m) := by apply Measurable.subtype_mk; fun_prop
  have hm : Measurable (Function.uncurry (fun x z : J => flip (cap m x) z)) :=
    flip_meas.comp ((hc.comp measurable_fst).prodMk measurable_snd)
  exact ((MeasurePreserving.id (volume : Measure J)).skew_product hm
    (ae_of_all _ fun x => (flip_mp (cap m x)).map_eq)).comp Measure.measurePreserving_swap

noncomputable def evalPair (m : ℚ) (p : ℚ × ℚ) : ℚ := p.2+m*p.1

theorem separating (T : Finset (ℚ × ℚ)) :
    ∃ m : Slope, Set.InjOn (evalPair m.val) (T : Set (ℚ × ℚ)) := by
  classical
  let bad := (T ×ˢ T).image (fun p => (p.2.2-p.1.2)/(p.1.1-p.2.1))
  obtain ⟨m,hm,hm'⟩ := (Set.Ioo_infinite (show (0:ℚ)<1/4 by norm_num)).exists_notMem_finset bad
  refine ⟨⟨m,hm⟩,?_⟩
  intro p hp q hq h
  change p.2+m*p.1 = q.2+m*q.1 at h
  by_cases hfst : p.1 = q.1
  · exact Prod.ext hfst (by rw [hfst] at h; linarith)
  · exfalso; apply hm'; apply Finset.mem_image.mpr
    refine ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr hfst)).mpr
    linarith

noncomputable def decoder (c : Code) (r : ℚ) : ℚ :=
  if r = 0 then 0 else
    if h : ∃ p ∈ c.2, evalPair c.1.val p = r then h.choose.1 else 0

theorem decoder_zero (c : Code) : decoder c 0 = 0 := by simp [decoder]

theorem decoder_spec (c : Code) (hz : (0,0) ∈ c.2)
    (hi : Set.InjOn (evalPair c.1.val) (c.2 : Set (ℚ × ℚ))) {p : ℚ × ℚ} (hp : p ∈ c.2) :
    decoder c (evalPair c.1.val p) = p.1 := by
  by_cases h : evalPair c.1.val p = 0
  · have eq : p = (0,0) := hi hp hz (by simpa [evalPair] using h)
    subst p; simp [evalPair,decoder]
  · have hh : ∃ u ∈ c.2, evalPair c.1.val u = evalPair c.1.val p := ⟨p,hp,rfl⟩
    rw [decoder,if_neg h,dif_pos hh]
    exact congrArg Prod.fst (hi hh.choose_spec.1 hp hh.choose_spec.2)

noncomputable def readX {ι : Type*} (b : Module.Basis ι ℚ ℝ) (c : Code) (z : J) : ℝ :=
  b.repr.symm (Finsupp.mapRange (decoder c) (decoder_zero c) (b.repr (1-z.val)))

noncomputable def graphFun {ι : Type*} (b : Module.Basis ι ℚ ℝ) (c : Code) (z : J) : J :=
  if h : readX b c z ∈ J then ⟨readX b c z,h⟩ else 0

theorem point_covered {ι : Type*} (b : Module.Basis ι ℚ ℝ) (x y : J)
    (hy : y.val ≤ 1/2) :
    ∃ c : Code, (x,y) ∈ transform c.1 '' Set.range (fun z : J => (z,graphFun b c z)) := by
  classical
  let X := b.repr x.val
  let Y := b.repr y.val
  let T := insert (0,0) ((X.support ∪ Y.support).image (fun i => (X i,Y i)))
  have hz : (0,0) ∈ T := Finset.mem_insert_self ..
  have hall (i : ι) : (X i,Y i) ∈ T := by
    by_cases h : i ∈ X.support ∪ Y.support
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
    · have h₁ : i ∉ X.support := fun H => h (Finset.mem_union_left _ H)
      have h₂ : i ∉ Y.support := fun H => h (Finset.mem_union_right _ H)
      simpa [Finsupp.notMem_support_iff.mp h₁,Finsupp.notMem_support_iff.mp h₂] using hz
  obtain ⟨m,hinj⟩ := separating T
  let c : Code := (m,T)
  let a := cap m x
  have hm : (m.val:ℝ) ≤ 1/4 := by
    have he : (m.val:ℝ) ≤ ((1/4:ℚ):ℝ) := Rat.cast_le.mpr m.property.2.le
    norm_num at he ⊢; exact he
  have hy' : y ≤ a := by
    change y.val ≤ 1-(m.val:ℝ)*x.val
    have H := mul_le_mul hm x.property.2 x.property.1 (by norm_num : (0:ℝ) ≤ 1/4)
    linarith
  let z := flip a y
  have hz' : 1-z.val = y.val + m.val • x.val := by
    change 1-(flip a y).val = _
    rw [flip,dif_pos hy']; change 1-(1-(m.val:ℝ)*x.val-y.val) = _
    rw [Rat.smul_def]; ring
  have hread : readX b c z = x.val := by
    apply b.repr.injective
    rw [readX,b.repr.apply_symm_apply,hz',map_add,map_smul]
    ext i
    change decoder c (Y i + m.val * X i) = X i
    exact decoder_spec c hz hinj (hall i)
  have hg : graphFun b c z = x := by
    have H : readX b c z ∈ J := hread ▸ x.property
    apply Subtype.ext; simpa [graphFun,H] using hread
  refine ⟨c,(z,graphFun b c z),⟨z,rfl⟩,?_⟩
  rw [hg]
  exact Prod.ext rfl (flip_invol a y)

end CountableGraphCover

theorem OMA.solution : type_of% @OMA.S_mo_272639.main := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  letI : Nonempty CountableGraphCover.Code := ⟨(⟨1/8,by constructor <;> norm_num⟩,∅)⟩
  obtain ⟨e,he⟩ := exists_surjective_nat CountableGraphCover.Code
  let k := fun n => CountableGraphCover.graphFun b (e n)
  let f := fun n => CountableGraphCover.transform (e n).1
  let h : CountableGraphCover.J := ⟨1/2,by constructor <;> norm_num⟩
  let S := (Set.univ : Set CountableGraphCover.J) ×ˢ Set.Iic h
  dsimp only
  intro H
  have H' := H k f (fun n => ⟨CountableGraphCover.transform_bij _,CountableGraphCover.transform_mp _⟩)
    S (MeasurableSet.univ.prod measurableSet_Iic).nullMeasurableSet
  have H₀ := H' (by
    rintro ⟨x,y⟩ hxy
    obtain ⟨c,hc⟩ := CountableGraphCover.point_covered b x y hxy.2
    obtain ⟨n,rfl⟩ := he c
    exact Set.mem_iUnion.mpr ⟨n,hc⟩)
  change ((volume : Measure CountableGraphCover.J).prod volume) S = 0 at H₀
  rw [show S = _ from rfl, Measure.prod_prod,measure_univ,one_mul,unitInterval.volume_Iic] at H₀
  norm_num [h] at H₀
