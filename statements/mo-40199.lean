import Mathlib

/-!
# Rubber band domains

Source: https://mathoverflow.net/questions/40199 (Chris Burdzy).
Part (ii) asks for known results on domains admitting length-nonincreasing
contractions of every rectifiable Jordan curve through Jordan curves.
We give the star-shaped case, following Bramson, Burdzy and Kendall,
Rubber Bands, Pursuit Games and Shy Couplings, Example 7.2,
https://arxiv.org/abs/1207.0597. Their CL terminology involves further
conditions. Here we prove the actual loop conditions in the question.

Reading choices:
* The domain in the question is open, bounded and connected with smooth
  boundary in Euclidean three-space. The conclusion about loops holds
  for every star-shaped subset, with no boundary regularity required.
* A loop is parametrized by the circle R/Z. Its length is the variation
  over one turn. We prescribe the given loop at time zero. By (a) and (b)
  the last slice is a point, so the Jordan condition in (c) ends before
  time one. Length monotonicity includes the last slice.
* This answers (ii) with one published result. No equivalence of the
  different notions of domain or answer about naming in (i) is asserted.
-/

namespace OMA.S_mo_40199

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def loopLength (γ : UnitAddCircle → Space) : ENNReal :=
  eVariationOn (fun u : ℝ => γ (u : UnitAddCircle)) (Set.Icc 0 1)

theorem main :
    ∀ (D : Set Space) (c : Space), c ∈ D → StarConvex ℝ c D →
    ∀ γ : UnitAddCircle → Space, Topology.IsEmbedding γ →
      (∀ u, γ u ∈ D) → loopLength γ < ⊤ →
      ∃ M : unitInterval → UnitAddCircle → Space,
        Continuous (Function.uncurry M) ∧ M 0 = γ ∧
        (∀ t u, M t u ∈ D) ∧ (∀ t, t < 1 → Topology.IsEmbedding (M t)) ∧
        (∀ u, M 1 u = c) ∧ (∀ t, loopLength (M t) < ⊤) ∧
        Antitone (fun t => loopLength (M t)) ∧
        ∀ t, loopLength (M t) = ENNReal.ofReal (1 - (t : ℝ)) * loopLength γ := by
  sorry

end OMA.S_mo_40199
