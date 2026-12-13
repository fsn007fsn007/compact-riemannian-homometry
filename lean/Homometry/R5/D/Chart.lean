import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Geometry.Manifold.Sheaf.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.IsManifold.Basic
import Homometry.R5.D.Local

/-!
# Team D, step 3c: `IsChart` data on a Riemannian manifold, with distortion `→ 1`

From TauCeti `exists_open_lipschitzOnWith_extChartAt_tangentSpace_and_leftInvOn` we build, at every
point `x` of a boundaryless Riemannian manifold of dimension `n` and every `r > 1`, an open
neighbourhood `U` and maps `φ : M → ℝⁿ`, `g : ℝⁿ → M` such that `IsChart r U φ g`, and such that
`φ ∘ f` is smooth whenever `f` is a smooth map into `M`.
-/

open Bundle Function Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Homometry.R5.D

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

include I in
theorem exists_chart (x : M) {n : ℕ} (hn : Module.finrank ℝ E = n) {r : ℝ≥0} (hr : 1 < r) :
    ∃ (U : Set M) (φ : M → EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → M),
      IsChart r U φ g ∧ x ∈ U ∧
      ∀ (k : ℕ) (f : EuclideanSpace ℝ (Fin k) → M) (s : Set (EuclideanSpace ℝ (Fin k))),
        IsOpen s → ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I ∞ f s →
        ContDiffOn ℝ ∞ (fun v => φ (f v)) (s ∩ f ⁻¹' U) := by
  obtain ⟨U, hU, hxU, hsrc, hlip, g0, hleft, hglip⟩ :=
    TauCeti.Manifold.exists_open_lipschitzOnWith_extChartAt_tangentSpace_and_leftInvOn
      (I := I) x hr
  let c : M → TangentSpace I x := fun y =>
    (trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ x (extChartAt I x y)
  have hfr : Module.finrank ℝ (TangentSpace I x) = n :=
    (TauCeti.finrank_tangentSpace (I := I) x).trans hn
  let e : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hfr)).repr
  have hopen : IsOpen (extChartAt I x '' U) := by
    rw [(extChartAt I x).image_eq_target_inter_inv_preimage hsrc]
    exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU
  refine ⟨U, fun y => e (c y), fun v => g0 (e.symm v), ⟨hU, ?_, ?_, ?_, ?_⟩, hxU, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    rw [e.dist_map]
    exact hlip.dist_le_mul y hy z hz
  · intro y hy
    simp only [LinearIsometryEquiv.symm_apply_apply]
    exact hleft hy
  · refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    calc dist (g0 (e.symm (e (c y)))) (g0 (e.symm (e (c z))))
        = dist (g0 (c y)) (g0 (c z)) := by simp
      _ ≤ r * dist (c y) (c z) := hglip.dist_le_mul _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      _ = r * dist (e (c y)) (e (c z)) := by rw [e.dist_map]
  · have hopenT : IsOpen (show Set (TangentSpace I x) from extChartAt I x '' U) := hopen
    have : (fun y => e (c y)) '' U = e '' (show Set (TangentSpace I x) from extChartAt I x '' U) := by
      ext w
      simp only [mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨extChartAt I x y, ⟨y, hy, rfl⟩, by simp [c]⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, by simp [c]⟩
    rw [this]
    exact e.toHomeomorph.isOpenMap _ hopenT
  · intro k f s hs hf
    have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞
        (fun v => extChartAt I x (f v)) (s ∩ f ⁻¹' U) := by
      refine (contMDiffOn_extChartAt (I := I) (x := x) (n := ∞)).comp (hf.mono inter_subset_left) ?_
      intro v hv
      have := hsrc hv.2
      rwa [extChartAt_source] at this
    have h2 := contMDiffOn_iff_contDiffOn.1 h1
    let L : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) from
        e.toLinearEquiv.toLinearMap)
    have h3 := L.contDiff.comp_contDiffOn h2
    refine h3.congr fun v hv => ?_
    simp only [Function.comp_apply, c, TauCeti.Manifold.symmL_trivializationAt_self]
    rfl

end Homometry.R5.D
