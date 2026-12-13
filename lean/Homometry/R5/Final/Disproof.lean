import Homometry.R5.B.Quotient
import Homometry.R5.D.Riem
import Homometry.R5.C.Main
import Homometry.Groups
import Homometry.Transport
import Homometry.R5.S.Sphere
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient

/-!
# Team I: integration — `¬ OMA.S_mo_65279.Statement` from the Team A / Team S data

`TeamAData E G` bundles exactly what is needed from the concrete group `G = SU(3) × SU(3)`
(with its bi-invariant Riemannian distance) and from the lifted-sphere parametrization; the
instance structure on `G` (group, metric, bi-invariance, topological group, compactness, Borel,
Riemannian manifold of dimension 16, simple connectivity) is taken as instance parameters.

The witness is `X = H\G`, `Y = K\G` (orbit spaces of left multiplication, TauCeti orbit metric),
`n₁ = n₂ = 16`, and the constant map `f = fun _ => K·1`:
* sphere profiles: lifted to `G` (`B.preimage_cthickening_sphere`, `B.measure_transfer`), moved to
  the identity coset by a right translation (an isometry of `G`), and computed by
  `D.riemannianTubeDeriv` on the lifted-sphere parametrization (discharging the Euclidean tube
  lemma with `C.euclideanTubeLemma`); the `K` side is the image of the `H` side under `T`;
* discrete spheres: `B.discrete_sphere_card_eq` with the bijection of lifted spheres;
* no isometry: an isometry is a homeomorphism, and `π₁ (L\G) ≃* Lᵐᵒᵖ` for the covering
  `G → L\G` with `G` simply connected, while `H ≄* K`.
-/

set_option linter.unusedSectionVars false

open Metric Set MeasureTheory Filter Bundle Manifold
open scoped ENNReal Topology Manifold ContDiff

noncomputable section

namespace Homometry.R5.Final

open Homometry.R5.B Homometry.R5.D

/-- **What the integration needs from Teams A and S.** -/
structure TeamAData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type) [Group G] [MetricSpace G] where
  /-- The subgroup `H = (ρ×ρ)(Hs)`. -/
  H : Subgroup G
  /-- The subgroup `K = (ρ×ρ)(Ks)`. -/
  K : Subgroup G
  finite_H : Finite H
  finite_K : Finite K
  /-- The ambient isometry (partial inversion) carrying `H` onto `K`. -/
  T : G ≃ᵢ G
  T_image : T '' (H : Set G) = K
  /-- `H` and `K` are not isomorphic (from `Homometry.not_iso`, see `not_iso_map`). -/
  not_iso : IsEmpty (H ≃* K)
  /-- The model has real dimension `16`. -/
  finrank_eq : Module.finrank ℝ E = 16
  /-- The distance of `G` is intrinsic. -/
  isIntrinsic : OMA.S_mo_65279.IsIntrinsic G

/-! ### Helpers for Team A: the fields `T_image` and `not_iso` from `ρ` -/

section Helpers

variable {G : Type} [Group G]

theorem not_iso_map (ρ : Homometry.P × Homometry.P →* G) (hρ : Function.Injective ρ) :
    IsEmpty (Homometry.Hs.map ρ ≃* Homometry.Ks.map ρ) :=
  ⟨fun e => Homometry.not_iso.false
    (((Homometry.Hs.equivMapOfInjective ρ hρ).trans e).trans
      (Homometry.Ks.equivMapOfInjective ρ hρ).symm)⟩

theorem T_image_map (T : G → G) (ρ : Homometry.P × Homometry.P →* G)
    (hT : ∀ p, T (ρ p) = ρ (Homometry.T p)) :
    T '' (Homometry.Hs.map ρ : Set G) = Homometry.Ks.map ρ := by
  rw [Subgroup.coe_map, Subgroup.coe_map, ← Homometry.T_image, image_image, image_image]
  exact image_congr fun p _ => hT p

end Helpers

/-! ### Generic part -/

section Generic

variable {G : Type} [Group G] [MetricSpace G] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Lifted sphere `{z | min_{h ∈ L} d(z, h z₀) = r}` (the preimage of `sphere (L z₀) r`). -/
def liftS (L : Subgroup G) (z₀ : G) (r : ℝ) : Set G := {z | ⨅ h : L, dist z ((h : G) * z₀) = r}

/-- Right translation, an isometry of `G`. -/
def rmul (g : G) : G ≃ᵢ G where
  toEquiv := Equiv.mulRight g
  isometry_toFun := Isometry.of_dist_eq fun x y => dist_mul_right x y g

theorem rmul_image (L : Subgroup G) (g : G) (r : ℝ) :
    rmul g '' liftS L 1 r = liftS L g r := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    change ⨅ h : L, dist (z * g) ((h : G) * g) = r
    simp_rw [dist_mul_right]
    simpa [liftS] using hz
  · intro hw
    refine ⟨w * g⁻¹, ?_, by simp [rmul]⟩
    change ⨅ h : L, dist (w * g⁻¹) ((h : G) * 1) = r
    have : ∀ h : L, dist (w * g⁻¹) ((h : G) * 1) = dist w ((h : G) * g) := fun h => by
      rw [← dist_mul_right (w * g⁻¹) _ g]; simp
    simp_rw [this]
    exact hw

/-- The bijection `H ≃ K` induced by `T`. -/
def subEquiv (T : G ≃ᵢ G) {H K : Subgroup G} (hT : T '' (H : Set G) = K) : H ≃ K where
  toFun h := ⟨T h, by rw [← SetLike.mem_coe, ← hT]; exact mem_image_of_mem _ h.2⟩
  invFun k := ⟨T.symm k, by
    have hk : (k : G) ∈ T '' (H : Set G) := by rw [hT]; exact k.2
    obtain ⟨h, hh, he⟩ := hk
    rw [← he, T.symm_apply_apply]; exact hh⟩
  left_inv h := by simp
  right_inv k := by simp

theorem T_image_liftS (T : G ≃ᵢ G) {H K : Subgroup G} (hT : T '' (H : Set G) = K) (r : ℝ) :
    T '' liftS H 1 r = liftS K 1 r := by
  have key : ∀ z : G, ⨅ h : H, dist z ((h : G) * 1) = ⨅ k : K, dist (T z) ((k : G) * 1) := by
    intro z
    refine Equiv.iInf_congr (subEquiv T hT) fun h => ?_
    simp [subEquiv, T.dist_eq]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    change ⨅ k : K, dist (T z) ((k : G) * 1) = r
    rw [← key]; exact hz
  · intro hw
    refine ⟨T.symm w, ?_, T.apply_symm_apply w⟩
    change ⨅ h : H, dist (T.symm w) ((h : G) * 1) = r
    rw [key, T.apply_symm_apply]; exact hw

theorem metricVolume_image (n : ℕ) (Φ : G ≃ᵢ G) (s : Set G) :
    OMA.S_mo_65279.metricVolume n G (Φ '' s) = OMA.S_mo_65279.metricVolume n G s := by
  unfold OMA.S_mo_65279.metricVolume
  simp only [smul_apply, smul_eq_mul, IsometryEquiv.hausdorffMeasure_image]

/-- Tube profiles are invariant under isometries of `G`. -/
theorem hasTubeProfile_image (n : ℕ) (Φ : G ≃ᵢ G) {S : Set G} {a : ℝ}
    (h : HasTubeProfile (OMA.S_mo_65279.metricVolume n G) S a) :
    HasTubeProfile (OMA.S_mo_65279.metricVolume n G) (Φ '' S) a := by
  have e : ∀ t, OMA.S_mo_65279.metricVolume n G (cthickening t (Φ '' S)) =
      OMA.S_mo_65279.metricVolume n G (cthickening t S) := fun t => by
    rw [← Homometry.image_cthickening, metricVolume_image]
  unfold HasTubeProfile at h ⊢
  simp_rw [e]
  exact h

/-- **Profile on the quotient from the profile of the lifted sphere.** -/
theorem hasSphereProfile_proj (L : Subgroup G) [Finite L] (n : ℕ) (z₀ : G) (r : ℝ) {a : ℝ}
    (h : HasTubeProfile (OMA.S_mo_65279.metricVolume n G) (liftS L z₀ r) a) :
    OMA.S_mo_65279.HasSphereProfile n (proj L z₀) r (a / Nat.card L) := by
  rw [hasSphereProfile_iff]
  have hc0 : (Nat.card L : ℝ≥0∞) ≠ 0 := by
    have := Nat.card_pos (α := L); exact_mod_cast this.ne'
  have hct : (Nat.card L : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have e : ∀ t, OMA.S_mo_65279.metricVolume n (MulAction.orbitRel.Quotient L G)
      (cthickening t (sphere (proj L z₀) r)) =
      OMA.S_mo_65279.metricVolume n G (cthickening t (liftS L z₀ r)) / Nat.card L := fun t => by
    rw [liftS, ← preimage_cthickening_sphere, measure_transfer (L := L) n isClosed_cthickening.measurableSet,
      mul_comm, ENNReal.mul_div_cancel_right hc0 hct]
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; exact ENNReal.div_ne_top h0 hc0
  · filter_upwards [h1] with t ht
    rw [e]; exact ENNReal.div_ne_top ht hc0
  · have : (fun t => (OMA.S_mo_65279.metricVolume n (MulAction.orbitRel.Quotient L G)
        (cthickening t (sphere (proj L z₀) r))).toReal) =
        fun t => (OMA.S_mo_65279.metricVolume n G (cthickening t (liftS L z₀ r))).toReal /
          Nat.card L := by
      funext t; rw [e, ENNReal.toReal_div, ENNReal.toReal_natCast]
    rw [this]
    exact h2.div_const _

/-! ### The fundamental group obstruction -/

theorem not_homeomorph [SimplyConnectedSpace G] (H K : Subgroup G) [Finite H] [Finite K]
    (hHK : IsEmpty (H ≃* K))
    (φ : MulAction.orbitRel.Quotient H G ≃ₜ MulAction.orbitRel.Quotient K G) : False := by
  have pH := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (E := G) (G := H)
  have pK := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (E := G) (G := K)
  set x₀ : MulAction.orbitRel.Quotient H G := Quotient.mk _ 1
  obtain ⟨e', he'⟩ := Quotient.mk_surjective (s := MulAction.orbitRel K G) (φ x₀)
  have π₁H := pH.fundamentalGroupEquiv (x := x₀) ⟨1, rfl⟩
  have π₁K := pK.fundamentalGroupEquiv (x := φ x₀) ⟨e', he'⟩
  have i := (π₁H.symm.trans (FundamentalGroup.homeomorphMulEquiv φ x₀)).trans π₁K
  exact hHK.false (MulEquiv.unop i)

end Generic

/-! ### Charts -/

/-- `ChartedSpace E HM` for a boundaryless model, via the homeomorphism `I`. -/
@[instance_reducible]
def modelCharts {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
    (I : ModelWithCorners ℝ E HM) [I.Boundaryless] : ChartedSpace E HM :=
  I.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)

/-! ### The disproof -/

section Main

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] (I : ModelWithCorners ℝ E HM) [I.Boundaryless]
  {G : Type} [Group G] [MetricSpace G] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [ChartedSpace HM G] [IsManifold I ∞ G]
  [RiemannianBundle (TangentSpace I : G → Type _)] [IsRiemannianManifold I G]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : G → Type _)]
  [SimplyConnectedSpace G]

include I

/-- The quotient `L\G` is charted on `ℝ¹⁶`. -/
@[instance_reducible]
def chartsQ (D : TeamAData E G) (L : Subgroup G) [Finite L] :
    ChartedSpace (EuclideanSpace ℝ (Fin 16)) (MulAction.orbitRel.Quotient L G) :=
  @quotientChartedSpace G _ _ _ L _ _ E _ _ _
    (@ChartedSpace.comp E _ HM _ G _ (modelCharts I) _) 16 D.finrank_eq

/-- Profile of the lifted sphere `E_H(r)` at the identity, for `r > 0`. -/
theorem base_profile (D : TeamAData E G) (r : ℝ) (hr : 0 < r) :
    ∃ a : ℝ, HasTubeProfile (OMA.S_mo_65279.metricVolume 16 G) (liftS D.H 1 r) a := by
  have := D.finite_H
  have : IsContinuousRiemannianBundle E (TangentSpace I : G → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := (TangentSpace I : G → Type _))
  obtain ⟨N, U, f, C, hU, hf, hC, hCU, heq⟩ :=
    Homometry.R5.S.liftedSphereParam16 I D.finrank_eq D.H 1 hr
  rw [liftS, heq]
  exact riemannianTubeDeriv I D.finrank_eq Homometry.R5.C.euclideanTubeLemma U f C hU hf hC hCU

/-- **The disproof**, from the Team A / Team S data. -/
theorem not_statement_of (D : TeamAData E G) : ¬ OMA.S_mo_65279.Statement := by
  intro hS
  have := D.finite_H
  have := D.finite_K
  let := chartsQ I D D.H
  let := chartsQ I D D.K
  have hcard : Nat.card D.H = Nat.card D.K := Nat.card_congr (subEquiv D.T D.T_image)
  obtain ⟨φ⟩ := hS 16 16 (MulAction.orbitRel.Quotient D.H G) (MulAction.orbitRel.Quotient D.K G)
    (isIntrinsic_quotient D.H D.isIntrinsic) (isIntrinsic_quotient D.K D.isIntrinsic)
    ⟨fun _ => proj D.K 1, fun x r hr => by
      obtain ⟨g, rfl⟩ := proj_surjective D.H x
      obtain ⟨a, ha⟩ := base_profile I D r hr
      refine ⟨⟨a / Nat.card D.H, ?_, ?_⟩, fun hdisc => ?_⟩
      · have := hasTubeProfile_image 16 (rmul g) ha
        rw [rmul_image] at this
        exact hasSphereProfile_proj D.H 16 g r this
      · have := hasTubeProfile_image 16 D.T ha
        rw [T_image_liftS D.T D.T_image] at this
        rw [hcard]
        exact hasSphereProfile_proj D.K 16 1 r this
      · have e₁ : liftS D.H g r ≃ liftS D.H 1 r :=
          (Equiv.subtypeEquivRight fun z =>
              Iff.of_eq (congrArg (z ∈ ·) (rmul_image D.H g r).symm)).trans
            (Equiv.Set.image (rmul g) _ (rmul g).injective).symm
        have e₂ : liftS D.H 1 r ≃ liftS D.K 1 r :=
          (Equiv.Set.image D.T _ D.T.injective).trans
            (Equiv.subtypeEquivRight fun z =>
              Iff.of_eq (congrArg (z ∈ ·) (T_image_liftS D.T D.T_image r)))
        exact discrete_sphere_card_eq D.H D.K hcard g 1 r (e₁.trans e₂) hdisc⟩
  exact not_homeomorph D.H D.K D.not_iso φ.toHomeomorph

end Main

end Homometry.R5.Final

end
