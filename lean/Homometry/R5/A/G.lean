import Homometry.R5.Official
import TauCeti.Geometry.Manifold.Instances.Unitary.Special
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Smooth
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Lie.Subgroup.SpecialUnitary
import TauCeti.Algebra.Lie.Unitary.Special

/-!
# Team A: the bi-invariant Riemannian metric on `G = SU(3) × SU(3)`

* `S` is a type synonym of `SU(3)` carrying the left-invariant Riemannian metric of an
  `Ad`-invariant inner product `b0` on `𝔰𝔲(3)` (hence bi-invariant), and its Riemannian distance.
* `G` is a type synonym of `S × S` with the product Riemannian metric (TauCeti
  `instRiemannianBundleProd`) and its Riemannian distance. The product metric is again
  bi-invariant: left and right translations are products of Riemannian isometries.
* The partial inversion `(x, y) ↦ (x, y⁻¹)` is a Riemannian isometry of `G` (product of the
  identity and of inversion on `S`, which is a metric isometry for any bi-invariant metric, hence a
  Riemannian isometry by Myers–Steenrod, TauCeti `IsometryEquiv.toRiemannianIsometry`).
* `G` is intrinsic (`isIntrinsic_G`), via TauCeti `Manifold.isLengthSpace`.
-/

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator
open TauCeti Bundle Manifold

namespace Homometry.R5

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Generic bridge: a length space is intrinsic in the official sense (`T := 1`). -/
theorem isIntrinsic_of_isLengthSpace {X : Type*} [MetricSpace X] (h : TauCeti.IsLengthSpace X) :
    OMA.S_mo_65279.IsIntrinsic X := by
  intro x y ε hε
  obtain ⟨γ, ⟨hc, h0, h1⟩, hv⟩ := h.exists_eVariationOn_lt hε
  exact ⟨1, γ, one_pos, hc, h0, h1, hv⟩

abbrev S3 : Type := Matrix.specialUnitaryGroup (Fin 3) ℂ
abbrev IS := Matrix.specialUnitaryGroup.model (Fin 3) ℂ
abbrev IG := IS.prod IS

/-- The model space of `IS` (the Lie algebra `𝔰𝔲(3)`), read off from `IS` itself. -/
abbrev EOf {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (_ : ModelWithCorners ℝ E H) : Type _ := E
abbrev H3 : Type := EOf IS

/-! Global copies of the instances on the model space `𝔰𝔲(3)` that TauCeti obtains from the local
instance `Matrix.l2OpNormedAlgebraReal`, so that importers need not activate it. -/
instance instNormedAddCommGroupH3 : NormedAddCommGroup H3 := inferInstance
instance instNormedSpaceH3 : NormedSpace ℝ H3 := inferInstance
instance instFiniteDimensionalH3 : FiniteDimensional ℝ H3 := inferInstance
instance instTopologicalSpaceModelProdH3 : TopologicalSpace (ModelProd H3 H3) := inferInstance

/-! ### `finrank 𝔰𝔲(3) = 8` -/

section FinrankAux
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev H3aux : Type := ↥(LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
  (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ)) (TauCeti.GLSpecialUnitary (Fin 3) ℂ)))

theorem mem_sl_l2 (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 3) (Fin 3) ℂ)).symm A ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ))
          ((Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 3) ℂ →* GL (Fin 3) ℂ).range :
            Subgroup (Matrix (Fin 3) (Fin 3) ℂ)ˣ) ↔
      A ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℂ := by
  rw [TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
      (Matrix.SpecialLinearGroup.isClosedEmbedding_toGL.isClosed_range),
    ← Matrix.forall_det_exp_smul_eq_one_iff_mem_sl]
  simp only [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, Units.ext_iff,
    Matrix.GeneralLinearGroup.val_det_apply, TauCeti.expUnit_coe, Units.val_one]

theorem mem_u_l2 (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 3) (Fin 3) ℂ)).symm A ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ))
          (unitarySubgroup (Matrix (Fin 3) (Fin 3) ℂ)ˣ) ↔ Aᴴ = -A := by
  rw [TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint]
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]

theorem mem_su_l2 (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 3) (Fin 3) ℂ)).symm A ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ))
          (GLSpecialUnitary (Fin 3) ℂ : Subgroup (Matrix (Fin 3) (Fin 3) ℂ)ˣ) ↔
      Aᴴ = -A ∧ A.trace = 0 := by
  have e : TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ))
        (GLSpecialUnitary (Fin 3) ℂ : Subgroup (Matrix (Fin 3) (Fin 3) ℂ)ˣ) =
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ))
          (unitarySubgroup (Matrix (Fin 3) (Fin 3) ℂ)ˣ) ⊓
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ))
          ((Matrix.SpecialLinearGroup.toGL :
            Matrix.SpecialLinearGroup (Fin 3) ℂ →* GL (Fin 3) ℂ).range :
              Subgroup (Matrix (Fin 3) (Fin 3) ℂ)ˣ) := by
    rw [GLSpecialUnitary.eq_unitarySubgroup_inf_ker_det,
      ← Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
    exact TauCeti.Lie.lieSubalgebraOfSubgroup_inf
      (isClosed_unitarySubgroup_units (Matrix (Fin 3) (Fin 3) ℂ))
      Matrix.SpecialLinearGroup.isClosedEmbedding_toGL.isClosed_range
  rw [e, LieSubalgebra.mem_inf, mem_u_l2, mem_sl_l2, LieAlgebra.SpecialLinear.mem_sl_iff]

theorem finrank_H3aux : Module.finrank ℝ H3aux = 8 := by
  have hmap : (LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ)) (TauCeti.GLSpecialUnitary (Fin 3) ℂ))).map
        ((TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 3) (Fin 3) ℂ)).toLinearEquiv :
          _ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ) =
      (specialUnitaryLieAlgebra (Fin 3)).toSubmodule := by
    ext A
    rw [Submodule.mem_map_equiv]
    exact mem_su_l2 A
  have h := LinearEquiv.finrank_map_eq
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 3) (Fin 3) ℂ)).toLinearEquiv
    (LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℂ)) (TauCeti.GLSpecialUnitary (Fin 3) ℂ)))
  rw [hmap] at h
  have h8 := finrank_specialUnitaryLieAlgebra (Fin 3)
  simp at h8
  exact h.symm.trans h8

end FinrankAux

/-- `finrank ℝ 𝔰𝔲(3) = 8` (the model space of `IS`). -/
theorem finrank_H3 : Module.finrank ℝ H3 = 8 := finrank_H3aux

/-- `finrank ℝ (𝔰𝔲(3) × 𝔰𝔲(3)) = 16` (the model space of `IG`). -/
theorem finrank_H3H3 : Module.finrank ℝ (H3 × H3) = 16 := by
  rw [Module.finrank_prod, finrank_H3]

/-! ### `S`: `SU(3)` with a bi-invariant Riemannian metric -/

/-- `SU(3)` as a type synonym (so that the chordal subtype metric is not inherited). -/
def S : Type := S3

instance : Group S := inferInstanceAs (Group S3)
instance : TopologicalSpace S := inferInstanceAs (TopologicalSpace S3)
instance : IsTopologicalGroup S := inferInstanceAs (IsTopologicalGroup S3)
instance : T2Space S := inferInstanceAs (T2Space S3)
instance : CompactSpace S := inferInstanceAs (CompactSpace S3)
instance : PathConnectedSpace S := inferInstanceAs (PathConnectedSpace S3)
instance : ChartedSpace H3 S := inferInstanceAs (ChartedSpace H3 S3)
instance : IsManifold IS ∞ S := inferInstanceAs (IsManifold IS ∞ S3)
instance : LieGroup IS ∞ S := inferInstanceAs (LieGroup IS ∞ S3)

/-- An `Ad`-invariant inner product on `𝔰𝔲(3)`. -/
def b0 : GroupLieAlgebra IS S →L[ℝ] GroupLieAlgebra IS S →L[ℝ] ℝ :=
  Classical.choose (Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant
    (I := IS) (G := S))

theorem b0_spec :
    (∀ a c, b0 a c = b0 c a) ∧ (∀ a, a ≠ 0 → 0 < b0 a a) ∧
      ∀ (g : S) (a c : GroupLieAlgebra IS S),
        b0 (Lie.adjointContinuousLinearMap g a) (Lie.adjointContinuousLinearMap g c) = b0 a c :=
  Classical.choose_spec (Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant
    (I := IS) (G := S))

/-- The bi-invariant (left-invariant, `Ad`-invariant at `1`) Riemannian metric on `S`. -/
def gS : ContMDiffRiemannianMetric IS ∞ H3 (fun x : S => TangentSpace IS x) :=
  leftInvariantMetric (m := ∞) (n := ∞) (by simp) b0 b0_spec.1 b0_spec.2.1

instance : RiemannianBundle (fun x : S => TangentSpace IS x) := ⟨gS.toRiemannianMetric⟩
instance : IsContMDiffRiemannianBundle IS ∞ H3 (fun x : S => TangentSpace IS x) :=
  ⟨⟨gS.inner, gS.contMDiff, fun _ _ _ => rfl⟩⟩
instance : IsContinuousRiemannianBundle H3 (fun x : S => TangentSpace IS x) :=
  Bundle.instIsContinuousRiemannianBundle gS.toContinuousRiemannianMetric

/-- The Riemannian distance on `S`. -/
instance instMetricSpaceS : MetricSpace S := MetricSpace.ofRiemannianMetric IS S

instance : IsRiemannianManifold IS S := inferInstanceAs
  (letI : MetricSpace S := MetricSpace.ofRiemannianMetric IS S
   IsRiemannianManifold IS S)

theorem inner_mul_left_S (g x : S) (v w : TangentSpace IS x) :
    inner ℝ (mfderiv IS IS (g * ·) x v) (mfderiv IS IS (g * ·) x w) = inner ℝ v w :=
  leftInvariantMetric_inner_mfderiv_mul_left (m := ∞) (n := ∞) (by simp) b0 b0_spec.1
    b0_spec.2.1 g x v w

theorem inner_mul_right_S (g x : S) (v w : TangentSpace IS x) :
    inner ℝ (mfderiv IS IS (· * g) x v) (mfderiv IS IS (· * g) x w) = inner ℝ v w :=
  leftInvariantMetric_inner_mfderiv_mul_right (m := ∞) (n := ∞) (by simp) b0 b0_spec.1
    b0_spec.2.1 b0_spec.2.2 g x v w

/-- Left translation on `S` as a Riemannian isometry. -/
def lmulS (g : S) : RiemannianIsometry IS IS S S :=
  RiemannianIsometry.constSMul (I := IS) (M := S) g (fun y v w => inner_mul_left_S g y v w)

/-- Right translation on `S` as a Riemannian isometry. -/
def rmulS (g : S) : RiemannianIsometry IS IS S S :=
  RiemannianIsometry.constSMul (I := IS) (M := S) (MulOpposite.op g)
    (fun y v w => inner_mul_right_S g y v w)

theorem lmulS_apply (g x : S) : lmulS g x = g * x := by
  simp [lmulS, RiemannianIsometry.coe_constSMul]

theorem rmulS_apply (g x : S) : rmulS g x = x * g := by
  simp [rmulS, RiemannianIsometry.coe_constSMul]

instance : IsIsometricSMul S S :=
  ⟨fun g => by
    have h := IsometryClass.isometry (lmulS g)
    have e : (⇑(lmulS g) : S → S) = (g • ·) := funext fun x => lmulS_apply g x
    rwa [e] at h⟩

instance : IsIsometricSMul Sᵐᵒᵖ S :=
  ⟨fun g => by
    have h := IsometryClass.isometry (rmulS g.unop)
    have e : (⇑(rmulS g.unop) : S → S) = (g • ·) := funext fun x => rmulS_apply g.unop x
    rwa [e] at h⟩

/-- Inversion on `S` as a Riemannian isometry (it is a metric isometry for the bi-invariant
distance; Myers–Steenrod). -/
def invS : RiemannianIsometry IS IS S S := (IsometryEquiv.inv S).toRiemannianIsometry IS IS

theorem invS_apply (x : S) : invS x = x⁻¹ := rfl

/-! ### `G = S × S` with the product Riemannian metric -/

/-- `SU(3) × SU(3)` as a type synonym, carrying the product of the bi-invariant metrics. -/
def G : Type := S × S

instance : Group G := inferInstanceAs (Group (S × S))
instance : TopologicalSpace G := inferInstanceAs (TopologicalSpace (S × S))
instance : IsTopologicalGroup G := inferInstanceAs (IsTopologicalGroup (S × S))
instance : T2Space G := inferInstanceAs (T2Space (S × S))
instance : CompactSpace G := inferInstanceAs (CompactSpace (S × S))
instance : PathConnectedSpace G := inferInstanceAs (PathConnectedSpace (S × S))
instance : ConnectedSpace G := inferInstance
instance : ChartedSpace (ModelProd H3 H3) G :=
  inferInstanceAs (ChartedSpace (ModelProd H3 H3) (S × S))
instance : IsManifold IG ∞ G := inferInstanceAs (IsManifold IG ∞ (S × S))
instance : LieGroup IG ∞ G := inferInstanceAs (LieGroup IG ∞ (S × S))

instance : RiemannianBundle (fun x : G => TangentSpace IG x) :=
  inferInstanceAs (RiemannianBundle (fun x : S × S => TangentSpace IG x))
instance : IsContMDiffRiemannianBundle IG ∞ (H3 × H3) (fun x : G => TangentSpace IG x) :=
  inferInstanceAs (IsContMDiffRiemannianBundle IG ∞ (H3 × H3) (fun x : S × S => TangentSpace IG x))
instance : IsContinuousRiemannianBundle (H3 × H3) (fun x : G => TangentSpace IG x) :=
  inferInstanceAs (IsContinuousRiemannianBundle (H3 × H3) (fun x : S × S => TangentSpace IG x))

/-- The Riemannian distance of the bi-invariant product metric, as the metric space of `G`. -/
instance instMetricSpaceG : MetricSpace G := MetricSpace.ofRiemannianMetric IG G

instance : IsRiemannianManifold IG G := inferInstanceAs
  (letI : MetricSpace G := MetricSpace.ofRiemannianMetric IG G
   IsRiemannianManifold IG G)

/-- The metric topology of `G` is the (product) manifold topology. -/
theorem topology_eq : (instMetricSpaceG.toUniformSpace.toTopologicalSpace : TopologicalSpace G) =
    (inferInstance : TopologicalSpace G) := rfl

instance : MeasurableSpace G := borel G
instance : BorelSpace G := ⟨rfl⟩

theorem finrank_model_G : Module.finrank ℝ (H3 × H3) = 16 := finrank_H3H3

/-- `G` is a length space. -/
theorem isLengthSpace_G : TauCeti.IsLengthSpace G := Manifold.isLengthSpace IG

/-- **`G` is intrinsic** (official definition). -/
theorem isIntrinsic_G : OMA.S_mo_65279.IsIntrinsic G := isIntrinsic_of_isLengthSpace isLengthSpace_G

/-- Pair constructor for `G`. -/
def mkG (a b : S) : G := ((a, b) : S × S)
/-- First component. -/
def G.fst (x : G) : S := Prod.fst (α := S) (β := S) x
/-- Second component. -/
def G.snd (x : G) : S := Prod.snd (α := S) (β := S) x

/-- Left translation on `G` as a Riemannian isometry. -/
def lmulG (g : G) : RiemannianIsometry IG IG G G := (lmulS g.fst).prodCongr (lmulS g.snd)
/-- Right translation on `G` as a Riemannian isometry. -/
def rmulG (g : G) : RiemannianIsometry IG IG G G := (rmulS g.fst).prodCongr (rmulS g.snd)

theorem lmulG_apply (g x : G) : lmulG g x = g * x := by
  show ((lmulS g.fst x.fst, lmulS g.snd x.snd) : S × S) = g * x
  rw [lmulS_apply, lmulS_apply]; rfl

theorem rmulG_apply (g x : G) : rmulG g x = x * g := by
  show ((rmulS g.fst x.fst, rmulS g.snd x.snd) : S × S) = x * g
  rw [rmulS_apply, rmulS_apply]; rfl

instance : IsIsometricSMul G G :=
  ⟨fun g => by
    have h := IsometryClass.isometry (lmulG g)
    have e : (⇑(lmulG g) : G → G) = (g • ·) := funext fun x => lmulG_apply g x
    rwa [e] at h⟩

instance : IsIsometricSMul Gᵐᵒᵖ G :=
  ⟨fun g => by
    have h := IsometryClass.isometry (rmulG g.unop)
    have e : (⇑(rmulG g.unop) : G → G) = (g • ·) := funext fun x => rmulG_apply g.unop x
    rwa [e] at h⟩

/-- The partial inversion `(x, y) ↦ (x, y⁻¹)` of `G` as a Riemannian isometry. -/
def partialInvRI : RiemannianIsometry IG IG G G := (RiemannianIsometry.refl IS S).prodCongr invS

/-- **The partial inversion `(x, y) ↦ (x, y⁻¹)` is an isometry of `G`** (for the Riemannian
distance of the bi-invariant product metric). -/
def partialInvG : G ≃ᵢ G := (partialInvRI : G ≃ᵢ G)

theorem partialInvG_apply (x : G) : partialInvG x = mkG x.fst x.snd⁻¹ := rfl

end

end Homometry.R5
