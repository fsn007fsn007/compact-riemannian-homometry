import Homometry.Groups
import Mathlib.Analysis.AperiodicOrder.Delone.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Orbit-set transport

Let `X` be a metric space and `T : X ≃ᵢ X` an isometry with `T '' H = K`. Then `T` carries the level sets
`{g | infDist g H ⋈ r}` (the full preimages of balls and spheres around the base point of `H \ X`) onto
the corresponding sets for `K`, and the closed `ε`-tubes of those spheres onto each other. Consequently every
Hausdorff measure, and the cardinality, of these sets agree (`transport_profile`).

For a group `G` with a bi-invariant metric, inversion is an isometry. Hence the partial inversion
`(x, y) ↦ (x, y⁻¹)` of `G × G` is one too (`partialInv`), and right translations are isometries
(homogeneity, `transport_right`).

`main` combines this with `Groups.lean`: for every group `G` with a bi-invariant metric and every injective
`ρ : P →* G`, the subgroups `H' = (ρ×ρ)(Hs)` and `K' = (ρ×ρ)(Ks)` of `G × G` are not isomorphic. Yet
for every pair of base points, radius, tube width and Hausdorff dimension, the lifted spheres, balls and
tubes have equal measure and the spheres have equal cardinality.
-/

namespace Homometry

open Metric Set MeasureTheory
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- Isometries preserve distance to a set: `infDist (T x) (T '' H) = infDist x H`. -/
theorem infDist_iso (T : X ≃ᵢ X) (x : X) (H : Set X) : infDist (T x) (T '' H) = infDist x H :=
  infDist_image T.isometry

/-- **Level sets of the distance to `H` are transported to those of `K = T '' H`.** -/
theorem image_level (T : X ≃ᵢ X) {H K : Set X} (hT : T '' H = K) (p : ℝ → Prop) :
    T '' {g | p (infDist g H)} = {g | p (infDist g K)} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change p (infDist (T x) K)
    rw [← hT, infDist_iso]; exact hx
  · intro hy
    refine ⟨T.symm y, ?_, T.apply_symm_apply y⟩
    change p (infDist (T.symm y) H)
    have := infDist_iso T (T.symm y) H
    rw [T.apply_symm_apply, hT] at this
    rw [← this]; exact hy

theorem image_cthickening (T : X ≃ᵢ X) (ε : ℝ) (S : Set X) :
    T '' cthickening ε S = cthickening ε (T '' S) := by
  ext y
  simp only [mem_cthickening_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.infEDist_image T.isometry]; exact hx
  · intro hy
    refine ⟨T.symm y, ?_, T.apply_symm_apply y⟩
    have := Metric.infEDist_image (x := T.symm y) (t := S) T.isometry
    rw [T.apply_symm_apply] at this
    rw [mem_cthickening_iff, ← this]; exact hy

/-- Lifted distance sphere of radius `r` around the base point of `H \ X`. -/
def liftSphere (H : Set X) (r : ℝ) : Set X := {g | infDist g H = r}
/-- Lifted open ball. -/
def liftBall (H : Set X) (r : ℝ) : Set X := {g | infDist g H < r}
/-- Lifted closed ball. -/
def liftClosedBall (H : Set X) (r : ℝ) : Set X := {g | infDist g H ≤ r}

variable [MeasurableSpace X] [BorelSpace X]

/-- **Transport of the whole profile.** -/
theorem transport_profile (T : X ≃ᵢ X) {H K : Set X} (hT : T '' H = K) (r ε d : ℝ) :
    μH[d] (liftSphere H r) = μH[d] (liftSphere K r) ∧
    μH[d] (cthickening ε (liftSphere H r)) = μH[d] (cthickening ε (liftSphere K r)) ∧
    μH[d] (liftBall H r) = μH[d] (liftBall K r) ∧
    μH[d] (liftClosedBall H r) = μH[d] (liftClosedBall K r) ∧
    Cardinal.mk (liftSphere H r) = Cardinal.mk (liftSphere K r) := by
  have hs : T '' liftSphere H r = liftSphere K r := image_level T hT (· = r)
  have hb : T '' liftBall H r = liftBall K r := image_level T hT (· < r)
  have hc : T '' liftClosedBall H r = liftClosedBall K r := image_level T hT (· ≤ r)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hs, IsometryEquiv.hausdorffMeasure_image]
  · rw [← hs, ← image_cthickening, IsometryEquiv.hausdorffMeasure_image]
  · rw [← hb, IsometryEquiv.hausdorffMeasure_image]
  · rw [← hc, IsometryEquiv.hausdorffMeasure_image]
  · rw [← hs]; exact (Cardinal.mk_image_eq T.injective).symm

/-! ### Bi-invariant metrics -/

section BiInvariant

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]

/-- Partial inversion `(x, y) ↦ (x, y⁻¹)` is an isometry of `G × G` (product metric). -/
def partialInv : G × G ≃ᵢ G × G where
  toFun p := (p.1, p.2⁻¹)
  invFun p := (p.1, p.2⁻¹)
  left_inv p := by simp
  right_inv p := by simp
  isometry_toFun := Isometry.of_dist_eq fun p q => by simp [Prod.dist_eq]

/-- Right translation in `G × G` is an isometry (homogeneity of `H \ (G × G)`). -/
def rightMul (x : G × G) : G × G ≃ᵢ G × G where
  toFun p := p * x
  invFun p := p * x⁻¹
  left_inv p := by simp
  right_inv p := by simp
  isometry_toFun := Isometry.of_dist_eq fun p q => by simp [Prod.dist_eq]

end BiInvariant

/-! ### The counterexample, for any group with a bi-invariant metric containing `P` -/

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- `H' = (ρ × ρ)(Hs)`. -/
def Hρ (ρ : P →* G) : Subgroup (G × G) := Hs.map (ρ.prodMap ρ)
/-- `K' = (ρ × ρ)(Ks)`. -/
def Kρ (ρ : P →* G) : Subgroup (G × G) := Ks.map (ρ.prodMap ρ)

theorem partialInv_image (ρ : P →* G) :
    partialInv '' ((Hρ ρ : Subgroup (G × G)) : Set (G × G)) = (Kρ ρ : Set (G × G)) := by
  have hc : ∀ p : P × P, partialInv (ρ.prodMap ρ p) = ρ.prodMap ρ (T p) := fun p => by
    simp [partialInv, T]
  simp only [Hρ, Kρ, Subgroup.coe_map, ← T_image, image_image]
  ext q
  simp only [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, hp, (hc p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, hp, hc p⟩

theorem Hρ_iso (ρ : P →* G) (hρ : Function.Injective ρ) : Nonempty (Hs ≃* Hρ ρ) :=
  ⟨Subgroup.equivMapOfInjective Hs (ρ.prodMap ρ) (Prod.map_injective.mpr ⟨hρ, hρ⟩)⟩

theorem Kρ_iso (ρ : P →* G) (hρ : Function.Injective ρ) : Nonempty (Ks ≃* Kρ ρ) :=
  ⟨Subgroup.equivMapOfInjective Ks (ρ.prodMap ρ) (Prod.map_injective.mpr ⟨hρ, hρ⟩)⟩

/-- **Main theorem (metric core of the counterexample).** For any group `G` with a bi-invariant metric and any
injective `ρ : P →* G`:
* `H' = (ρ×ρ)(Hs)` and `K' = (ρ×ρ)(Ks)` are finite subgroups of `G × G` of order 147 that are **not isomorphic**;
* for **all** base points `x, y` (cosets `H'x`, `K'y`), radii `r`, tube widths `ε` and Hausdorff dimensions `d`,
  the lifted spheres, their `ε`-tubes, the lifted open and closed balls have equal `d`-dimensional Hausdorff
  measure, and the lifted spheres have equal cardinality. -/
theorem main (ρ : P →* G) (hρ : Function.Injective ρ) :
    Nat.card (Hρ ρ) = 147 ∧ Nat.card (Kρ ρ) = 147 ∧ IsEmpty (Hρ ρ ≃* Kρ ρ) ∧
    ∀ (x y : G × G) (r ε d : ℝ),
      let H' := (· * x) '' ((Hρ ρ : Subgroup (G × G)) : Set (G × G))
      let K' := (· * y) '' ((Kρ ρ : Subgroup (G × G)) : Set (G × G))
      μH[d] (liftSphere H' r) = μH[d] (liftSphere K' r) ∧
      μH[d] (cthickening ε (liftSphere H' r)) = μH[d] (cthickening ε (liftSphere K' r)) ∧
      μH[d] (liftBall H' r) = μH[d] (liftBall K' r) ∧
      μH[d] (liftClosedBall H' r) = μH[d] (liftClosedBall K' r) ∧
      Cardinal.mk (liftSphere H' r) = Cardinal.mk (liftSphere K' r) := by
  obtain ⟨eH⟩ := Hρ_iso ρ hρ
  obtain ⟨eK⟩ := Kρ_iso ρ hρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Nat.card_congr eH.toEquiv, card_Hs]
  · rw [← Nat.card_congr eK.toEquiv, card_Ks]
  · exact IsEmpty.mk fun e => not_iso.false ((eH.trans e).trans eK.symm)
  · intro x y r ε d
    -- Compose: right-translate by x⁻¹, partial inversion, right-translate by y.
    let Φ : G × G ≃ᵢ G × G := ((rightMul x⁻¹).trans partialInv).trans (rightMul y)
    have hΦ : Φ '' ((· * x) '' ((Hρ ρ : Subgroup (G × G)) : Set (G × G))) =
        (· * y) '' ((Kρ ρ : Subgroup (G × G)) : Set (G × G)) := by
      rw [← partialInv_image ρ, image_image, image_image]
      refine image_congr fun p _ => ?_
      show rightMul y (partialInv (rightMul x⁻¹ (p * x))) = partialInv p * y
      simp [rightMul]
    exact transport_profile Φ hΦ r ε d

end Homometry
