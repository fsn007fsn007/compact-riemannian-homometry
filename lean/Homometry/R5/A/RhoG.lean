import Homometry.R5.A.G
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SimplyConnected
import TauCeti.AlgebraicTopology.FundamentalGroup.Product

/-!
# Team A, item 4: `ρG`, the transport map, and further instances on `G`

`Homometry.Groups` / `Homometry.SU3` start with `import Mathlib`, which cannot be imported together
with TauCeti's geodesic modules (duplicate `HasDerivWithinAt.mem_posTangentConeAt`), and `G.lean`
needs those modules (Myers–Steenrod). So this file is generic in the finite group: for any group
`Q`, any hom `ρ : Q →* SU(3)` (e.g. `Q := Homometry.P`, `ρ := Homometry.rho`), we get
`ρG ρ : Q × Q →* G`, and the partial inversion `partialInvG` of `G` (an isometry of the Riemannian
distance) intertwines `ρG ρ` with `Homometry.T p = (p.1, p.2⁻¹)` (`partialInvG_ρG`). With
`Homometry.T_image` this gives `partialInvG '' (Hs.map (ρG rho)) = Ks.map (ρG rho)`
(`image_map_of_image`).
-/

namespace Homometry.R5

open Set

noncomputable section

/-- `G` is simply connected (TauCeti: `SU(n)` is simply connected; products). -/
instance : SimplyConnectedSpace S := inferInstanceAs (SimplyConnectedSpace S3)
instance : SimplyConnectedSpace G := inferInstanceAs (SimplyConnectedSpace (S × S))

instance : SecondCountableTopology G := inferInstance

variable {Q : Type*} [Group Q]

/-- A hom into `SU(3)` read in the synonym `S`. -/
def toS (ρ : Q →* S3) : Q →* S := ρ

/-- `(x, y) ↦ (ρ x, ρ y)` into `G`. For `ρ := Homometry.rho` this is the embedding `P × P →* G`. -/
def ρG (ρ : Q →* S3) : Q × Q →* G := (toS ρ).prodMap (toS ρ)

theorem ρG_injective {ρ : Q →* S3} (hρ : Function.Injective ρ) : Function.Injective (ρG ρ) :=
  Prod.map_injective.mpr ⟨hρ, hρ⟩

theorem ρG_apply (ρ : Q →* S3) (p : Q × Q) : ρG ρ p = mkG (ρ p.1) (ρ p.2) := rfl

/-- **The partial inversion of `G` intertwines `ρG ρ` with `p ↦ (p.1, p.2⁻¹)`.** -/
theorem partialInvG_ρG (ρ : Q →* S3) (p : Q × Q) :
    partialInvG (ρG ρ p) = ρG ρ (p.1, p.2⁻¹) := by
  rw [partialInvG_apply]
  show mkG (ρ p.1) (toS ρ p.2)⁻¹ = mkG (ρ p.1) (toS ρ p.2⁻¹)
  rw [map_inv]

/-- Transport of subgroups: if `T₀ := (p ↦ (p.1, p.2⁻¹))` maps `H₀` onto `K₀` in `Q × Q`, then
`partialInvG` maps `H₀.map (ρG ρ)` onto `K₀.map (ρG ρ)`. -/
theorem image_map_of_image (ρ : Q →* S3) (H₀ K₀ : Subgroup (Q × Q))
    (h : (fun p : Q × Q => (p.1, p.2⁻¹)) '' (H₀ : Set (Q × Q)) = K₀) :
    partialInvG '' ((H₀.map (ρG ρ) : Subgroup G) : Set G) = (K₀.map (ρG ρ) : Set G) := by
  rw [Subgroup.coe_map, Subgroup.coe_map, ← h, image_image, image_image]
  exact image_congr fun p _ => partialInvG_ρG ρ p

/-- Right translation on `G` as an isometry. -/
def rightMulG (x : G) : G ≃ᵢ G where
  toEquiv := Equiv.mulRight x
  isometry_toFun := Isometry.of_dist_eq fun p q => dist_mul_right p q x

/-- Left translation on `G` as an isometry. -/
def leftMulG (x : G) : G ≃ᵢ G where
  toEquiv := Equiv.mulLeft x
  isometry_toFun := Isometry.of_dist_eq fun p q => dist_mul_left x p q

end

end Homometry.R5
