import Homometry.R5.Final.Disproof
import Homometry.SU3
import Homometry.R5.A.RhoG

/-!
# Team A: the disproof, instantiating Team I's integration on the concrete `G`

`G = SU(3) × SU(3)` (type synonym `Homometry.R5.G`) with the bi-invariant product Riemannian
metric, `H = (ρ×ρ)(Hs)`, `K = (ρ×ρ)(Ks)`, `T` = partial inversion.
-/

namespace Homometry.R5

open Homometry.R5.Final

noncomputable section

/-- The Team A data for `G = SU(3) × SU(3)`. -/
def teamAData : TeamAData (H3 × H3) G where
  H := Homometry.Hs.map (ρG Homometry.rho)
  K := Homometry.Ks.map (ρG Homometry.rho)
  finite_H := Finite.of_equiv _
    (Homometry.Hs.equivMapOfInjective _ (ρG_injective Homometry.rho_injective)).toEquiv
  finite_K := Finite.of_equiv _
    (Homometry.Ks.equivMapOfInjective _ (ρG_injective Homometry.rho_injective)).toEquiv
  T := partialInvG
  T_image := T_image_map partialInvG (ρG Homometry.rho) fun p => partialInvG_ρG Homometry.rho p
  not_iso := not_iso_map (ρG Homometry.rho) (ρG_injective Homometry.rho_injective)
  finrank_eq := finrank_H3H3
  isIntrinsic := isIntrinsic_G

/-- **The official statement is false.** -/
theorem disproof : ¬ OMA.S_mo_65279.Statement := not_statement_of IG teamAData

end

end Homometry.R5
