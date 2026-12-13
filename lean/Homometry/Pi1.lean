import Homometry.Integrate
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic

/-!
# π₁ of the two quotients of `SU(3) × SU(3)`, and their non-homeomorphism

`SU(3) × SU(3)` is simply connected (TauCeti, one factor at a time and then products). The
quotient by a finite subgroup is a covering (`Subgroup.isQuotientCoveringMap`, Mathlib), so π₁ of
the quotient is the subgroup (up to `ᵐᵒᵖ`). The two subgroups are not isomorphic
(`Homometry.not_iso`), so the two quotient spaces are not homeomorphic.
-/

open scoped Matrix.Norms.L2Operator

namespace Homometry.Pi1

open Homometry.Integrate

abbrev G2 := S × S

/-- π₁ of the quotient of the simply connected group `G2` by a finite subgroup `L`. -/
noncomputable def pi1Equiv (L : Subgroup G2) [Finite L] (e : G2) :
    FundamentalGroup (G2 ⧸ L) (QuotientGroup.mk e) ≃* L := by
  have hd : IsDiscrete ((L : Set G2)) := (Set.toFinite _).isDiscrete
  have hc := Subgroup.isQuotientCoveringMap L hd
  exact (hc.fundamentalGroupEquiv ⟨e, rfl⟩).trans (Subgroup.mulEquivOpMop L).symm

instance : Finite (Hρ (G := S) rho) := Nat.finite_of_card_ne_zero (by
  rw [(main_SU3).1]; norm_num)
instance : Finite (Kρ (G := S) rho) := Nat.finite_of_card_ne_zero (by
  rw [(main_SU3).2.1]; norm_num)

/-- **The two quotients are not homeomorphic.** -/
theorem not_homeomorph :
    IsEmpty ((G2 ⧸ Hρ (G := S) rho) ≃ₜ (G2 ⧸ Kρ (G := S) rho)) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨e', he'⟩ := QuotientGroup.mk_surjective (h (QuotientGroup.mk 1))
  have π := ((pi1Equiv (Hρ rho) 1).symm.trans
    (FundamentalGroup.homeomorphMulEquiv h (QuotientGroup.mk 1))).trans
    ((he' ▸ pi1Equiv (Kρ rho) e'))
  exact (main_SU3).2.2.1.false π

end Homometry.Pi1
