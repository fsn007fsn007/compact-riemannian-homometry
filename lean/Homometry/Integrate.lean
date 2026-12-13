import Homometry.Transport
import Homometry.SU3
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SimplyConnected
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# `Homometry.main` instantiated on SU(3), with SU(3) simply connected (TauCeti)

The metric on `SU(3)` is the chordal metric `dist A B = ‖A - B‖` of the `ℓ²` operator norm
(`Matrix.Norms.L2Operator`), the same norm that TauCeti uses for the topology of
`Matrix.specialUnitaryGroup`. Left and right multiplication by unitaries are isometries for it
(`CStarRing.norm_coe_unitary_mul`, `CStarRing.norm_mul_coe_unitary`), so it is bi-invariant.
This is a genuine bi-invariant metric, but not the intrinsic Riemannian (geodesic) one.
-/

open scoped Matrix.Norms.L2Operator

namespace Homometry.Integrate

abbrev S := Matrix.specialUnitaryGroup (Fin 3) ℂ

/-- An element of `SU(3)` as a unitary element of the C*-algebra of matrices. -/
def toU (g : S) : unitary (Matrix (Fin 3) (Fin 3) ℂ) := ⟨g.1, by
  have h := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  rw [Unitary.mem_iff]
  exact ⟨by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp h,
         by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp h⟩⟩

instance : IsIsometricSMul S S := ⟨fun g => Isometry.of_dist_eq fun x y => by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  show ‖(g.1 * x.1) - (g.1 * y.1)‖ = _
  rw [← mul_sub]
  exact CStarRing.norm_coe_unitary_mul (toU g) _⟩

instance : IsIsometricSMul Sᵐᵒᵖ S := ⟨fun g => Isometry.of_dist_eq fun x y => by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  show ‖(x.1 * g.unop.1) - (y.1 * g.unop.1)‖ = _
  rw [← sub_mul]
  exact CStarRing.norm_mul_coe_unitary _ (toU g.unop)⟩

-- The homometry statement for the two 147-element subgroups of `SU(3) × SU(3)`.
private def mainSU3Proof := Homometry.main (G := S) rho rho_injective

/-- The homometry statement on `SU(3) × SU(3)` (statement as in `Homometry.main`). -/
theorem main_SU3 : type_of% mainSU3Proof := mainSU3Proof

/-- `SU(3) × SU(3)` is simply connected: TauCeti for each factor, plus products. -/
example : SimplyConnectedSpace S := inferInstance

end Homometry.Integrate
