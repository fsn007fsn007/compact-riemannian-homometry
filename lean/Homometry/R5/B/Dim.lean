import TauCeti.Geometry.Lie.Subgroup.Unitary.Determinant

/-!
# Team B, R4: the real dimension of the model of `SU(n)` is `n² - 1`, so `8` for `n = 3`.

Proof: `SU(n)` acts freely and properly on `U(n)` with orbit projection `det : U(n) → U(1)`, a
submersion; `ProperSMul.finrank_eq_add_of_isSubmersion` gives `dim U(n) = dim U(1) + dim SU(n)`
(this is the mechanism of `Matrix.UnitaryGroup.finrank_lieSubalgebraOfSubgroup_ker_detCircle_add_one`,
here applied to the native structure `Matrix.specialUnitaryGroup.model`).
-/

open Function Manifold
open scoped Matrix.Norms.L2Operator ContDiff

noncomputable section

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField finrank_real_complex_fact'

namespace Homometry.R5.B

open Matrix Matrix.UnitaryGroup

theorem finrank_su_model_add_one {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] :
    Module.finrank ℝ (GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℂ)
      (Matrix.specialUnitaryGroup n ℂ)) + 1 = Fintype.card n * Fintype.card n := by
  have h := ProperSMul.finrank_eq_add_of_isSubmersion
    (I := Matrix.specialUnitaryGroup.model n ℂ)
    (isSubmersion_detCircle (n := n)) (fun _ _ => detCircle_eq_detCircle_iff (n := n))
  rw [finrank_euclideanSpace_fin] at h
  have hU : Module.finrank ℝ (LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix n n ℂ)) (unitarySubgroup (Matrix n n ℂ)ˣ))) =
        Fintype.card n * Fintype.card n :=
    TauCeti.finrank_groupLieAlgebra_unitaryGroup (ι := n)
  have hE : Module.finrank ℝ (GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℂ)
      (Matrix.specialUnitaryGroup n ℂ)) = Module.finrank ℝ (LieSubalgebra.toSubmodule
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℂ))
        (TauCeti.GLSpecialUnitary n ℂ))) := rfl
  omega

/-- **R4.** `finrank ℝ (model of SU(3)) = 8`. -/
theorem finrank_su3_model :
    Module.finrank ℝ (GroupLieAlgebra (Matrix.specialUnitaryGroup.model (Fin 3) ℂ)
      (Matrix.specialUnitaryGroup (Fin 3) ℂ)) = 8 := by
  have := finrank_su_model_add_one (n := Fin 3)
  rw [Fintype.card_fin] at this
  omega

/-- `finrank ℝ (𝔰𝔲(3) × 𝔰𝔲(3)) = 16`. -/
theorem finrank_su3_model_prod :
    Module.finrank ℝ (GroupLieAlgebra (Matrix.specialUnitaryGroup.model (Fin 3) ℂ)
      (Matrix.specialUnitaryGroup (Fin 3) ℂ) ×
      GroupLieAlgebra (Matrix.specialUnitaryGroup.model (Fin 3) ℂ)
      (Matrix.specialUnitaryGroup (Fin 3) ℂ)) = 16 := by
  rw [Module.finrank_prod, finrank_su3_model]

end Homometry.R5.B

end
