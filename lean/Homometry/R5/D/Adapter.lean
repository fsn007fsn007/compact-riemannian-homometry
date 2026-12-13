import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic
import Homometry.R5.Official

/-!
# Team D, step 1: the derivative adapter

Converts a tube expansion `V(t) = V(0) + a t + o(t)` (or a limit `V(t)/(2t) → L` with `V 0 = 0`)
into the official conjunct `HasDerivWithinAt (fun t => (V t).toReal) a (Ici 0) 0`, together with
the finiteness conjuncts, and handles the empty set.
-/

open Set MeasureTheory Filter Metric
open scoped ENNReal Topology

namespace Homometry.R5.D

/-- The three conjuncts of `HasSphereProfile`, for a general set `E` in place of the sphere. -/
def HasTubeProfile {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (ν : Measure X) (E : Set X) (a : ℝ) : Prop :=
  ν (cthickening 0 E) ≠ ∞ ∧ (∀ᶠ t in 𝓝[Ici 0] 0, ν (cthickening t E) ≠ ∞) ∧
    HasDerivWithinAt (fun t => (ν (cthickening t E)).toReal) a (Ici 0) 0

/-- `HasSphereProfile` is `HasTubeProfile` for the sphere and the normalized Hausdorff volume. -/
theorem hasSphereProfile_iff {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (n : ℕ) (x : X) (r a : ℝ) :
    OMA.S_mo_65279.HasSphereProfile n x r a ↔
      HasTubeProfile (OMA.S_mo_65279.metricVolume n X) (sphere x r) a :=
  Iff.rfl

/-- Little-o expansion to a one-sided derivative on `Ici 0`. -/
theorem hasDerivWithinAt_Ici_of_isLittleO {g : ℝ → ℝ} {a : ℝ}
    (h : (fun t => g t - g 0 - a * t) =o[𝓝[Ici 0] 0] fun t => t) :
    HasDerivWithinAt g a (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO]
  simpa [smul_eq_mul, mul_comm] using h

/-- The slope formulation, on `Ioi 0`. -/
theorem hasDerivWithinAt_Ici_of_tendsto_slope {g : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun t => (g t - g 0) / t) (𝓝[>] 0) (𝓝 a)) :
    HasDerivWithinAt g a (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have : (Ici (0:ℝ) \ {0}) = Ioi 0 := by
    ext t; simp [lt_iff_le_and_ne, eq_comm]
  rw [this]
  refine h.congr fun t => ?_
  simp [slope_def_field, div_eq_inv_mul]

/-- **Derivative adapter.** If `ν(tube t) / (2t) → L` as `t ↓ 0` with `L < ∞`, the tube has measure
`0` at `t = 0` and finite measure for small `t`, then `HasTubeProfile` holds with `a = 2 L`. -/
theorem hasTubeProfile_of_tendsto {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (ν : Measure X) (E : Set X) (L : ℝ≥0∞) (hL : L ≠ ∞)
    (h0 : ν (cthickening 0 E) = 0)
    (hfin : ∀ᶠ t in 𝓝[>] 0, ν (cthickening t E) ≠ ∞)
    (hlim : Tendsto (fun t : ℝ => ν (cthickening t E) / ENNReal.ofReal (2 * t)) (𝓝[>] 0) (𝓝 L)) :
    HasTubeProfile ν E (2 * L.toReal) := by
  have hz : ν (cthickening 0 E) ≠ ∞ := by rw [h0]; exact ENNReal.zero_ne_top
  refine ⟨hz, ?_, ?_⟩
  · -- finiteness on `Ici 0`: at `0` and on `Ioi 0`
    have : 𝓝[Ici (0:ℝ)] 0 = 𝓝[{0}] 0 ⊔ 𝓝[>] 0 := by
      rw [← nhdsWithin_union]; congr 1; ext t; simp [le_iff_eq_or_lt, eq_comm]
    rw [this, eventually_sup]
    refine ⟨?_, hfin⟩
    rw [nhdsWithin_singleton, eventually_pure]
    exact hz
  · apply hasDerivWithinAt_Ici_of_tendsto_slope
    have h2 := (ENNReal.tendsto_toReal hL).comp hlim
    have h3 := h2.const_mul 2
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0:ℝ) < t := ht
    simp only [Function.comp, ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2 * t),
      h0, ENNReal.toReal_zero, sub_zero]
    field_simp

/-- Empty case: all tubes are empty, the profile exists with derivative `0`. -/
theorem hasTubeProfile_empty {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (ν : Measure X) : HasTubeProfile ν (∅ : Set X) 0 := by
  refine ⟨by simp, Eventually.of_forall fun t => by simp, ?_⟩
  simp only [cthickening_empty, measure_empty, ENNReal.toReal_zero]
  exact hasDerivWithinAt_const _ _ _

end Homometry.R5.D
