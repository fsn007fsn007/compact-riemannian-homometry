import Homometry.R5.C.Partition
import TauCeti.Geometry.Euclidean.Volume.Parallel
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Team C, stage 1 (report §3.1): flat compact subsets, and Lipschitz scaling of `μHE`
-/

open Filter MeasureTheory Metric Set Topology Module
open scoped ENNReal NNReal Pointwise

namespace Homometry.R5.C

/-- `μHE[d]` of a Lipschitz image (TauCeti `LipschitzOnWith.euclideanHausdorffMeasure_image_le`). -/
theorem ehm_image_le {d : ℕ} {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {s : Set X} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) :
    (μHE[d] : Measure Y) (f '' s) ≤ (K : ℝ≥0∞) ^ d * (μHE[d] : Measure X) s :=
  hf.euclideanHausdorffMeasure_image_le d

section Euclid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem volume_image_le {m : ℕ} (hn : finrank ℝ E = m + 1) {f : E → E} {s : Set E} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) : volume (f '' s) ≤ (K : ℝ≥0∞) ^ (m + 1) * volume s := by
  have hv : (μHE[m + 1] : Measure E) = volume := by
    rw [← hn]; exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have := ehm_image_le (d := m + 1) hf
  rwa [hv] at this

/-- **Flat tube lemma** (report §3.1), from TauCeti's parallel-volume theorem: a compact subset of
an affine hyperplane has Minkowski content equal to its Euclidean Hausdorff measure. -/
theorem tubeLim_flat {m : ℕ} (hn : finrank ℝ E = m + 1) {A : AffineSubspace ℝ E}
    (hA : finrank ℝ A.direction = m) {F : Set E} (hF : IsCompact F) (hFA : F ⊆ A) :
    TubeLim (volume : Measure E) (μHE[m] : Measure E) F := by
  have hW : finrank ℝ A.directionᗮ = 1 := by
    have := A.direction.finrank_add_finrank_orthogonal
    omega
  have hT := TauCeti.tendsto_volume_real_add_smul_closedBall_div hF hFA
  rw [hA] at hT
  refine ⟨?_, ?_⟩
  · have h1 := TauCeti.euclideanHausdorffMeasure_mul_volume_closedBall_le_volume_add_smul_closedBall
      hFA 1
    rw [hA] at h1
    have h2 : volume (F + (1 : ℝ) • closedBall (0 : E) 1) < ∞ :=
      (hF.add ((isCompact_closedBall 0 1).smul 1)).measure_lt_top
    have h3 : volume (closedBall (0 : A.directionᗮ) 1) ≠ 0 :=
      (measure_closedBall_pos volume _ one_pos).ne'
    have h4 : (μHE[m] : Measure E) F * volume (closedBall (0 : A.directionᗮ) 1) < ∞ :=
      lt_of_le_of_lt h1 h2
    exact ENNReal.lt_top_of_mul_ne_top_left h4.ne h3
  · refine hT.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [TauCeti.volume_real_closedBall_of_finrank_eq_one hW 0 ht.le, hF.add_smul_closedBall_eq_cthickening ht.le]
    simp [tubeRatio, measureReal_def]

end Euclid

end Homometry.R5.C
