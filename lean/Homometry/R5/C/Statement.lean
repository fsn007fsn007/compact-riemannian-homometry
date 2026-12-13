import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Tactic

/-!
# Team C interface: the Euclidean compact C¹-image tube lemma

`EuclideanTubeLemma` is the interface C → D.  For `n ≥ 2`, finitely many `C¹` maps `f i` on open
`U i ⊆ ℝ^(n-1)` into `ℝ^n`, compact `K i ⊆ U i`, and `E = ⋃ i, f i '' K i`: every compact `C ⊆ E`
has Minkowski content equal to its Euclidean Hausdorff measure, which is finite.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Homometry.R5.C

/-- **Interface C → D.** -/
def EuclideanTubeLemma : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (N : ℕ) (U : Fin N → Set (EuclideanSpace ℝ (Fin (n - 1))))
    (f : Fin N → EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n))
    (K : Fin N → Set (EuclideanSpace ℝ (Fin (n - 1)))),
    (∀ i, IsOpen (U i)) → (∀ i, ContDiffOn ℝ 1 (f i) (U i)) →
    (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ U i) →
  ∀ C : Set (EuclideanSpace ℝ (Fin n)),
    IsCompact C → C ⊆ ⋃ i, f i '' K i →
      Tendsto (fun t : ℝ =>
          volume (cthickening t C) / ENNReal.ofReal (2 * t))
        (𝓝[>] 0)
        (𝓝 (MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) C)) ∧
      MeasureTheory.Measure.euclideanHausdorffMeasure (n - 1) C < ∞

end Homometry.R5.C
