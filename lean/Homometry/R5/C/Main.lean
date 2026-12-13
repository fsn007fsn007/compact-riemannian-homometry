import Homometry.R5.C.Statement
import Homometry.R5.C.Final

/-!
# Team C: the Euclidean tube lemma
-/

open Filter MeasureTheory Metric Set Topology Module
open scoped ENNReal

namespace Homometry.R5.C

/-- **Interface C → D.** The Euclidean compact `C¹`-image tube lemma. -/
theorem euclideanTubeLemma : EuclideanTubeLemma := by
  intro n hn N U f K hU hf hK hKU C hC hCsub
  have hm : 1 ≤ n - 1 := by omega
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) = n - 1 := by simp
  have hG : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n - 1 + 1 := by simp; omega
  obtain ⟨hfin, hlim⟩ := tubeGood_images hm hE hG hU hf hK hKU C hCsub hC
  refine ⟨?_, hfin⟩
  have h1 := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_toReal hfin.ne] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  unfold tubeRatio
  rw [ENNReal.ofReal_div_of_pos (by linarith : 0 < 2 * t),
    ENNReal.ofReal_toReal hC.cthickening.measure_lt_top.ne]

end Homometry.R5.C
