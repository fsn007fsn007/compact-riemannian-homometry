import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic

/-!
# Team D, step 3a: localization of the tube limit to one almost-isometric chart

Abstract version of REPORT §2.3 (4).  `M` is an arbitrary metric space; a *chart* is a pair
`φ : M → ℝⁿ`, `g : ℝⁿ → M`, on an open set `U`, with `φ`, `g` both `r`-Lipschitz, `g ∘ φ = id` on
`U`, and `φ '' U` open.  For a compact `C ⊆ U`, the Euclidean tube limit for `φ '' C` yields

* `limsup μHE[n](C_t)/(2t) ≤ r^(n+1+m) μHE[m](C)`,
* `μHE[m](C) ≤ r^(n+1+m) liminf μHE[n](C_t)/(2t)`

(stated with an `ε` slack in the `∀ᶠ` form).
-/

open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace Homometry.R5.D

/-- A `K`-Lipschitz map increases `μHE[d]` by at most `K ^ d`. -/
theorem ehm_image_le {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {K : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : LipschitzOnWith K f s) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] s := by
  simp_rw [Measure.euclideanHausdorffMeasure_def, _root_.smul_apply, mul_smul_comm,
    ← ENNReal.rpow_natCast]
  gcongr
  exact hf.hausdorffMeasure_image_le d.cast_nonneg

/-- A chart of ratio `r` on `U`: both `φ` and a left inverse `g` are `r`-Lipschitz. -/
structure IsChart {M : Type*} [MetricSpace M] {n : ℕ} (r : ℝ≥0) (U : Set M)
    (φ : M → EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → M) : Prop where
  isOpen : IsOpen U
  lip : LipschitzOnWith r φ U
  left : LeftInvOn g φ U
  glip : LipschitzOnWith r g (φ '' U)
  isOpen_image : IsOpen (φ '' U)

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Tube quotient `μHE[n](C_t) / (2t)`. -/
noncomputable def tubeQ (n : ℕ) (C : Set M) (t : ℝ) : ℝ≥0∞ :=
  μHE[n] (cthickening t C) / ENNReal.ofReal (2 * t)

/-- The Euclidean tube limit hypothesis for a compact set in `ℝⁿ`, in the shape of
`EuclideanTubeLemma`. -/
def EucLimit (n m : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Tendsto (fun s : ℝ => volume (cthickening s S) / ENNReal.ofReal (2 * s)) (𝓝[>] 0)
    (𝓝 (μHE[m] S))

private lemma ofReal_two_mul_ne (t : ℝ) (ht : 0 < t) :
    ENNReal.ofReal (2 * t) ≠ 0 ∧ ENNReal.ofReal (2 * t) ≠ ∞ :=
  ⟨(ENNReal.ofReal_pos.2 (by positivity)).ne', ENNReal.ofReal_ne_top⟩

private lemma tendsto_mul_const_gt {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => c * t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 (c * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos hc ht

theorem local_upper {n m : ℕ} {r : ℝ≥0} (hr : 1 ≤ r) {U : Set M}
    {φ : M → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → M}
    (hch : IsChart r U φ g) {C : Set M} (hC : IsCompact C) (hCU : C ⊆ U)
    (hEuc : EucLimit n m (φ '' C)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), tubeQ n C t ≤ (r : ℝ≥0∞) ^ (n + 1 + m) * μHE[m] C + ε := by
  have hr0 : (0:ℝ) < r := lt_of_lt_of_le one_pos (by exact_mod_cast hr)
  have hK0 : (r : ℝ≥0∞) ≠ 0 := by simpa using hr0.ne'
  have hKt : (r : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  by_cases hL : μHE[m] C = ∞
  · refine Eventually.of_forall fun t => ?_
    rw [hL, ENNReal.mul_top (pow_ne_zero _ hK0), top_add]
    exact le_top
  obtain ⟨δ, hδ, hδU⟩ := hC.exists_cthickening_subset_open hch.isOpen hCU
  set L' := μHE[m] (φ '' C) with hL'def
  have hL' : L' ≤ (r : ℝ≥0∞) ^ m * μHE[m] C := ehm_image_le (hch.lip.mono hCU) m
  have hL'top : L' ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hKt) hL) hL'
  set ε' : ℝ≥0∞ := ε / (r : ℝ≥0∞) ^ (n + 1) with hε'def
  have hε' : ε' ≠ 0 := by
    rw [hε'def]
    exact (ENNReal.div_pos_iff.2 ⟨hε, ENNReal.pow_ne_top hKt⟩).ne'
  have h1 : ∀ᶠ s in 𝓝[>] (0:ℝ),
      volume (cthickening s (φ '' C)) / ENNReal.ofReal (2 * s) < L' + ε' :=
    hEuc.eventually (gt_mem_nhds (ENNReal.lt_add_right hL'top hε'))
  have h2 := (tendsto_mul_const_gt hr0).eventually h1
  filter_upwards [h2, Ioo_mem_nhdsGT hδ] with t ht htδ
  obtain ⟨ht0, htδ⟩ := htδ
  have hsub : cthickening t C ⊆ U := (cthickening_mono htδ.le C).trans hδU
  -- images of tubes lie in tubes of the image
  have himg : φ '' cthickening t C ⊆ cthickening ((r : ℝ) * t) (φ '' C) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hC.cthickening_eq_biUnion_closedBall ht0.le] at hy
    simp only [mem_iUnion, mem_closedBall, exists_prop] at hy
    obtain ⟨z, hz, hyz⟩ := hy
    have hyU : y ∈ U := hsub (by
      rw [hC.cthickening_eq_biUnion_closedBall ht0.le]
      simp only [mem_iUnion, mem_closedBall, exists_prop]; exact ⟨z, hz, hyz⟩)
    refine mem_cthickening_of_dist_le (φ y) (φ z) _ _ (mem_image_of_mem φ hz) ?_
    calc dist (φ y) (φ z) ≤ r * dist y z := hch.lip.dist_le_mul y hyU z (hCU hz)
      _ ≤ r * t := by gcongr
  have hμ1 : μHE[n] (cthickening t C) ≤ (r : ℝ≥0∞) ^ n * μHE[n] (φ '' cthickening t C) := by
    have := ehm_image_le (hch.glip.mono (image_mono hsub)) n
    rwa [hch.left.image_image' hsub] at this
  have hμ2 : μHE[n] (φ '' cthickening t C) ≤ volume (cthickening ((r : ℝ) * t) (φ '' C)) := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
    exact measure_mono himg
  have hne := ofReal_two_mul_ne ((r : ℝ) * t) (mul_pos hr0 ht0)
  have hvol : volume (cthickening ((r : ℝ) * t) (φ '' C)) ≤
      (L' + ε') * ((r : ℝ≥0∞) * ENNReal.ofReal (2 * t)) := by
    have := (ENNReal.div_le_iff hne.1 hne.2).1 ht.le
    have e : ENNReal.ofReal (2 * ((r : ℝ) * t)) = (r : ℝ≥0∞) * ENNReal.ofReal (2 * t) := by
      rw [show 2 * ((r : ℝ) * t) = (r : ℝ) * (2 * t) by ring, ENNReal.ofReal_mul hr0.le,
        ENNReal.ofReal_coe_nnreal]
    rwa [e] at this
  have hbound : μHE[n] (cthickening t C) ≤
      ((r : ℝ≥0∞) ^ (n + 1) * (L' + ε')) * ENNReal.ofReal (2 * t) := by
    calc μHE[n] (cthickening t C)
        ≤ (r : ℝ≥0∞) ^ n * ((L' + ε') * ((r : ℝ≥0∞) * ENNReal.ofReal (2 * t))) :=
          hμ1.trans (by gcongr; exact hμ2.trans hvol)
      _ = ((r : ℝ≥0∞) ^ (n + 1) * (L' + ε')) * ENNReal.ofReal (2 * t) := by ring
  refine (ENNReal.div_le_of_le_mul hbound).trans ?_
  calc (r : ℝ≥0∞) ^ (n + 1) * (L' + ε')
      = (r : ℝ≥0∞) ^ (n + 1) * L' + (r : ℝ≥0∞) ^ (n + 1) * ε' := mul_add _ _ _
    _ ≤ (r : ℝ≥0∞) ^ (n + 1) * ((r : ℝ≥0∞) ^ m * μHE[m] C) + ε := by
        gcongr
        rw [hε'def, ENNReal.mul_div_cancel (pow_ne_zero _ hK0) (ENNReal.pow_ne_top hKt)]
    _ = (r : ℝ≥0∞) ^ (n + 1 + m) * μHE[m] C + ε := by ring


theorem local_lower {n m : ℕ} {r : ℝ≥0} (hr : 1 ≤ r) {U : Set M}
    {φ : M → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → M}
    (hch : IsChart r U φ g) {C : Set M} (hC : IsCompact C) (hCU : C ⊆ U)
    (hEuc : EucLimit n m (φ '' C)) (hfin : μHE[m] (φ '' C) ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), μHE[m] C ≤ (r : ℝ≥0∞) ^ (n + 1 + m) * tubeQ n C t + ε := by
  have hr0 : (0:ℝ) < r := lt_of_lt_of_le one_pos (by exact_mod_cast hr)
  have hK0 : (r : ℝ≥0∞) ≠ 0 := by simpa using hr0.ne'
  have hKt : (r : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  obtain ⟨δ, hδ, hδU⟩ := hC.exists_cthickening_subset_open hch.isOpen hCU
  have hφC : IsCompact (φ '' C) := hC.image_of_continuousOn (hch.lip.continuousOn.mono hCU)
  obtain ⟨δ2, hδ2, hδ2U⟩ :=
    hφC.exists_cthickening_subset_open hch.isOpen_image (image_mono hCU)
  set L' := μHE[m] (φ '' C) with hL'def
  have hL' : μHE[m] C ≤ (r : ℝ≥0∞) ^ m * L' := by
    have := ehm_image_le (hch.glip.mono (image_mono hCU)) m
    rwa [hch.left.image_image' hCU] at this
  set ε' : ℝ≥0∞ := ε / (r : ℝ≥0∞) ^ m with hε'def
  have hε' : ε' ≠ 0 := by
    rw [hε'def]
    exact (ENNReal.div_pos_iff.2 ⟨hε, ENNReal.pow_ne_top hKt⟩).ne'
  -- eventual lower bound on the Euclidean quotient
  have h1 : ∀ᶠ s in 𝓝[>] (0:ℝ),
      L' ≤ volume (cthickening s (φ '' C)) / ENNReal.ofReal (2 * s) + ε' := by
    by_cases h0 : L' = 0
    · exact Eventually.of_forall fun s => by simp [h0]
    · have hlt : L' - ε' < L' := ENNReal.sub_lt_self hfin h0 hε'
      filter_upwards [hEuc.eventually (lt_mem_nhds hlt)] with s hs
      exact tsub_le_iff_right.1 hs.le
  have h2 := (tendsto_mul_const_gt (inv_pos.2 hr0)).eventually h1
  filter_upwards [h2, Ioo_mem_nhdsGT (lt_min hδ (mul_pos hr0 hδ2))] with t ht htδ
  obtain ⟨ht0, htδ'⟩ := htδ
  have htδ1 : t < δ := htδ'.trans_le (min_le_left _ _)
  have htδ2 : (r : ℝ)⁻¹ * t ≤ δ2 := by
    have : t < r * δ2 := htδ'.trans_le (min_le_right _ _)
    rw [inv_mul_le_iff₀ hr0]; exact this.le
  set s : ℝ := (r : ℝ)⁻¹ * t with hs
  have hs0 : 0 < s := mul_pos (inv_pos.2 hr0) ht0
  have hts : (r : ℝ) * s = t := by rw [hs]; field_simp
  have hsubU : cthickening t C ⊆ U := (cthickening_mono htδ1.le C).trans hδU
  -- the Euclidean tube lies in the image of the tube
  have himg : cthickening s (φ '' C) ⊆ φ '' cthickening t C := by
    intro w hw
    have hwU : w ∈ φ '' U := hδ2U (cthickening_mono htδ2 _ hw)
    obtain ⟨y, hyU, rfl⟩ := hwU
    rw [hφC.cthickening_eq_biUnion_closedBall hs0.le] at hw
    simp only [mem_iUnion, mem_closedBall, exists_prop] at hw
    obtain ⟨_, ⟨z, hz, rfl⟩, hwz⟩ := hw
    refine ⟨y, ?_, rfl⟩
    refine mem_cthickening_of_dist_le y z _ _ hz ?_
    have h3 := hch.glip.dist_le_mul (φ y) (mem_image_of_mem φ hyU) (φ z)
      (mem_image_of_mem φ (hCU hz))
    rw [hch.left hyU, hch.left (hCU hz)] at h3
    calc dist y z ≤ r * dist (φ y) (φ z) := h3
      _ ≤ r * s := by gcongr
      _ = t := hts
  have hμ1 : volume (cthickening s (φ '' C)) ≤ (r : ℝ≥0∞) ^ n * μHE[n] (cthickening t C) := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
    exact (measure_mono himg).trans (ehm_image_le (hch.lip.mono hsubU) n)
  have hne := ofReal_two_mul_ne s hs0
  have hne' := ofReal_two_mul_ne t ht0
  have e : (r : ℝ≥0∞) * ENNReal.ofReal (2 * s) = ENNReal.ofReal (2 * t) := by
    rw [← hts, show 2 * ((r : ℝ) * s) = (r : ℝ) * (2 * s) by ring, ENNReal.ofReal_mul hr0.le,
      ENNReal.ofReal_coe_nnreal]
  have hR : volume (cthickening s (φ '' C)) / ENNReal.ofReal (2 * s) ≤
      (r : ℝ≥0∞) ^ (n + 1) * tubeQ n C t := by
    rw [ENNReal.div_le_iff hne.1 hne.2]
    calc volume (cthickening s (φ '' C)) ≤ (r : ℝ≥0∞) ^ n * μHE[n] (cthickening t C) := hμ1
      _ = (r : ℝ≥0∞) ^ n * (μHE[n] (cthickening t C) / ENNReal.ofReal (2 * t) *
            ENNReal.ofReal (2 * t)) := by rw [ENNReal.div_mul_cancel hne'.1 hne'.2]
      _ = (r : ℝ≥0∞) ^ (n + 1) * tubeQ n C t * ENNReal.ofReal (2 * s) := by
          rw [← e, tubeQ, ← e]; ring
  calc μHE[m] C ≤ (r : ℝ≥0∞) ^ m * L' := hL'
    _ ≤ (r : ℝ≥0∞) ^ m * ((r : ℝ≥0∞) ^ (n + 1) * tubeQ n C t + ε') := by
        gcongr
        exact ht.trans (by gcongr)
    _ = (r : ℝ≥0∞) ^ (n + 1 + m) * tubeQ n C t + (r : ℝ≥0∞) ^ m * ε' := by ring
    _ ≤ (r : ℝ≥0∞) ^ (n + 1 + m) * tubeQ n C t + ε := by
        gcongr
        rw [hε'def, ENNReal.mul_div_cancel (pow_ne_zero _ hK0) (ENNReal.pow_ne_top hKt)]

end Homometry.R5.D
