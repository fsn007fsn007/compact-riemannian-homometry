import Homometry.R5.C.Reg
import Homometry.R5.C.Hausdorff

/-!
# Final assembly (abstract form)
-/

open Filter MeasureTheory Metric Set Topology Module
open scoped ENNReal NNReal

namespace Homometry.R5.C

section Assembly

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

theorem isCompact_nearCrit {U : Set E} (hU : IsOpen U) {f : E → G} (hf : ContDiffOn ℝ 1 f U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (η : ℝ) : IsCompact (nearCrit f K η) := by
  have hc : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hprod : IsCompact (K ×ˢ sphere (0 : E) 1) := hK.prod (isCompact_sphere 0 1)
  have hg : ContinuousOn (fun p : E × E => ‖fderiv ℝ f p.1 p.2‖) (K ×ˢ sphere (0 : E) 1) := by
    have h1 : ContinuousOn (fun p : E × E => fderiv ℝ f p.1) (K ×ˢ sphere (0 : E) 1) :=
      (hc.mono hKU).comp continuousOn_fst (fun p hp => hp.1)
    exact (h1.clm_apply continuousOn_snd).norm
  have hZcl : IsClosed ((K ×ˢ sphere (0 : E) 1) ∩
      (fun p : E × E => ‖fderiv ℝ f p.1 p.2‖) ⁻¹' Iic η) :=
    hg.preimage_isClosed_of_isClosed hprod.isClosed isClosed_Iic
  have hZ := hprod.of_isClosed_subset hZcl inter_subset_left
  have : nearCrit f K η = Prod.fst '' ((K ×ˢ sphere (0 : E) 1) ∩
      (fun p : E × E => ‖fderiv ℝ f p.1 p.2‖) ⁻¹' Iic η) := by
    ext x
    constructor
    · rintro ⟨hx, v, hv, h⟩
      exact ⟨(x, v), ⟨⟨hx, by simpa using hv⟩, h⟩, rfl⟩
    · rintro ⟨⟨x', v⟩, ⟨⟨hx, hv⟩, h⟩, rfl⟩
      exact ⟨hx, v, by simpa using hv, h⟩
  rw [this]
  exact hZ.image continuous_fst

theorem tubeGood_reg {m : ℕ} (hm : 1 ≤ m) (hE : finrank ℝ E = m) (hG : finrank ℝ G = m + 1)
    {U : Set E} (hU : IsOpen U) {f : E → G} (hf : ContDiffOn ℝ 1 f U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {η : ℝ} (hη : 0 < η) :
    TubeGood (volume : Measure G) (Measure.euclideanHausdorffMeasure m : Measure G)
      (f '' regSet f K η) := by
  classical
  obtain ⟨r₀, hr₀, hpatch⟩ := tubeGood_patch hm hE hG hU hf hK hKU hη
  have hRc := isCompact_regSet hU hf hK hKU η
  obtain ⟨t, htR, htfin, hcov⟩ := finite_cover_balls_of_compact hRc hr₀
  have hfc : ContinuousOn f (regSet f K η) := hf.continuousOn.mono (fun x hx => hKU hx.1)
  have heq : f '' regSet f K η =
      ⋃ x ∈ htfin.toFinset, f '' (regSet f K η ∩ closedBall x r₀) := by
    ext y
    simp only [mem_image, mem_iUnion, Finite.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := hcov hx
      simp only [mem_iUnion, exists_prop] at this
      obtain ⟨c, hc, hxc⟩ := this
      exact ⟨c, hc, x, ⟨hx, (mem_ball.1 hxc).le⟩, rfl⟩
    · rintro ⟨c, hc, x, hx, rfl⟩
      exact ⟨x, hx.1, rfl⟩
  rw [heq]
  refine tubeGood_biUnion' _ _ (fun x _ => ?_) (fun x hx => ?_)
  · exact (hRc.inter_right isClosed_closedBall).image_of_continuousOn
      (hfc.mono inter_subset_left)
  · exact hpatch x (htR (by simpa using hx))

/-- **Abstract tube lemma.** Finite unions of compact `C¹` images of `m`-dimensional parameter
sets in an `(m+1)`-dimensional space are `TubeGood`. -/
theorem tubeGood_images {m : ℕ} (hm : 1 ≤ m) (hE : finrank ℝ E = m) (hG : finrank ℝ G = m + 1)
    {N : ℕ} {U : Fin N → Set E} (hU : ∀ i, IsOpen (U i)) {f : Fin N → E → G}
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) (U i)) {K : Fin N → Set E} (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, K i ⊆ U i) :
    TubeGood (volume : Measure G) (Measure.euclideanHausdorffMeasure m : Measure G)
      (⋃ i, f i '' K i) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hFE : k + 1 ≤ finrank ℝ G := by omega
  choose Cc hCc using fun i => near_critical_estimate hE hFE (hU i) (hf i) (hK i) (hKU i)
  obtain ⟨c0, hc0⟩ := hausdorff_le_of_tube_bound hG
  set a : Fin N → ℝ := fun i => max (Cc i) 0 with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => le_max_right _ _
  set S₀ : ℝ := ∑ i, a i + 1 with hS₀def
  have hsum0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha0 i
  have hS₀ : 1 ≤ S₀ := by linarith
  refine tubeGood_of_approx fun ε hε => ?_
  set η : ℝ := min 1 (ε / (((c0 : ℝ) + 1) * S₀)) with hηdef
  have hc0r : (0 : ℝ) ≤ c0 := c0.2
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : ((c0 : ℝ) + 1) * S₀ * η ≤ ε := by
    calc ((c0 : ℝ) + 1) * S₀ * η ≤ ((c0 : ℝ) + 1) * S₀ * (ε / (((c0 : ℝ) + 1) * S₀)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε := by field_simp
  have hr : ∀ i, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      volume (cthickening r (f i '' nearCrit (f i) (K i) η)) ≤ ENNReal.ofReal (a i * η * r) := by
    intro i
    obtain ⟨r₀, hr₀, h⟩ := hCc i η hη0 hη1
    refine ⟨r₀, hr₀, fun r hr hrr => (h r hr hrr).trans ?_⟩
    have h1 : finrank ℝ G - (k + 1) = 1 := by omega
    rw [h1, pow_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : Cc i ≤ a i := le_max_left _ _
    have hηr : 0 ≤ η * r := by positivity
    nlinarith
  choose r₀ hr₀pos hr₀ using hr
  set B : Fin N → Set G := fun i => f i '' nearCrit (f i) (K i) η with hB
  have hBc : ∀ i, IsCompact (B i) := fun i =>
    (isCompact_nearCrit (hU i) (hf i) (hK i) (hKU i) η).image_of_continuousOn
      ((hf i).continuousOn.mono (fun x hx => hKU i hx.1))
  have hBub : ∀ i, UpBd (volume : Measure G) (B i) (a i * η / 2) := by
    intro i ε' hε'
    filter_upwards [Ioo_mem_nhdsGT (hr₀pos i)] with r hr
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hr₀ i r hr.1 hr.2.le)
    have hr0 : 0 < r := hr.1
    rw [ENNReal.toReal_ofReal (by have := ha0 i; positivity)] at h1
    unfold tubeRatio
    rw [div_le_iff₀ (by linarith [hr.1])]
    have : a i * η / 2 * (2 * r) = a i * η * r := by ring
    nlinarith [hr.1]
  have hBmu : ∀ i, (Measure.euclideanHausdorffMeasure (k + 1) : Measure G) (B i) ≤
      ENNReal.ofReal ((c0 : ℝ) * a i * η) := by
    intro i
    have hAnn : 0 ≤ a i * η := by have := ha0 i; positivity
    have := hc0 (B i) (a i * η).toNNReal (hBc i) (by
      filter_upwards [Ioo_mem_nhdsGT (hr₀pos i)] with r hr
      rw [Real.coe_toNNReal _ hAnn]
      exact hr₀ i r hr.1 hr.2.le)
    refine this.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    push_cast
    rw [Real.coe_toNNReal _ hAnn]
    exact le_of_eq (by ring_nf)
  refine ⟨⋃ i, f i '' regSet (f i) (K i) η, ⋃ i, B i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCompact_iUnion fun i => (isCompact_regSet (hU i) (hf i) (hK i) (hKU i) η).image_of_continuousOn
      ((hf i).continuousOn.mono (fun x hx => hKU i hx.1))
  · exact isCompact_iUnion hBc
  · intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨i, x, hx, rfl⟩ := hy
    rcases subset_regSet_union_nearCrit (f i) (K i) hη0 hx with h | h
    · exact Or.inl (mem_iUnion.2 ⟨i, x, h, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨i, x, h, rfl⟩)
  · have := tubeGood_biUnion' (ν := (volume : Measure G))
      (μ := (Measure.euclideanHausdorffMeasure (k + 1) : Measure G)) Finset.univ
      (fun i => f i '' regSet (f i) (K i) η)
      (fun i _ => (isCompact_regSet (hU i) (hf i) (hK i) (hKU i) η).image_of_continuousOn
        ((hf i).continuousOn.mono (fun x hx => hKU i hx.1)))
      (fun i _ => tubeGood_reg hm hE hG (hU i) (hf i) (hK i) (hKU i) hη0)
    simpa using this
  · have := UpBd.biUnion (ν := (volume : Measure G)) Finset.univ B (fun i => a i * η / 2) hBc
      (fun i _ => hBub i)
    simp only [Finset.mem_univ, iUnion_true] at this
    refine this.mono_val ?_
    rw [← Finset.sum_div, ← Finset.sum_mul]
    have : (∑ i, a i) * η / 2 ≤ ε := by
      have h2 : (∑ i, a i) * η ≤ S₀ * η := mul_le_mul_of_nonneg_right (by linarith) hη0.le
      nlinarith [mul_nonneg hc0r (mul_nonneg (by linarith : (0:ℝ) ≤ S₀) hη0.le)]
    exact this
  · calc (Measure.euclideanHausdorffMeasure (k + 1) : Measure G) (⋃ i, B i)
        ≤ ∑ i, (Measure.euclideanHausdorffMeasure (k + 1) : Measure G) (B i) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ i, ENNReal.ofReal ((c0 : ℝ) * a i * η) := Finset.sum_le_sum fun i _ => hBmu i
      _ = ENNReal.ofReal (∑ i, (c0 : ℝ) * a i * η) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => by have := ha0 i; positivity).symm
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : ∑ i, (c0 : ℝ) * a i * η = (c0 : ℝ) * (∑ i, a i) * η := by
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [this]
          nlinarith [mul_nonneg hc0r (mul_nonneg (by linarith : (0:ℝ) ≤ S₀) hη0.le),
            mul_nonneg hc0r hsum0, mul_nonneg (mul_nonneg hc0r hsum0) hη0.le]

end Assembly

end Homometry.R5.C
