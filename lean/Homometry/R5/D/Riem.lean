import Homometry.R5.Official
import Homometry.R5.D.Adapter
import Homometry.R5.D.Local
import Homometry.R5.D.Global
import Homometry.R5.D.Chart
import Homometry.R5.C.Statement

/-!
# Team D: `RiemannianTubeDeriv`

For a compact boundaryless Riemannian manifold `G` of dimension `16` (distance = Riemannian
distance) and a set `S = ⋃ f_i '' K_i` of finitely many smooth images of compact subsets of open
subsets of `ℝ¹⁵`, the closed tubes around `S` have finite normalized Hausdorff volume and
`t ↦ (metricVolume 16 G (cthickening t S)).toReal` has a right derivative at `0`.

The Euclidean tube lemma (Team C) is an explicit hypothesis `EuclideanTubeLemmaLocal`, with the
shape given in `COORDINATION.md`; it is to be replaced by `Homometry.R5.C.EuclideanTubeLemma`.
-/

open Function Set MeasureTheory Filter Metric Bundle Manifold
open scoped ContDiff ENNReal NNReal Topology Manifold

namespace Homometry.R5.D

/-- Normalization: the official `metricVolume n X` is the Euclidean Hausdorff measure `μHE[n]`. -/
theorem metricVolume_eq {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (n : ℕ) :
    OMA.S_mo_65279.metricVolume n X = μHE[n] := by
  unfold OMA.S_mo_65279.metricVolume
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)] •
        μH[(n : ℝ)] := Measure.isAddLeftInvariant_eq_smul _ _
  have hB0 : μH[(n : ℝ)] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
    (Metric.measure_ball_pos _ _ one_pos).ne'
  have hBt : μH[(n : ℝ)] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have key : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) /
      μH[(n : ℝ)] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)] : ℝ≥0∞) := by
    conv_lhs => rw [hvol]
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_div_cancel_right hB0 hBt
  show (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / μH[(n : ℝ)] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) • μH[(n : ℝ)] = μHE[n]
  rw [key, Measure.euclideanHausdorffMeasure_def]
  ext s
  rw [ENNReal.smul_def]

theorem riemannianTubeDeriv
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [MetricSpace G] [ChartedSpace H G] [IsManifold I ∞ G]
    [RiemannianBundle (TangentSpace I : G → Type _)] [IsRiemannianManifold I G]
    [IsContinuousRiemannianBundle E (TangentSpace I : G → Type _)]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (hdim : Module.finrank ℝ E = 16) (hTube : Homometry.R5.C.EuclideanTubeLemma)
    {N : ℕ} (U : Fin N → Set (EuclideanSpace ℝ (Fin 15)))
    (f : Fin N → EuclideanSpace ℝ (Fin 15) → G) (K : Fin N → Set (EuclideanSpace ℝ (Fin 15)))
    (hU : ∀ i, IsOpen (U i))
    (hf : ∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 15)) I ∞ (f i) (U i))
    (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i) :
    ∃ a : ℝ, HasTubeProfile (OMA.S_mo_65279.metricVolume 16 G) (⋃ i, f i '' K i) a := by
  have hcont : ∀ i, ContinuousOn (f i) (U i) := fun i => (hf i).continuousOn
  have hSc : IsCompact (⋃ i, f i '' K i) :=
    isCompact_iUnion fun i => (hK i).image_of_continuousOn ((hcont i).mono (hKU i))
  rcases (⋃ i, f i '' K i).eq_empty_or_nonempty with h | hne
  · rw [h]; exact ⟨0, hasTubeProfile_empty _⟩
  have hloc : LocalTubeData 16 15 (⋃ i, f i '' K i) := by
    intro x hx r hr
    obtain ⟨V, φ, g, hch, hxV, hsm⟩ := exists_chart I x hdim hr
    refine ⟨V, φ, g, hch, hxV, ?_⟩
    intro C hC hCS hCV
    let U' : Fin N → Set (EuclideanSpace ℝ (Fin 15)) := fun i => U i ∩ f i ⁻¹' V
    let F : Fin N → EuclideanSpace ℝ (Fin 15) → EuclideanSpace ℝ (Fin 16) := fun i v => φ (f i v)
    let K' : Fin N → Set (EuclideanSpace ℝ (Fin 15)) := fun i => K i ∩ f i ⁻¹' C
    have hU' : ∀ i, IsOpen (U' i) := fun i => (hcont i).isOpen_inter_preimage (hU i) hch.isOpen
    have hF : ∀ i, ContDiffOn ℝ 1 (F i) (U' i) := fun i =>
      (hsm 15 (f i) (U i) (hU i) (hf i)).of_le (by exact_mod_cast le_top)
    have hK' : ∀ i, IsCompact (K' i) := fun i =>
      (hK i).of_isClosed_subset
        (((hcont i).mono (hKU i)).preimage_isClosed_of_isClosed (hK i).isClosed hC.isClosed)
        inter_subset_left
    have hK'U : ∀ i, K' i ⊆ U' i := fun i z hz => ⟨hKU i hz.1, hCV hz.2⟩
    have himg : (⋃ i, F i '' K' i) = φ '' C := by
      ext w
      constructor
      · intro hw
        obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hw |>.imp fun i hi => hi
        exact ⟨f i z, hz.2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, z, hz, hzy⟩ := mem_iUnion.1 (hCS hy) |>.imp fun i hi => hi
        refine mem_iUnion.2 ⟨i, z, ⟨hz, ?_⟩, ?_⟩
        · simpa [hzy] using hy
        · simp [F, hzy]
    have hφC : IsCompact (φ '' C) := hC.image_of_continuousOn (hch.lip.continuousOn.mono hCV)
    have := hTube 16 (by norm_num) N U' F K' hU' hF hK' hK'U (φ '' C) hφC (himg ▸ subset_rfl)
    exact ⟨this.1, this.2.ne⟩
  obtain ⟨hfin, hlim⟩ := tube_limit (n := 16) (m := 15) hSc hne hloc
  refine ⟨2 * (μHE[15] (⋃ i, f i '' K i)).toReal, ?_⟩
  rw [metricVolume_eq]
  refine hasTubeProfile_of_tendsto _ _ (μHE[15] (⋃ i, f i '' K i)) hfin ?_ ?_ hlim
  · rw [cthickening_zero, hSc.isClosed.closure_eq]
    rcases Measure.euclideanHausdorffMeasure_zero_or_top (show 15 < 16 by norm_num)
      (⋃ i, f i '' K i) with h | h
    · exact h
    · exact absurd h hfin
  · filter_upwards [hlim.eventually (gt_mem_nhds (lt_top_iff_ne_top.2 hfin)),
      self_mem_nhdsWithin] with t ht ht0
    intro hcon
    unfold tubeQ at ht
    rw [hcon, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at ht
    exact lt_irrefl _ ht

end Homometry.R5.D
