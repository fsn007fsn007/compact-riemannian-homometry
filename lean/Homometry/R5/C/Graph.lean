import TauCeti.Geometry.Euclidean.Volume.Parallel
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import Homometry.R5.C.Basic

/-!
# C20: compact-subset graph fibre squeeze

`G` is a finite-dimensional real inner product space, `V ≤ G` a submodule with `Vᗮ` one-dimensional.
We use the orthogonal coordinates `Φ = V.measurableEquivProd 0 : G ≃ᵐ V × Vᗮ` (volume preserving).
-/

open Filter MeasureTheory Metric Set Topology Module
open scoped ENNReal NNReal

namespace Homometry.R5.C

section Coords

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] (V : Submodule ℝ G)

/-- First orthogonal coordinate (projection to `V`). -/
noncomputable def pV (x : G) : V := (V.measurableEquivProd (0 : G) x).1
/-- Second orthogonal coordinate (projection to `Vᗮ`). -/
noncomputable def pP (x : G) : Vᗮ := (V.measurableEquivProd (0 : G) x).2

theorem pV_add_pP (x : G) : (pV V x : G) + (pP V x : G) = x := by
  have := (V.measurableEquivProd (0 : G)).symm_apply_apply x
  rw [Submodule.measurableEquivProd_symm_apply] at this
  simp_all [pV, pP]

theorem symm_coords (a : V) (b : Vᗮ) :
    (V.measurableEquivProd (0 : G)).symm (a, b) = (a : G) + b := by
  simp

theorem pV_sub (x y : G) : pV V x - pV V y = pV V (x - y) := by
  simp [pV, Submodule.measurableEquivProd_apply, map_sub]

theorem pP_sub (x y : G) : pP V x - pP V y = pP V (x - y) := by
  simp [pP, Submodule.measurableEquivProd_apply, map_sub]

theorem norm_sq_eq (x : G) : ‖x‖ ^ 2 = ‖pV V x‖ ^ 2 + ‖pP V x‖ ^ 2 := by
  have h := pV_add_pP V x
  have hi : inner ℝ (pV V x : G) (pP V x : G) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (pV V x).2 (pP V x).2
  conv_lhs => rw [← h]
  rw [norm_add_sq_real, hi]
  simp

theorem norm_sub_sq_eq (x y : G) :
    ‖x - y‖ ^ 2 = ‖pV V x - pV V y‖ ^ 2 + ‖pP V x - pP V y‖ ^ 2 := by
  rw [pV_sub, pP_sub, norm_sq_eq V (x - y)]

theorem norm_pV_sub_le (x y : G) : ‖pV V x - pV V y‖ ≤ ‖x - y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_eq V x y]; nlinarith [sq_nonneg ‖pP V x - pP V y‖]

theorem norm_pP_sub_le (x y : G) : ‖pP V x - pP V y‖ ≤ ‖x - y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_eq V x y]; nlinarith [sq_nonneg ‖pV V x - pV V y‖]

theorem pV_coe (a : V) (b : Vᗮ) : pV V ((a : G) + b) = a := by
  have := (V.measurableEquivProd (0 : G)).apply_symm_apply (a, b)
  rw [symm_coords] at this
  simp_all [pV]

theorem pP_coe (a : V) (b : Vᗮ) : pP V ((a : G) + b) = b := by
  have := (V.measurableEquivProd (0 : G)).apply_symm_apply (a, b)
  rw [symm_coords] at this
  simp_all [pP]


theorem lipschitz_pV : LipschitzWith 1 (pV V : G → V) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_eq_norm, pV_sub] using norm_pV_sub_le V x y

theorem lipschitz_pP : LipschitzWith 1 (pP V : G → Vᗮ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_eq_norm, pP_sub] using norm_pP_sub_le V x y

end Coords


section Squeeze

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] (V : Submodule ℝ G)

/-- Fubini in orthogonal coordinates. -/
theorem volume_eq_lintegral_fibre {T : Set G} (hT : MeasurableSet T) :
    volume T = ∫⁻ p : V, volume {y : Vᗮ | (p : G) + y ∈ T} := by
  set Φ := V.measurableEquivProd (0 : G) with hΦ
  have hmp := V.measurePreserving_measurableEquivProd_volume (0 : G)
  have hs : MeasurableSet (Φ.symm ⁻¹' T) := Φ.symm.measurable hT
  have h1 : volume T = volume (Φ.symm ⁻¹' T) := by
    have := hmp.measure_preimage_equiv (Φ.symm ⁻¹' T)
    rw [← this]; congr 1; ext x; simp only [mem_preimage, hΦ, MeasurableEquiv.symm_apply_apply]
  rw [h1, Measure.volume_eq_prod, Measure.prod_apply hs]
  refine lintegral_congr fun p => ?_
  congr 1; ext y; simp [hΦ]

theorem volume_closedBall_perp (hperp : finrank ℝ Vᗮ = 1) (b : Vᗮ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall b r) = ENNReal.ofReal (2 * r) := by
  have := TauCeti.volume_real_closedBall_of_finrank_eq_one hperp b hr
  rw [measureReal_def] at this
  rw [← this, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

/-- **Lower bound.** `2 r vol(P_V S) ≤ vol(T_r S)`. -/
theorem lower_bound (hperp : finrank ℝ Vᗮ = 1) {S : Set G} (hS : IsCompact S) {r : ℝ}
    (hr : 0 ≤ r) :
    ENNReal.ofReal (2 * r) * volume (pV V '' S) ≤ volume (cthickening r S) := by
  have hQ : IsCompact (pV V '' S) := hS.image (lipschitz_pV V).continuous
  rw [volume_eq_lintegral_fibre V isClosed_cthickening.measurableSet,
    ← lintegral_indicator_const hQ.measurableSet]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ pV V '' S
  · obtain ⟨s, hs, rfl⟩ := hp
    rw [indicator_of_mem (mem_image_of_mem _ hs), ← volume_closedBall_perp V hperp (pP V s) hr]
    refine measure_mono fun y hy => ?_
    simp only [mem_setOf_eq]
    refine mem_cthickening_of_dist_le _ s r S hs ?_
    rw [dist_eq_norm]
    have h := pV_add_pP V s
    have : (pV V s : G) + (y : G) - s = (y : G) - (pP V s : G) := by
      calc (pV V s : G) + (y : G) - s = (pV V s : G) + (y : G) - ((pV V s : G) + (pP V s : G)) := by
            rw [h]
        _ = (y : G) - (pP V s : G) := by abel
    rw [this]
    simpa [dist_eq_norm] using hy
  · rw [indicator_of_notMem hp]; exact bot_le

/-- **Upper bound.** -/
theorem upper_bound (hperp : finrank ℝ Vᗮ = 1) {S : Set G} (hS : IsCompact S) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hg : ∀ x ∈ S, ∀ y ∈ S, ‖pP V x - pP V y‖ ≤ δ * ‖pV V x - pV V y‖) {r : ℝ} (hr : 0 ≤ r) :
    volume (cthickening r S) ≤
      ENNReal.ofReal (2 * ((1 + 2 * δ) * r)) * volume (cthickening r (pV V '' S)) := by
  rw [volume_eq_lintegral_fibre V isClosed_cthickening.measurableSet,
    ← lintegral_indicator_const isClosed_cthickening.measurableSet]
  refine lintegral_mono fun p => ?_
  -- witnesses
  have wit : ∀ y : Vᗮ, (p : G) + y ∈ cthickening r S →
      ∃ s ∈ S, ‖(p : V) - pV V s‖ ≤ r ∧ ‖y - pP V s‖ ≤ r := by
    intro y hy
    rw [hS.cthickening_eq_biUnion_closedBall hr] at hy
    simp only [mem_iUnion, mem_closedBall, exists_prop] at hy
    obtain ⟨s, hs, hd⟩ := hy
    rw [dist_eq_norm] at hd
    refine ⟨s, hs, ?_, ?_⟩
    · have := norm_pV_sub_le V ((p : G) + y) s
      rw [pV_coe] at this
      exact this.trans hd
    · have := norm_pP_sub_le V ((p : G) + y) s
      rw [pP_coe] at this
      exact this.trans hd
  by_cases hne : ∃ y : Vᗮ, (p : G) + y ∈ cthickening r S
  · obtain ⟨y₁, hy₁⟩ := hne
    obtain ⟨s₁, hs₁, hp₁, -⟩ := wit y₁ hy₁
    have hpQ : p ∈ cthickening r (pV V '' S) :=
      mem_cthickening_of_dist_le p (pV V s₁) r _ ⟨s₁, hs₁, rfl⟩ (by rwa [dist_eq_norm])
    rw [indicator_of_mem hpQ, ← volume_closedBall_perp V hperp (pP V s₁) (by positivity)]
    refine measure_mono fun y hy => ?_
    obtain ⟨s, hs, hp, hy'⟩ := wit y hy
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hg s hs s₁ hs₁
    have h2 : ‖pV V s - pV V s₁‖ ≤ 2 * r := by
      have : pV V s - pV V s₁ = (p - pV V s₁) - (p - pV V s) := by abel
      rw [this]
      calc _ ≤ ‖(p : V) - pV V s₁‖ + ‖(p : V) - pV V s‖ := norm_sub_le _ _
        _ ≤ 2 * r := by linarith
    calc ‖y - pP V s₁‖ = ‖(y - pP V s) + (pP V s - pP V s₁)‖ := by congr 1; abel
      _ ≤ ‖y - pP V s‖ + ‖pP V s - pP V s₁‖ := norm_add_le _ _
      _ ≤ r + δ * (2 * r) := add_le_add hy' (h1.trans (mul_le_mul_of_nonneg_left h2 hδ))
      _ = (1 + 2 * δ) * r := by ring
  · simp only [not_exists] at hne
    have : {y : Vᗮ | (p : G) + y ∈ cthickening r S} = ∅ := by
      ext y; simpa using hne y
    rw [this, measure_empty]; exact bot_le

end Squeeze


section QGoodGraph

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] (V : Submodule ℝ G)

theorem ehm_eq_volume_sub {m : ℕ} (hdim : finrank ℝ V = m) :
    (Measure.euclideanHausdorffMeasure m : Measure V) = volume := by
  subst hdim; exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume

/-- Comparison of the `m`-dimensional Hausdorff measure of a graph with the volume of its
projection. -/
theorem hausdorff_compare {m : ℕ} (hdim : finrank ℝ V = m) {S : Set G} {K : ℝ≥0}
    (hK : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ K * ‖pV V x - pV V y‖) :
    volume (pV V '' S) ≤ Measure.euclideanHausdorffMeasure m S ∧
      Measure.euclideanHausdorffMeasure m S ≤ (K : ℝ≥0∞) ^ m * volume (pV V '' S) := by
  have h0 := ehm_eq_volume_sub V hdim
  constructor
  · have := ((lipschitz_pV V).lipschitzOnWith (s := S)).euclideanHausdorffMeasure_image_le m
    rw [h0] at this
    simpa using this
  · have hanti : AntilipschitzWith K (S.domRestrict (pV V)) := by
      refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
      have := hK x.1 x.2 y.1 y.2
      rw [Subtype.dist_eq, dist_eq_norm]
      simpa [dist_eq_norm, Set.domRestrict, pV_sub] using this
    have := hanti.le_euclideanHausdorffMeasure_image_of_domRestrict (f := pV V) (s := S) m
    rw [h0] at this
    exact this

theorem qgood_of_graph {m : ℕ} (hdim : finrank ℝ V = m) (hperp : finrank ℝ Vᗮ = 1) {S : Set G}
    (hS : IsCompact S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ x ∈ S, ∀ y ∈ S, ‖pP V x - pP V y‖ ≤ δ * ‖pV V x - pV V y‖) {K : ℝ≥0}
    (hK1 : 1 ≤ K) (hK : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ K * ‖pV V x - pV V y‖) :
    Measure.euclideanHausdorffMeasure m S < ∞ ∧
      UpBd (volume : Measure G) S ((1 + 2 * δ) * (Measure.euclideanHausdorffMeasure m S).toReal) ∧
      LoBd (volume : Measure G) S ((Measure.euclideanHausdorffMeasure m S).toReal / (K : ℝ) ^ m) := by
  obtain ⟨hc1, hc2⟩ := hausdorff_compare V hdim hK
  have hQ : IsCompact (pV V '' S) := hS.image (lipschitz_pV V).continuous
  have hQfin : volume (pV V '' S) < ∞ := hQ.measure_lt_top
  have hfin : Measure.euclideanHausdorffMeasure m S < ∞ :=
    lt_of_le_of_lt hc2 (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hQfin)
  have hKpos : (0 : ℝ) < (K : ℝ) ^ m := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    positivity
  refine ⟨hfin, ?_, ?_⟩
  · intro ε hε
    set c : ℝ := (1 + 2 * δ) * (Measure.euclideanHausdorffMeasure m S).toReal with hc
    have hT : Tendsto (fun r : ℝ => (1 + 2 * δ) * (volume (cthickening r (pV V '' S))).toReal)
        (𝓝[>] 0) (𝓝 ((1 + 2 * δ) * (volume (pV V '' S)).toReal)) := by
      refine Tendsto.const_mul _ ?_
      exact ((ENNReal.tendsto_toReal hQfin.ne).comp
        (tendsto_measure_cthickening_of_isCompact hQ)).mono_left nhdsWithin_le_nhds
    have hle : (1 + 2 * δ) * (volume (pV V '' S)).toReal ≤ c := by
      rw [hc]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne hc1) (by positivity)
    filter_upwards [hT.eventually (gt_mem_nhds (by linarith : (1 + 2 * δ) *
      (volume (pV V '' S)).toReal < (1 + 2 * δ) * (volume (pV V '' S)).toReal + ε)),
      self_mem_nhdsWithin] with r h1 hr
    have hr0 : (0 : ℝ) < r := hr
    have hub := upper_bound V hperp hS hδ (fun x hx y hy => hg x hx y hy) hr0.le
    have hfin2 : volume (cthickening r (pV V '' S)) < ∞ := hQ.cthickening.measure_lt_top
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2.ne) hub
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    unfold tubeRatio
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · intro ε hε
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := hr
    have hlb := lower_bound V hperp hS hr0.le
    have hfin2 : volume (cthickening r S) < ∞ := hS.cthickening.measure_lt_top
    have h2 := ENNReal.toReal_mono hfin2.ne hlb
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    have h3 : (Measure.euclideanHausdorffMeasure m S).toReal ≤
        (K : ℝ) ^ m * (volume (pV V '' S)).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
        hQfin.ne) hc2
      simpa [ENNReal.toReal_mul] using this
    have h4 : (Measure.euclideanHausdorffMeasure m S).toReal / (K : ℝ) ^ m ≤
        (volume (pV V '' S)).toReal := by
      rw [div_le_iff₀ hKpos]; linarith
    have h5 : (volume (pV V '' S)).toReal ≤ tubeRatio volume S r := by
      unfold tubeRatio
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

end QGoodGraph

end Homometry.R5.C
