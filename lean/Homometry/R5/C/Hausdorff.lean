import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Tactic
import TauCeti.MeasureTheory.Covering.PackingNumber
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Team C: a Minkowski upper bound controls the Euclidean Hausdorff measure

If `volume (cthickening t S) ≤ A t` for arbitrarily small `t`, then `μHE[n-1] S ≤ c₀ A`, with
`c₀` depending only on the dimension (covering by balls of radius `2t`).
-/

open Filter MeasureTheory Metric Set Topology Module
open scoped ENNReal NNReal Pointwise

namespace Homometry.R5.C

section Euclid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem hausdorff_le_of_tube_bound {m : ℕ} (hn : finrank ℝ E = m + 1) :
    ∃ c0 : ℝ≥0, ∀ (S : Set E) (A : ℝ≥0), IsCompact S →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), volume (cthickening t S) ≤ ENNReal.ofReal (A * t)) →
      (μHE[m] : Measure E) S ≤ ((c0 * A : ℝ≥0) : ℝ≥0∞) := by
  set ω0 : ℝ≥0∞ := volume (ball (0 : E) 1) with hω0
  have hω0pos : ω0 ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hω0fin : ω0 ≠ ∞ := measure_ball_lt_top.ne
  set ω : ℝ≥0 := ω0.toNNReal with hω
  have hωpos : ω ≠ 0 := by
    simpa [hω, ENNReal.toNNReal_eq_zero_iff, hω0pos, hω0fin] using (ENNReal.toNNReal_ne_zero.2 ⟨hω0pos, hω0fin⟩)
  have hωe : (ω : ℝ≥0∞) = ω0 := ENNReal.coe_toNNReal hω0fin
  have hball : ∀ (x : E) (r : ℝ), 0 ≤ r →
      volume (closedBall x r) = ENNReal.ofReal (r ^ (m + 1)) * ω0 := by
    intro x r hr
    rw [Measure.addHaar_closedBall _ _ hr, hn]
  set c : ℝ≥0 := MeasureTheory.Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin m))) μH[m] with hc
  refine ⟨c * (4 ^ m * ω⁻¹), fun S A hS hA => ?_⟩
  have hH : (μH[m] : Measure E) S ≤ ((4 ^ m * ω⁻¹ * A : ℝ≥0) : ℝ≥0∞) := by
    refine TauCeti.hausdorffMeasure_le_of_forall_exists_closedBall_cover (d := (m : ℝ))
      fun δ hδ ε hε => ?_
    obtain ⟨t, ht1, ht2⟩ := (hA.and (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < δ / 2))).exists
    have ht : 0 < t := ht2.1
    set tn : ℝ≥0 := t.toNNReal with htn
    have htn' : (tn : ℝ) = t := Real.coe_toNNReal _ ht.le
    have hhalf : (((2 * tn) / 2 : ℝ≥0) : ℝ) = t := by push_cast; rw [htn']; ring
    have hm : ∀ x ∈ S, ENNReal.ofReal (t ^ (m + 1)) * ω0 ≤
        volume (closedBall x (((2 * tn) / 2 : ℝ≥0) : ℝ)) := by
      intro x _
      rw [hhalf, hball x t ht.le]
    have hm0 : ENNReal.ofReal (t ^ (m + 1)) * ω0 ≠ 0 :=
      mul_ne_zero (by simp; positivity) hω0pos
    have hfin : volume (cthickening (((2 * tn) / 2 : ℝ≥0) : ℝ) S) ≠ ∞ :=
      hS.cthickening.measure_lt_top.ne
    obtain ⟨C, hCS, hcov, -, hcard⟩ := TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall
      (μ := volume) (A := S) (ε := 2 * tn) hm hm0 hfin
    have hhalf2 : (((2 * tn : ℝ≥0) : ℝ) / 2) = t := by push_cast; rw [htn']; ring
    rw [hhalf2] at hcard
    refine ⟨C, inferInstance, fun x => (x : E), fun _ => 2 * t, fun _ => by linarith [ht2.2], ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hcov hy
      refine mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
      rw [mem_closedBall, dist_edist]
      have : edist y x ≤ ENNReal.ofReal (2 * t) := by
        refine hxy.trans ?_
        rw [← ENNReal.ofReal_coe_nnreal]
        push_cast; rw [htn']
      exact (ENNReal.toReal_le_of_le_ofReal (by positivity) this)
    · have hc1 : (C.card : ℝ≥0∞) * (ENNReal.ofReal (t ^ (m + 1)) * ω0) ≤
          ENNReal.ofReal (A * t) := hcard.trans ht1
      have hc2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc1
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast, ← hωe,
        ENNReal.coe_toReal] at hc2
      have hc3 : (C.card : ℝ) * t ^ m * ω ≤ A := by
        have : t * ((C.card : ℝ) * t ^ m * ω) ≤ t * A := by
          calc _ = (C.card : ℝ) * (t ^ (m + 1) * ω) := by ring
            _ ≤ A * t := hc2
            _ = t * A := by ring
        exact le_of_mul_le_mul_left this ht
      have hωr : (0 : ℝ) < ω := by exact_mod_cast pos_iff_ne_zero.2 hωpos
      have hc4 : (C.card : ℝ) * (4 * t) ^ m ≤ 4 ^ m * (ω : ℝ)⁻¹ * A := by
        rw [mul_pow]
        calc (C.card : ℝ) * (4 ^ m * t ^ m) = 4 ^ m * ((C.card : ℝ) * t ^ m) := by ring
          _ ≤ 4 ^ m * (A / ω) := by
              gcongr
              rw [le_div_iff₀ hωr]; exact hc3
          _ = _ := by ring
      rw [tsum_fintype]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      rw [show (2 * (2 * t)) = 4 * t by ring, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      refine le_trans (ENNReal.ofReal_le_ofReal hc4) ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      push_cast
      exact le_self_add
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc (c : ℝ≥0∞) * μH[m] S ≤ c * ((4 ^ m * ω⁻¹ * A : ℝ≥0) : ℝ≥0∞) := by gcongr
    _ = _ := by push_cast; ring

end Euclid

end Homometry.R5.C
