import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Homometry.R5.C.Patch
import Homometry.R5.C.Partition

/-!
# Tube limits on regular patches
-/

open Filter MeasureTheory Metric Set Topology Module
open scoped ENNReal NNReal

namespace Homometry.R5.C

section Reg

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

theorem ehm_eq_volume {m : ℕ} (hdim : finrank ℝ E = m) :
    (Measure.euclideanHausdorffMeasure m : Measure E) = volume := by
  subst hdim; exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume

theorem norm_le_pV_add_pP (V : Submodule ℝ G) (x : G) : ‖x‖ ≤ ‖pV V x‖ + ‖pP V x‖ := by
  conv_lhs => rw [← pV_add_pP V x]
  exact (norm_add_le _ _)

theorem tubeGood_patch {m : ℕ} (hm : 1 ≤ m) (hE : finrank ℝ E = m) (hG : finrank ℝ G = m + 1)
    {U : Set E} (hU : IsOpen U) {f : E → G} (hf : ContDiffOn ℝ 1 f U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ > 0, ∀ x₀ ∈ regSet f K η,
      TubeGood (volume : Measure G) (Measure.euclideanHausdorffMeasure m : Measure G)
        (f '' (regSet f K η ∩ closedBall x₀ r₀)) := by
  classical
  haveI : Nontrivial E := (Module.finrank_pos_iff (R := ℝ) (M := E)).1 (by omega)
  obtain ⟨L₁, hL₁, ρ₁, hρ₁, hP1⟩ := patch_estimate hE hG hU hf hK hKU hη one_pos le_rfl
  refine ⟨ρ₁ / 2, by positivity, fun x₀ hx₀ => ?_⟩
  set P := regSet f K η ∩ closedBall x₀ (ρ₁ / 2) with hPdef
  have hPc : IsCompact P := (isCompact_regSet hU hf hK hKU η).inter_right isClosed_closedBall
  have hPball : P ⊆ ball x₀ ρ₁ := fun x hx =>
    lt_of_le_of_lt (mem_closedBall.1 hx.2) (by linarith)
  obtain ⟨V₀, -, -, hV₀⟩ := hP1 x₀ hx₀
  have hinj : InjOn f (ball x₀ ρ₁) := by
    intro y hy z hz hyz
    have := (hV₀ y hy z hz).2.1
    rw [hyz, sub_self, norm_zero] at this
    have h2 : ‖z - y‖ ≤ 0 := by nlinarith [norm_nonneg (z - y)]
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h2)).symm
  have hlip : LipschitzOnWith (Real.toNNReal L₁) f (ball x₀ ρ₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have := (hV₀ z hz y hy).2.2
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL₁]
    exact this
  refine tubeGood_of_partition fun q hq => ?_
  -- choose δ
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ((1 + δ) ^ m < q ∧ 1 + 2 * δ < q) ∧ δ ∈ Ioo (0 : ℝ) 1 := by
    have h1 : Tendsto (fun δ : ℝ => (1 + δ) ^ m) (𝓝 0) (𝓝 1) := by
      have : Continuous (fun δ : ℝ => (1 + δ) ^ m) := by fun_prop
      simpa using this.tendsto 0
    have h2 : Tendsto (fun δ : ℝ => 1 + 2 * δ) (𝓝 0) (𝓝 1) := by
      have : Continuous (fun δ : ℝ => 1 + 2 * δ) := by fun_prop
      simpa using this.tendsto 0
    refine Filter.Eventually.and ?_ (Ioo_mem_nhdsGT one_pos)
    exact ((h1.eventually (gt_mem_nhds hq)).and (h2.eventually (gt_mem_nhds hq))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ, ⟨⟨hδq1, hδq2⟩, hδ0, hδ1⟩⟩ := hev.exists
  obtain ⟨L, hL0, ρ, hρ, hP⟩ := patch_estimate hE hG hU hf hK hKU hη hδ0 hδ1.le
  set e : ℝ := min ρ ρ₁ / 4 with hedef
  have he : 0 < e := by positivity
  have heρ : 2 * e < ρ := by
    have : min ρ ρ₁ ≤ ρ := min_le_left _ _
    rw [hedef]; linarith [lt_min hρ hρ₁]
  obtain ⟨t, htP, htfin, hcov⟩ := finite_cover_balls_of_compact hPc he
  set tf := htfin.toFinset with htf
  set N := tf.card with hN
  set c : Fin N → E := fun k => ((tf.equivFin.symm k : tf) : E) with hc
  have hcover : ∀ x ∈ P, ∃ k, x ∈ ball (c k) e := by
    intro x hx
    have := hcov hx
    simp only [mem_iUnion, exists_prop] at this
    obtain ⟨y, hy, hxy⟩ := this
    have hyt : y ∈ tf := by simpa [htf] using hy
    refine ⟨tf.equivFin ⟨y, hyt⟩, ?_⟩
    simpa [hc] using hxy
  set R : Fin N → Set E := fun k =>
    (P ∩ closedBall (c k) e) \ ⋃ l : Fin N, ⋃ (_ : l < k), ball (c l) e with hR
  have hRP : ∀ k, R k ⊆ P := fun k x hx => hx.1.1
  have hRc : ∀ k, IsCompact (R k) := fun k =>
    (hPc.inter_right isClosed_closedBall).diff
      (isOpen_iUnion fun l => isOpen_iUnion fun _ => isOpen_ball)
  have hfc : ContinuousOn f P := hf.continuousOn.mono (fun x hx => hKU hx.1.1)
  refine ⟨N, fun k => f '' R k, fun k => (hRc k).image_of_continuousOn (hfc.mono (hRP k)),
    ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k0, hk0⟩ := hcover x hx
    obtain ⟨k, hk, hmin⟩ := (wellFounded_lt (α := Fin N)).has_min
      {k | x ∈ ball (c k) e} ⟨k0, hk0⟩
    refine mem_iUnion.2 ⟨k, x, ⟨⟨hx, mem_closedBall.2 (mem_ball.1 hk).le⟩, ?_⟩, rfl⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro l hl hxl
    exact hmin l hxl hl
  · intro k S hS hSc
    by_cases hne : S.Nonempty
    · obtain ⟨s₀, hs₀⟩ := hne
      obtain ⟨x₀', hx₀', rfl⟩ := hS hs₀
      have hreg : x₀' ∈ regSet f K η := (hRP k hx₀').1
      obtain ⟨V, hVd, hVp, hV⟩ := hP x₀' hreg
      have hRball : ∀ z ∈ R k, z ∈ ball x₀' ρ := by
        intro z hz
        have h1 := mem_closedBall.1 hz.1.2
        have h2 := mem_closedBall.1 hx₀'.1.2
        rw [mem_ball]
        calc dist z x₀' ≤ dist z (c k) + dist (c k) x₀' := dist_triangle _ _ _
          _ ≤ e + e := add_le_add h1 (by rw [dist_comm]; exact h2)
          _ < ρ := by linarith
      have hgr : ∀ a ∈ S, ∃ z ∈ R k, f z = a := fun a ha => by
        obtain ⟨z, hz, hza⟩ := hS ha; exact ⟨z, hz, hza⟩
      set Kn : ℝ≥0 := Real.toNNReal (1 + δ) with hKn
      have hKnR : (Kn : ℝ) = 1 + δ := Real.coe_toNNReal _ (by linarith)
      have hK1 : 1 ≤ Kn := by
        rw [← NNReal.coe_le_coe, hKnR]; simp; exact hδ0.le
      have hg : ∀ a ∈ S, ∀ b ∈ S, ‖pP V a - pP V b‖ ≤ δ * ‖pV V a - pV V b‖ := by
        intro a ha b hb
        obtain ⟨z, hz, rfl⟩ := hgr a ha
        obtain ⟨y, hy, rfl⟩ := hgr b hb
        exact (hV y (hRball y hy) z (hRball z hz)).1
      have hKk : ∀ a ∈ S, ∀ b ∈ S, ‖a - b‖ ≤ Kn * ‖pV V a - pV V b‖ := by
        intro a ha b hb
        have h1 := norm_le_pV_add_pP V (a - b)
        rw [← pV_sub, ← pP_sub] at h1
        have h2 := hg a ha b hb
        rw [hKnR]; nlinarith [norm_nonneg (pV V a - pV V b)]
      obtain ⟨hfin, hup, hlo⟩ := qgood_of_graph V hVd hVp hSc hδ0.le hg hK1 hKk
      refine ⟨hfin, hup.mono_val ?_, hlo.mono_val ?_⟩
      · exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
      · rw [hKnR]
        exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg (by positivity) hδq1.le
    · rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨by simp, ?_, ?_⟩
      · simpa using (upBd_empty : UpBd (volume : Measure G) (∅ : Set G) 0)
      · intro ε hε
        filter_upwards with r
        rw [tubeRatio_empty]; simp; exact hε.le
  · intro k l hkl
    have key : ∀ k l : Fin N, k < l →
        (Measure.euclideanHausdorffMeasure m : Measure G) (f '' R k ∩ f '' R l) = 0 := by
      intro k l hlt
      rw [← hinj.image_inter ((hRP k).trans hPball) ((hRP l).trans hPball)]
      have hsph : R k ∩ R l ⊆ sphere (c k) e := by
        rintro x ⟨hxk, hxl⟩
        rw [mem_sphere]
        apply le_antisymm (mem_closedBall.1 hxk.1.2)
        by_contra hlt'
        push Not at hlt'
        apply hxl.2
        simp only [mem_iUnion, exists_prop]
        exact ⟨k, hlt, mem_ball.2 hlt'⟩
      have hL := (hlip.mono (((inter_subset_left (s := R k) (t := R l)).trans (hRP k)).trans
        hPball)).euclideanHausdorffMeasure_image_le m
      rw [ehm_eq_volume hE] at hL
      have h0 : volume (R k ∩ R l) = 0 :=
        measure_mono_null hsph (Measure.addHaar_sphere volume (c k) e)
      rw [h0, mul_zero] at hL
      exact le_antisymm hL bot_le
    rcases lt_or_gt_of_ne hkl with h | h
    · exact key k l h
    · rw [inter_comm]; exact key l k h

end Reg

end Homometry.R5.C
