import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Finset.Functor
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# C21: near-critical estimate (two-net argument)
-/

namespace Homometry.R5.C

open MeasureTheory Metric Set Filter Topology Module

section LocalNet

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Second net: the image of a ball under a linear map with a near-kernel direction is covered by
few small balls. -/
theorem local_net {k : ℕ} (hE : finrank ℝ E = k + 1) {A : E →L[ℝ] F} {L η h ρ : ℝ}
    (hL : 0 < L) (hA : ‖A‖ ≤ L) (hh : 0 ≤ h) (hρ : 0 < ρ) {v : E} (hv : ‖v‖ = 1)
    (hAv : ‖A v‖ ≤ η) :
    ∃ S : Finset F, (S.card : ℝ) ≤ (1 + 2 * h * L / ρ) ^ k ∧
      ∀ u : E, ‖u‖ ≤ h → ∃ s ∈ S, ‖A u - s‖ ≤ η * h + ρ := by
  classical
  have : Fact (finrank ℝ E = k + 1) := ⟨hE⟩
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hWk : finrank ℝ (ℝ ∙ v)ᗮ = k := Submodule.finrank_orthogonal_span_singleton hv0
  have hε : (ρ / L).toNNReal ≠ 0 := by
    simpa [Real.toNNReal_eq_zero] using div_pos hρ hL
  obtain ⟨N, -, hcov, hcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (E := (ℝ ∙ v)ᗮ) (A := closedBall 0 h) (x := 0) (r := h.toNNReal) (ε := (ρ / L).toNNReal) hε
    (by rw [Real.coe_toNNReal _ hh]) 
  rw [hWk, Real.coe_toNNReal _ hh, Real.coe_toNNReal _ (div_pos hρ hL).le] at hcard
  have hdiv : 2 * h / (ρ / L) = 2 * h * L / ρ := by field_simp
  rw [hdiv] at hcard
  have hη : 0 ≤ η := (norm_nonneg _).trans hAv
  refine ⟨N.image (fun w : (ℝ ∙ v)ᗮ => A (w : E)), ?_, ?_⟩
  · exact (Nat.cast_le.2 Finset.card_image_le).trans (by simpa using hcard)
  · intro u hu
    set a : ℝ := inner ℝ v u with ha
    have hvv : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    have hmem : u - a • v ∈ (ℝ ∙ v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        hvv, ← ha]; ring
    have hnorm : ‖u - a • v‖ ^ 2 = ‖u‖ ^ 2 - a ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, hv, Real.norm_eq_abs, sq_abs,
        real_inner_comm, ← ha]; ring
    have hw : ‖u - a • v‖ ≤ h := by
      have h1 : ‖u - a • v‖ ^ 2 ≤ h ^ 2 := by
        have : ‖u‖ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
        nlinarith [sq_nonneg a]
      exact le_of_sq_le_sq h1 hh
    have ha' : |a| ≤ h := by
      have := abs_real_inner_le_norm v u
      rw [hv, one_mul] at this
      exact this.trans hu
    obtain ⟨y, hyN, hy⟩ := hcov (x := (⟨u - a • v, hmem⟩ : (ℝ ∙ v)ᗮ))
      (by simpa [mem_closedBall, dist_zero_right] using hw)
    refine ⟨A (y : E), Finset.mem_image_of_mem _ hyN, ?_⟩
    have hd : dist (⟨u - a • v, hmem⟩ : (ℝ ∙ v)ᗮ) y ≤ ρ / L := by
      have := hy
      simpa [edist_dist, ENNReal.ofReal_le_iff_le_toReal, Real.coe_toNNReal _ (div_pos hρ hL).le,
        (div_pos hρ hL).le] using this
    have hd' : ‖(u - a • v) - (y : E)‖ ≤ ρ / L := by
      have : dist (⟨u - a • v, hmem⟩ : (ℝ ∙ v)ᗮ) y = ‖(u - a • v) - (y : E)‖ := by
        rw [dist_eq_norm]; rfl
      rwa [this] at hd
    have hu_eq : A u - A (y : E) = a • A v + A ((u - a • v) - (y : E)) := by
      rw [map_sub, map_sub, map_smul]; abel
    rw [hu_eq]
    calc ‖a • A v + A ((u - a • v) - (y : E))‖
        ≤ ‖a • A v‖ + ‖A ((u - a • v) - (y : E))‖ := norm_add_le _ _
      _ ≤ h * η + L * (ρ / L) := by
        gcongr
        · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ha' hAv (norm_nonneg _) hh
        · exact (A.le_opNorm _).trans (mul_le_mul hA hd' (norm_nonneg _) hL.le)
      _ = η * h + ρ := by rw [mul_div_cancel₀ _ hL.ne']; ring

end LocalNet


section Uniform

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform bound of the derivative on a compact subset of the open domain. -/
theorem exists_fderiv_bound {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ 1 f U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ L := by
  have hc : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨L, hL⟩ := (hK.image_of_continuousOn (hc.mono hKU)).isBounded.exists_norm_le
  refine ⟨max 1 L, le_max_left _ _, fun x hx => ?_⟩
  exact (hL _ ⟨x, hx, rfl⟩).trans (le_max_right _ _)

/-- Uniform continuity of the derivative near a compact set, together with the mean value
estimate. -/
theorem exists_mvt_radius {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ 1 f U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist y x < δ →
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ θ * ‖y - x‖ := by
  obtain ⟨δ0, hδ0, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  have hc : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hK' : IsCompact (cthickening δ0 K) := hK.cthickening
  have huc := hK'.uniformContinuousOn_of_continuous (hc.mono hsub)
  obtain ⟨δ1, hδ1, h1⟩ := Metric.uniformContinuousOn_iff.1 huc θ hθ
  refine ⟨min δ1 δ0, lt_min hδ1 hδ0, fun x hx y hy => ?_⟩
  have hxK' : x ∈ cthickening δ0 K := self_subset_cthickening _ hx
  have hball : ball x (min δ1 δ0) ⊆ cthickening δ0 K := by
    intro z hz
    refine mem_cthickening_of_dist_le z x δ0 K hx ?_
    exact (mem_ball.1 hz).le.trans (min_le_right _ _)
  have hdiff : ∀ z ∈ ball x (min δ1 δ0), DifferentiableAt ℝ f z := fun z hz =>
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsub (hball hz)))
  refine (Convex.norm_image_sub_le_of_norm_fderiv_le' (C := θ) (s := ball x (min δ1 δ0))
    hdiff (fun z hz => ?_) (convex_ball _ _) (mem_ball_self (lt_min hδ1 hδ0)) hy).trans ?_
  · have := h1 z (hball hz) x hxK' (lt_of_lt_of_le (mem_ball.1 hz) (min_le_left _ _))
    rw [dist_eq_norm] at this
    exact this.le
  · rw [mul_comm]

end Uniform


section Arithmetic

/-- The elementary real inequality at the end of the two-net count. -/
theorem net_count_le {k j : ℕ} {R L c η r : ℝ} (hR : 0 < R) (hL : 1 ≤ L) (hc : 0 ≤ c)
    (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 < r) (hrR : r ≤ 4 * R * η) :
    (1 + 4 * R * η / r) ^ (k + 1) * (1 + L / η) ^ k * ((3 * r) ^ (k + 1 + j) * c) ≤
      ((8 * R) ^ (k + 1) * (2 * L) ^ k * 3 ^ (k + 1 + j) * c) * η * r ^ j := by
  have ha : 1 + 4 * R * η / r ≤ 8 * R * η / r := by
    have : 1 ≤ 4 * R * η / r := by rw [le_div_iff₀ hr]; linarith
    have e : 8 * R * η / r = 2 * (4 * R * η / r) := by ring
    rw [e]; linarith
  have hb : 1 + L / η ≤ 2 * L / η := by
    have : 1 ≤ L / η := by rw [le_div_iff₀ hη]; linarith
    have e : 2 * L / η = 2 * (L / η) := by ring
    rw [e]; linarith
  have h0a : 0 ≤ 1 + 4 * R * η / r := by positivity
  have h0b : 0 ≤ 1 + L / η := by positivity
  calc (1 + 4 * R * η / r) ^ (k + 1) * (1 + L / η) ^ k * ((3 * r) ^ (k + 1 + j) * c)
      ≤ (8 * R * η / r) ^ (k + 1) * (2 * L / η) ^ k * ((3 * r) ^ (k + 1 + j) * c) := by
        gcongr
    _ = ((8 * R) ^ (k + 1) * (2 * L) ^ k * 3 ^ (k + 1 + j) * c) * η * r ^ j := by
        rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, pow_add (3 * r) (k + 1) j, mul_pow,
          mul_pow, pow_succ η k, pow_add (3:ℝ) (k+1) j, pow_succ r k]
        field_simp

end Arithmetic


section Main

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The near-critical set `E_η`: points of `K` where `Df` is nearly degenerate. -/
def nearCrit (f : E → F) (K : Set E) (η : ℝ) : Set E :=
  {x | x ∈ K ∧ ∃ v : E, ‖v‖ = 1 ∧ ‖fderiv ℝ f x v‖ ≤ η}

/-- **C21.** Two-net estimate for the near-critical set. -/
theorem near_critical_estimate {k : ℕ} (hE : finrank ℝ E = k + 1) (hFE : k + 1 ≤ finrank ℝ F)
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ 1 f U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      volume (cthickening r (f '' nearCrit f K η)) ≤
        ENNReal.ofReal (C * η * r ^ (finrank ℝ F - (k + 1))) := by
  classical
  obtain ⟨L, hL1, hL⟩ := exists_fderiv_bound hU hf hK hKU
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : E)
  set R := max R0 1 with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKR : K ⊆ closedBall (0 : E) R :=
    hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hFE
  have hnj : finrank ℝ F - (k + 1) = j := by omega
  set c : ℝ := (volume (ball (0 : F) 1)).toReal with hcdef
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hcball : volume (ball (0 : F) 1) = ENNReal.ofReal c :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  refine ⟨(8 * R) ^ (k + 1) * (2 * L) ^ k * 3 ^ (k + 1 + j) * c, fun η hη hη1 => ?_⟩
  obtain ⟨δ, hδ, hmvt⟩ := exists_mvt_radius hU hf hK hKU hη
  refine ⟨min (η * δ) (4 * R * η), lt_min (by positivity) (by positivity), fun r hr hrr => ?_⟩
  have hr1 : r ≤ η * δ := hrr.trans (min_le_left _ _)
  have hr2 : r ≤ 4 * R * η := hrr.trans (min_le_right _ _)
  set h : ℝ := r / (2 * η) with hh
  have hhpos : 0 < h := by positivity
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ (by positivity)]; nlinarith
  have hηh : η * h = r / 2 := by rw [hh]; field_simp
  set Eη := nearCrit f K η with hEη
  have hε1 : h.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hhpos
  obtain ⟨N, hNsub, hNcov, hNcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (E := E) (A := Eη) (x := 0) (r := R.toNNReal) (ε := h.toNNReal) hε1
    (by
      intro y hy
      have := hKR hy.1
      simpa [Real.coe_toNNReal _ hR.le] using this)
  rw [hE, Real.coe_toNNReal _ hR.le, Real.coe_toNNReal _ hhpos.le] at hNcard
  have key : ∀ x : E, x ∈ Eη → ∃ S : Finset F, (S.card : ℝ) ≤ (1 + 2 * h * L / r) ^ k ∧
      ∀ u : E, ‖u‖ ≤ h → ∃ s ∈ S, ‖fderiv ℝ f x u - s‖ ≤ η * h + r := by
    intro x hx
    obtain ⟨hxK, v, hv, hAv⟩ := hx
    exact local_net hE (by linarith) (hL x hxK) hhpos.le hr hv hAv
  choose! S hScard hScov using key
  set P : Finset F := N.biUnion (fun x => (S x).image (fun s => f x + s)) with hP
  have h2R : 2 * R / h = 4 * R * η / r := by rw [hh]; field_simp; ring
  have h2L : 2 * h * L / r = L / η := by rw [hh]; field_simp
  have hPcard : (P.card : ℝ) ≤ (1 + 4 * R * η / r) ^ (k + 1) * (1 + L / η) ^ k := by
    have h1 : (P.card : ℝ) ≤ ∑ x ∈ N, (((S x).image (fun s => f x + s)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ x ∈ N, (((S x).image (fun s => f x + s)).card : ℝ) ≤
        ∑ x ∈ N, (1 + L / η) ^ k := by
      refine Finset.sum_le_sum fun x hx => ?_
      have := hScard x (hNsub hx)
      rw [h2L] at this
      exact (Nat.cast_le.2 Finset.card_image_le).trans this
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    rw [h2R] at hNcard
    calc (P.card : ℝ) ≤ _ := h1.trans h2
      _ ≤ _ := mul_le_mul_of_nonneg_right hNcard (by positivity)
  have hcover : f '' Eη ⊆ cthickening (2 * r) (P : Set F) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxN, hxy⟩ := hNcov hy
    have hxE : x ∈ Eη := hNsub hxN
    have hdyx : dist y x ≤ h := by
      simpa [edist_dist, ENNReal.ofReal_le_iff_le_toReal, Real.coe_toNNReal _ hhpos.le,
        hhpos.le] using hxy
    have hnorm : ‖y - x‖ ≤ h := by rwa [← dist_eq_norm]
    have h1 := hmvt x hxE.1 y (lt_of_le_of_lt hdyx hhδ)
    obtain ⟨s, hsS, hs⟩ := hScov x hxE (y - x) hnorm
    have hp : f x + s ∈ P := by
      rw [hP, Finset.mem_biUnion]
      exact ⟨x, hxN, Finset.mem_image_of_mem _ hsS⟩
    refine mem_cthickening_of_dist_le (f y) (f x + s) (2 * r) _ hp ?_
    rw [dist_eq_norm]
    have e : f y - (f x + s) = (f y - f x - fderiv ℝ f x (y - x)) + (fderiv ℝ f x (y - x) - s) := by
      abel
    rw [e]
    calc _ ≤ ‖f y - f x - fderiv ℝ f x (y - x)‖ + ‖fderiv ℝ f x (y - x) - s‖ := norm_add_le _ _
      _ ≤ η * ‖y - x‖ + (η * h + r) := add_le_add h1 hs
      _ ≤ η * h + (η * h + r) := by gcongr
      _ = 2 * r := by rw [hηh]; ring
  have hsub : cthickening r (f '' Eη) ⊆ ⋃ p ∈ P, closedBall p (r + 2 * r) := by
    refine (cthickening_subset_of_subset r hcover).trans ?_
    refine (cthickening_cthickening_subset hr.le (by positivity) _).trans ?_
    rw [(P.finite_toSet.isCompact).cthickening_eq_biUnion_closedBall (by positivity),
      Finset.set_biUnion_coe]
  have hvol : volume (cthickening r (f '' Eη)) ≤
      (P.card : ENNReal) * (ENNReal.ofReal ((3 * r) ^ (k + 1 + j)) * ENNReal.ofReal c) := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hb : ∀ p ∈ P, volume (closedBall p (r + 2 * r)) =
        ENNReal.ofReal ((3 * r) ^ (k + 1 + j)) * ENNReal.ofReal c := by
      intro p _
      rw [Measure.addHaar_closedBall volume p (by positivity), hcball, ← hj]
      congr 3; ring
    rw [Finset.sum_congr rfl hb, Finset.sum_const, nsmul_eq_mul]
  rw [hnj]
  refine hvol.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (P.card : ℝ) * ((3 * r) ^ (k + 1 + j) * c)
      ≤ (1 + 4 * R * η / r) ^ (k + 1) * (1 + L / η) ^ k * ((3 * r) ^ (k + 1 + j) * c) :=
        mul_le_mul_of_nonneg_right hPcard (by positivity)
    _ ≤ _ := net_count_le hR hL1 hc0 hη hη1 hr hr2

end Main

end Homometry.R5.C
