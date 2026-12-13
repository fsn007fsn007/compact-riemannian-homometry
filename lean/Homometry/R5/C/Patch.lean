import Homometry.R5.C.Graph
import Homometry.R5.C.NearCritical

/-!
# Regular patches: graph property, injectivity, Lipschitz bound
-/

open Filter MeasureTheory Metric Set Topology Module
open scoped ENNReal NNReal

namespace Homometry.R5.C

section Proj

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] (V : Submodule ℝ G)

theorem pV_add (x y : G) : pV V (x + y) = pV V x + pV V y := by
  simp [pV, Submodule.measurableEquivProd_apply, map_add]

theorem pP_add (x y : G) : pP V (x + y) = pP V x + pP V y := by
  simp [pP, Submodule.measurableEquivProd_apply, map_add]

theorem pV_zero : pV V (0 : G) = 0 := by
  simp [pV, Submodule.measurableEquivProd_apply]

theorem pP_zero : pP V (0 : G) = 0 := by
  simp [pP, Submodule.measurableEquivProd_apply]

theorem norm_pV_le (x : G) : ‖pV V x‖ ≤ ‖x‖ := by
  simpa [pV_zero] using norm_pV_sub_le V x 0

theorem norm_pP_le (x : G) : ‖pP V x‖ ≤ ‖x‖ := by
  simpa [pP_zero] using norm_pP_sub_le V x 0

theorem pV_of_mem {v : G} (hv : v ∈ V) : pV V v = ⟨v, hv⟩ := by
  have := pV_coe V ⟨v, hv⟩ 0
  simpa using this

theorem pP_of_mem {v : G} (hv : v ∈ V) : pP V v = 0 := by
  have := pP_coe V ⟨v, hv⟩ 0
  simpa using this

end Proj

section Uniform2

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Mean value estimate with a uniform radius, for pairs of points in a ball around a point of
`K`. -/
theorem exists_mvt_ball {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ 1 f U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ ball x δ, ∀ z ∈ ball x δ,
      ‖f z - f y - fderiv ℝ f x (z - y)‖ ≤ θ * ‖z - y‖ := by
  obtain ⟨δ0, hδ0, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  have hc : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hK' : IsCompact (cthickening δ0 K) := hK.cthickening
  have huc := hK'.uniformContinuousOn_of_continuous (hc.mono hsub)
  obtain ⟨δ1, hδ1, h1⟩ := Metric.uniformContinuousOn_iff.1 huc θ hθ
  refine ⟨min δ1 δ0, lt_min hδ1 hδ0, fun x hx y hy z hz => ?_⟩
  have hxK' : x ∈ cthickening δ0 K := self_subset_cthickening _ hx
  have hball : ball x (min δ1 δ0) ⊆ cthickening δ0 K := by
    intro w hw
    refine mem_cthickening_of_dist_le w x δ0 K hx ?_
    exact (mem_ball.1 hw).le.trans (min_le_right _ _)
  have hdiff : ∀ w ∈ ball x (min δ1 δ0), DifferentiableAt ℝ f w := fun w hw =>
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsub (hball hw)))
  refine (Convex.norm_image_sub_le_of_norm_fderiv_le' (C := θ) (s := ball x (min δ1 δ0))
    hdiff (fun w hw => ?_) (convex_ball _ _) hy hz).trans ?_
  · have := h1 w (hball hw) x hxK' (lt_of_lt_of_le (mem_ball.1 hw) (min_le_left _ _))
    rw [dist_eq_norm] at this
    exact this.le
  · rw [mul_comm]

end Uniform2


section Regular

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

/-- The regular part of `K`: where `Df` expands by at least `η`. -/
def regSet (f : E → G) (K : Set E) (η : ℝ) : Set E :=
  {x | x ∈ K ∧ ∀ u : E, η * ‖u‖ ≤ ‖fderiv ℝ f x u‖}

theorem regSet_subset (f : E → G) (K : Set E) (η : ℝ) : regSet f K η ⊆ K := fun _ h => h.1

theorem isCompact_regSet {U : Set E} (hU : IsOpen U) {f : E → G} (hf : ContDiffOn ℝ 1 f U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (η : ℝ) : IsCompact (regSet f K η) := by
  have hc : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hcl : IsClosed (regSet f K η) := by
    have : regSet f K η = K ∩ ⋂ u : E, (K ∩ (fun x => ‖fderiv ℝ f x u‖) ⁻¹' Ici (η * ‖u‖)) := by
      ext x; simp only [regSet, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ici]
      constructor
      · rintro ⟨hx, h⟩; exact ⟨hx, fun u => ⟨hx, h u⟩⟩
      · rintro ⟨hx, h⟩; exact ⟨hx, fun u => (h u).2⟩
    rw [this]
    refine hK.isClosed.inter (isClosed_iInter fun u => ?_)
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hK.isClosed isClosed_Ici
    exact (((hc.mono hKU).clm_apply continuousOn_const)).norm
  exact hK.of_isClosed_subset hcl (regSet_subset f K η)

/-- Cover of `K` by the regular and near-critical parts. -/
theorem subset_regSet_union_nearCrit (f : E → G) (K : Set E) {η : ℝ} (hη : 0 < η) :
    K ⊆ regSet f K η ∪ nearCrit f K η := by
  intro x hx
  by_cases h : ∀ u : E, η * ‖u‖ ≤ ‖fderiv ℝ f x u‖
  · exact Or.inl ⟨hx, h⟩
  · right
    push Not at h
    obtain ⟨u, hu⟩ := h
    have hu0 : u ≠ 0 := by
      rintro rfl; simp at hu
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
    refine ⟨hx, ‖u‖⁻¹ • u, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hn]
      rw [mul_comm]; exact hu.le

/-- **Patch estimate.** Near a regular point the image is a `δ`-graph over the range of `Df`,
and `f` is injective and Lipschitz. -/
theorem patch_estimate {m : ℕ} (hE : finrank ℝ E = m) (hG : finrank ℝ G = m + 1)
    {U : Set E} (hU : IsOpen U) {f : E → G} (hf : ContDiffOn ℝ 1 f U)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {η : ℝ} (hη : 0 < η) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ ρ > 0, ∀ x₀ ∈ regSet f K η, ∃ V : Submodule ℝ G,
      finrank ℝ V = m ∧ finrank ℝ Vᗮ = 1 ∧ ∀ y ∈ ball x₀ ρ, ∀ z ∈ ball x₀ ρ,
        ‖pP V (f z) - pP V (f y)‖ ≤ δ * ‖pV V (f z) - pV V (f y)‖ ∧
        η / 2 * ‖z - y‖ ≤ ‖pV V (f z) - pV V (f y)‖ ∧ ‖f z - f y‖ ≤ L * ‖z - y‖ := by
  obtain ⟨Lb, hLb1, hLb⟩ := exists_fderiv_bound hU hf hK hKU
  set θ : ℝ := η * δ / (1 + δ) with hθ
  have hθpos : 0 < θ := by positivity
  have hθη : θ = δ * (η - θ) := by rw [hθ]; field_simp; ring
  have hθ2 : θ ≤ η / 2 := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨ρ, hρ, hmvt⟩ := exists_mvt_ball hU hf hK hKU hθpos
  refine ⟨Lb + η, by linarith, ρ, hρ, fun x₀ hx₀ => ?_⟩
  set A := fderiv ℝ f x₀ with hA
  set V : Submodule ℝ G := LinearMap.range (A : E →ₗ[ℝ] G) with hV
  have hAinj : Function.Injective A := by
    intro u v huv
    have h1 := hx₀.2 (u - v)
    rw [map_sub, huv, sub_self, norm_zero] at h1
    have : ‖u - v‖ ≤ 0 := by nlinarith [norm_nonneg (u - v)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hVd : finrank ℝ V = m := by
    rw [hV, LinearMap.finrank_range_of_inj (f := (A : E →ₗ[ℝ] G)) hAinj, hE]
  refine ⟨V, hVd, ?_, fun y hy z hz => ?_⟩
  · have := V.finrank_add_finrank_orthogonal
    omega
  · have he := hmvt x₀ hx₀.1 y hy z hz
    set w := z - y with hw
    set e := f z - f y - A w with hedef
    have hd : f z - f y = A w + e := by rw [hedef]; abel
    have hAw : A w ∈ V := ⟨w, rfl⟩
    have hpP : pP V (f z) - pP V (f y) = pP V e := by
      rw [pP_sub, hd, pP_add, pP_of_mem V hAw, zero_add]
    have hpV : pV V (f z) - pV V (f y) = (⟨A w, hAw⟩ : V) + pV V e := by
      rw [pV_sub, hd, pV_add, pV_of_mem V hAw]
    have hAw' : η * ‖w‖ ≤ ‖A w‖ := hx₀.2 w
    have h1 : ‖pP V e‖ ≤ θ * ‖w‖ := (norm_pP_le V e).trans he
    have h2 : (η - θ) * ‖w‖ ≤ ‖pV V (f z) - pV V (f y)‖ := by
      rw [hpV]
      have : ‖(⟨A w, hAw⟩ : V)‖ = ‖A w‖ := rfl
      have h3 := norm_sub_norm_le ((⟨A w, hAw⟩ : V)) (-(pV V e))
      rw [sub_neg_eq_add, norm_neg, this] at h3
      have h4 : ‖pV V e‖ ≤ θ * ‖w‖ := (norm_pV_le V e).trans he
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hpP]
      calc ‖pP V e‖ ≤ θ * ‖w‖ := h1
        _ = δ * ((η - θ) * ‖w‖) := by rw [← mul_assoc, ← hθη]
        _ ≤ δ * ‖pV V (f z) - pV V (f y)‖ := mul_le_mul_of_nonneg_left h2 hδ0.le
    · refine le_trans ?_ h2
      have hh : η / 2 ≤ η - θ := by linarith
      exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    · rw [hd]
      calc ‖A w + e‖ ≤ ‖A w‖ + ‖e‖ := norm_add_le _ _
        _ ≤ Lb * ‖w‖ + θ * ‖w‖ := by
          refine add_le_add ((A.le_opNorm w).trans (mul_le_mul_of_nonneg_right
            (hLb x₀ hx₀.1) (norm_nonneg _))) he
        _ ≤ (Lb + η) * ‖w‖ := by nlinarith [norm_nonneg w]

end Regular

end Homometry.R5.C
