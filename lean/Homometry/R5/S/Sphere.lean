import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

/-!
# Team S: the lifted-sphere parametrization (generic)

For a compact boundaryless smooth Riemannian manifold `M` of dimension `d + 1` (whose metric is
the Riemannian distance), a finite family of points `s : ι → M` and `r > 0`, the set
`{z | ⨅ j, dist z (s j) = r}` is a finite union `⋃ i : Fin N, f i '' K i` of smooth images of
compact subsets `K i ⊆ U i` of open sets `U i ⊆ ℝ^d`.
-/

open Set Metric Bundle Manifold TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Homometry.R5.S

/-! ### Coordinate patches of the unit sphere of `ℝ^{d+1}` -/

section Patch

variable {d : ℕ}

/-- Insert a zero coordinate at position `j`. -/
def iota (j : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  ∑ i : Fin d, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single (j.succAbove i) (1 : ℝ))

theorem iota_apply_succAbove (j : Fin (d + 1)) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    iota j u (j.succAbove i) = u i := by
  simp [iota, Pi.single_apply, Finset.sum_apply]

theorem iota_apply_self (j : Fin (d + 1)) (u : EuclideanSpace ℝ (Fin d)) : iota j u j = 0 := by
  simp [iota, Finset.sum_apply, (Fin.succAbove_ne j _).symm]

/-- `±1`. -/
def sgn : Bool → ℝ
  | true => 1
  | false => -1

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

/-- The graph patch of the unit sphere over the hyperplane `x_j = 0`, on the side `sgn b`. -/
def patch (j : Fin (d + 1)) (b : Bool) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  iota j u + (sgn b * Real.sqrt (1 - ‖u‖ ^ 2)) • EuclideanSpace.single j (1 : ℝ)

theorem patch_apply_self (j : Fin (d + 1)) (b : Bool) (u : EuclideanSpace ℝ (Fin d)) :
    patch j b u j = sgn b * Real.sqrt (1 - ‖u‖ ^ 2) := by
  simp [patch, iota_apply_self]

theorem patch_apply_succAbove (j : Fin (d + 1)) (b : Bool) (u : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : patch j b u (j.succAbove i) = u i := by
  simp [patch, iota_apply_succAbove]

/-- The radius of the compact parameter balls. -/
def rho (d : ℕ) : ℝ := 1 - 1 / (2 * (d + 1))

theorem rho_lt_one (d : ℕ) : rho d < 1 := by
  unfold rho
  have : (0 : ℝ) < 1 / (2 * (d + 1)) := by positivity
  linarith

theorem rho_nonneg (d : ℕ) : 0 ≤ rho d := by
  unfold rho
  have h : (1 : ℝ) / (2 * (d + 1)) ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  linarith

theorem one_sub_le_rho_sq (d : ℕ) : 1 - 1 / ((d : ℝ) + 1) ≤ rho d ^ 2 := by
  unfold rho
  have hd : (0 : ℝ) < d + 1 := by positivity
  have e : (1 - 1 / (2 * ((d : ℝ) + 1))) ^ 2 =
      1 - 1 / ((d : ℝ) + 1) + (1 / (2 * ((d : ℝ) + 1))) ^ 2 := by
    field_simp
    ring
  rw [e]
  nlinarith [sq_nonneg (1 / (2 * ((d : ℝ) + 1)))]

theorem exists_patch (x : EuclideanSpace ℝ (Fin (d + 1))) (hx : ‖x‖ = 1) :
    ∃ (j : Fin (d + 1)) (b : Bool) (u : EuclideanSpace ℝ (Fin d)),
      ‖u‖ ≤ rho d ∧ patch j b u = x := by
  have hsum : ∑ k : Fin (d + 1), x k ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq x
    simp only [Real.norm_eq_abs, sq_abs, hx] at this
    linarith
  have hd : (0 : ℝ) < d + 1 := by positivity
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le
    (s := (Finset.univ : Finset (Fin (d + 1))))
    (f := fun _ => (1 / ((d : ℝ) + 1))) (g := fun k => x k ^ 2) Finset.univ_nonempty
    (by
      rw [hsum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [mul_one_div_cancel hd.ne'])
  set u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => x (j.succAbove i)) with hu
  have hu2 : ‖u‖ ^ 2 = 1 - x j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have := Fin.sum_univ_succAbove (fun k => x k ^ 2) j
    simp only [Real.norm_eq_abs, sq_abs, hu]
    linarith
  have hs : Real.sqrt (1 - ‖u‖ ^ 2) = |x j| := by
    rw [hu2, sub_sub_cancel, Real.sqrt_sq_eq_abs]
  refine ⟨j, decide (0 ≤ x j), u, ?_, ?_⟩
  · have hn : ‖u‖ ^ 2 ≤ rho d ^ 2 := by
      rw [hu2]
      have := one_sub_le_rho_sq d
      simp only at hj
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (rho_nonneg d)).1 hn
  · ext k
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
    · rw [patch_apply_self, hs]
      by_cases h0 : 0 ≤ x k
      · simp [sgn, h0, abs_of_nonneg h0]
      · simp [sgn, h0, abs_of_neg (not_le.1 h0)]
    · rw [patch_apply_succAbove]

theorem contDiffOn_patch (j : Fin (d + 1)) (b : Bool) :
    ContDiffOn ℝ ∞ (patch j b) (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have h1 : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin d) => 1 - ‖u‖ ^ 2) :=
    contDiff_const.sub (_root_.contDiff_norm_sq ℝ)
  have h2 : ContDiffOn ℝ ∞ (fun u : EuclideanSpace ℝ (Fin d) => Real.sqrt (1 - ‖u‖ ^ 2))
      (ball 0 1) :=
    h1.contDiffOn.sqrt (fun u hu => by
      have : ‖u‖ < 1 := by simpa using hu
      have : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
      linarith)
  exact (iota j).contDiff.contDiffOn.add ((contDiffOn_const.mul h2).smul contDiffOn_const)

theorem continuous_patch (j : Fin (d + 1)) (b : Bool) : Continuous (patch (d := d) j b) := by
  unfold patch
  have : Continuous fun u : EuclideanSpace ℝ (Fin d) => (sgn b * Real.sqrt (1 - ‖u‖ ^ 2)) := by
    fun_prop
  exact (iota j).continuous.add (this.smul continuous_const)

end Patch

/-! ### The generic lifted sphere -/

section Generic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] [CompactSpace M]

/-- A linear isometry from `ℝ^{d+1}` onto the tangent space at `p`. -/
def tangentIso {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (p : M) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace I p :=
  ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex
    (finCongr (show Module.finrank ℝ (TangentSpace I p) = d + 1 from hdim))).repr.symm

/-- The exponential chart of the radius-`r` geodesic sphere around `p`. -/
def sphereMap {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (p : M) (r : ℝ) (j : Fin (d + 1))
    (b : Bool) (u : EuclideanSpace ℝ (Fin d)) : M :=
  riemannianExp I M p (tangentIso I hdim p (r • patch j b u))

omit [IsRiemannianManifold I M] in
theorem contMDiff_exp_tangentIso {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (p : M) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) I ∞
      (fun v => riemannianExp I M p (tangentIso I hdim p v)) := by
  have hexp : ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
    have h := contMDiffOn_riemannianExp (I := I) (M := M) p
    rw [expDomain_eq_univ_of_compactSpace] at h
    exact contMDiffOn_univ.1 h
  exact hexp.comp
    (tangentIso I hdim p).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff

omit [IsRiemannianManifold I M] in
theorem contMDiffOn_sphereMap {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (p : M) (r : ℝ)
    (j : Fin (d + 1)) (b : Bool) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ∞ (sphereMap I hdim p r j b)
      (ball 0 1) := by
  have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞
      (fun u => r • patch j b u) (ball 0 1) :=
    ((contDiffOn_patch j b).const_smul r).contMDiffOn
  exact (contMDiff_exp_tangentIso I hdim p).comp_contMDiffOn h1

omit [IsRiemannianManifold I M] in
theorem continuous_sphereMap {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (p : M) (r : ℝ)
    (j : Fin (d + 1)) (b : Bool) : Continuous (sphereMap I hdim p r j b) :=
  (contMDiff_exp_tangentIso I hdim p).continuous.comp ((continuous_patch j b).const_smul r)

/-- Every point at distance `r > 0` from `p` lies in the image of one of the `2(d+1)` patches,
with a parameter in the compact ball of radius `rho d`. -/
theorem exists_sphereMap_eq {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) (p z : M) {r : ℝ}
    (hr : 0 < r) (hz : dist z p = r) :
    ∃ (j : Fin (d + 1)) (b : Bool) (u : EuclideanSpace ℝ (Fin d)),
      ‖u‖ ≤ rho d ∧ sphereMap I hdim p r j b u = z := by
  obtain ⟨v, hv, hn⟩ := exists_riemannianExp_eq_and_norm_eq_dist
    (expDomain_eq_univ_of_compactSpace (I := I) (M := M) p) z
  rw [dist_comm, hz] at hn
  set e := tangentIso I hdim p
  set x : EuclideanSpace ℝ (Fin (d + 1)) := r⁻¹ • e.symm v with hx
  have hx1 : ‖x‖ = 1 := by
    rw [hx, norm_smul, LinearIsometryEquiv.norm_map, hn, norm_inv, Real.norm_eq_abs,
      abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  obtain ⟨j, b, u, hu, hpu⟩ := exists_patch x hx1
  refine ⟨j, b, u, hu, ?_⟩
  have : r • patch j b u = e.symm v := by
    rw [hpu, hx, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [sphereMap, this, LinearIsometryEquiv.apply_symm_apply, hv]

omit [I.Boundaryless] [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] [CompactSpace M] in
/-- The lifted sphere, characterised pointwise. -/
theorem iInf_dist_eq_iff {ι : Type*} [Finite ι] (s : ι → M) {r : ℝ} (hr : 0 < r) (z : M) :
    (⨅ j, dist z (s j)) = r ↔ ∃ j₀, dist z (s j₀) = r ∧ ∀ j, r ≤ dist z (s j) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Real.iInf_of_isEmpty, IsEmpty.exists_iff, iff_false]
    exact hr.ne
  have hbdd : BddBelow (range fun j => dist z (s j)) := (finite_range _).bddBelow
  constructor
  · intro h
    obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := fun j => dist z (s j))
    refine ⟨j₀, hj₀.trans h, fun j => ?_⟩
    rw [← h]
    exact ciInf_le hbdd j
  · rintro ⟨j₀, hj₀, hj⟩
    apply le_antisymm
    · rw [← hj₀]; exact ciInf_le hbdd j₀
    · exact le_ciInf hj

/-- **Lifted-sphere parametrization (generic).** -/
theorem liftedSphereParam_generic {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    {ι : Type*} [Finite ι] (s : ι → M) {r : ℝ} (hr : 0 < r) :
    ∃ (N : ℕ) (U : Fin N → Set (EuclideanSpace ℝ (Fin d)))
      (f : Fin N → EuclideanSpace ℝ (Fin d) → M) (K : Fin N → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ∞ (f i) (U i)) ∧
      (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ U i) ∧
      {z : M | ⨅ j, dist z (s j) = r} = ⋃ i, f i '' K i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let J := ι × Fin (d + 1) × Bool
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let F : J → EuclideanSpace ℝ (Fin d) → M := fun i => sphereMap I hdim (s i.1) r i.2.1 i.2.2
  let T : ι → Set M := fun j₀ => {z | dist z (s j₀) = r ∧ ∀ j, r ≤ dist z (s j)}
  have hT : ∀ j₀, IsClosed (T j₀) := fun j₀ => by
    have e : T j₀ = {z | dist z (s j₀) = r} ∩ ⋂ j, {z | r ≤ dist z (s j)} := by
      ext z; simp [T]
    rw [e]
    exact (isClosed_eq (continuous_id.dist continuous_const) continuous_const).inter
      (isClosed_iInter fun j => isClosed_le continuous_const
        (continuous_id.dist continuous_const))
  let Kj : J → Set (EuclideanSpace ℝ (Fin d)) := fun i => closedBall 0 (rho d) ∩ F i ⁻¹' T i.1
  refine ⟨Fintype.card J, fun _ => ball 0 1, fun i => F (eJ.symm i), fun i => Kj (eJ.symm i),
    fun _ => isOpen_ball, fun i => contMDiffOn_sphereMap I hdim _ _ _ _, fun i => ?_,
    fun i u hu => ?_, ?_⟩
  · exact (isCompact_closedBall _ _).inter_right
      ((hT _).preimage (continuous_sphereMap I hdim _ _ _ _))
  · have := hu.1
    rw [mem_closedBall_zero_iff] at this
    rw [mem_ball_zero_iff]
    exact this.trans_lt (rho_lt_one d)
  · ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, iInf_dist_eq_iff s hr z]
    constructor
    · rintro ⟨j₀, hj₀, hj⟩
      obtain ⟨j, b, u, hu, hfu⟩ := exists_sphereMap_eq I hdim (s j₀) z hr hj₀
      refine ⟨eJ (j₀, j, b), u, ?_, ?_⟩
      · rw [Equiv.symm_apply_apply]
        refine ⟨mem_closedBall_zero_iff.2 hu, ?_⟩
        show F (j₀, j, b) u ∈ T j₀
        rw [show F (j₀, j, b) u = z from hfu]
        exact ⟨hj₀, hj⟩
      · rw [Equiv.symm_apply_apply]; exact hfu
    · rintro ⟨i, u, hu, rfl⟩
      exact ⟨_, hu.2⟩

/-- The form used downstream: orbit spheres of a finite subgroup of a group with the above
structure. -/
theorem liftedSphereParam_subgroup {d : ℕ} (hdim : Module.finrank ℝ E = d + 1) [Group M]
    (L : Subgroup M) [Finite L] (z₀ : M) {r : ℝ} (hr : 0 < r) :
    ∃ (N : ℕ) (U : Fin N → Set (EuclideanSpace ℝ (Fin d)))
      (f : Fin N → EuclideanSpace ℝ (Fin d) → M) (K : Fin N → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ∞ (f i) (U i)) ∧
      (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ U i) ∧
      {z : M | ⨅ h : L, dist z ((h : M) * z₀) = r} = ⋃ i, f i '' K i :=
  liftedSphereParam_generic I hdim (fun h : L => (h : M) * z₀) hr

/-- Specialization to dimension `16` (parameters in `ℝ¹⁵`). -/
theorem liftedSphereParam16 (hdim : Module.finrank ℝ E = 16) [Group M]
    (L : Subgroup M) [Finite L] (z₀ : M) {r : ℝ} (hr : 0 < r) :
    ∃ (N : ℕ) (U : Fin N → Set (EuclideanSpace ℝ (Fin 15)))
      (f : Fin N → EuclideanSpace ℝ (Fin 15) → M) (K : Fin N → Set (EuclideanSpace ℝ (Fin 15))),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 15)) I ∞ (f i) (U i)) ∧
      (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ U i) ∧
      {z : M | ⨅ h : L, dist z ((h : M) * z₀) = r} = ⋃ i, f i '' K i :=
  liftedSphereParam_subgroup I (d := 15) hdim L z₀ hr

end Generic

end Homometry.R5.S
