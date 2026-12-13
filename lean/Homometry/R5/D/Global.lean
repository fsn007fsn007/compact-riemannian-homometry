import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Homometry.R5.D.Local

/-!
# Team D, step 3b: the global localization squeeze (REPORT §2.3)

For a compact `E` in a compact metric space `M` which, near each of its points and for every chart
ratio `r > 1`, has a chart `φ` in which the Euclidean tube limit holds for all compact pieces,
we prove

`μHE[n](E_t) / (2t) → μHE[m](E)` as `t ↓ 0`,   and   `μHE[m](E) < ∞`.

The proof is the partition argument of REPORT §2.3: pieces `C_i = E ∩ closedBall \ ⋃_{j<i} ball`
with null boundary for the upper bound, and inner-regular compact `D_i ⊆ F_i` (disjoint pieces) for
the lower bound; `r ↓ 1` at the end.
-/

open Function Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace Homometry.R5.D

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

theorem exists_null_sphere (μ : Measure M) [SFinite μ] (x : M) {a b : ℝ} (hab : a < b) :
    ∃ ρ ∈ Ioo a b, μ (sphere x ρ) = 0 := by
  by_contra h
  push Not at h
  have hc : {ρ : ℝ | 0 < μ (sphere x ρ)}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun ρ => isClosed_sphere.measurableSet)
      (fun ρ ρ' hne => by
        rw [Function.onFun, disjoint_left]
        intro y hy hy'
        exact hne (hy.symm.trans hy'))
  have : Ioo a b ⊆ {ρ : ℝ | 0 < μ (sphere x ρ)} := fun ρ hρ => pos_iff_ne_zero.2 (h ρ hρ)
  have h3 := Cardinal.le_aleph0_iff_set_countable.2 (hc.mono this)
  rw [Cardinal.mk_Ioo_real hab] at h3
  exact absurd h3 (not_le.2 Cardinal.aleph0_lt_continuum)

/-- Local hypotheses on a set `E`: at each point, for each ratio `r > 1`, a chart of ratio `r` in
which the Euclidean tube limit and finiteness hold for every compact piece of `E` in the chart. -/
def LocalTubeData (n m : ℕ) (E : Set M) : Prop :=
  ∀ x ∈ E, ∀ r : ℝ≥0, 1 < r → ∃ (U : Set M) (φ : M → EuclideanSpace ℝ (Fin n))
      (g : EuclideanSpace ℝ (Fin n) → M), IsChart r U φ g ∧ x ∈ U ∧
      ∀ C : Set M, IsCompact C → C ⊆ E → C ⊆ U → EucLimit n m (φ '' C) ∧ μHE[m] (φ '' C) ≠ ∞

theorem ehm_le_of_chart {n m : ℕ} {r : ℝ≥0} {U : Set M} {φ : M → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → M} (hch : IsChart r U φ g) {C : Set M} (hCU : C ⊆ U) :
    μHE[m] C ≤ (r : ℝ≥0∞) ^ m * μHE[m] (φ '' C) := by
  have := ehm_image_le (hch.glip.mono (image_mono hCU)) m
  rwa [hch.left.image_image' hCU] at this

theorem eps_split (N : ℕ) (hN : N ≠ 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ε' : ℝ≥0∞, ε' ≠ 0 ∧ (N : ℝ≥0∞) * ε' + N * ε' ≤ ε := by
  have h2N0 : (2 : ℝ≥0∞) * N ≠ 0 := by simpa using hN
  have h2Nt : (2 : ℝ≥0∞) * N ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top N)
  refine ⟨ε / (2 * N), (ENNReal.div_pos_iff.2 ⟨hε, h2Nt⟩).ne', ?_⟩
  calc (N : ℝ≥0∞) * (ε / (2 * N)) + N * (ε / (2 * N)) = (2 * N) * (ε / (2 * N)) := by ring
    _ = ε := ENNReal.mul_div_cancel h2N0 h2Nt
    _ ≤ ε := le_rfl

theorem tube_subset_iUnion {ι : Type*} [Fintype ι] {E : Set M} (hE : IsCompact E) {C : ι → Set M}
    (hEC : E ⊆ ⋃ i, C i) {t : ℝ} (ht : 0 ≤ t) :
    cthickening t E ⊆ ⋃ i, cthickening t (C i) := by
  intro y hy
  rw [hE.cthickening_eq_biUnion_closedBall ht] at hy
  simp only [mem_iUnion, mem_closedBall, exists_prop] at hy
  obtain ⟨z, hz, hyz⟩ := hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hEC hz)
  exact mem_iUnion.2 ⟨i, mem_cthickening_of_dist_le y z t _ hi hyz⟩

theorem tubeQ_le_sum {n : ℕ} {ι : Type*} [Fintype ι] {E : Set M} (hE : IsCompact E)
    {C : ι → Set M} (hEC : E ⊆ ⋃ i, C i) {t : ℝ} (ht : 0 < t) :
    tubeQ n E t ≤ ∑ i, tubeQ n (C i) t := by
  unfold tubeQ
  calc μHE[n] (cthickening t E) / ENNReal.ofReal (2 * t)
      ≤ (∑ i, μHE[n] (cthickening t (C i))) / ENNReal.ofReal (2 * t) := by
        gcongr
        exact (measure_mono (tube_subset_iUnion hE hEC ht.le)).trans
          (measure_iUnion_fintype_le _ _)
    _ = ∑ i, μHE[n] (cthickening t (C i)) / ENNReal.ofReal (2 * t) := by
        simp only [div_eq_mul_inv, Finset.sum_mul]

theorem sum_tubeQ_le {n : ℕ} {ι : Type*} [Fintype ι] {E : Set M} {D : ι → Set M}
    (hDE : ∀ i, D i ⊆ E) {t : ℝ} 
    (hdisj : Pairwise (Disjoint on fun i => cthickening t (D i))) :
    ∑ i, tubeQ n (D i) t ≤ tubeQ n E t := by
  unfold tubeQ
  have h1 : ∑ i, μHE[n] (cthickening t (D i)) ≤ μHE[n] (cthickening t E) := by
    calc ∑ i, μHE[n] (cthickening t (D i)) = μHE[n] (⋃ i, cthickening t (D i)) := by
          rw [measure_iUnion hdisj (fun i => isClosed_cthickening.measurableSet), tsum_fintype]
      _ ≤ _ := measure_mono (iUnion_subset fun i => cthickening_subset_of_subset t (hDE i))
  calc ∑ i, μHE[n] (cthickening t (D i)) / ENNReal.ofReal (2 * t)
      = (∑ i, μHE[n] (cthickening t (D i))) / ENNReal.ofReal (2 * t) := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := by gcongr

/-- The finite partition of `E` into small pieces inside charts (REPORT §2.3). -/
theorem exists_partition {n m : ℕ} {E : Set M} (hE : IsCompact E) (hne : E.Nonempty)
    (hloc : LocalTubeData n m E) {r : ℝ≥0} (hr : 1 < r) :
    ∃ (N : ℕ) (_ : N ≠ 0) (F C U : Fin N → Set M) (φ : Fin N → M → EuclideanSpace ℝ (Fin n))
      (g : Fin N → EuclideanSpace ℝ (Fin n) → M),
      (∀ i, IsChart r (U i) (φ i) (g i)) ∧
      (∀ i, ∀ D : Set M, IsCompact D → D ⊆ E → D ⊆ U i →
        EucLimit n m (φ i '' D) ∧ μHE[m] (φ i '' D) ≠ ∞) ∧
      (∀ i, IsCompact (C i)) ∧ (∀ i, C i ⊆ E) ∧ (∀ i, C i ⊆ U i) ∧
      (∀ i, MeasurableSet (F i)) ∧ (∀ i, F i ⊆ C i) ∧
      Pairwise (Disjoint on F) ∧ E = ⋃ i, F i ∧ (∀ i, μHE[m] (C i) ≤ μHE[m] (F i)) := by
  classical
  have hch' := fun x (hx : x ∈ E) => hloc x hx r hr
  choose! U φ g hch hxU hD using hch'
  have hrad : ∀ x ∈ E, ∃ b ρ : ℝ, 0 < ρ ∧ ρ ≤ b ∧ closedBall x b ⊆ U x ∧
      μHE[m] (E ∩ sphere x ρ) = 0 := by
    intro x hx
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 (hch x hx).isOpen x (hxU x hx)
    have hbpos : 0 < e / 2 := half_pos he
    have hcb : closedBall x (e / 2) ⊆ U x := (closedBall_subset_ball (half_lt_self he)).trans hball
    have hcpt : IsCompact (E ∩ closedBall x (e / 2)) := hE.inter_right isClosed_closedBall
    have hfin : μHE[m] (E ∩ closedBall x (e / 2)) ≠ ∞ := by
      have hsub : E ∩ closedBall x (e / 2) ⊆ U x := inter_subset_right.trans hcb
      exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
          (hD x hx _ hcpt inter_subset_left hsub).2) (ehm_le_of_chart (hch x hx) hsub)
    haveI : IsFiniteMeasure (μHE[m].restrict (E ∩ closedBall x (e / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hfin⟩
    obtain ⟨ρ, hρ, hρ0⟩ := exists_null_sphere (μHE[m].restrict (E ∩ closedBall x (e / 2))) x
      (half_lt_self hbpos)
    refine ⟨e / 2, ρ, lt_trans (half_pos hbpos) hρ.1, hρ.2.le, hcb, ?_⟩
    rw [Measure.restrict_apply isClosed_sphere.measurableSet] at hρ0
    have hsub : E ∩ sphere x ρ ⊆ sphere x ρ ∩ (E ∩ closedBall x (e / 2)) := by
      intro y hy
      have hd : dist y x = ρ := hy.2
      exact ⟨hy.2, hy.1, by rw [mem_closedBall, hd]; exact hρ.2.le⟩
    exact measure_mono_null hsub hρ0
  choose! b ρ hρpos hρb hcb hnull using hrad
  obtain ⟨t, ht⟩ := hE.elim_nhds_subcover' (fun x _ => ball x (ρ x))
    (fun x hx => ball_mem_nhds x (hρpos x hx))
  set N := t.card with hNdef
  set e : t ≃ Fin N := t.equivFin with he
  have hN : N ≠ 0 := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨x, hxt, _⟩ : ∃ x ∈ t, y ∈ ball (x : M) (ρ x) := by simpa [mem_iUnion] using ht hy
    exact (Finset.card_pos.2 ⟨x, hxt⟩).ne'
  let c : Fin N → M := fun i => (((e.symm i : t) : E) : M)
  have hcE : ∀ i, c i ∈ E := fun i => ((e.symm i : t) : E).2
  let F : Fin N → Set M := fun i =>
    E ∩ ball (c i) (ρ (c i)) ∩ ⋂ j, ⋂ (_ : j < i), (ball (c j) (ρ (c j)))ᶜ
  let C : Fin N → Set M := fun i =>
    E ∩ closedBall (c i) (ρ (c i)) ∩ ⋂ j, ⋂ (_ : j < i), (ball (c j) (ρ (c j)))ᶜ
  have hFE : ∀ i, F i ⊆ E := fun i => inter_subset_left.trans inter_subset_left
  have hCE : ∀ i, C i ⊆ E := fun i => inter_subset_left.trans inter_subset_left
  have hFC : ∀ i, F i ⊆ C i := fun i =>
    inter_subset_inter_left _ (inter_subset_inter_right _ ball_subset_closedBall)
  have hCU : ∀ i, C i ⊆ U (c i) := fun i =>
    (inter_subset_left.trans inter_subset_right).trans
      ((closedBall_subset_closedBall (hρb _ (hcE i))).trans (hcb _ (hcE i)))
  have hCc : ∀ i, IsCompact (C i) := fun i =>
    (hE.inter_right isClosed_closedBall).inter_right
      (isClosed_iInter fun j => isClosed_iInter fun _ => isOpen_ball.isClosed_compl)
  have hFm : ∀ i, MeasurableSet (F i) := fun i =>
    (hE.isClosed.measurableSet.inter measurableSet_ball).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_ball.compl)
  have hlt : ∀ i j, i < j → Disjoint (F i) (F j) := by
    intro i j hij
    rw [disjoint_left]
    intro y hyi hyj
    have h1 : y ∈ ball (c i) (ρ (c i)) := hyi.1.2
    have h2 := mem_iInter.1 (mem_iInter.1 hyj.2 i) hij
    exact h2 h1
  have hdisj : Pairwise (Disjoint on F) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  have hcover : E ⊆ ⋃ i, F i := by
    intro y hy
    obtain ⟨x, hxt, hyx⟩ : ∃ x : E, x ∈ t ∧ y ∈ ball (x : M) (ρ x) := by
      simpa [mem_iUnion] using ht hy
    have hc0 : c (e ⟨x, hxt⟩) = x := by simp [c]
    have hS : {i : Fin N | y ∈ ball (c i) (ρ (c i))}.Nonempty :=
      ⟨e ⟨x, hxt⟩, by simp only [mem_setOf_eq]; rw [hc0]; exact hyx⟩
    obtain ⟨a, haS, hamin⟩ := (wellFounded_lt (α := Fin N)).has_min _ hS
    refine mem_iUnion.2 ⟨a, ⟨hy, haS⟩, ?_⟩
    simp only [mem_iInter, mem_compl_iff]
    intro j hj hjy
    exact hamin j hjy hj
  have hEF : E = ⋃ i, F i := subset_antisymm hcover (iUnion_subset hFE)
  have hCF : ∀ i, μHE[m] (C i) ≤ μHE[m] (F i) := by
    intro i
    have hsub : C i ⊆ F i ∪ (E ∩ sphere (c i) (ρ (c i))) := by
      intro y hy
      have hyE : y ∈ E := hy.1.1
      have hyc : dist y (c i) ≤ ρ (c i) := hy.1.2
      rcases hyc.lt_or_eq with h | h
      · exact Or.inl ⟨⟨hyE, h⟩, hy.2⟩
      · exact Or.inr ⟨hyE, h⟩
    calc μHE[m] (C i) ≤ μHE[m] (F i ∪ (E ∩ sphere (c i) (ρ (c i)))) := measure_mono hsub
      _ ≤ μHE[m] (F i) + μHE[m] (E ∩ sphere (c i) (ρ (c i))) := measure_union_le _ _
      _ = μHE[m] (F i) := by rw [hnull _ (hcE i), add_zero]
  exact ⟨N, hN, F, C, fun i => U (c i), fun i => φ (c i), fun i => g (c i),
    fun i => hch _ (hcE i), fun i D hD1 hD2 hD3 => hD _ (hcE i) D hD1 hD2 hD3, hCc, hCE, hCU, hFm,
    hFC, hdisj, hEF, hCF⟩


theorem exists_r_mul_lt {k : ℕ} {a c : ℝ≥0∞} (ha : a ≠ ∞) (hac : a < c) :
    ∃ r : ℝ≥0, 1 < r ∧ (r : ℝ≥0∞) ^ k * a < c := by
  have h1 : Tendsto (fun r : ℝ≥0 => (r : ℝ≥0∞) ^ k) (𝓝 1) (𝓝 1) := by
    have := (ENNReal.continuous_coe.comp (continuous_pow k)).tendsto (1 : ℝ≥0)
    simp only [Function.comp_def, ENNReal.coe_pow, one_pow, ENNReal.coe_one] at this
    exact this
  have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr ha)
  rw [one_mul] at h2
  have h3 : ∀ᶠ r : ℝ≥0 in 𝓝[>] (1 : ℝ≥0), (r : ℝ≥0∞) ^ k * a < c :=
    (h2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hac)
  obtain ⟨r, hr1, hr2⟩ := (h3.and self_mem_nhdsWithin).exists
  exact ⟨r, hr2, hr1⟩

/-- Two-sided bounds with distortion `r` (REPORT §2.3 (4)), for every `r > 1`. -/
theorem global_bounds [CompactSpace M] {n m : ℕ} {E : Set M} (hE : IsCompact E) (hne : E.Nonempty)
    (hloc : LocalTubeData n m E) {r : ℝ≥0} (hr : 1 < r) :
    μHE[m] E ≠ ∞ ∧
    (∀ ε : ℝ≥0∞, ε ≠ 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      tubeQ n E t ≤ (r : ℝ≥0∞) ^ (n + 1 + m) * μHE[m] E + ε) ∧
    (∀ ε : ℝ≥0∞, ε ≠ 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      μHE[m] E ≤ (r : ℝ≥0∞) ^ (n + 1 + m) * tubeQ n E t + ε) := by
  obtain ⟨N, hN, F, C, U, φ, g, hch, hD, hCc, hCE, hCU, hFm, hFC, hdisj, hEF, hCF⟩ :=
    exists_partition hE hne hloc hr
  have hr1 : 1 ≤ r := hr.le
  have hKt : (r : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hμE : μHE[m] E = ∑ i, μHE[m] (F i) := by
    conv_lhs => rw [hEF]
    rw [measure_iUnion hdisj hFm, tsum_fintype]
  have hCfin : ∀ i, μHE[m] (C i) ≠ ∞ := fun i =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hKt)
      (hD i (C i) (hCc i) (hCE i) (hCU i)).2) (ehm_le_of_chart (hch i) (hCU i))
  have hfinE : μHE[m] E ≠ ∞ := by
    rw [hμE]
    exact ENNReal.sum_ne_top.2 fun i _ =>
      ne_top_of_le_ne_top (hCfin i) (measure_mono (hFC i))
  have hEC : E ⊆ ⋃ i, C i := hEF.subset.trans (iUnion_mono hFC)
  have hNε : ∀ ε' : ℝ≥0∞, ∑ _i : Fin N, ε' = N * ε' := by
    intro ε'; simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hfinE, ?_, ?_⟩
  · intro ε hε
    obtain ⟨ε', hε', hsum⟩ := eps_split N hN hε
    have h1 : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        tubeQ n (C i) t ≤ (r : ℝ≥0∞) ^ (n + 1 + m) * μHE[m] (C i) + ε' := fun i =>
      local_upper hr1 (hch i) (hCc i) (hCU i) (hD i (C i) (hCc i) (hCE i) (hCU i)).1 hε'
    filter_upwards [eventually_all.2 h1, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    calc tubeQ n E t ≤ ∑ i, tubeQ n (C i) t := tubeQ_le_sum hE hEC ht0'
      _ ≤ ∑ i, ((r : ℝ≥0∞) ^ (n + 1 + m) * μHE[m] (C i) + ε') :=
          Finset.sum_le_sum fun i _ => ht i
      _ = (r : ℝ≥0∞) ^ (n + 1 + m) * ∑ i, μHE[m] (C i) + N * ε' := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hNε]
      _ ≤ (r : ℝ≥0∞) ^ (n + 1 + m) * μHE[m] E + ε := by
          rw [hμE]
          exact add_le_add (mul_le_mul_right (Finset.sum_le_sum fun i _ => hCF i) _)
            (le_self_add.trans hsum)
  · intro ε hε
    obtain ⟨ε', hε', hsum⟩ := eps_split N hN hε
    haveI : IsFiniteMeasure (μHE[m].restrict E) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hfinE⟩
    have hD' : ∀ i, ∃ D, D ⊆ F i ∧ IsCompact D ∧ μHE[m] (F i) < μHE[m] D + ε' := by
      intro i
      have hFE : F i ⊆ E := (hFC i).trans (hCE i)
      obtain ⟨D, hDF, hDc, hlt⟩ := (hFm i).exists_isCompact_lt_add (μ := μHE[m].restrict E)
        (by
          rw [Measure.restrict_eq_self _ hFE]
          exact ne_top_of_le_ne_top (hCfin i) (measure_mono (hFC i))) hε'
      refine ⟨D, hDF, hDc, ?_⟩
      rwa [Measure.restrict_eq_self _ hFE, Measure.restrict_eq_self _ (hDF.trans hFE)] at hlt
    choose D hDF hDc hDlt using hD'
    have hDU : ∀ i, D i ⊆ U i := fun i => (hDF i).trans ((hFC i).trans (hCU i))
    have hDE : ∀ i, D i ⊆ E := fun i => (hDF i).trans ((hFC i).trans (hCE i))
    have hsep : ∀ᶠ t in 𝓝[>] (0 : ℝ), Pairwise (Disjoint on fun i => cthickening t (D i)) := by
      have key : ∀ i j, ∀ᶠ t in 𝓝[>] (0 : ℝ),
          i ≠ j → Disjoint (cthickening t (D i)) (cthickening t (D j)) := by
        intro i j
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ h => absurd hij h
        · obtain ⟨δ, hδ, hd⟩ :=
            (Disjoint.mono (hDF i) (hDF j) (hdisj hij)).exists_cthickenings (hDc i)
              (hDc j).isClosed
          filter_upwards [Ioo_mem_nhdsGT hδ] with t ht _
          exact hd.mono (cthickening_mono ht.2.le _) (cthickening_mono ht.2.le _)
      filter_upwards [eventually_all.2 fun i => eventually_all.2 (key i)] with t ht i j hij
      exact ht i j hij
    have h1 : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        μHE[m] (D i) ≤ (r : ℝ≥0∞) ^ (n + 1 + m) * tubeQ n (D i) t + ε' := fun i =>
      local_lower hr1 (hch i) (hDc i) (hDU i) (hD i (D i) (hDc i) (hDE i) (hDU i)).1
        (hD i (D i) (hDc i) (hDE i) (hDU i)).2 hε'
    filter_upwards [eventually_all.2 h1, hsep] with t ht hsepD
    have hsumQ := sum_tubeQ_le (n := n) (E := E) hDE hsepD
    calc μHE[m] E = ∑ i, μHE[m] (F i) := hμE
      _ ≤ ∑ i, (μHE[m] (D i) + ε') := Finset.sum_le_sum fun i _ => (hDlt i).le
      _ ≤ ∑ i, (((r : ℝ≥0∞) ^ (n + 1 + m) * tubeQ n (D i) t + ε') + ε') :=
          Finset.sum_le_sum fun i _ => add_le_add_left (ht i) _ |>.trans_eq' rfl
      _ = (r : ℝ≥0∞) ^ (n + 1 + m) * ∑ i, tubeQ n (D i) t + (N * ε' + N * ε') := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hNε]
          ring
      _ ≤ (r : ℝ≥0∞) ^ (n + 1 + m) * tubeQ n E t + ε :=
          add_le_add (mul_le_mul_right hsumQ _) hsum

/-- **The localized tube limit.** -/
theorem tube_limit [CompactSpace M] {n m : ℕ} {E : Set M} (hE : IsCompact E) (hne : E.Nonempty)
    (hloc : LocalTubeData n m E) :
    μHE[m] E ≠ ∞ ∧ Tendsto (fun t => tubeQ n E t) (𝓝[>] 0) (𝓝 (μHE[m] E)) := by
  obtain ⟨hfin, -, -⟩ := global_bounds hE hne hloc (r := 2) (by norm_num)
  refine ⟨hfin, ?_⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨r, hr, hra⟩ := exists_r_mul_lt (k := n + 1 + m) (ne_top_of_lt ha) ha
    obtain ⟨c1, hc1a, hc1l⟩ := exists_between hra
    obtain ⟨-, -, hlow⟩ := global_bounds hE hne hloc hr
    have hr0 : (0 : ℝ≥0) < r := lt_trans one_pos hr
    have hK0 : (r : ℝ≥0∞) ^ (n + 1 + m) ≠ 0 := pow_ne_zero _ (by simpa using hr0.ne')
    have hKt : (r : ℝ≥0∞) ^ (n + 1 + m) ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    have hε : c1 - (r : ℝ≥0∞) ^ (n + 1 + m) * a ≠ 0 := (tsub_pos_of_lt hc1a).ne'
    have hεt : c1 - (r : ℝ≥0∞) ^ (n + 1 + m) * a ≠ ∞ :=
      ne_top_of_le_ne_top (ne_top_of_lt hc1l) tsub_le_self
    filter_upwards [hlow _ hε] with t ht
    have hlt : (r : ℝ≥0∞) ^ (n + 1 + m) * a + (c1 - (r : ℝ≥0∞) ^ (n + 1 + m) * a) <
        μHE[m] E := by
      rw [add_tsub_cancel_of_le hc1a.le]; exact hc1l
    have h2 := (ENNReal.add_lt_add_iff_right hεt).1 (hlt.trans_le ht)
    exact (ENNReal.mul_lt_mul_iff_right hK0 hKt).1 h2
  · intro a ha
    obtain ⟨r, hr, hra⟩ := exists_r_mul_lt (k := n + 1 + m) hfin ha
    obtain ⟨c1, hc1a, hc1l⟩ := exists_between hra
    obtain ⟨-, hup, -⟩ := global_bounds hE hne hloc hr
    have hε : c1 - (r : ℝ≥0∞) ^ (n + 1 + m) * μHE[m] E ≠ 0 := (tsub_pos_of_lt hc1a).ne'
    filter_upwards [hup _ hε] with t ht
    refine ht.trans_lt ?_
    rw [add_tsub_cancel_of_le hc1a.le]; exact hc1l

end Homometry.R5.D
