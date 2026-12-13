import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic

/-!
# Team C, stage 0: abstract tube-content calculus

Generic (any proper metric space `E`, Lebesgue-like measure `ν` finite on compacts, "content"
measure `μ`): the tube ratio `ν (cthickening t C) / (2 t)`, one-sided bounds `UpBd`/`LoBd`,
the hereditary good property `TubeGood`, and the abstract lemmas of report §3.3:
finite unions (tube-intersection sandwich), approximation by good sets plus a small bad part,
and good partitions with null overlaps.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Homometry.R5.C

section Generic

variable {E : Type*} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The tube ratio `ν (closed t-thickening of C) / (2 t)`, as a real number. -/
noncomputable def tubeRatio (ν : Measure E) (C : Set E) (t : ℝ) : ℝ :=
  (ν (cthickening t C)).toReal / (2 * t)

/-- Upper bound for the tube ratio as `t ↓ 0`. -/
def UpBd (ν : Measure E) (C : Set E) (c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), tubeRatio ν C t ≤ c + ε

/-- Lower bound for the tube ratio as `t ↓ 0`. -/
def LoBd (ν : Measure E) (C : Set E) (c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), c - ε ≤ tubeRatio ν C t

/-- The tube ratio converges to the (finite) content. -/
def TubeLim (ν μ : Measure E) (C : Set E) : Prop :=
  μ C < ∞ ∧ Tendsto (tubeRatio ν C) (𝓝[>] 0) (𝓝 (μ C).toReal)

/-- Hereditary version: every compact subset has the limit property. -/
def TubeGood (ν μ : Measure E) (S : Set E) : Prop :=
  ∀ C, C ⊆ S → IsCompact C → TubeLim ν μ C

/-- Hereditary two-sided `q`-quasi bounds. -/
def QGood (ν μ : Measure E) (q : ℝ) (T : Set E) : Prop :=
  ∀ S, S ⊆ T → IsCompact S →
    μ S < ∞ ∧ UpBd ν S (q * (μ S).toReal) ∧ LoBd ν S ((μ S).toReal / q)

variable {ν μ : Measure E} [IsFiniteMeasureOnCompacts ν]

theorem measure_cthickening_ne_top {C : Set E} (hC : IsCompact C) (t : ℝ) :
    ν (cthickening t C) ≠ ∞ :=
  hC.cthickening.measure_lt_top.ne

theorem tubeRatio_empty (t : ℝ) : tubeRatio ν (∅ : Set E) t = 0 := by
  simp [tubeRatio]

theorem tubeRatio_nonneg (C : Set E) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tubeRatio ν C t := by
  unfold tubeRatio; positivity

theorem tubeRatio_mono {C C' : Set E} (hC' : IsCompact C') (h : C ⊆ C') {t : ℝ} (ht : 0 < t) :
    tubeRatio ν C t ≤ tubeRatio ν C' t := by
  unfold tubeRatio
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact ENNReal.toReal_mono (measure_cthickening_ne_top hC' t)
    (measure_mono (cthickening_subset_of_subset t h))

theorem tubeRatio_union_le {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) {t : ℝ}
    (ht : 0 < t) : tubeRatio ν (A ∪ B) t ≤ tubeRatio ν A t + tubeRatio ν B t := by
  unfold tubeRatio
  rw [← add_div, cthickening_union]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← ENNReal.toReal_add (measure_cthickening_ne_top hA t) (measure_cthickening_ne_top hB t)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨measure_cthickening_ne_top hA t, measure_cthickening_ne_top hB t⟩) (measure_union_le _ _)

theorem tubeRatio_union_add_inter {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) (t : ℝ) :
    tubeRatio ν (A ∪ B) t + (ν (cthickening t A ∩ cthickening t B)).toReal / (2 * t) =
      tubeRatio ν A t + tubeRatio ν B t := by
  unfold tubeRatio
  rw [← add_div, ← add_div, cthickening_union]
  congr 1
  have hAB : ν (cthickening t A ∪ cthickening t B) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨measure_cthickening_ne_top hA t, measure_cthickening_ne_top hB t⟩) (measure_union_le _ _)
  have h := measure_union_add_inter (μ := ν) (cthickening t A)
    (isClosed_cthickening : IsClosed (cthickening t B)).measurableSet
  have h1 : ν (cthickening t A ∩ cthickening t B) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_cthickening_ne_top hA t) (measure_mono inter_subset_left)
  rw [← ENNReal.toReal_add hAB h1, ← ENNReal.toReal_add (measure_cthickening_ne_top hA t)
    (measure_cthickening_ne_top hB t), h]

theorem tubeRatio_union_of_disjoint {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) {t : ℝ}
    (h : Disjoint (cthickening t A) (cthickening t B)) :
    tubeRatio ν (A ∪ B) t = tubeRatio ν A t + tubeRatio ν B t := by
  unfold tubeRatio
  rw [← add_div, cthickening_union, measure_union h (isClosed_cthickening.measurableSet),
    ENNReal.toReal_add (measure_cthickening_ne_top hA t) (measure_cthickening_ne_top hB t)]

/-! ### One-sided bounds -/

theorem upBd_of_tendsto {C : Set E} {c : ℝ}
    (h : Tendsto (tubeRatio ν C) (𝓝[>] 0) (𝓝 c)) : UpBd ν C c := by
  intro ε hε
  exact (h.eventually (gt_mem_nhds (by linarith : c < c + ε))).mono fun _ h => h.le

theorem loBd_of_tendsto {C : Set E} {c : ℝ}
    (h : Tendsto (tubeRatio ν C) (𝓝[>] 0) (𝓝 c)) : LoBd ν C c := by
  intro ε hε
  exact (h.eventually (lt_mem_nhds (by linarith : c - ε < c))).mono fun _ h => h.le

theorem UpBd.mono_val {C : Set E} {c c' : ℝ} (h : UpBd ν C c) (hc : c ≤ c') : UpBd ν C c' :=
  fun ε hε => (h ε hε).mono fun _ ht => ht.trans (by linarith)

theorem LoBd.mono_val {C : Set E} {c c' : ℝ} (h : LoBd ν C c) (hc : c' ≤ c) : LoBd ν C c' :=
  fun ε hε => (h ε hε).mono fun _ ht => (by linarith : c' - ε ≤ c - ε).trans ht

theorem UpBd.mono_set {C C' : Set E} (hC' : IsCompact C') (hCC : C ⊆ C') {c : ℝ}
    (h : UpBd ν C' c) : UpBd ν C c := by
  intro ε hε
  filter_upwards [h ε hε, self_mem_nhdsWithin] with t ht ht0
  exact (tubeRatio_mono hC' hCC ht0).trans ht

theorem LoBd.mono_set {C C' : Set E} (hC' : IsCompact C') (hCC : C ⊆ C') {c : ℝ}
    (h : LoBd ν C c) : LoBd ν C' c := by
  intro ε hε
  filter_upwards [h ε hε, self_mem_nhdsWithin] with t ht ht0
  exact ht.trans (tubeRatio_mono hC' hCC ht0)

theorem upBd_empty : UpBd ν (∅ : Set E) 0 := by
  intro ε hε
  filter_upwards with t
  simp [tubeRatio_empty]; exact hε.le

theorem UpBd.union {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) {a b : ℝ}
    (ha : UpBd ν A a) (hb : UpBd ν B b) : UpBd ν (A ∪ B) (a + b) := by
  intro ε hε
  filter_upwards [ha (ε / 2) (by positivity), hb (ε / 2) (by positivity),
    self_mem_nhdsWithin] with t h1 h2 ht
  have := tubeRatio_union_le (ν := ν) hA hB ht
  linarith

theorem UpBd.biUnion {ι : Type*} (s : Finset ι) (P : ι → Set E) (c : ι → ℝ)
    (hP : ∀ i, IsCompact (P i)) (h : ∀ i ∈ s, UpBd ν (P i) (c i)) :
    UpBd ν (⋃ i ∈ s, P i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using upBd_empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact UpBd.union (hP a) (s.isCompact_biUnion fun i _ => hP i)
      (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Finite unions: the tube-intersection sandwich (report §3.3) -/

theorem inter_cthickening_subset {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) {t δ : ℝ}
    (ht : 0 ≤ t) (hδ : 2 * t ≤ δ) :
    cthickening t A ∩ cthickening t B ⊆ cthickening t (cthickening δ B ∩ A) := by
  rintro y ⟨hyA, hyB⟩
  rw [hA.cthickening_eq_biUnion_closedBall ht] at hyA
  rw [hB.cthickening_eq_biUnion_closedBall ht] at hyB
  simp only [mem_iUnion] at hyA hyB
  obtain ⟨a, ha, hya⟩ := hyA
  obtain ⟨b, hb, hyb⟩ := hyB
  rw [mem_closedBall] at hya hyb
  have hab : a ∈ cthickening δ B := by
    refine mem_cthickening_of_dist_le a b δ B hb ?_
    calc dist a b ≤ dist a y + dist y b := dist_triangle _ _ _
      _ ≤ t + t := by rw [dist_comm a y]; exact add_le_add hya hyb
      _ ≤ δ := by linarith
  exact mem_cthickening_of_dist_le y a t _ ⟨hab, ha⟩ hya

theorem tubeLim_union {A B : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (gA : TubeGood ν μ A) (gB : TubeGood ν μ B) : TubeLim ν μ (A ∪ B) := by
  obtain ⟨hfA, hlA⟩ := gA A subset_rfl hA
  obtain ⟨hfB, hlB⟩ := gB B subset_rfl hB
  have hAB : IsCompact (A ∩ B) := hA.inter_right hB.isClosed
  obtain ⟨hfI, hlI⟩ := gA (A ∩ B) inter_subset_left hAB
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, ∀ t, W t =
      (ν (cthickening t A ∩ cthickening t B)).toReal / (2 * t) := ⟨_, fun _ => rfl⟩
  have hW_ge : ∀ t : ℝ, 0 < t → tubeRatio ν (A ∩ B) t ≤ W t := by
    intro t ht
    rw [hW]
    unfold tubeRatio
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine ENNReal.toReal_mono ?_ (measure_mono ?_)
    · exact ne_top_of_le_ne_top (measure_cthickening_ne_top hA t) (measure_mono inter_subset_left)
    · exact subset_inter (cthickening_subset_of_subset t inter_subset_left)
        (cthickening_subset_of_subset t inter_subset_right)
  have hW_lo : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), (μ (A ∩ B)).toReal - ε ≤ W t := by
    intro ε hε
    filter_upwards [loBd_of_tendsto hlI ε hε, self_mem_nhdsWithin] with t h1 h2
    exact h1.trans (hW_ge t h2)
  have hW_up : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), W t ≤ (μ (A ∩ B)).toReal + ε := by
    intro ε hε
    haveI : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hfA⟩
    have hcont := tendsto_measure_cthickening_of_isCompact (μ := μ.restrict A) hB
    have e1 : ∀ r : ℝ, (μ.restrict A) (cthickening r B) = μ (cthickening r B ∩ A) :=
      fun r => Measure.restrict_apply isClosed_cthickening.measurableSet
    have e2 : (μ.restrict A) B = μ (A ∩ B) := by
      rw [Measure.restrict_apply hB.isClosed.measurableSet, inter_comm]
    have hcont' : Tendsto (fun r : ℝ => (μ (cthickening r B ∩ A)).toReal) (𝓝 0)
        (𝓝 (μ (A ∩ B)).toReal) := by
      have h1 := (ENNReal.tendsto_toReal (measure_ne_top (μ.restrict A) B)).comp hcont
      rw [e2] at h1
      refine h1.congr fun r => ?_
      simp only [Function.comp_apply, e1]
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0,
        (μ (cthickening δ B ∩ A)).toReal ≤ (μ (A ∩ B)).toReal + ε / 2 := by
      have := hcont'.eventually (gt_mem_nhds
        (by linarith : (μ (A ∩ B)).toReal < (μ (A ∩ B)).toReal + ε / 2))
      obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 this
      refine ⟨η / 2, by positivity, (h ?_).le⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have hCδ : IsCompact (cthickening δ B ∩ A) := hA.inter_left isClosed_cthickening
    obtain ⟨-, hl⟩ := gA _ inter_subset_right hCδ
    filter_upwards [hl.eventually (gt_mem_nhds (by linarith :
      (μ (cthickening δ B ∩ A)).toReal < (μ (cthickening δ B ∩ A)).toReal + ε / 2)),
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < δ / 2)] with t h1 h2
    have h3 : W t ≤ tubeRatio ν (cthickening δ B ∩ A) t := by
      rw [hW]
      unfold tubeRatio
      apply div_le_div_of_nonneg_right _ (by linarith [h2.1])
      exact ENNReal.toReal_mono (measure_cthickening_ne_top hCδ t) (measure_mono
        (inter_cthickening_subset hA hB h2.1.le (by linarith [h2.2])))
    linarith
  have hWT : Tendsto W (𝓝[>] 0) (𝓝 (μ (A ∩ B)).toReal) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hW_lo (ε / 2) (by positivity), hW_up (ε / 2) (by positivity)] with t h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hfin : μ (A ∪ B) < ∞ :=
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hfA, hfB⟩)
  refine ⟨hfin, ?_⟩
  have hval : (μ (A ∪ B)).toReal = (μ A).toReal + (μ B).toReal - (μ (A ∩ B)).toReal := by
    have h := measure_union_add_inter (μ := μ) A hB.isClosed.measurableSet
    have hI : μ (A ∩ B) ≠ ∞ := ne_top_of_le_ne_top hfA.ne (measure_mono inter_subset_left)
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add hfin.ne hI, ENNReal.toReal_add hfA.ne hfB.ne] at this
    linarith
  rw [hval]
  refine ((hlA.add hlB).sub hWT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := tubeRatio_union_add_inter (ν := ν) hA hB t
  rw [hW]
  linarith

theorem tubeGood_union {A B : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (gA : TubeGood ν μ A) (gB : TubeGood ν μ B) : TubeGood ν μ (A ∪ B) := by
  intro C hC hCc
  have e : C = (C ∩ A) ∪ (C ∩ B) := by
    ext x
    constructor
    · intro hx
      rcases hC hx with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have := tubeLim_union (hCc.inter_right hA.isClosed) (hCc.inter_right hB.isClosed)
    (fun S hS hSc => gA S (hS.trans inter_subset_right) hSc)
    (fun S hS hSc => gB S (hS.trans inter_subset_right) hSc)
  rwa [← e] at this

theorem tubeGood_empty : TubeGood ν μ (∅ : Set E) := by
  intro C hC _
  have : C = ∅ := subset_empty_iff.1 hC
  subst this
  refine ⟨by simp, ?_⟩
  simp only [measure_empty, ENNReal.toReal_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards with t
  simp [tubeRatio_empty]

theorem tubeGood_biUnion {ι : Type*} (s : Finset ι) (P : ι → Set E) (hP : ∀ i, IsCompact (P i))
    (g : ∀ i, TubeGood ν μ (P i)) : TubeGood ν μ (⋃ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tubeGood_empty (ν := ν) (μ := μ))
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact tubeGood_union (hP a) (s.isCompact_biUnion fun i _ => hP i) (g a) ih

/-! ### Approximation by good sets plus a small bad part -/

theorem tubeLim_of_approx {S : Set E} (hS : IsCompact S)
    (h : ∀ ε > 0, ∃ A B : Set E, IsCompact A ∧ IsCompact B ∧ S ⊆ A ∪ B ∧ TubeGood ν μ A ∧
      UpBd ν B ε ∧ μ B ≤ ENNReal.ofReal ε) : TubeLim ν μ S := by
  have hfinS : μ S < ∞ := by
    obtain ⟨A, B, hA, hB, hSAB, gA, -, hBμ⟩ := h 1 one_pos
    obtain ⟨hfSA, -⟩ := gA (S ∩ A) inter_subset_right (hS.inter_right hA.isClosed)
    have hsub : S ⊆ (S ∩ A) ∪ B := by
      intro x hx
      rcases hSAB hx with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    exact (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨hfSA, hBμ.trans_lt ENNReal.ofReal_lt_top⟩))
  refine ⟨hfinS, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, B, hA, hB, hSAB, gA, hBu, hBμ⟩ := h (ε / 3) (by positivity)
  have hSA : IsCompact (S ∩ A) := hS.inter_right hA.isClosed
  obtain ⟨hfSA, hlSA⟩ := gA (S ∩ A) inter_subset_right hSA
  have hsub : S ⊆ (S ∩ A) ∪ B := by
    intro x hx
    rcases hSAB hx with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have hfinB : μ B ≠ ∞ := (hBμ.trans_lt ENNReal.ofReal_lt_top).ne
  have hmuB : (μ B).toReal ≤ ε / 3 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBμ
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hμS_le : (μ S).toReal ≤ (μ (S ∩ A)).toReal + (μ B).toReal := by
    rw [← ENNReal.toReal_add hfSA.ne hfinB]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfSA.ne, hfinB⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
  have hμSA_le : (μ (S ∩ A)).toReal ≤ (μ S).toReal :=
    ENNReal.toReal_mono hfinS.ne (measure_mono inter_subset_left)
  have hup : UpBd ν S ((μ (S ∩ A)).toReal + ε / 3) :=
    UpBd.mono_set (hSA.union hB) hsub
      (UpBd.union hSA hB (upBd_of_tendsto hlSA) hBu)
  have hlo : LoBd ν S (μ (S ∩ A)).toReal :=
    LoBd.mono_set hS inter_subset_left (loBd_of_tendsto hlSA)
  filter_upwards [hup (ε / 3) (by positivity), hlo (ε / 3) (by positivity)] with t h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem tubeGood_of_approx {T : Set E}
    (h : ∀ ε > 0, ∃ A B : Set E, IsCompact A ∧ IsCompact B ∧ T ⊆ A ∪ B ∧ TubeGood ν μ A ∧
      UpBd ν B ε ∧ μ B ≤ ENNReal.ofReal ε) : TubeGood ν μ T := by
  intro C hC hCc
  refine tubeLim_of_approx hCc fun ε hε => ?_
  obtain ⟨A, B, hA, hB, hTAB, gA, hBu, hBμ⟩ := h ε hε
  exact ⟨A, B, hA, hB, hC.trans hTAB, gA, hBu, hBμ⟩


/-- `tubeGood_biUnion` with hypotheses only for indices in the finset. -/
theorem tubeGood_biUnion' {ι : Type*} (s : Finset ι) (P : ι → Set E)
    (hP : ∀ i ∈ s, IsCompact (P i)) (g : ∀ i ∈ s, TubeGood ν μ (P i)) :
    TubeGood ν μ (⋃ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tubeGood_empty (ν := ν) (μ := μ))
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact tubeGood_union (hP a (Finset.mem_insert_self _ _))
      (s.isCompact_biUnion fun i hi => hP i (Finset.mem_insert_of_mem hi))
      (g a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
        (fun i hi => g i (Finset.mem_insert_of_mem hi)))
end Generic

end Homometry.R5.C
