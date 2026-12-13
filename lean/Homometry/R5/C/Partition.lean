import Homometry.R5.C.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Team C, stage 0b: good partitions with null overlaps (lower bound by separated inner pieces)
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Homometry.R5.C

section Generic

variable {E : Type*} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
variable {ν μ : Measure E} [IsFiniteMeasureOnCompacts ν]

/-- Adding a piece with null overlap to a set with a lower bound: separated inner approximation. -/
theorem loBd_union_of_null_inter {P Q : Set E} {q a : ℝ} (hq : 0 < q)
    (hP : IsCompact P) (hQ : IsCompact Q) (hPQ : μ (Q ∩ P) = 0) (hμQ : μ Q < ∞)
    (ha : LoBd ν P a)
    (hQ' : ∀ Q', Q' ⊆ Q → IsCompact Q' → LoBd ν Q' ((μ Q').toReal / q)) :
    LoBd ν (P ∪ Q) (a + (μ Q).toReal / q) := by
  intro ε hε
  have hmeas : MeasurableSet (Q \ P) :=
    hQ.isClosed.measurableSet.diff hP.isClosed.measurableSet
  haveI : IsFiniteMeasure (μ.restrict (Q \ P)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono diff_subset).trans_lt hμQ⟩
  have hεne : ENNReal.ofReal (q * ε / 4) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  obtain ⟨K, hKsub, hK, hlt⟩ := hmeas.exists_isCompact_lt_add (μ := μ.restrict (Q \ P))
    (measure_ne_top _ _) hεne
  rw [Measure.restrict_apply_self, Measure.restrict_eq_self _ hKsub] at hlt
  have hKQ : K ⊆ Q := hKsub.trans diff_subset
  have hQP : μ (Q \ P) = μ Q := by
    have h0 : μ (Q ∩ P) = 0 := hPQ
    have hs : Q \ P = Q \ (Q ∩ P) := by
      ext x; simp only [mem_diff, mem_inter_iff]; tauto
    rw [hs]; exact measure_diff_null h0
  rw [hQP] at hlt
  have hKfin : μ K ≠ ∞ := ne_top_of_le_ne_top hμQ.ne (measure_mono hKQ)
  have h3 : (μ Q).toReal ≤ (μ K).toReal + q * ε / 4 := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hKfin, ENNReal.ofReal_ne_top⟩) hlt.le
    rwa [ENNReal.toReal_add hKfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at this
  have hdisj : Disjoint P K := by
    rw [Set.disjoint_left]
    intro x hxP hxK
    exact (hKsub hxK).2 hxP
  obtain ⟨δ, hδ, hd⟩ := hdisj.exists_cthickenings hP hK.isClosed
  have h4 : (μ Q).toReal / q ≤ (μ K).toReal / q + ε / 4 := by
    calc (μ Q).toReal / q ≤ ((μ K).toReal + q * ε / 4) / q := by gcongr
      _ = (μ K).toReal / q + ε / 4 := by field_simp
  filter_upwards [ha (ε / 4) (by positivity), hQ' K hKQ hK (ε / 4) (by positivity),
    Ioo_mem_nhdsGT hδ] with t h1 h2 ht
  have hdt : Disjoint (cthickening t P) (cthickening t K) :=
    hd.mono (cthickening_mono ht.2.le _) (cthickening_mono ht.2.le _)
  have e := tubeRatio_union_of_disjoint (ν := ν) hP hK hdt
  have hm : tubeRatio ν (P ∪ K) t ≤ tubeRatio ν (P ∪ Q) t :=
    tubeRatio_mono (hP.union hQ) (union_subset_union_right _ hKQ) ht.1
  linarith

theorem tubeLim_of_qbounds {S : Set E} (hfin : μ S < ∞)
    (h : ∀ q > 1, UpBd ν S (q * (μ S).toReal) ∧ LoBd ν S ((μ S).toReal / q)) :
    TubeLim ν μ S := by
  refine ⟨hfin, ?_⟩
  set m := (μ S).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  set q : ℝ := 1 + ε / (4 * (m + 1)) with hqdef
  have hpos : 0 < ε / (4 * (m + 1)) := by positivity
  have hq1 : 1 < q := by rw [hqdef]; linarith
  have hqm : (q - 1) * m ≤ ε / 4 := by
    have : (q - 1) * m = ε / 4 * (m / (m + 1)) := by rw [hqdef]; field_simp; ring
    rw [this]
    have h1 : m / (m + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [div_nonneg hm0 (by linarith : (0:ℝ) ≤ m + 1)]
  have hlow : m - ε / 4 ≤ m / q := by
    have : m * (2 - q) ≤ m / q := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (q - 1), mul_nonneg hm0 (sq_nonneg (q - 1))]
    nlinarith
  obtain ⟨hu, hl⟩ := h q hq1
  filter_upwards [hu (ε / 4) (by positivity), hl (ε / 4) (by positivity)] with t h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

/-- **Good partitions.** A compact set that, for every `q > 1`, is covered by finitely many
compact pieces with `q`-quasi bounds and pairwise `μ`-null overlaps is `TubeGood`. -/
theorem tubeGood_of_partition {T : Set E}
    (h : ∀ q > 1, ∃ (N : ℕ) (D : Fin N → Set E), (∀ k, IsCompact (D k)) ∧ T ⊆ ⋃ k, D k ∧
      (∀ k, QGood ν μ q (D k)) ∧ ∀ k l, k ≠ l → μ (D k ∩ D l) = 0) : TubeGood ν μ T := by
  classical
  intro S hST hS
  have key : ∀ q > 1, μ S < ∞ ∧ UpBd ν S (q * (μ S).toReal) ∧ LoBd ν S ((μ S).toReal / q) := by
    intro q hq
    obtain ⟨N, D, hDc, hcov, hQ, hnull⟩ := h q hq
    set P : Fin N → Set E := fun k => S ∩ D k with hP
    have hPc : ∀ k, IsCompact (P k) := fun k => hS.inter_right (hDc k).isClosed
    have hPQ : ∀ k, μ (P k) < ∞ ∧ UpBd ν (P k) (q * (μ (P k)).toReal) ∧
        LoBd ν (P k) ((μ (P k)).toReal / q) := fun k => hQ k (P k) inter_subset_right (hPc k)
    have hSeq : S = ⋃ k ∈ (Finset.univ : Finset (Fin N)), P k := by
      ext x
      simp only [hP, Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff]
      constructor
      · intro hx
        have := hcov (hST hx)
        simp only [mem_iUnion] at this
        obtain ⟨k, hk⟩ := this
        exact ⟨k, hx, hk⟩
      · rintro ⟨k, hx, -⟩; exact hx
    have hnullP : ∀ k l, k ≠ l → μ (P k ∩ P l) = 0 := fun k l hkl =>
      measure_mono_null (inter_subset_inter inter_subset_right inter_subset_right) (hnull k l hkl)
    have hsum : μ S = ∑ k, μ (P k) := by
      conv_lhs => rw [hSeq]
      exact measure_biUnion_finset₀ (fun k _ l _ hkl => hnullP k l hkl)
        (fun k _ => (hPc k).isClosed.measurableSet.nullMeasurableSet)
    have hfin : μ S < ∞ := by
      rw [hsum]; exact ENNReal.sum_lt_top.2 fun k _ => (hPQ k).1
    have hsumR : (μ S).toReal = ∑ k, (μ (P k)).toReal := by
      rw [hsum, ENNReal.toReal_sum fun k _ => (hPQ k).1.ne]
    refine ⟨hfin, ?_, ?_⟩
    · have := UpBd.biUnion (ν := ν) Finset.univ P (fun k => q * (μ (P k)).toReal) hPc
        (fun k _ => (hPQ k).2.1)
      rw [← hSeq, ← Finset.mul_sum, ← hsumR] at this
      exact this
    · have hind : ∀ s : Finset (Fin N), LoBd ν (⋃ k ∈ s, P k)
          (∑ k ∈ s, (μ (P k)).toReal / q) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
          intro ε hε
          filter_upwards with t
          simp [tubeRatio_empty]; exact hε.le
        | insert a s ha ih =>
          rw [Finset.set_biUnion_insert, union_comm, Finset.sum_insert ha, add_comm]
          have hUc : IsCompact (⋃ k ∈ s, P k) := s.isCompact_biUnion fun k _ => hPc k
          refine loBd_union_of_null_inter (by linarith) hUc (hPc a) ?_ (hPQ a).1 ih ?_
          · rw [inter_iUnion₂]
            exact (measure_biUnion_null_iff s.countable_toSet).2 fun l hl =>
              hnullP a l (fun h => ha (h ▸ hl))
          · intro Q' hQ' hQ'c
            exact (hQ a Q' (hQ'.trans inter_subset_right) hQ'c).2.2
      have := hind Finset.univ
      rw [← hSeq, ← Finset.sum_div, ← hsumR] at this
      exact this
  obtain ⟨hfin, -, -⟩ := key 2 one_lt_two
  exact tubeLim_of_qbounds hfin fun q hq => (key q hq).2

end Generic

end Homometry.R5.C
