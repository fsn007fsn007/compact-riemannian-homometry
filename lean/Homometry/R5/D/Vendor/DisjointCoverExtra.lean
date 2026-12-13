/-
Vendored from TauCeti pull request #57213 (open), head commit
a058a0c71594c912c4f0b6f48962482a8f7475b2, file `TauCeti/MeasureTheory/Covering/DisjointCover.lean`
(the added declaration `MeasureTheory.Measure.le_smul_of_open_cover`; proof unchanged).
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the original file: The Tau Ceti contributors.
Vendored (not modified in proof) by Homometry team D; namespace renamed to
`Homometry.R5.D.Vendor` to avoid clashes with the eventual merge of the PR.
-/
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Order.Disjointed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.MeasureTheory.Covering.DisjointCover

open Function MeasureTheory Set
open scoped ENNReal Topology

namespace Homometry.R5.D.Vendor

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]

/-- A comparison between two measures that holds on measurable subsets of a neighbourhood
of each point holds on the entire Lindelöf space. -/
theorem le_smul_of_open_cover [OpensMeasurableSpace α]
    [LindelofSpace α] {μ ν : Measure α} {a : ℝ≥0∞}
    (h : ∀ p : α, ∃ U : Set α, IsOpen U ∧ p ∈ U ∧
      ∀ s : Set α, MeasurableSet s → s ⊆ U → μ s ≤ a * ν s) :
    μ ≤ a • ν := by
  classical
  apply Measure.le_intro
  intro s hs hnonempty
  have hα : (univ : Set α).Nonempty := hnonempty.mono (subset_univ s)
  choose U hopen hmem hbound using h
  obtain ⟨D, hD, hdisj, hcover, hlocal⟩ :=
    TauCeti.exists_disjoint_measurableSet_cover_of_mem_nhds hα isLindelof_univ U
      (fun p _ ↦ (hopen p).mem_nhds (hmem p)) (fun p _ ↦ (hopen p).measurableSet)
  have hU : ⋃ i, s ∩ D i = s := by
    rw [← inter_iUnion, eq_univ_of_univ_subset hcover, inter_univ]
  have hpair : Pairwise (Disjoint on fun i ↦ s ∩ D i) :=
    fun i j hij ↦ (hdisj hij).mono inter_subset_right inter_subset_right
  rw [smul_apply, smul_eq_mul, ← hU, measure_iUnion hpair (fun i ↦ hs.inter (hD i)),
    measure_iUnion hpair (fun i ↦ hs.inter (hD i)), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ ?_
  obtain ⟨p, _, hp⟩ := hlocal i
  exact hbound p _ (hs.inter (hD i)) (inter_subset_right.trans hp)

end Homometry.R5.D.Vendor
