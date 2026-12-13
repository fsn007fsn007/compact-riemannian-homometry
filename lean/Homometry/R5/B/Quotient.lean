import Homometry.R5.Official
import TauCeti.Topology.MetricSpace.Orbit.Quotient
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Geometry.Manifold.Instances.Quotient
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

/-!
# Team B: the orbit space `X = L\G` of a finite subgroup of a metric group (generic in `G`)

`G` is a group with a metric, invariant under left and right translations, and `L ≤ G` is a finite
subgroup acting by left multiplication.  The quotient `MulAction.orbitRel.Quotient L G` carries the
TauCeti orbit metric `dist ⟦x⟧ ⟦y⟧ = ⨅ h : L, dist x (h * y)`.
-/

set_option linter.unusedSectionVars false

open Metric Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace Homometry.R5.B

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]
  [IsTopologicalGroup G] (L : Subgroup G) [Finite L]

/-- The quotient map `G → L\G`. -/
abbrev proj : G → MulAction.orbitRel.Quotient L G := Quotient.mk _

instance instIsIsometricSMulSubgroup : IsIsometricSMul L G :=
  ⟨fun h => isometry_smul G (h : G)⟩

theorem proj_surjective : Function.Surjective (proj L) := Quotient.mk_surjective

theorem proj_eq_iff (a b : G) : proj L a = proj L b ↔ ∃ h : L, (h : G) * b = a := by
  unfold proj
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  rfl

theorem proj_mul (h : L) (b : G) : proj L ((h : G) * b) = proj L b :=
  (proj_eq_iff L _ _).2 ⟨h, rfl⟩

/-- The orbit metric: `dist (q a) (q b) = ⨅ h, dist a (h * b)`. -/
theorem dist_proj (a b : G) : dist (proj L a) (proj L b) = ⨅ h : L, dist a ((h : G) * b) :=
  MulAction.orbitRel.Quotient.dist_mk_mk a b

theorem dist_proj_le (a b : G) : dist (proj L a) (proj L b) ≤ dist a b :=
  MulAction.orbitRel.Quotient.dist_mk_mk_le a b

theorem exists_dist_proj (a b : G) :
    ∃ h : L, dist (proj L a) (proj L b) = dist a ((h : G) * b) :=
  MulAction.orbitRel.Quotient.exists_dist_mk_mk_eq a b

theorem continuous_proj : Continuous (proj L) :=
  continuous_quot_mk

/-! ### 1. metric space, 3. compactness etc. -/

example : MetricSpace (MulAction.orbitRel.Quotient L G) := inferInstance

instance [CompactSpace G] : CompactSpace (MulAction.orbitRel.Quotient L G) :=
  ⟨by rw [← (proj_surjective L).range_eq]; exact isCompact_range (continuous_proj L)⟩

instance : Nonempty (MulAction.orbitRel.Quotient L G) := ⟨proj L 1⟩

/-- The Borel σ-algebra on the quotient (high priority, to avoid a diamond with the quotient
σ-algebra). -/
instance (priority := high) instMeasurableSpaceQuot :
    MeasurableSpace (MulAction.orbitRel.Quotient L G) := borel _

instance (priority := high) instBorelSpaceQuot :
    BorelSpace (MulAction.orbitRel.Quotient L G) := ⟨rfl⟩

/-! ### 5. Tube pullback -/

theorem infEDist_proj (z : G) (C : Set (MulAction.orbitRel.Quotient L G)) :
    Metric.infEDist (proj L z) C = Metric.infEDist z (proj L ⁻¹' C) := by
  refine le_antisymm ?_ ?_
  · refine Metric.le_infEDist.2 fun w hw => ?_
    refine (Metric.infEDist_le_edist_of_mem (show proj L w ∈ C from hw)).trans ?_
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (dist_proj_le L z w)
  · refine Metric.le_infEDist.2 fun c hc => ?_
    obtain ⟨w, rfl⟩ := proj_surjective L c
    obtain ⟨h, hh⟩ := exists_dist_proj L z w
    have hmem : (h : G) * w ∈ proj L ⁻¹' C := by
      simpa [proj_mul] using hc
    refine (Metric.infEDist_le_edist_of_mem hmem).trans ?_
    rw [edist_dist, edist_dist, hh]

/-- Tube pullback: `q ⁻¹' (cthickening t C) = cthickening t (q ⁻¹' C)` for every real `t`
(the empty case included). -/
theorem preimage_cthickening (t : ℝ) (C : Set (MulAction.orbitRel.Quotient L G)) :
    proj L ⁻¹' Metric.cthickening t C = Metric.cthickening t (proj L ⁻¹' C) := by
  ext z
  simp only [mem_preimage, Metric.mem_cthickening_iff, infEDist_proj]

/-- `q ⁻¹' (sphere (q z₀) r) = {z | ⨅ h, dist z (h * z₀) = r}`. -/
theorem preimage_sphere (z₀ : G) (r : ℝ) :
    proj L ⁻¹' Metric.sphere (proj L z₀) r = {z | ⨅ h : L, dist z ((h : G) * z₀) = r} := by
  ext z
  simp only [mem_preimage, Metric.mem_sphere, dist_proj, mem_setOf_eq]

/-- The tube of the preimage of the sphere: `q ⁻¹' (cthickening t (sphere (q z₀) r))
= cthickening t {z | ⨅ h, dist z (h * z₀) = r}`. -/
theorem preimage_cthickening_sphere (z₀ : G) (r t : ℝ) :
    proj L ⁻¹' Metric.cthickening t (Metric.sphere (proj L z₀) r) =
      Metric.cthickening t {z | ⨅ h : L, dist z ((h : G) * z₀) = r} := by
  rw [preimage_cthickening, preimage_sphere]

/-! ### 2. Intrinsic metric -/

theorem isIntrinsic_quotient (hG : OMA.S_mo_65279.IsIntrinsic G) :
    OMA.S_mo_65279.IsIntrinsic (MulAction.orbitRel.Quotient L G) := by
  intro x y ε hxy
  obtain ⟨a, rfl⟩ := proj_surjective L x
  obtain ⟨b, rfl⟩ := proj_surjective L y
  obtain ⟨h, hh⟩ := exists_dist_proj L a b
  have hedist : edist a ((h : G) * b) < ε := by
    rw [edist_dist] at hxy ⊢
    rwa [← hh]
  obtain ⟨T, γ, hT, hγc, hγ0, hγT, hγv⟩ := hG a ((h : G) * b) ε hedist
  refine ⟨T, proj L ∘ γ, hT, (continuous_proj L).comp_continuousOn hγc, by simp [hγ0], ?_, ?_⟩
  · simp [hγT, proj_mul]
  · have hlip : LipschitzWith 1 (proj L) :=
      LipschitzWith.of_dist_le_mul fun a b => by simpa using dist_proj_le L a b
    have := (hlip.lipschitzOnWith (s := Set.univ)).comp_eVariationOn_le
      (g := γ) (s := Icc 0 T) (Set.mapsTo_univ _ _)
    simpa using this.trans_lt (by simpa using hγv)

/-! ### 6. Measure transfer -/

section Measure

variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Uniform separation of the nontrivial elements of the finite subgroup. -/
theorem exists_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ h : L, h ≠ 1 → 4 * ε < dist (h : G) 1 := by
  have key : ∀ h : L, ∀ᶠ ε in 𝓝 (0 : ℝ), h ≠ 1 → 4 * ε < dist (h : G) 1 := by
    intro h
    by_cases h1 : h = 1
    · exact Filter.Eventually.of_forall fun _ hh => absurd h1 hh
    · have hpos : 0 < dist (h : G) 1 := dist_pos.2 (by simpa using h1)
      have : Filter.Tendsto (fun ε : ℝ => 4 * ε) (𝓝 0) (𝓝 (4 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      filter_upwards [this.eventually (gt_mem_nhds hpos)] with ε hε _ using hε
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ h : L, h ≠ 1 → 4 * ε < dist (h : G) 1 :=
    Filter.eventually_all.2 key
  obtain ⟨ε, hε, hε0⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨ε, hε0, hε⟩

variable {L}

/-- On sets of diameter `< 2ε` the quotient map is isometric. -/
theorem dist_proj_eq {ε : ℝ} (hε : ∀ h : L, h ≠ 1 → 4 * ε < dist (h : G) 1) {a b : G}
    (hab : dist a b < 2 * ε) : dist (proj L a) (proj L b) = dist a b := by
  refine le_antisymm (dist_proj_le L a b) ?_
  rw [dist_proj]
  refine le_ciInf fun h => ?_
  by_cases h1 : h = 1
  · subst h1; simp
  · have h4 := hε h h1
    have : dist b ((h : G) * b) = dist (h : G) 1 := by
      rw [dist_comm]
      calc dist ((h : G) * b) b = dist ((h : G) * b) (1 * b) := by rw [one_mul]
        _ = dist (h : G) 1 := dist_mul_right _ _ _
    have := dist_triangle b a ((h : G) * b)
    rw [dist_comm b a] at this
    linarith [dist_comm a b, dist_comm ((h : G) * b) a]

theorem isometry_proj_ball {ε : ℝ} (hε : ∀ h : L, h ≠ 1 → 4 * ε < dist (h : G) 1) (a : G) :
    Isometry (fun x : ball a ε => proj L (x : G)) := by
  refine Isometry.of_dist_eq fun x y => ?_
  have hx := x.2
  have hy := y.2
  have : dist (x : G) (y : G) < 2 * ε := by
    have := dist_triangle (x : G) a (y : G)
    rw [mem_ball] at hx hy
    linarith [dist_comm a (y : G)]
  exact dist_proj_eq hε this

theorem hausdorffMeasure_proj_image {ε : ℝ} (hε : ∀ h : L, h ≠ 1 → 4 * ε < dist (h : G) 1)
    (a : G) {d : ℝ} (hd : 0 ≤ d) {S : Set G} (hS : S ⊆ ball a ε) :
    μH[d] (proj L '' S) = μH[d] S := by
  set S' : Set (ball a ε) := Subtype.val ⁻¹' S with hS'
  have h1 : Subtype.val '' S' = S := by
    rw [hS', Subtype.image_preimage_coe]
    exact inter_eq_right.2 hS
  have h2 : (fun x : ball a ε => proj L (x : G)) '' S' = proj L '' S := by
    rw [← h1, image_image]
  have := ((isometry_proj_ball hε a).hausdorffMeasure_image (Or.inl hd) S')
  have h3 := ((isometry_subtypeVal (s := ball a ε)).hausdorffMeasure_image (Or.inl hd) S')
  rw [h2] at this
  rw [h1] at h3
  rw [this, h3]

/-- Local transfer, on a set contained in the image of a small ball. -/
theorem local_transfer {ε : ℝ} (hε : ∀ h : L, h ≠ 1 → 4 * ε < dist (h : G) 1) (a : G)
    {d : ℝ} (hd : 0 ≤ d) {C : Set (MulAction.orbitRel.Quotient L G)} (hC : MeasurableSet C)
    (hCsub : C ⊆ proj L '' ball a ε) :
    μH[d] (proj L ⁻¹' C) = (Nat.card L : ℝ≥0∞) * μH[d] C := by
  have := Fintype.ofFinite L
  set S : Set G := ball a ε ∩ proj L ⁻¹' C with hS
  have hSmeas : MeasurableSet S :=
    measurableSet_ball.inter ((continuous_proj L).measurable hC)
  have himg : proj L '' S = C := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨u, ⟨_, hu⟩, rfl⟩
      exact hu
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := hCsub hx
      exact ⟨u, ⟨hu, hx⟩, rfl⟩
  have hSε : μH[d] S = μH[d] C := by
    rw [← hausdorffMeasure_proj_image hε a hd (inter_subset_left : S ⊆ ball a ε), himg]
  -- the pieces `h • S`
  set T : L → Set G := fun h => (fun z => (h : G)⁻¹ * z) ⁻¹' S with hT
  have hTimg : ∀ h : L, T h = (fun z => (h : G) * z) '' S := fun h => by
    rw [Set.image_mul_left]
  have hTmeas : ∀ h : L, MeasurableSet (T h) := fun h =>
    (continuous_const.mul continuous_id).measurable hSmeas
  have hTμ : ∀ h : L, μH[d] (T h) = μH[d] S := fun h => by
    rw [hTimg]
    exact (isometry_smul G (h : G)).hausdorffMeasure_image (Or.inl hd) S
  have hunion : proj L ⁻¹' C = ⋃ h : L, T h := by
    ext z
    simp only [mem_preimage, mem_iUnion, hTimg, mem_image]
    constructor
    · intro hz
      have : proj L z ∈ proj L '' S := by rw [himg]; exact hz
      obtain ⟨u, hu, huz⟩ := this
      obtain ⟨h, hh⟩ := (proj_eq_iff L z u).1 huz.symm
      exact ⟨h, u, hu, hh⟩
    · rintro ⟨h, u, ⟨_, hu⟩, rfl⟩
      rwa [proj_mul]
  have hdisj : Pairwise (Function.onFun Disjoint T) := by
    intro h h' hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz hz'
    rw [hTimg] at hz hz'
    obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hz
    obtain ⟨u', ⟨hu1', hu2'⟩, hu'⟩ := hz'
    have hq : proj L u = proj L u' := by
      have hu'' : (h' : G) * u' = (h : G) * u := hu'
      rw [← proj_mul L h u, ← proj_mul L h' u', hu'']
    have hd0 : dist u u' < 2 * ε := by
      have := dist_triangle u a u'
      rw [mem_ball] at hu1 hu1'
      linarith [dist_comm a u']
    have := dist_proj_eq hε hd0
    rw [hq, dist_self] at this
    have huu : u = u' := dist_eq_zero.1 this.symm
    subst huu
    exact hne (Subtype.ext (mul_right_cancel hu'.symm))
  rw [hunion, measure_iUnion hdisj hTmeas, tsum_fintype]
  simp only [hTμ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hSε]
  rw [Nat.card_eq_fintype_card]

/-- **Measure transfer for Hausdorff measure** (any `d ≥ 0`). -/
theorem hausdorffMeasure_preimage_proj {d : ℝ} (hd : 0 ≤ d)
    {B : Set (MulAction.orbitRel.Quotient L G)} (hB : MeasurableSet B) :
    μH[d] (proj L ⁻¹' B) = (Nat.card L : ℝ≥0∞) * μH[d] B := by
  obtain ⟨ε, hε0, hε⟩ := exists_eps L
  obtain ⟨t, -, htfin, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (Set.univ : Set (MulAction.orbitRel.Quotient L G))) hε0
  have htne : t.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have : (Set.univ : Set (MulAction.orbitRel.Quotient L G)).Nonempty := ⟨proj L 1, trivial⟩
    obtain ⟨x, hx⟩ := this
    have := hcov hx
    simp [hne] at this
  obtain ⟨c, hc⟩ := htfin.countable.exists_eq_range htne
  set Bl : ℕ → Set (MulAction.orbitRel.Quotient L G) := fun n => ball (c n) ε with hBl
  have hBlcov : ⋃ n, Bl n = univ := by
    refine eq_univ_of_forall fun x => ?_
    have := hcov (mem_univ x)
    simp only [mem_iUnion] at this
    obtain ⟨y, hy, hxy⟩ := this
    rw [hc] at hy
    obtain ⟨n, rfl⟩ := hy
    exact mem_iUnion.2 ⟨n, hxy⟩
  set D := disjointed Bl with hD
  have hDmeas : ∀ n, MeasurableSet (D n) := fun n =>
    MeasurableSet.disjointed (fun m => measurableSet_ball) n
  have hDdisj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed Bl
  have hDcov : ⋃ n, D n = univ := by rw [hD, iUnion_disjointed, hBlcov]
  have hloc : ∀ n, μH[d] (proj L ⁻¹' (B ∩ D n)) = (Nat.card L : ℝ≥0∞) * μH[d] (B ∩ D n) := by
    intro n
    set a : G := Quotient.out (c n)
    have hca : proj L a = c n := Quotient.out_eq _
    refine local_transfer hε a hd (hB.inter (hDmeas n)) ?_
    refine (inter_subset_right.trans (disjointed_subset Bl n)).trans ?_
    rw [hBl]
    simp only
    rw [← hca]
    exact (MulAction.orbitRel.Quotient.ball_mk (G := L) (X := G) a ε).subset
  have hBU : B = ⋃ n, B ∩ D n := by rw [← inter_iUnion, hDcov, inter_univ]
  have hdisjB : Pairwise (Function.onFun Disjoint fun n => B ∩ D n) := fun m n hmn =>
    (hDdisj hmn).mono inter_subset_right inter_subset_right
  have hdisjP : Pairwise (Function.onFun Disjoint fun n => proj L ⁻¹' (B ∩ D n)) :=
    fun m n hmn => (hdisjB hmn).preimage _
  have hmeasP : ∀ n, MeasurableSet (proj L ⁻¹' (B ∩ D n)) := fun n =>
    (continuous_proj L).measurable (hB.inter (hDmeas n))
  have hP : proj L ⁻¹' B = ⋃ n, proj L ⁻¹' (B ∩ D n) := by
    rw [← preimage_iUnion, ← hBU]
  rw [hP, measure_iUnion hdisjP hmeasP]
  simp only [hloc]
  rw [ENNReal.tsum_mul_left]
  congr 1
  conv_rhs => rw [hBU]
  exact (measure_iUnion hdisjB fun n => hB.inter (hDmeas n)).symm

/-- **Measure transfer (item 6)** for the official normalized volume. -/
theorem measure_transfer (n : ℕ) {B : Set (MulAction.orbitRel.Quotient L G)}
    (hB : MeasurableSet B) :
    OMA.S_mo_65279.metricVolume n G (proj L ⁻¹' B) =
      (Nat.card L : ℝ≥0∞) * OMA.S_mo_65279.metricVolume n (MulAction.orbitRel.Quotient L G) B := by
  unfold OMA.S_mo_65279.metricVolume
  simp only [smul_apply, smul_eq_mul]
  rw [hausdorffMeasure_preimage_proj (Nat.cast_nonneg n) hB]
  ring

end Measure

/-! ### 4. Charts on the quotient -/

section Charts

variable [CompactSpace G] {HM : Type*} [NormedAddCommGroup HM] [NormedSpace ℝ HM]
  [FiniteDimensional ℝ HM] [ChartedSpace HM G]

/-- The quotient `L\G` is a charted space modelled on `EuclideanSpace ℝ (Fin n)` whenever `G` is
charted over a model of real dimension `n`. -/
@[instance_reducible]
noncomputable def quotientChartedSpace (n : ℕ) (hdim : Module.finrank ℝ HM = n) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (MulAction.orbitRel.Quotient L G) :=
  letI : ChartedSpace HM (MulAction.orbitRel.Quotient L G) := inferInstance
  ChartedSpace.ofFinrankEq _ (by rw [hdim, finrank_euclideanSpace_fin])

end Charts

/-! ### 7. Cardinality transfer -/

section Card

variable {L}

theorem proj_out (s : MulAction.orbitRel.Quotient L G) : proj L (Quotient.out s) = s :=
  Quotient.out_eq s

/-- The fibre structure: `q ⁻¹' S ≃ L × S`. -/
noncomputable def preimageEquiv (S : Set (MulAction.orbitRel.Quotient L G)) :
    L × S ≃ (proj L ⁻¹' S : Set G) :=
  Equiv.ofBijective
    (fun p => ⟨(p.1 : G) * Quotient.out p.2.1, by
      show proj L _ ∈ S
      rw [proj_mul, proj_out]
      exact p.2.2⟩)
    (by
      constructor
      · rintro ⟨h, s⟩ ⟨h', s'⟩ heq
        have h1 : (h : G) * Quotient.out s.1 = (h' : G) * Quotient.out s'.1 :=
          congrArg Subtype.val heq
        have hs : s.1 = s'.1 := by
          have := congrArg (proj L) h1
          rwa [proj_mul, proj_mul, proj_out, proj_out] at this
        have hs' : s = s' := Subtype.ext hs
        subst hs'
        have : (h : G) = h' := mul_right_cancel h1
        rw [Subtype.ext this]
      · rintro ⟨z, hz⟩
        obtain ⟨h, hh⟩ := (proj_eq_iff L z (Quotient.out (proj L z))).1 (proj_out _).symm
        exact ⟨(h, ⟨proj L z, hz⟩), Subtype.ext hh⟩)

theorem cardinal_mk_preimage (S : Set (MulAction.orbitRel.Quotient L G)) :
    Cardinal.mk (proj L ⁻¹' S : Set G) = Cardinal.mk L * Cardinal.mk S := by
  rw [← Cardinal.mk_congr (preimageEquiv S), Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]

theorem nat_card_preimage (S : Set (MulAction.orbitRel.Quotient L G)) :
    Nat.card (proj L ⁻¹' S : Set G) = Nat.card L * Nat.card S := by
  rw [← Nat.card_prod, Nat.card_congr (preimageEquiv S)]

/-- Pure cardinal arithmetic for the discrete-sphere condition. -/
theorem cardinal_cancel {n a b e : Cardinal} (hn0 : n ≠ 0) (hn : n < Cardinal.aleph0)
    (h1 : e = n * a) (h2 : e = n * b) (hfin : a < Cardinal.aleph0 ∨ b < Cardinal.aleph0) :
    a = b := by
  have hn1 : 1 ≤ n := Cardinal.one_le_iff_ne_zero.2 hn0
  have hab : a < Cardinal.aleph0 ∧ b < Cardinal.aleph0 := by
    rcases hfin with ha | hb
    · refine ⟨ha, ?_⟩
      have : n * a < Cardinal.aleph0 := Cardinal.mul_lt_aleph0 hn ha
      calc b ≤ n * b := le_mul_of_one_le_left zero_le hn1
        _ = n * a := by rw [← h2, h1]
        _ < _ := this
    · refine ⟨?_, hb⟩
      have : n * b < Cardinal.aleph0 := Cardinal.mul_lt_aleph0 hn hb
      calc a ≤ n * a := le_mul_of_one_le_left zero_le hn1
        _ = n * b := by rw [← h1, h2]
        _ < _ := this
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 hn
  obtain ⟨p, rfl⟩ := Cardinal.lt_aleph0.1 hab.1
  obtain ⟨q, rfl⟩ := Cardinal.lt_aleph0.1 hab.2
  have hm : m ≠ 0 := by rintro rfl; simp at hn0
  have : (m * p : Cardinal) = m * q := by rw [← h1, h2]
  have h' : m * p = m * q := by exact_mod_cast this
  have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) h'
  rw [this]

/-- In a compact metric space a discrete sphere is finite. -/
theorem finite_of_isDiscrete_sphere {X : Type*} [MetricSpace X] [CompactSpace X] (x : X) (r : ℝ)
    (h : IsDiscrete (Metric.sphere x r)) : (Metric.sphere x r).Finite :=
  (Metric.isClosed_sphere.isCompact).finite h

end Card

section Card2

universe u

variable {G₁ G₂ : Type u} [Group G₁] [MetricSpace G₁] [IsIsometricSMul G₁ G₁]
  [IsIsometricSMul G₁ᵐᵒᵖ G₁] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [Group G₂] [MetricSpace G₂] [IsIsometricSMul G₂ G₂]
  [IsIsometricSMul G₂ᵐᵒᵖ G₂] [IsTopologicalGroup G₂] [CompactSpace G₂]

/-- **Discrete-sphere cardinality transfer** (handoff pkg 7).  If the lifted spheres of two finite
quotients with the same group order are in bijection, and one of the quotient spheres is discrete,
then both have the same cardinality. -/
theorem discrete_sphere_card_eq (L₁ : Subgroup G₁) (L₂ : Subgroup G₂) [Finite L₁] [Finite L₂]
    (hcard : Nat.card L₁ = Nat.card L₂) (z₁ : G₁) (z₂ : G₂) (r : ℝ)
    (e : {z : G₁ | ⨅ h : L₁, dist z ((h : G₁) * z₁) = r} ≃
      {z : G₂ | ⨅ h : L₂, dist z ((h : G₂) * z₂) = r})
    (hdisc : IsDiscrete (Metric.sphere (proj L₁ z₁) r) ∨
      IsDiscrete (Metric.sphere (proj L₂ z₂) r)) :
    Cardinal.mk (Metric.sphere (proj L₁ z₁) r) = Cardinal.mk (Metric.sphere (proj L₂ z₂) r) := by
  have h1 := cardinal_mk_preimage (Metric.sphere (proj L₁ z₁) r)
  have h2 := cardinal_mk_preimage (Metric.sphere (proj L₂ z₂) r)
  rw [preimage_sphere] at h1 h2
  have he := Cardinal.mk_congr e
  have hL : Cardinal.mk L₁ = Cardinal.mk L₂ := by
    rw [← Nat.cast_card, ← Nat.cast_card, hcard]
  refine cardinal_cancel (n := Cardinal.mk L₁) (e := Cardinal.mk
    {z : G₁ | ⨅ h : L₁, dist z ((h : G₁) * z₁) = r}) ?_ ((Cardinal.mk_lt_aleph0 _))
    h1 (by rw [he, h2, hL]) ?_
  · exact Cardinal.mk_ne_zero _
  · rcases hdisc with h | h
    · exact Or.inl (Cardinal.mk_set_lt_aleph0_iff.2 (finite_of_isDiscrete_sphere _ _ h))
    · exact Or.inr (Cardinal.mk_set_lt_aleph0_iff.2 (finite_of_isDiscrete_sphere _ _ h))

end Card2

end Homometry.R5.B

end
