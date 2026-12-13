# Lean evidence: GRAND-HOMOMETRY R5 disproof of `OMA.S_mo_65279`

Prepared 2026-12-13 by the formalization coordinator session.
Nothing has been published externally.

## 0. Important: prior formal disproof of the same statement (read first)

The official statement `statements/mo-65279.lean` in `lefttosolve2/open-math-agents` (main) is **already disproved upstream**.
- The proof is `proofs/mo-65279.lean`, `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65279.main)`.
- Its counterexample is the punctured plane against the plane, distinguished by completeness. The statement has no completeness hypothesis.
- That proof file was last changed in commit `a76257af31daa8d73bd20306ad2975c3152e8e64` on 2026-12-01, "[batch] 29 statements with their proofs (codex)". This is from the GitHub API.
- Our disproof was completed 2026-12-12 at about 23:15Z, so it is **not the first formal disproof** of that statement.
- What is new in ours: a **compact, homogeneous (Lie-group quotient), smooth Riemannian** counterexample in dimension 16, where both spaces are complete. The upstream proof uses non-compact, non-complete spaces.
- The paper and any announcement must state this and must not claim a "first disproof" of the formal statement.
- Copies of both upstream files: `upstream_statements_mo-65279.lean` and `upstream_proofs_mo-65279.lean`.
- This was also recorded earlier in `GRAND_HOMOMETRY_LONG_RUN_II/tauceti_gate/TAUCETI_GATE_REPORT.md`, Gate 8.

## 1. Toolchain and dependencies (files in this folder)

| File | Contents |
|---|---|
| `lean-toolchain` | `leanprover/lean4:v4.37.0-rc2` |
| `lakefile.toml` | The TauCeti project lakefile. One local change: the added `[[lean_lib]] name = "Homometry"`, see `TAUCETI_LOCAL_DIFF.patch`. |
| `lake-manifest.json` | Full dependency hashes. Mathlib is `a7bad5ae42e320dcf36ebf887120108d5239c727`; also plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries, Cli. |
| `TAUCETI_COMMIT.txt` | TauCeti `70fb755e0776a053b84cda67f170d87bb5b361d8`, the `main` HEAD at checkout time. |
| `TAUCETI_LOCAL_CHANGES.txt` / `TAUCETI_LOCAL_DIFF.patch` | The only changes to TauCeti: the lakefile line above, plus the untracked `Homometry/` tree. |

## 2. Build log

The pod (RunPod `y7mup09x8wffle`) was terminated at 23:26:56Z, and termination was verified with spend at $0/h. No fresh rebuild was made for this package, because that needs a new pod and owner approval. The outputs below were captured verbatim from the coordinator's independent verification runs on that pod.

`lake build Homometry.R5.A.Disproof` at 23:17:13Z. `Homometry.R5.C.Main` is in its closure.
```
⚠ [12975/12975] Ran Homometry.R5.A.Disproof:irArts
Build completed successfully (12975 jobs).
```
The only warnings were Lake's "consider adding `module`" advisories.

Earlier targets, built separately:
- `Homometry.R5.C.Main` gave "Build completed successfully (19005 jobs)".
- `Homometry.R5.D.Riem` gave "(18659 jobs)".
- `Homometry.R5.S.Sphere` gave "(9519 jobs)".
- `Homometry.R5.A.RhoG` gave "(12429 jobs)".
- `Homometry.R5.B.Quotient` and `Homometry.R5.B.Dim` gave "(11163 jobs)".

The C, D and B targets were built before Team M's import-only refactor. That refactor touched only import lines and is described in section 5. After it, the full closure was rebuilt as part of `A.Disproof` (12975 jobs, above).

## 3. `#check` / `#print axioms` outputs (verbatim)

```
Homometry.R5.disproof : ¬OMA.S_mo_65279.Statement
'Homometry.R5.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.Final.not_statement_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.C.euclideanTubeLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.D.riemannianTubeDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.D.metricVolume_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.B.isIntrinsic_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.B.measure_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.B.hausdorffMeasure_preimage_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.B.preimage_cthickening_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.B.discrete_sphere_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.B.quotientChartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.B.finrank_su3_model_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.isIntrinsic_G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.partialInvG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.partialInvG_ρG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.finrank_H3H3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.instIsIsometricSMulMulOppositeG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.S.liftedSphereParam16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.S.liftedSphereParam_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound]
'Homometry.R5.C.near_critical_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Notes:
- **Not separately printed:** `not_iso` / `pi1Equiv` / `Final.not_homeomorph`, the IsIntrinsic-for-G theorem (`isIntrinsic_of_isLengthSpace`), and `not_iso_map`. All of them are in the closure of `disproof`, whose axiom list is standard, so they cannot use other axioms.
- **The old `Homometry.Pi1.pi1Equiv`** (for the chordal-metric type) is *not used*. The R5 disproof uses its own generic `Homometry.R5.Final.not_homeomorph`.
- **Source scan:** `rg -w "sorry|admit|native_decide|implemented_by|extern|axiom|opaque"` over all of `Homometry/` (excluding `old/`) found only one match, a comment in `Official.lean`.

## 4. Statement fidelity against upstream

- The upstream file is `statements/mo-65279.lean` on `main`, copied as `upstream_statements_mo-65279.lean`. The latest commit touching it, according to the GitHub API, is `a76257af31daa8d73bd20306ad2975c3152e8e64` (2026-12-01).
- I compared it textually with `Homometry/R5/Official.lean`, which has md5 `0fb7559329da72c482d07a89488cfaa1`, unchanged throughout. The two are identical apart from three things:
  - `theorem main :` became `def Statement : Prop :=`;
  - `:= by sorry` was removed;
  - the docstring of that declaration differs.
- All definitions are character-identical: `IsIntrinsic`, `metricVolume`, `HasSphereProfile`, imports and namespace.
- **Not done:** a compiled check `example : OMA.S_mo_65279.Statement = type_of% @upstream.main`. The upstream file contains a `sorry`, it is a different module (`OMAStatements.S_mo_65279`), and the pod is gone. The textual diff above is the evidence instead.

## 5. Vendor files: provenance and licence

- `R5/D/Vendor/IntrinsicHausdorff.lean` comes from TauCeti PR #57213 (open), head `a058a0c71594c912c4f0b6f48962482a8f7475b2`, file `TauCeti/Geometry/Manifold/Riemannian/VolumeDensity/IntrinsicHausdorff.lean`.
  - Copyright (c) 2026 The Tau Ceti contributors, Apache-2.0. The original authors are Axel Delaval, Zhiyuan Zhang and Leheng Chen.
  - Proofs are unchanged. The changes are: `module`/`public` keywords removed, namespace renamed to `Homometry.R5.D.Vendor`, and one lemma taken from the second vendor file.
- `R5/D/Vendor/DisjointCoverExtra.lean` comes from the same PR and head, file `TauCeti/MeasureTheory/Covering/DisjointCover.lean`, declaration `MeasureTheory.Measure.le_smul_of_open_cover`. Apache-2.0, proof unchanged.
- **Neither vendor file is imported by the disproof.** Nothing outside `Vendor/` imports them, as checked with grep. Team B proved the measure transfer directly, and Team D compares with Lebesgue measure through Lipschitz charts. They can be dropped from a release without affecting the proof.

Team M's import refactor changed **only import lines**, and was checked against a backup. It covered C/*, D/*, Groups, SU3, Transport, Integrate and C/Partition, replacing blanket `import Mathlib`, which clashes with TauCeti's `TangentCone.Basic`. Team I then added `include I` and two imports in `Final/Disproof.lean`.

## 6. Byte identity: local pack against the built pod tree

- `sha256_pod_tree.txt` (32 files) comes from the backup archive taken from the pod after the final build. Archive md5 is `c34d7445ecaf62c2099e3edfb3fe3256`, matched on both ends.
- `sha256_local_pack.txt` (39 files) is `C:\ETH_Experiment\GRAND_HOMOMETRY_R5\pod\pack\Homometry`.
- **Result:** all 32 pod files are byte-identical to local. Local has 7 extra files, `R5/C/old/{Bad,Distort,Extend,Grid,Hausdorff,Patch,Slab}.lean`. These are retired scratch files that are never imported and were not on the pod.
- `Homometry_built_tree/` is a copy of the exact pod tree.

## 7. Main declarations (signatures as compiled)

**Final theorem**
```lean
theorem Homometry.R5.disproof : ¬ OMA.S_mo_65279.Statement := not_statement_of IG teamAData
```
- `G := S × S`, where `S` is a type synonym of `Matrix.specialUnitaryGroup (Fin 3) ℂ`.
- `S` carries TauCeti's `leftInvariantMetric` for an Ad-invariant form, so its metric is bi-invariant. `G` carries the product Riemannian metric, with MetricSpace given by the Riemannian distance.
- `H = Hs.map (ρG rho)`, `K = Ks.map (ρG rho)` and `T = partialInvG`, the map (x,y) ↦ (x,y⁻¹).

**Generic assembly**
```lean
theorem Homometry.R5.Final.not_statement_of (I : ModelWithCorners ℝ E HM) [I.Boundaryless]
  {G : Type} [Group G] [MetricSpace G] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [ChartedSpace HM G] [IsManifold I ∞ G] [RiemannianBundle (TangentSpace I)]
  [IsRiemannianManifold I G] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I)]
  [SimplyConnectedSpace G] (D : TeamAData E G) : ¬ OMA.S_mo_65279.Statement
```
- `TeamAData E G` has fields `H K : Subgroup G`, `finite_H`, `finite_K`, `T : G ≃ᵢ G`, `T_image : T '' H = K`, `not_iso : IsEmpty (H ≃* K)`, `finrank_eq : finrank ℝ E = 16` and `isIntrinsic : IsIntrinsic G`.

**Team C (Euclidean tube lemma)**
```lean
theorem Homometry.R5.C.euclideanTubeLemma : EuclideanTubeLemma
-- EuclideanTubeLemma : ∀ n ≥ 2, ∀ N (U : Fin N → Set ℝ^{n-1}) (f : Fin N → ℝ^{n-1} → ℝ^n) (K : Fin N → Set ℝ^{n-1}),
--   (∀ i, IsOpen (U i)) → (∀ i, ContDiffOn ℝ 1 (f i) (U i)) → (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ U i) →
--   ∀ C, IsCompact C → C ⊆ ⋃ i, f i '' K i →
--   Tendsto (fun t => volume (cthickening t C) / ofReal (2 t)) (𝓝[>] 0) (𝓝 (μHE[n-1] C)) ∧ μHE[n-1] C < ⊤
-- (ℝ^k means EuclideanSpace ℝ (Fin k))
```

**Team D (tube derivative)**
```lean
theorem Homometry.R5.D.riemannianTubeDeriv  -- compact boundaryless Riemannian G, finrank E = 16
  : EuclideanTubeLemma → ∀ {N} (U : Fin N → Set ℝ^15) (f : Fin N → ℝ^15 → G) (K : Fin N → Set ℝ^15),
    (∀ i, IsOpen (U i)) → (∀ i, ContMDiffOn 𝓘(ℝ,ℝ^15) I ⊤ (f i) (U i)) → (∀ i, IsCompact (K i)) →
    (∀ i, K i ⊆ U i) → ∃ a, HasTubeProfile (metricVolume 16 G) (⋃ i, f i '' K i) a
```
- `HasTubeProfile ν S a` is the official `HasSphereProfile` pattern for an arbitrary set `S`: `V 0 ≠ ∞`, `V t ≠ ∞` eventually, and `HasDerivWithinAt (V ·).toReal a (Ici 0) 0`.
- **Radii and centres:** `riemannianTubeDeriv` has no centre or radius. It covers every finite union of smooth compact images of ℝ¹⁵.
- Team S (`liftedSphereParam16` / `liftedSphereParam_subgroup`) shows that for **every** finite subgroup L, **every** `z₀ : G` and **every** `r > 0`, the lifted sphere `{z | ⨅ h : L, dist z (h*z₀) = r}` is such a union.
- So the profile exists for every centre and every r > 0. Empty spheres, for r beyond the diameter, are included.
- `Statement` quantifies only `0 < r`. The case r = 0 is not needed.

**Team B (quotient)**
- `isIntrinsic_quotient (L) [Finite L] : IsIntrinsic G → IsIntrinsic (L\G)`
- `measure_transfer n (hB : MeasurableSet B) : metricVolume n G (proj L ⁻¹' B) = Nat.card L * metricVolume n (L\G) B`
- `preimage_cthickening_sphere L z₀ r t : proj L ⁻¹' cthickening t (sphere (proj L z₀) r) = cthickening t {z | ⨅ h, dist z (h*z₀) = r}`
- `discrete_sphere_card_eq`: equal `Nat.card L₁ = Nat.card L₂` plus a bijection of the lifted spheres, with one quotient sphere discrete, gives equal `Cardinal.mk` of the quotient spheres.
- `quotientChartedSpace n (hdim : finrank ℝ HM = n)` gives `ChartedSpace (EuclideanSpace ℝ (Fin n)) (L\G)`.

**Team A (concrete G)**
- `isIntrinsic_of_isLengthSpace (h : TauCeti.IsLengthSpace X) : IsIntrinsic X`; `isIntrinsic_G`.
- `partialInvG : G ≃ᵢ G`, which is a Riemannian isometry via Myers–Steenrod.
- `finrank_H3H3 : finrank ℝ (H3 × H3) = 16`.
- `instance : SimplyConnectedSpace G`.

**Team S (sphere parametrization)**
- `liftedSphereParam_generic`, for a compact boundaryless Riemannian M with smooth metric and a finite family of points.
- `liftedSphereParam16`.

**What exactly is formalized (for the theorem-to-Lean table)**
- **Proved:** the official `HasSphereProfile 16 x r a` for X and `HasSphereProfile 16 (f x) r a` for Y with the **same** `a`, for every x and every r > 0, plus the discrete-sphere cardinality clause.
  - `f` is the constant map to the identity coset. Homogeneity under right translations gives the profile at every point.
  - `a` is the base lifted-sphere profile divided by |H| = |K|.
- **Not stated as a theorem:** full equality of tube volumes `V_X(t) = V_Y(t)` for all t. Only the derivative at 0, which is the official profile, is proved equal.
- **Proved non-homeomorphism:** `Homometry.R5.Final.not_homeomorph`, whose hypotheses are a simply connected G, finite H and K, `IsEmpty (H ≃* K)`, and `φ : H\G ≃ₜ K\G`. Its conclusion is `False`.
  - The proof goes through `IsQuotientCoveringMap.fundamentalGroupEquiv`, π₁(L\G) ≃* Lᵐᵒᵖ, and `FundamentalGroup.homeomorphMulEquiv`.
  - This is a formalized statement that the Riemannian quotients H\G and K\G are **not homeomorphic**, which is stronger than non-isometric.
  - No separate homotopy-equivalence statement is formalized.
