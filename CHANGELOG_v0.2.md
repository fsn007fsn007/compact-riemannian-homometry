# Correction ledger: v0.1 → v0.2

The referee report (AI-assisted, 13 Dec 2026) audited the v0.1 PDF, SHA-256 `ce14467e…8618`.
Its two objections whose premises were shown false have been dropped by agreement with the author (F02, Lean-audit grep).

## Mathematical corrections

| ID | Issue | Change in v0.2 | Location |
|---|---|---|---|
| M01 | "any bi-invariant metric" on SU(3)² was not justified | The metric is the product of two bi-invariant metrics throughout. A remark proves that every bi-invariant metric on SU(3)² is a product, but nothing uses it | Abstract; §3 Remark 3.2; §5 |
| M02 | Lemma 3.2(iii) relied on evenly covered sets being metric isometries | New proof with balls of radius a, 4a < δ_z = min_{γ≠e} d(z,γz). It gives distance-preserving sheets, then a Borel partition | Lemma 3.3(iii) |
| M03 | Chart containment and parameter restriction were implicit | Explicit: C_t ⊂ V and φ(C)_{t/a} ⊂ B_{R/4} for small t; Q_i' = Q_i ∩ F_i⁻¹(C); a^{-1}-Lipschitz chart; density bounds [a^n, b^n] | §4.2 |
| M04 | Appendix was a sketch | Full proof (Lemmas A.2–A.9, Theorem A.1). Adds the critical-image nullity (Lemma A.5), the graph squeeze (A.6), regular patches without the inverse function theorem (A.7), the exact patch limit (A.8), the union lemma (A.9) and the compact-subset extension (A.3) | Appendix A |
| M05 | The S²×S² remark claimed more than it showed | It now says the tube ≠ annulus as sets, both volumes are O(t⁴), and coarea gives only almost-every-radius information | Remark 4.5 |
| m=0 | The finite-union closure property is false for m=0 | Theorem 4.1 is stated for m ≥ 1; the property is used only for m = n−1 ≥ 1 | §4 |
| KF | Kirszbraun/McShane were not needed | Elementary separated-domains argument | §4 |
| R2.2 | The invariant count lacked justification | Elements outside N have order 3 and their conjugacy class contains the coset gN. Inside N, invariant lines give 1+8·6 = 49 and 1+2·6 = 13 | Remark 2.2 |
| ab | χ was not shown to be the abelianisation | BAB⁻¹A⁻¹ = A, so [P,P] = ⟨A⟩ | §2 |
| π₁ | Simple connectivity of SU(3) was not justified | Fibration SU(2) → SU(3) → S⁵ and Hatcher Thm 4.41, Prop 4.48, checked against Hatcher's text | §5 |
| scope | Dimension and boundary conventions | n ≥ 2, no boundary, nonempty, second countable, cardinals | §1, Thm 4.2 |

## Methodological and editorial changes

- **Contributions separated:** §1.4 separates classical mathematics, our construction, proof methods, and machine-checked results.
- **Prior disproof credited:** the punctured-plane disproof is credited with the PR, user, date and merge commit (§1.3, §6).
- **MathOverflow question:** the question is paraphrased from the primary source, via the Stack Exchange API, with one short quotation (§1.1).
- **Theorem-to-Lean table:** §6.3 gives the correspondence. Informal strengthenings are labelled *informal*, including the full tube equality for all t, H^s, ball volumes, homotopy type and real-analyticity.
- **Statement fidelity:** stated honestly as a textual comparison, not a compiled definitional-equality check.
- **New context:** Mémoli–Needham. Their Example 3.18 flat tori are isometric (mirror-image lattices), checked against arXiv v5. Our pair answers the global-distribution (Glo)/(Hom) problems negatively in dimension 16.
- **Bibliography:** every entry was verified against a primary or bibliographic source (`reports/REFERENCE_VERIFICATION.md`), and incorrect metadata was corrected. Unverified or tangential suggestions were dropped (Aydın–Iacobelli, Aldous–Blanc–Curien) or kept only as context with corrected titles (Herman–Pakianathan, Balch et al.).
- **Typesetting:** PDF metadata added; ragged-right bibliography; breakable tables with repeated headers; no overfull boxes.
- **AI disclosure:** rewritten as the author directed.

## Second referee round (v0.2, revised 13 Dec 2026)

| ID | Point | Decision | Change |
|---|---|---|---|
| M01 | "case s = 16" in Lemma 3.3, which is stated for a general G | Accepted | Now "s = dim G" |
| M02 | "Since Γ is finite, the infimum is attained" was ambiguous | Accepted | Now states d_X(p(z),p(w)) = inf_γ d_G(z,γw), a minimum over the finite set Γ. No claim about minimising curves |
| M03 | Punctured plane: "removing a point does not change the volume of any neighbourhood" was too loose | Accepted | The removed point lies in the closure of the rest of the circle, so the distance function is unchanged; the tube in X is the tube in Y minus the origin |
| M04 | Lean table overstated `metricVolume_eq` | Accepted (important) | `metricVolume_eq` proves only that the official measure equals the Euclidean-normalised Hausdorff measure. The identification with the Riemannian volume is now a separate row, marked *informal* and cited to Federer 3.2.46; the formal statement does not need it |
| E1 | Set-builder notation for H, K in the abstract | Accepted | Done |
| E2 | minimizing → minimising (British) | Accepted | 4 occurrences |
| E3 | Keep Proposition 3.4 on one page | Accepted | needspace; now entirely on p. 7 |
| E4 | Add repository URL **and release commit** | URL accepted; commit rejected | A file cannot contain the hash of the commit that contains it. The URL is in §6.2. The release is identified by the repository tag/commit and by MANIFEST.sha256 |
| E5 | Remove "pre-release, not for circulation" | Deferred | It is removed only when the author approves public release, after the independent rebuild |
