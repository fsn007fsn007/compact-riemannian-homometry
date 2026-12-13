# Reference verification (primary sources), checked 2026-12-13

Method: Stack Exchange API, Crossref API, arXiv (abs and PDF text via pdftotext), GitHub API and raw files, Hatcher's free PDF. Springer pages were not readable (login redirect), so theorem statements from paywalled papers are marked UNVERIFIED unless a second source quotes them. Quotes are kept under 15 words.

## Summary table

| # | Item | Status | Key point |
|---|------|--------|-----------|
| 1 | MO 65279, O'Rourke | VERIFIED | Posted 2011-05-17, 0 answers. Completeness NOT required. Smoothness not required in the question. |
| 2 | MO 65491, Petrunin | VERIFIED (attribution confirmed) | Follow-up on lattice Voronoi cells, one non-answer. |
| 3 | GitHub PR 173388 | VERIFIED, with a major caveat | Counterexample = punctured plane vs plane, f = inclusion. It exploits incompleteness, so it is irrelevant to the compact case. |
| 4 | Kneser 1955 | VERIFIED metadata. Satz 3 content only via secondary source. | DOI 10.1007/BF01900510 |
| 5 | Federer 3.2.39 / 3.2.46 | 3.2.39 VERIFIED (secondary). 3.2.46 PARTIAL (topic only). | One 2025 arXiv paper cites 3.2.29 instead. That is a typo. |
| 6 | Villa 2009 | VERIFIED metadata. Theorem 2.1 UNVERIFIED. | Not the right source for Riemannian Kneser. |
| 7 | Cannarsa–Czarnecki | CORRECTED (year, journal details, DOI) | manuscripta math. 131 (2010) 507–530. Thm 2.3/C is the Riemannian-tensor version. |
| 8 | Aydın–Iacobelli | VERIFIED (title varies by version) | Appendix A only asserts the Minkowski = Hausdorff fact, with no citation. |
| 9 | Mémoli 2011 | VERIFIED | |
| 10 | Mémoli–Needham | VERIFIED | Example 3.18 (flat tori) looks wrong: the two tori look isometric. See details. |
| 11 | Herman–Pakianathan | CORRECTED (title and topic) | About average distance vs diameter, NOT homometry. |
| 12 | Balch–Peterson–Shonkwiler | CORRECTED (DOI contains 2020, not 2021) | Volumes of balls in 3-dim lens spaces. Tangential. |
| 13 | Aldous–Blanc–Curien | VERIFIED, updated (Toulouse 34(5), 2025) | Random distance distribution. Tangential. |
| 14 | Rosenblatt–Seymour | VERIFIED | |
| 15 | Gray–Vanhecke; Sunada; Milnor; Patterson; BBI; Hatcher 1.40 | All VERIFIED | Sunada and Milnor end pages are not in Crossref. |

No item was FABRICATED. Several guessed DOIs (Kneser, Cannarsa–Czarnecki, Herman–Pakianathan) were wrong in my first probes. The correct ones below come from Crossref bibliographic search.

---

## 1. MathOverflow 65279

URLs fetched:
- https://api.stackexchange.com/2.3/questions/65279?site=mathoverflow&filter=withbody
- https://api.stackexchange.com/2.3/questions/65279/comments?site=mathoverflow&filter=withbody
- https://api.stackexchange.com/2.3/questions/65279/answers?site=mathoverflow&filter=withbody

Canonical page: https://mathoverflow.net/questions/65279/homometric-rightarrow-isometric (the page itself was not fetched, only the API).

- **Author and title:** Joseph O'Rourke (user 6094), "Homometric $\Rightarrow$ isometric?".
- **Posted:** 2011-05-17 23:07 UTC (creation_date 1305673624). Last edited 2017-04-13 (by the community user). Last activity 2012-08-20.
- **Tags:** mg.metric-geometry, isometries, riemannian-geometry, manifolds, geometry.
- **Score and views:** score 7, 895 views.
- **Answers:** 0 (answer_count 0, is_answered false).
- **License:** CC BY-SA 3.0.

### Question, faithful paraphrase
There is a mapping between two Riemannian manifolds M1 and M2. For each x1 in M1, the codimension-1 measure of the set of points at distance d from x1 equals that of the set at distance d from the corresponding x2 in M2, for all d>0. Such manifolds are called "homometric". Does this imply they are isometric?

Short quoted fragments:
- "for all $d>0$"
- "a precise definition of the appropriate 'measure'" (via the comments)
- "Say then the two manifolds are *homometric*."
- "as few assumptions as possible"
- "my manifolds are not smooth"

Details:
- **Correspondence:** the map x1 → x2 is just a correspondence. No bijectivity, continuity or isometry is stated.
- **2-manifolds:** the condition means that circles of radius d have the same circumference.
- **Discrete spheres:** "When only a discrete set of points are at distance d from x1", O'Rourke "would like the cardinality of that set to match", while conceding that "perhaps this is too much to ask".
- **Assumptions:** O'Rourke prefers as few as possible (even non-smooth, e.g. polyhedral manifolds). He would be happy with any insight under any assumptions. In the comments he says he'd "be quite happy" with smooth Riemannian manifolds.
- **Completeness and compactness:** neither is stated anywhere in the question or the comments. The Lean formalisation (item 3) states explicitly that there is no completeness requirement.
- **Motivation:** homometric sets in crystallography. He cites Rosenblatt–Seymour 1982 and MO 31741 ("Largest pair of homometric Golomb rulers?").
- **Addendum (dated 18 Aug 2012):** James Cranch suggested mimicking discrete homometric pairs by manifolds, then deleted his sketch. The addendum points to Petrunin's follow-up MO 65491.

### Comments (all 10 retrieved, UTC)
1. 2011-05-17 23:14, James Cranch: asks how distances and measures are defined. A Riemannian structure would ordinarily need smoothness.
2. 2011-05-17 23:32, O'Rourke: he means shortest-path metrics, e.g. polyhedral manifolds. He would be happy with smooth Riemannian manifolds.
3. **2011-05-18 00:31, Theo Johnson-Freyd:** "measure" must be codimension-1. For a closed set C in a Riemannian manifold M, let C_ε be the set of points within distance ε of C. Then the size of C is d/dε at ε=0 of Vol(C_ε). More generally, the n-th Taylor coefficient in ε gives a codimension-n measure (up to a global constant).
4. 2011-05-18 00:33, Theo Johnson-Freyd: M1 and M2 should come with Riemannian geometry, and the question should be edited to say so.
5. 2011-05-18 01:18, O'Rourke: accepts the clarification.
6. 2011-05-18 22:23, Anton Petrunin: he suspects a pair of homometric flat tori. For flat tori, homometricity reformulates in terms of Voronoi domains of the lattices.
7. 2011-05-18 23:10, O'Rourke: thanks Petrunin.
8. 2011-05-20 07:33, Roland Bacher: a discrete analogue is distance-regular graphs with the same parameters.
9. 2011-05-21 00:13, O'Rourke: points to MO 65491 and says a positive resolution there would answer his question.
10. **2012-08-18 10:04, Benoît Kloeckner:** (a) for smooth Riemannian manifolds, homometricity is equivalent to matching ball volumes, by integration; (b) small-ball volume is asymptotically Euclidean, with the second term governed by scalar curvature, so a homometric map preserves scalar curvature. This is the only Kloeckner comment.

(The API returned 10 comments in total, listed chronologically.)

**Relevance to our paper.** Our answer is negative for compact homogeneous Riemannian manifolds, which is stronger than the original question, since the original does not require compactness or completeness. The definition used is the Johnson-Freyd one (derivative of tube volume at ε=0). Kloeckner's comment is consistent with our setting: ball-volume equality is equivalent to sphere-size equality, and equal scalar curvature is automatic for homogeneous spaces with equal profiles. The discrete-cardinality clause is vacuous for 16-manifolds where all spheres are infinite.

## 2. MathOverflow 65491

URL fetched: https://api.stackexchange.com/2.3/questions/65491?site=mathoverflow&filter=withbody (and its /answers endpoint).

- **Author and title:** Anton Petrunin (user 1441), "Voronoi cell of lattices with the same profile". Posted 2011-05-20 00:48 UTC.
- **Score, views and answers:** score 22, 870 views, 1 answer.
- **Question:** the profile of a body V is p_V(r)=vol(V∩B_r(0)). Can the Voronoi cells of two lattices have the same profile without being isometric?
- **Stated link:** "inspired by" MO 65279.
- **Only answer:** O'Rourke, 2014-01-26, "a trivial comment (not an answer)". It shows two non-congruent convex bodies with the same profile (picture) and says the challenge is to do this for lattice Voronoi cells. The question is therefore still unresolved on MO.

**Relevance.** It is a flat-torus reformulation of 65279. If solved positively, it would give homometric non-isometric flat tori. Ours is a different construction (homogeneous, non-flat). It should be cited as related work.

## 3. GitHub PR 173388

URLs fetched:
- https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/173388
- https://raw.githubusercontent.com/lefttosolve2/open-math-agents/a6fbd5412b0df5d80cef595456a7ea0e06ce463a/proofs/mo-65279.lean
- https://raw.githubusercontent.com/lefttosolve2/open-math-agents/a6fbd5412b0df5d80cef595456a7ea0e06ce463a/statements/mo-65279.lean
- https://api.github.com/repos/lefttosolve2/open-math-agents/commits?path=statements/mo-65279.lean&per_page=5

A GitHub 429 occurred on the first raw fetch and a 500 on the commits API. Both succeeded after waiting 30–40 s.

- **Title:** "[batch] 29 statements with their proofs (codex)".
- **User login:** alireza-karimi (head repo alireza-karimi/open-math-agents, branch oma/batch-auto-codex-20261201-135415).
- **State:** closed, merged.
- **Created:** 2026-12-01T19:54:23Z. **Merged:** 2026-12-02T05:41:21Z.
- **merge_commit_sha:** `a6fbd5412b0df5d80cef595456a7ea0e06ce463a`.
- **Body (verbatim fields):** "Agent: codex", "Model: gpt-6.2-sol", "58 files sent as one batch (#164313): 29 statements, 29 proofs." The model name is as stated in the PR. I cannot verify it independently.
- **Files:** proofs/mo-65279.lean (16,556 bytes) and statements/mo-65279.lean (3,192 bytes) both exist at the merge commit.
- **Latest commit touching statements/mo-65279.lean:** `a76257af31daa8d73bd20306ad2975c3152e8e64`, dated 2026-12-01T19:54:17Z, message "[batch] 29 statements with their proofs (codex)". It is the only commit the API returned for that path, and it equals the PR head SHA in the PR's statuses_url. The path history therefore has one commit.

### What the formal statement says (statements/mo-65279.lean)
- It is a Lean 4 / Mathlib statement `OMA.S_mo_65279.main`, left as `sorry`.
- **Objects:** second-countable topological manifolds X, Y (charted spaces over Euclidean space, any dimensions n1, n2). The metric must be intrinsic (infimum of lengths of continuous curves). Its docstring says "There is no completeness requirement."
- **Volume:** Hausdorff measure in the manifold's dimension, normalised to Lebesgue measure in Euclidean space.
- **Sphere size:** right derivative at 0 of the volume of the closed r-neighbourhood of the sphere, as in Johnson-Freyd's comment. The volume must be finite near 0.
- **Hypothesis:** a map f : X → Y such that all sphere profiles agree, with equal cardinality when a sphere is discrete.
- **Conclusion:** `Nonempty (X ≃ᵢ Y)`.

### The counterexample (proofs/mo-65279.lean, theorem `OMA.disproof`)
- X = the punctured plane ℝ²∖{0} with the induced length metric, which is intrinsic because paths can detour around the origin. Y = ℝ².
- f = the inclusion `Subtype.val`. The profile of a sphere of radius r about any point is 4π·r in both spaces (`4 * unitDiskArea * r`). The punctured tube volume equals the plane's, since deleting a point does not change volume.
- The spaces are not isometric because the punctured plane is not complete. The Lean file proves this via `punctured_not_isometric`, using that completeness would make the image closed, but it is dense and not closed.
- The file's own docstring says "completeness distinguishes the two spaces."

**Assessment.** The formal "disproof" is a valid negative answer to the question as literally stated (no completeness). It is trivial and exploits incompleteness. It does not touch the compact or complete case, which is what our paper addresses. Our paper should state clearly that the cheap counterexample exists and that ours is compact, homogeneous, and genuinely different. No proof of the Lean statement is in this PR. The file is a disproof of the statement as formalised, and the statement is a formalisation by an AI agent, not O'Rourke's text.

## 4. Kneser 1955

URLs fetched: Crossref bibliographic search (query "Kneser Einige Bemerkungen ... Flächenmaß") returning https://doi.org/10.1007/bf01900510. The Springer page was not read.

- **Authors, title:** Martin Kneser, "Einige Bemerkungen über das Minkowskische Flächenmaß".
- **Journal:** Archiv der Mathematik 6, issue 5 (Aug 1955), pages 382–390.
- **DOI:** 10.1007/BF01900510. Note that 10.1007/BF01900507 resolves to Levi's paper, so do not use that.
- **Content:** per Cannarsa–Czarnecki (item 7), Theorem A cites [Kn55, Satz 3] and [Fed, Thm 3.2.39]. The statement is that a compact p-rectifiable subset M of ℝⁿ (Lipschitz image of a compact subset of ℝᵖ) has lim L^n(B(M,t))/(ω_{n−p} t^{n−p}) = H^p(M). Kneser's own text was not seen, so the Satz number and exact form are UNVERIFIED primary-side.
- **Relevance:** Euclidean only. For Riemannian manifolds see items 5 and 7.

## 5. Federer, Geometric Measure Theory (Springer, Grundlehren 153, 1969)

URLs fetched:
- https://en.wikipedia.org/wiki/Minkowski_content
- https://arxiv.org/html/2504.03339v2
- Cannarsa–Czarnecki preprint https://cvgmt.sns.it/media/doc/paper/1037/art_minkowski_content_reachable.pdf

- **3.2.39 (VERIFIED, secondary):** Wikipedia (p. 275) states that if A is a closed m-rectifiable subset of ℝⁿ (image of a bounded subset of ℝᵐ under a Lipschitz map), then the m-dimensional Minkowski content exists and equals H^m(A). Cannarsa–Czarnecki state it for compact p-rectifiable M, citing 3.2.39.
- **Numbering discrepancy:** arXiv 2504.03339 cites "Theorem 3.2.29" for the same statement. That is almost certainly a typo.
- **3.2.46 (PARTIAL):** Cannarsa–Czarnecki say "Federer explains how to extend the theory of Hausdorff measures to Riemannian manifolds [Fed, paragraph 3.2.46]". They also cite Federer p. 281 for the setting of a continuous metric tensor F on an open set of ℝⁿ with Lipschitz-curve distance d_F. I could not confirm a statement that Hausdorff measure equals Riemannian volume, so this exact claim is UNVERIFIED. Ideally someone should check the book.
- **Caveat for our paper:** 3.2.39 is Euclidean. The Riemannian case needs either charts with bi-Lipschitz constants tending to 1, or Cannarsa–Czarnecki Thm 2.3. Distance spheres must also be shown rectifiable. For a compact manifold, a sphere is contained in the image of the (smooth, hence locally Lipschitz) exponential map on a Euclidean sphere, so it is rectifiable, but this should be said explicitly. Federer's rectifiable notion (Lipschitz image of a bounded subset of ℝᵐ) passes to subsets.

## 6. Villa

URLs fetched: Crossref https://api.crossref.org/works/10.1007/s10231-008-0093-2. The Springer page redirected to a login. A web search found only the abstract.

- **Emanuele Villa**, "On the outer Minkowski content of sets", Annali di Matematica Pura ed Applicata 188(4), 619–630, published online 2008-12-24, print 2009. DOI 10.1007/s10231-008-0093-2. VERIFIED.
- **Abstract (paraphrase from search snippet):** gives general conditions, stable under finite unions, for the existence of the outer Minkowski content of Borel subsets of ℝ^d. They also ensure existence of the (d−1)-dimensional Minkowski content of the boundary.
- **Theorem 2.1:** UNVERIFIED (full text unavailable).
- **Reference list from Crossref (8 items):** Ambrosio–Colesanti–Villa (Math. Ann. 342, 2008), Hug–Last–Weil, Federer GMT (1969), Ambrosio–Fusco–Pallara, Federer "Curvature measures", Rataj (two items), Stachó. No Kneser.
- **Relevance:** weak. It concerns the outer Minkowski content of d-dimensional sets in ℝ^d, not Kneser-type results on Riemannian manifolds. It can be cited at most for the one-sided content.

## 7. Cannarsa–Czarnecki

URLs fetched: Crossref (works/10.1007/s00229-010-0334-8) and the cvgmt preprint above.

- **Authors:** Piermarco Cannarsa, Marc-Olivier Czarnecki. "Minkowski content for reachable sets".
- **Journal:** manuscripta mathematica 131(3–4), 507–530 (2010), online 2010-01-27. DOI 10.1007/s00229-010-0334-8.
- **Thm A (Kneser; Federer 3.2.39):** compact p-rectifiable M ⊂ ℝⁿ has lim L^n(B(M,t))/(ω_{n−p}t^{n−p}) = H^p(M). Their abstract credits Kneser 1955.
- **Thm 2.3 / Thm C (Riemannian):** Ω ⊂ ℝⁿ open, F : Ω → positive definite matrices continuous, d_F the associated distance (Lipschitz curves). For M compact p-rectifiable in Ω, lim L^n(B_{d_F}(M,t))/(ω_{n−p}t^{n−p}) = H^p_F(M). This uses Lebesgue measure L^n and an "adapted", non-intrinsic Hausdorff measure H^p_F with weight |det F|^{−1/2p}.
- **Caveats:** they stress that the result does not hold with the intrinsic H^p_{d_F} (example F=λ²·Id). They also say there has apparently been no strict extension of Kneser's result to the Riemannian setting beyond this. To use it for our Riemannian volume you must convert: with Riemannian volume √det F · L^n in place of L^n, the adapted measure becomes the intrinsic Hausdorff measure. This conversion is my inference and is not stated in their paper.
- **Also cited there:** Gray–Vanhecke, "The volumes of tubes in a Riemannian manifold", Rend. Sem. Mat. Univ. Politec. Torino 39 (1981), 1–50. That paper treats regular sets.
- **Verdict:** CORRECTED metadata (year 2010, manuscripta math. 131, DOI as above). It is the closest published source for a Riemannian Kneser theorem, but local and Euclidean-chart-based.

## 8. Aydın–Iacobelli

URLs fetched: https://arxiv.org/abs/2402.13164, https://arxiv.org/pdf/2402.13164 (v2, 21 May 2025), Crossref 10.1016/j.aim.2025.110311.

- **Ata Deniz Aydın, Mikaela Iacobelli.** Advances in Mathematics 474, article 110311, July 2025. DOI 10.1016/j.aim.2025.110311. VERIFIED.
- **Title:** arXiv v1 abstract page says "Asymptotic quantization on Riemannian manifolds via covering growth estimates"; the v2 PDF and journal say "Asymptotic quantization of measures on Riemannian manifolds via covering growth estimates". Use the journal title.
- **Appendix A (pp. 28–29), "Relation between covering growth and Minkowski contents of spheres":**
  - Definition A.1: for a d-dimensional Riemannian manifold M and compact A, the m-dimensional Minkowski content (m ≤ d) is the limit of vol_M(A_r)/(constant · r^{d−m}) as r → 0+, with upper and lower versions.
  - It states, without a citation, that for m-rectifiable A the content exists and equals Hausdorff measure. It also states, again uncited, that for geodesic spheres the content equals the derivative of vol_M(B_R(x0)) in R.
  - Prop A.2: the covering number N(A;r)·r^m is comparable to the content as r → 0+ (constant depending on d and m). Lemma A.3: vol(B_r(x))/(ω_d r^d) → 1 uniformly on compact sets.
- **Relevance:** only as a pointer. It asserts the needed fact but gives no proof or reference, so it is not a substitute for Kneser/Federer or Cannarsa–Czarnecki.

## 9. Mémoli 2011

URL fetched: Crossref 10.1007/s10208-011-9093-5. VERIFIED.
Facundo Mémoli, "Gromov–Wasserstein Distances and the Metric Approach to Object Matching", Foundations of Computational Mathematics 11(4), 417–487 (online 2011-04-30). Relevance: background for metric measure spaces and distance distributions. Not directly needed.

## 10. Mémoli–Needham

URLs fetched: https://arxiv.org/pdf/1810.09646 (v5, 18 Jul 2022; full text read), Crossref 10.1111/sapm.12526.

- **Metadata VERIFIED:** Facundo Mémoli, Tom Needham, "Distance distributions and inverse problems for metric measure spaces", Studies in Applied Mathematics 149(4), 943–1001 (Aug 2022), DOI 10.1111/sapm.12526.
- **Framework:** the paper studies local distance distributions h_X(p,r) (ball volume as a function of r at each point p) and global distributions H_X. It poses inverse problems (Glo), (Hom), (Sph), (Loc). In particular: does L^h(X,Y)=0 imply X ≅ Y?
- **Riemannian results:**
  - Lemma 3.16 (Taylor expansion of h_X(p,r) with scalar curvature, from Gray–Vanhecke).
  - Cor. 3.17: closed surfaces with equal global distance distribution (LH=0) are diffeomorphic.
  - Theorem 8: 2-dim constant-curvature surfaces are determined up to diffeomorphism by global distribution, and up to isometry if κ>0.
  - Prop 3.19: two generic Riemannian metrics on a closed surface with equal local distributions h_{g1}=h_{g2} over X × ℝ are equal.
  - Prop 3.13 (Ricci ≥ d−1) and Example 3.9 (sphere characterisation and failure).
- **Nonisometric pairs with equal DISTRIBUTIONS:** Example 3.9 (surfaces close to the sphere, equal global H, not isometric). Example 3.18 (flat tori, equal local distributions at the base point). Both are in dimension 2.
- **Flat tori in Example 3.18 (potential error):** T has lattice generated by u=(1,0), v=(1/3,1). T′ has lattice generated by u=(1,0), v′=(2/3,1). Reflecting T in the vertical axis sends the lattice to ⟨(1,0),(−1/3,1)⟩ = ⟨(1,0),(2/3,1)⟩, which is the lattice of T′. The two tori therefore seem to be isometric via an orientation-reversing isometry, contradicting the paper's claim that T ≄ T′. The paper itself says the triangles are "differing by a reflection". This is my own hand check and has not been confirmed by the authors. Do not cite Example 3.18 as a non-isometric pair without independent verification. It is also relevant to our construction, which uses the reflection (x,y)→(x,y⁻¹).
- **Compact homogeneous spaces:** the only statement is the flat torus example above (homogeneity used only to reduce H to h at one point). No theorem about compact homogeneous spaces in general.
- **Open question that we answer:** I did not find a stated question that matches ours exactly. The inverse problem (Glo) for local distance distributions in the Riemannian category, for dimension ≥ 3, is the closest. Table 1 in the discussion records which entries are open, but the glyphs were lost in text extraction, so I could not read which Riemannian cells are open. This should be checked visually in the PDF. Our pair, if correct, gives a negative answer to (Glo) for local distributions in the compact Riemannian category (dimension 16), provided the isometry f of the construction yields h_X(x,r)=h_Y(f(x),r).
- **Question 3.15:** whether curvature assumptions in Theorem 6 and Prop 3.13 can be removed. Not ours.

## 11. Herman–Pakianathan

URLs fetched: Crossref bibliographic search; arXiv 1407.5607 (found by web search; abstract page content not directly fetched).

- **Correct entry:** Mark Herman, Jonathan Pakianathan, "On the distribution of distances in homogeneous compact metric spaces", Topology and its Applications 193 (2015) 97–99, DOI 10.1016/j.topol.2015.06.011. arXiv 1407.5607.
- **Topic (from search snippets):** the average distance in a homogeneous compact metric space and its relation to the diameter, with extensions to vertex-transitive graphs and compact homogeneous Riemannian manifolds. It is not about homometry or ball-volume functions.
- **Relevance:** tangential. Cite only as related work on distance distributions of homogeneous spaces.

## 12. Balch–Peterson–Shonkwiler

URLs fetched: Crossref, arXiv 2004.13196 (via web search).

- **Brenden Balch, Chris Peterson, Clayton Shonkwiler**, "Distributions of distances and volumes of balls in homogeneous lens spaces", Differential Geometry and its Applications 74, 101712 (Feb 2021).
- **DOI:** 10.1016/j.difgeo.2020.101712. The DOI contains "2020", although the issue date is 2021.
- **Content:** distance distributions and ball volumes for 3-dimensional homogeneous lens spaces L(n;1). L(n;1) and L(n;n−1) are isometric. The abstract is as summarised by a search engine and was not read from the arXiv page.
- **Relevance:** tangential (ball-volume computations in homogeneous spaces).

## 13. Aldous–Blanc–Curien

URLs fetched: https://arxiv.org/abs/2403.10926 (metadata), Crossref bibliographic search.

- **David J. Aldous, Guillaume Blanc, Nicolas Curien**, "The distance problem on measured metric spaces", arXiv 2403.10926 (2024-03-16). Published in Annales de la Faculté des sciences de Toulouse: Mathématiques 34(5), 1345–1365, 2025, DOI 10.5802/afst.1835.
- **Abstract (from the arXiv page):** which distributions arise as the distance between two typical points in some measured metric space. They conjecture every distribution with a density whose support contains 0 does.
- **Relevance:** tangential. It concerns global distance distributions and realisability, not local/homometric uniqueness.

## 14. Rosenblatt–Seymour

URL fetched: Crossref 10.1137/0603035. VERIFIED.
Joseph Rosenblatt, Paul D. Seymour, "The structure of homometric sets", SIAM Journal on Algebraic and Discrete Methods 3(3), 343–350 (Sept 1982). Relevance: origin of the term "homometric" cited by O'Rourke.

## 15. Standard references

| Reference | Result | Status |
|---|---|---|
| Gray & Vanhecke, "Riemannian geometry as determined by the volumes of small geodesic balls", Acta Math. 142 (1979) 157–198, DOI 10.1007/BF02395060 | Crossref confirms authors, title, volume and pages | VERIFIED |
| Sunada, "Riemannian coverings and isospectral manifolds", Ann. of Math. 121(1) (1985) 169–186, DOI 10.2307/1971195 | Crossref gives start page 169 only. The end page 186 is from memory. | VERIFIED (end page unconfirmed) |
| Milnor, "Eigenvalues of the Laplace operator on certain manifolds", PNAS 51(4) (1964) 542, DOI 10.1073/pnas.51.4.542 | Crossref confirms; it is a one-page note | VERIFIED |
| Patterson, "Ambiguities in the X-ray analysis of crystal structures", Phys. Rev. 65 (1944) 195–201, DOI 10.1103/PhysRev.65.195 | Confirmed (issue 5–6, March 1944) | VERIFIED |
| Burago–Burago–Ivanov, A Course in Metric Geometry, GSM 33, AMS 2001 | Chapters appear in Crossref (DOIs 10.1090/gsm/033/xx) with year 2001. No whole-book Crossref record was examined. | VERIFIED (chapter-level) |
| Hatcher, Algebraic Topology, Prop. 1.40 | Free PDF read: if a group action satisfies the covering-space-action condition, then (a) Y → Y/G is a normal covering, (b) G is the deck group if Y is path-connected, (c) G ≅ π1(Y/G)/p*π1(Y) if Y is also locally path-connected. | VERIFIED |

URLs fetched for item 15: Crossref works for 10.1007/BF02395060, 10.2307/1971195, 10.1073/pnas.51.4.542, 10.1103/PhysRev.65.195, 10.1090/gsm/033/01 etc.; https://pi.math.cornell.edu/~hatcher/AT/AT.pdf.

## Corrections to carry into the bibliography
1. Kneser DOI is 10.1007/BF01900510 (not ...507).
2. Cannarsa–Czarnecki is manuscripta math. 131 (2010) 507–530, DOI 10.1007/s00229-010-0334-8.
3. Herman–Pakianathan title is "On the distribution of distances in homogeneous compact metric spaces", DOI 10.1016/j.topol.2015.06.011. It is not about homometry.
4. Balch et al. DOI is 10.1016/j.difgeo.2020.101712 (volume 74, year 2021).
5. Aydın–Iacobelli title uses "of measures" in the journal version.
6. Aldous–Blanc–Curien: Ann. Fac. Sci. Toulouse Math. (6) 34(5) (2025) 1345–1365, DOI 10.5802/afst.1835.
7. Federer: use 3.2.39. Do not copy "3.2.29" from arXiv 2504.03339.
8. Do not cite Mémoli–Needham Example 3.18 as non-isometric tori without checking: the two tori look isometric by reflection.
9. The GitHub Lean "disproof" uses the incomplete punctured plane. Mention it only as a degenerate counterexample to the uncompleted question.
