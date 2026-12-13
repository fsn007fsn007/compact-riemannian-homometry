# Compact homogeneous homometric Riemannian manifolds that are not isometric

This repository contains the paper and the Lean 4 formalisation for a compact, homogeneous counterexample to
J. O'Rourke's MathOverflow question 65279, "Homometric ⇒ isometric?".

- `paper/`: LaTeX source and PDF, version 0.2. DOI reserved on Zenodo: 10.5281/zenodo.25139299 (resolves once the record is published).
- `lean/`: the Lean development (`Homometry/`), the pinned project files, and `Audit.lean`.
- `evidence/`: verification evidence recorded at build time, and copies of the upstream Left to Solve files.
- `reports/`: the reference verification and the adversarial novelty search.
- `CHANGELOG_v0.2.md`: the mathematical correction ledger for v0.1 → v0.2.
- `MANIFEST.sha256`: SHA-256 hashes of every file in this release.

## The result

Let P ⊂ SU(3) be the Frobenius group of order 21, χ : P → Z/3 its abelianisation, and set
H = {(x,y) : χ(x) = χ(y)} and K = {(x,y) : χ(x) = −χ(y)} ⊂ P × P.
H and K are non-isomorphic groups of order 147, and the partial inversion (x,y) ↦ (x,y⁻¹) maps H onto K.
This map is an isometry of G = SU(3) × SU(3) with a product of bi-invariant metrics.

X = H\G and Y = K\G are compact, connected, homogeneous Riemannian 16-manifolds with these properties:
- **Equal tubes:** for every centre and radius, the closed t-neighbourhoods of corresponding distance spheres have equal volume, for every t.
- **Different topology:** π₁(X) ≅ H ≇ K ≅ π₁(Y).

## Relation to earlier work

The formal statement `OMA.S_mo_65279.main` was already refuted on 2 December 2026, by the punctured plane against the plane
(lefttosolve2/open-math-agents, PR #173388). Ours is **not** the first refutation. What it adds is a counterexample that is compact,
complete and homogeneous. See §1.3 and §6 of the paper.

## Formal verification

```
theorem Homometry.R5.disproof : ¬ OMA.S_mo_65279.Statement
'Homometry.R5.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **What `Statement` is:** the body of the upstream `OMA.S_mo_65279.main`. It is compared textually in §6.1 of the paper; no compiled
  definitional-equality check was made.
- **What is and isn't formalised:** see the theorem-to-Lean table in §6.3 of the paper. Several statements of the paper are labelled *informal* there.

### Reproducing

Requirements: `elan` and git. TauCeti is built from source; its trusted cache had no entry for this commit.

```sh
git clone https://github.com/TauCetiProject/TauCeti.git
cd TauCeti
git checkout 70fb755e0776a053b84cda67f170d87bb5b361d8
git apply ../lean/TAUCETI_LOCAL_DIFF.patch   # adds [[lean_lib]] name = "Homometry"
cp -r ../lean/Homometry ./Homometry
cp ../lean/Audit.lean ./Audit.lean
# lean-toolchain must be leanprover/lean4:v4.37.0-rc2, lake-manifest.json as in ../lean/
lake exe cache get || true                  # Mathlib cache, if available
lake build Homometry.R5.A.Disproof
lake env lean Audit.lean                    # every line must report [propext, Classical.choice, Quot.sound]
```

The recorded build (`evidence/README_EVIDENCE.md`) was run on a machine that no longer exists. It has not been repeated
independently; this package contains everything needed to do so.

The `Homometry/` tree here is the built tree minus one retired scratch file, `Homometry/R5/C/old/Pinned.lean`, which is never imported.
The hashes of the built tree are in `evidence/sha256_pod_tree.txt`.

## Licences and attribution

- `lean/Homometry/R5/Official.lean` reproduces the statement file of lefttosolve2/open-math-agents (Apache-2.0).
- `lean/Homometry/R5/D/Vendor/*` are copies, with minor syntactic changes, of files from TauCeti PR #57213
  (© 2026 The Tau Ceti contributors; Apache-2.0; authors Axel Delaval, Zhiyuan Zhang, Leheng Chen). The disproof does not import them.
- Lean code, scripts and other non-manuscript files by the author: Apache License 2.0 (`LICENSE`).
- The manuscript (`paper/`): Creative Commons Attribution 4.0 International (`LICENSE-CC-BY-4.0`).
- Third-party files keep their own licences; see `NOTICE`. How to cite: `CITATION.cff`.

## AI disclosure

OpenAI ChatGPT (GPT-6.2, chat mode) contributed substantially to the mathematical discovery, proof development, formalisation,
literature investigation and manuscript preparation. AI tools were also used to improve the English wording, as English is not the
author's first language. The author takes responsibility for the final manuscript.
