# Editorial and visual inspection: v0.2

- **Compiler:** Tectonic 0.17.0 (XeTeX engine).
- **Final compile:** 0 errors, 0 undefined references or citations, 0 overfull boxes. Underfull warnings appear only in ragged-right text.
- **PDF:** 20 pages, A4. pdfinfo reports Title, Author, Subject and Keywords.
- **Rendering:** every page was rendered at 60–70 dpi with poppler `pdftoppm` and inspected individually. Pages 10–13 were re-inspected after the layout fixes.

## Issues found and fixed during inspection

| Page | Issue | Fix |
|---|---|---|
| 5 | Wording "g times an element of (E⁻¹−I)n" | Now "g·(E⁻¹−I)n, N written additively" |
| 7 | Overfull display in the proof of Prop. 3.4 | Split into a two-line gather |
| 10–11 | The "Exceptional radii" heading was orphaned at the foot of a page | needspace before the heading |
| 12–13 | The Lean table could not break and left half a page blank; its header was separated from the body | ltablex, a repeated header, and needspace before §6.3 |
| 12 | Full 40-hex commit hashes overflowed the margin | Set with `\path` from xurl, which allows line breaks |
| 13 | Table row overstated the scope of HasSphereProfile | Now "every centre x ∈ X, the base point of Y" |

## Remaining

- **Red label:** "Version 0.2 — pre-release, not for circulation" stays until the author releases the paper.
- **Spelling:** British throughout (centre, neighbourhood, normalised, formalisation).
- **Accessibility:** some math glyphs lack ToUnicode maps (standard for Latin Modern math). This affects text extraction only, not appearance.
