# Extremal Monotone Paths in Domino Tilings and Square-Free Grids

**Research report · v1.0.0 · 16 December 2026**

[Read the paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Result register](RESULTS.md) · [中文总结](SUMMARY.zh-CN.md) · [Reproduce](REPRODUCIBILITY.md) · [Release files](https://github.com/AustrianArtPainter/extremal-domino-paths/releases/tag/v1.0.0)

How many northeast lattice paths can use the edges of a single domino tiling? On a $12\times12$ board two horizontal rows and a vertical remainder give **18,666 paths**. Either uniform orientation gives **18,564**. The same improvement works on every square of side $2k$ for $k\ge6$. The paper determines the exact transition and proves growth of order $\varphi^{4k}/\sqrt{k}$.

A second question permits any path family whose **union** misses at least one edge of every unit cell. Let $\Lambda$ be its maximum size and $D$ the maximum supported by one tiling. The [question of Principal Ultrafilter](https://math.stackexchange.com/questions/5147538/square-free-lattice-paths-and-domino-tilings) asks whether $D=\Lambda$ on every positive even-area rectangle. **The general question remains open in this work.**

## Proven ranges in the paper

Write $1\le m\le n$ and assume even area.

| Range | Conclusion | Evidence |
|---|---|---|
| $n+4\ge8m$ | Exact equality, value and all maximizing families | Analytical proof and Lean |
| $m\le14$, all lengths | Exact equality and value | Lean, including finite proof terms and tail |
| $15\le m\le22$, all lengths | Exact equality and value | Integer certificates and infinite-tail induction |
| All dimensions | A family maximal by inclusion has a common tiling iff all its paths have even area | Mathematical proof and Lean |

Two additional conclusions have separate proofs outside the Lean coverage. For $m\ge20$, [integer and rational comparisons](supplement/four.md) and the [sharper cutoff](supplement/slope.md) give the same classification as the long-board theorem for $n\ge4\min\{m-5,m-\lfloor m/320\rfloor+4\}$. In particular, $n\ge4m-20$ suffices.

For $0<\lambda<\varphi$ fixed, an [additional mathematical argument](supplement/even.md) gives exact equality for heights $2s$ and $2s+1$ and $m\le\lambda s$ for all sufficiently large $s$. It gives no numerical threshold.

## Start here

From the extracted complete archive or repository root, use Python 3.10 or later.

~~~sh
python3 -I -B check/verify.py
~~~

This checks file digests, witnesses, dependencies between table entries, stored audit outcomes and the polynomial tail. It relies on archived leaf and Lean results. For a small actual tree replay add `sample`. For all leaves use `full` with a C++20 compiler. [Detailed instructions](REPRODUCIBILITY.md) cover clean Lean builds, external checking, negative controls and small counterexamples.

* [Technical notes](supplement/README.md) give additional arguments in Chinese, including sharp packing bounds, staircase selection and obstructions to specific encoding strategies.
* [Limitations](LIMITATIONS.md) distinguish whole boards, partial packings, weighted endpoints and conditional statements.
* [AI contribution statement](AI_CONTRIBUTIONS.md) explains who did what. The report has no personal byline and has not undergone human peer review.

## Citation and rights

Cite by title. *Extremal Monotone Paths in Domino Tilings and Square-Free Grids*. Research report, version 1.0.0, 16 December 2026. [Versioned GitHub release](https://github.com/AustrianArtPainter/extremal-domino-paths/releases/tag/v1.0.0). Machine-readable metadata are in [CITATION.cff](CITATION.cff).

No additional copyright license is granted with this release. Public access does not imply an open-source or open-content license. External dependencies and cited works retain their respective terms.
