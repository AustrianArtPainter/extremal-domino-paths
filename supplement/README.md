# Mathematical notes and examples

These are selected mathematical sections from the project, mostly in Chinese. They are supporting notes, with equation numbers retained for cross-reference. Each note defines its own letters. Some narratives refer to earlier examples by name. Use the [result register](../RESULTS.md) for the exact assertions covered by this release. A question mark, a proposed strengthening or an unmet hypothesis does not supply a proof. The English paper has no dependency on these notes. Its term *square-free* refers to the union of the paths.

## Long rectangles and local obstructions

* [Fourfold bound](four.md), [odd heights](four-odd.md), [integer certificate](pascal.md), [rounding and threshold](slope.md). Entry C05 uses the bounded-width theorem through width 19 and the [rational series checks](../check/ratios). The explicit threshold is sufficient. Keep both the additive correction and the floor.
* [Explicit long-board inequalities](unified.md), [compact-slope estimates](elementary.md), [eventual exactness below the critical ratio](even.md). The estimates in the second note use the elementary step-weight bound (3) of the third note. That bound is established without its asymptotic inputs. Only the explicit aspect-ratio theorem in the first note belongs to the Lean development.
* [Two-row obstructions](two_rows.md) include the 15 by 6 board and an infinite family. The independent-set rule fails already on the displayed 9 by 6 example. Neither negative result bounds the unrestricted tiling maximum from above.

## Geometry and counts

* [Canonical reduction](ribbon.md), [ideals and antichains](antichains.md), [chain projections](diagonal.md), [reachable versus geometric chains](shadow.md). Missing an entire interior segment matters even when the endpoints of two blocks are ordered.
* [Conserved flows](chain.md), [staircase increments and dynamic programming](stairs.md), [square folding](fold.md), [holes](holes.md), [interface composition](frontier.md). A projection forgets the choices on empty cells.
* [Two-step model](cross.md), [extremal components](locks.md), [cycles](strands.md), [turns](bends.md), [disjoint boxes](bendbox.md). Pay attention to minimization among optimizers in the last note.
* [Adaptive upper bound](adaptive.md), [pair bound](pairs.md), [odd area](odd.md), [fifth column](five.md). The adaptive strategy can reselect a packing after each choice. A fixed packing has no such freedom.
* [Aligned blocks](axis.md), [one change of orientation](slides.md), [boundary band](band.md), [multiple changes](patches.md), [reduction](peel.md), [hitting a block](hit.md), [small components](small.md). The local comparison (185) in its full scope remains a question.
* [Boundary functional](flux.md), [critical inequality and equality cases](threshold.md). The objective sums over several endpoints.

## Simultaneous choice

* [Group budgets](channels.md), [reachable colors](gates.md), [single crossing](singlecross.md), [two outer strips](nested.md), [ordered removal of four sides](orders.md).
* [Common thresholds](flow.md), [variable left margin](flowcheck.md), [bottom](shift.md), [top](top.md), [two ends](sides.md), [one](first.md) and [two](second.md) initial pairs.
* [Arbitrary jumps under a ratio test](jumps.md), [neighbors](neighbors.md), [adjacent comparison](adjacent.md), [filters](filters.md), [wide range](wide.md), [segment estimates](segments.md), [low steps](linear.md), [high steps](beta.md). A sufficient test for all pairs can fail even when a consecutive-segment argument works. The two outer ranges concern different sufficient tests.

## Independent products and encoding

* [Network and powers](powers.md), [failure of a label bound](tags.md), [transport](transport.md), [nearby words](near.md), [witnesses](pivotal.md), [finite matching formula](products.md), [vertical strips](slabs.md), [coding whole types](batch.md). The board is fixed throughout. The column cuts of the example in (214) are at 2 and 4.
* The general matching rates have precedents in [Ahlswede and Cai, Theorems 4–6](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/133.pdf#page=6). Products of balanced flows give the finite matching formula by [Maystre, Theorems 4 and 5](https://gilbert.maystre.ch/assets/gmaystre_master_thesis.pdf#page=25). The finite formula and its proof are included for use on concrete board relations.
* The height-function background is discussed by [Saldanha and Tomei](https://arxiv.org/abs/math/9801111). Standard ideal/antichain bijections, symmetric chains, order comparisons, convex order, and finite entropy or support-function duality are treated as established methods. In particular, no priority is asserted for the general monotone-selection argument. A related two-stage comparison reduces to [Aubrun and Nechita, Proposition 2.5](https://arxiv.org/abs/0707.0211). The stronger coding question with specified cuts requires separate hypotheses.
* The geometric price convention is from the [Euclidean tensor preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L13-L58). The [modular shared-label result](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2030-L2066) concerns lower bounds on price. It gives no board comparison in this work. The preprint rules are not certified here. The elementary numerical failures in [tags](tags.md) can be checked directly from the displayed formula.

See [reproduction instructions](../REPRODUCIBILITY.md) for six executable checks. The scripts are supplementary to the English paper and do not search larger boards.
