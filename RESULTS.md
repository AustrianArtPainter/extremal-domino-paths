# Result register · v1.0.0

There are **33 grouped entries** below. They comprise 5 formal results, 21 reviewed mathematical results, 5 computer-assisted results and 2 conditional results. Some give several equivalent formulations. The counting unit is one labeled claim group, including applications of known theorems and counterexamples to auxiliary proposals. It is neither an estimate of novelty nor the count of Lean declarations. The [paper](paper/main.pdf) has **four main theorems**. Theorem 1 combines A01–A02, Theorem 2 uses A03, Theorem 3 is A04, and Theorem 4 combines A05 and C01.

Every board has positive integral dimensions. A path takes east and north unit steps from southwest to northeast. The union of a square-free family misses an edge of every unit cell. $\Lambda$ is its maximum cardinality, and $D$ maximizes the number of paths avoiding the interior seams of **one** full tiling on even area. For $s=\lfloor n/2\rfloor$, put $L(m,2s)=\binom{m+s}m$ and $L(m,2s+1)=\sum_{0\le j\le m/2}\binom{m-2j+s}{m-2j}$. Unless sorted dimensions are stipulated, coordinates are in the displayed orientation. Indices in sums start at zero where appropriate.

A geometric chain is a sequence of blocks whose successive northeast and southwest vertices satisfy $e_B\le s_C$ coordinatewise. $F_P(z)$ counts these chains by length, including the empty one. $H,V$ are horizontal and vertical. $S$ is the largest actual path count on the aligned southwest-vertical staircases in [the construction](supplement/stairs.md). Each [technical note](supplement/README.md) specifies its local symbols. A common count or bound is never a claim that the original family itself fits the resulting board.

## How to read the evidence

* **A** has a kernel proof, a recorded transitive axiom audit and additional replay checks. See [audit summaries](verification) and the [formal scope](paper/reproduce.tex).
* **B** has a mathematical proof and a separate AI review of the argument. This is not human peer review. Basic tools and directly implied results are credited in the entries and [background](supplement/README.md).
* **C** uses reproducible exact computations in addition to mathematical reductions. [Replay instructions](REPRODUCIBILITY.md) specify what is checked in each mode.
* **D** proves an implication under extra conditions. No universal existence of the certificate or other extra hypothesis is asserted.
* **E** is empirical. **F** is open, incomplete or withdrawn. Neither is counted above.

The revision codes below identify source snapshots in the research history for local traceability. They are opaque identifiers, not public commits or evidence of priority. Public proofs are linked directly and fixed by [v1.0.0](https://github.com/AustrianArtPainter/extremal-domino-paths/tree/v1.0.0) and the SHA-256 manifest. Auxiliary proof sections are presented with edited links and formatting. No entry claims worldwide priority.

## A · Formal results

### A01 · Uniform square threshold

For $k\ge1$, $D(2k,2k)=\binom{3k}k$ iff $k\le5$. A two-row reorientation beats that count for every $k\ge6$. At $k=6$ it gives 18,666 versus 18,564.

Two-row counts and A05 for the small cases. Resolves the square prediction of Liu and gives counterexamples to the general uniform-orientation question recorded by Walzer.

[Liu](v3_resume/Grid/Liu.lean) `1b7230fecb34` · [Sharp](v3_resume/Grid/Sharp.lean) `aae954e7d4e2` · [Kit](v3_resume/Grid/Kit.lean) `9f7d08d11f27`

### A02 · Square order with constants

For every $k\ge1$, $\varphi^{4k}/(80\sqrt{k})\le D(2k,2k)\le128\varphi^{4k}/\sqrt{k}$, $\varphi=(1+\sqrt5)/2$.

Diagonal construction, equal-part-count compositions and two-layer energy. See Bóna–Knopfmacher, Banderier–Hitczenko and Saloff-Coste–Zúñiga in the paper for the background.

[Liu](v3_resume/Grid/Liu.lean) `1b7230fecb34` · [Growth](v3_resume/Grid/Growth.lean) `71b42c6db049`

### A03 · Common tiling by parity

When $mn$ is even, a square-free family **inclusion-maximal among all square-free families** has a common tiling iff every path has even east-step height sum. In that case it is the full path set. Equality $D=\Lambda$ is equivalent to the existence of **a maximum-cardinality** all-even family.

Uses reachability, boundary edges and area. Classical domino height functions give context. Uniqueness by seam recovery is separately argued in the paper.

[Parity](v3_resume/Grid/Parity.lean) `a5ae72331e60`

### A04 · Long rectangles and rigidity

If $m\le n$, $mn$ is even and $n+4\ge8m$, both maxima equal $L(m,n)$. Even $n$ forces the vertical tiling. Odd $n$ forces a single horizontal row at bottom or top with the remainder vertical. The corresponding full path sets exhaust the maxima.

Two-corner recurrences and slack at equality. The original question gives narrower examples. No tree computation is used.

[MSE](v3_resume/Grid/MSE.lean) `a9e002ba6934` · [Long](v3_resume/Grid/Long.lean) `d78baf162317` · [Seam](v3_resume/Grid/Seam.lean) `e9e386483642`

### A05 · All lengths through width 14

For $1\le m\le14$ and $n\ge m$, $\Lambda=L$ except at $(12,12),(14,14)$, with values 18,666 and 118,008. For even area $D=\Lambda$ throughout.

Formal interval tree rules, 24 embedded trees and induction for the tail. Contains the small cases in the source question.

[Widths](v3_resume/Grid/Widths.lean) `85dad17244d1`

## B · Reviewed proofs and obstructions

### B01 · Failure without maximality

On $3\times6$, the two boundary paths together with ENENNENNN and NNNENNENE are square-free, have areas $0,4,14,18$ in increasing order and are separately realizable. They have no common tiling.

The original case is recorded in the parity review. See the example in the paper. Three cells between the inner paths have only two possible neighbors. Separates A03 from a false strengthening.

[parity](paper/parity.tex) `ec1fff7830f2`

### B02 · Sorting a path flow

Sort $r$ labeled paths by decreasing horizontal coordinate on each layer. All edge multiplicities are preserved. If $s_v$ labels depart from $v$, $a_v$ eastwards, and $c_{ij}$ counts the maximal runs of strict separation of ranks $i<j$, the fiber size is $\prod_v\binom{s_v}{a_v}=\prod_{i<j}((j-i+1)/(j-i))^{c_{ij}}$.

Flow decomposition and telescoping. The per-vertex multinomial rule is standard.

[chain](supplement/chain.md) `094888c5374b`

### B03 · Reachable versus geometric chains

An optimum on $m,n\ge2$ admits the canonical reduction. On such a canonical graph the reachable-chain polynomial counts antichains by size, and its value at 1 counts paths. Geometric chains dominate coefficientwise. On a full tiling, equality of the totals, equality of polynomials and absence of a maximal run of missing edges strictly inside a grid line are equivalent.

Equations (46)–(52). Uses the classical ideal/antichain bijection. A gap is charged at the first inaccessible connection.

[ribbon](supplement/ribbon.md) `003c9cab3537` · [antichains](supplement/antichains.md) `453c2d237703` · [diagonal](supplement/diagonal.md) `1ade55bef969` · [shadow](supplement/shadow.md) `7f000247013a`

### B04 · Staircase optimization and interface counts

For the southeast array of aligned $2\times2$ blocks with vertical set an ideal $I$, the path count is $N(\varnothing)+\sum_{(i,j)\in I}\Delta_{ij}$ with the explicit binomial gain in the staircase note. For a southwest cut across whole disjoint strips and holes the projected count satisfies $Z=Z_U Z_V-\sum_{X>X'}ww'-\sum_{Y>Y'}ww'$ in the endpoint coordinates of (123).

Counts through the changed block and the positive interface recurrence (120)–(125). Each maximum is within the indicated family. Dynamic programming on ideals is standard.

[stairs](supplement/stairs.md) `f7d82dd72260` · [fold](supplement/fold.md) `ea6c569460a7` · [holes](supplement/holes.md) `1984273718e9` · [frontier](supplement/frontier.md) `8ab5d66284f4`

### B05 · Two phases of an extremal graph

On any canonical graph attaining $\Lambda$ with both dimensions at least two, for each retained parity, the unpinned cell graph $K_b$ consists of paths and even cycles. Even components contain only dominoes, odd ones exactly one triple. A triple on a negative chain is straight. Cycles have four cells.

Definitions of pins and signs in the two-step model. Rewiring and strict improvement give necessary conditions, with the cycle argument in the companion note.

[cross](supplement/cross.md) `254d52744d57` · [locks](supplement/locks.md) `eb928686e2b8` · [strands](supplement/strands.md) `492d9bca9d2c`

### B06 · Disjoint bend boxes

For $m,n\ge2$, first maximize paths over canonical graphs, then minimize odd pieces and then bends. The bends may be oriented north then east. In this choice each lies in a disjoint $3\times3$ box of type P or Q shown in the proof.

Local replacement lemma and the two tie-breaking minima. The claim is existential within the optimum.

[bends](supplement/bends.md) `5df18a7c50cc` · [bendbox](supplement/bendbox.md) `292b5a8e6a43`

### B07 · Optimal adaptive packing

If the packing may be chosen anew after each selected domino in the remaining northeast rectangle, a single policy maximizes every chain coefficient. Its symmetric polynomial has $W=1$ on the axes and $1\times1$, and $W(i,j)=W(i-2,j)+z\sum_{t<j}W(i-2,t)$ for $i\ge j,\ i\ge2$.

Cell prices and explicit nonnegative slack, (156)–(161). This is a relaxation of a fixed packing.

[adaptive](supplement/adaptive.md) `b51e5178897b`

### B08 · Sharp two-domino bound with holes

For every packing of disjoint dominoes, $m\le n$ and $s=\lfloor n/2\rfloor$, the sharp bound on $[z^2]F_P$ is $\binom m2\binom s2+{\bf1}_{n\ {\rm odd}}s\lfloor(m-1)^2/4\rfloor$. It includes odd area.

Pair charging, including holes. Use vertical dominoes in the bottom $2s$ rows, then horizontal dominoes from the right on the spare row.

[pairs](supplement/pairs.md) `3c8136b662ea` · [odd](supplement/odd.md) `3c8136b662ea`

### B09 · Simultaneous coefficients through width five

For $m\le n$, $m\le5$ and even area, every packing, with or without holes, is bounded coefficientwise by the single board in B08. Its polynomial is $B_{m,s}+{\bf1}_{n\ {\rm odd}} z\sum_{0\le a<m/2} B_{2a,s}$ where $B_{u,s}=\sum_h\binom uh\binom sh z^h$.

B07, B08 and the cubic loss at width five. Distinct from the unweighted result A05.

[adaptive](supplement/adaptive.md) `b51e5178897b` · [pairs](supplement/pairs.md) `3c8136b662ea` · [five](supplement/five.md) `3c8136b662ea`

### B10 · One change of orientation

On any positive even-area board, among full tilings with no geometric pair $H\prec V$, the maximum of $F_P(1)$ equals $S(m,n)$. In the aligned block model satisfying (166), each non-staircase can be strictly improved to a staircase for each fixed $z>0$.

B03 and B04. The first result allows misalignment. The hypothesis holds for every geometric chain, including unrealizable ones.

[axis](supplement/axis.md) `2acf63ca16cc` · [slides](supplement/slides.md) `a9f956e8c55d`

### B11 · Boundary band and exact decomposition

For arbitrary disjoint dominoes, holes allowed, and $z>0$, the maximum of $F_P(z)$ equals $F_{H_0}(z)+\max_{I\subseteq J}(W(I)+\sum_L P_L)$ over southwest ideals, with local optima on the connected components of $J\setminus I$ as defined in (180)–(184). Under the single-change condition the reduced free part contributes at most two dominoes per chain.

Northwest marks of distinct components are incomparable. The stronger local inequality (185) is open. The notation $W$ here is the gain in (183), unrelated to B07.

[band](supplement/band.md) `dafb498368a1` · [patches](supplement/patches.md) `007962867a8a` · [peel](supplement/peel.md) `913097374dd0`

### B12 · Simultaneous staircase hits

On even area, disjoint east/north cell chains of length at least two can all be hit by the northwest marks of one standard staircase iff no required B cell lies strictly southwest in both coordinates of a required C cell. The B and C sets are extracted by (186). In that event every source geometric chain injects into one on that staircase, preserving length.

B03 and the four parity classes. The companion calculations for (185) cover components through seven cells at $z=1$ and the first $3	imes3$ reverse-pair case. They give no general comparison.

[hit](supplement/hit.md) `b450c3145fa1` · [small](supplement/small.md) `465a30bd6eb8`

### B13 · Weighted two-boundary threshold

Let $m=2a\ge2$, $n\ge1$, $0<X,Y<1$, $z=(X^{-2}-1)(Y^{-1}-1)$, $T=Y^{-1}$ and $b=\lfloor n/2\rfloor$. Over all packings the all-horizontal board maximizes (188), with value 1, iff $b=0$ or $T-1\ge z\sum_{i<b}iT^{-2i}/\sum_{i<b}T^{-2i}$. It is unique for one row or strict inequality. At equality the only additional maximizers turn the first two columns vertical over $2b$ consecutive rows, leaving every other domino horizontal.

A weighted sum of top and right endpoints. Column dual prices and their equality cases. No claim about the single endpoint follows.

[flux](supplement/flux.md) `a679a44aa32f` · [threshold](supplement/threshold.md) `e3f8b5b4410c`

### B14 · Two side strips and row directions

Take positive even-area dimensions $m=p+2d+\delta+q,\ n=2b+\epsilon$ with $\delta,\epsilon\in\{0,1\}$. Use disjoint straight strips of length at least two, allowing gaps. The outer $p,q$ columns have only vertical strips. No strip crosses into the middle. Each middle row has one orientation. For $r=p+q+\delta$, one staircase supports at least $F(1)+R_r$ paths, $R_r=\epsilon\sum_{0\le e<\lfloor r/2\rfloor}\binom{2e+b}b$.

B03, row budgets, a single-crossing comparison, and (226)–(228). Uses one common board for the convolution.

[channels](supplement/channels.md) `2a71bd92d615` · [singlecross](supplement/singlecross.md) `6db252a712f0` · [nested](supplement/nested.md) `6db252a712f0`

### B15 · Common thresholds at every height

On width $2d$ at heights $2j+\epsilon$, $0\le j\le b$, define $F_j(A)$ by placing $(j-A_i)_+$ vertical row pairs from the bottom in column pair $i$, horizontal elsewhere. For integral rows $0\le a_{j,i}\le j$ nondecreasing in $i$, with increments 0 or 1 in $j$, one nondecreasing vector $0\le A_i\le a_{b,i}$ gives $F_j(A)\ge F_j(a_j)$ simultaneously for every $j$.

Contiguous gains and ordered cuts, (GA1)–(GA9). At height one there are $1+d$ chains. Classical log-concavity and order arguments are background.

[flow](supplement/flow.md) `d8ac27ef2821` · [flowcheck](supplement/flowcheck.md) `542341916adc`

### B16 · Two sides with mixed middle

Use the B14 side conditions with $\delta=0$, $d\ge1$, $l\ge0$ an integer, replacing the middle by vertical intervals $[2l+\theta,2l+\theta+2v_i)$ in column pairs, $\theta=0,1$, $v_i$ nonnegative integers nonincreasing, intervals in bounds, horizontal elsewhere. Deletions are allowed. The bound $F(1)+R_{p+q}\le S$ holds for any number of pairs if $l=0$, or if only the first two pairs can have positive $v_i$, or if $10(b-1)\le3(2d-1)$ with $d\ge1$.

B15, truncation at both ends and comparison of increments. The last sufficient regime propagates positive filters and need not satisfy the unrestricted pair test.

[first](supplement/first.md) `4ca853eb0628` · [second](supplement/second.md) `70dabe91c767` · [sides](supplement/sides.md) `5fe1a4bc81f7` · [jumps](supplement/jumps.md) `41bff05485a1` · [neighbors](supplement/neighbors.md) `41bff05485a1` · [wide](supplement/wide.md) `ccffbe361594` · [segments](supplement/segments.md) `3ab9394e7ca4` · [linear](supplement/linear.md) `3ab9394e7ca4`

### B17 · Ordered removal and stopping probabilities

For the two-sided row and column pair removal on even-by-even boards, the geometric count equals the real path count and obeys $G(w)=\sum_{j=0}^{b}(j+1)G(w_j)$ for a vertical first operation against $b$ remaining horizontal pairs, symmetrically for horizontal. In the abstract fixed-order, fixed-priority procedure of (233)–(236), $p_1(i,t)\le p_0(i,t)$ and $P_1^*-P_0^*\le p_s(i,t)\Delta_{it}$ for both $s=0,1$.

B03, weak compositions and a common stopping point. An arbitrary priority permutation need not have a physical realization.

[orders](supplement/orders.md) `0ac3fdc62376` · [shadow](supplement/shadow.md) `7f000247013a`

### B18 · Independent products and label obstruction

On a fixed even-area board, independent feasible copies have maxima $\Lambda^r,D^r$ respectively. For every fixed $0<\alpha<1$ the bound $(E^\alpha+O^\alpha)^{1/\alpha}\le D$ fails for the indicated families on $1\times4t$ for all large $t$. Indeed $E=O=t$ and $D=2t+1$.

Elementary product identity and explicit words. Only the interpretation of the expression as a tensor price invokes the Euclidean preprint convention. Neither the geometry nor modular approximation proves a tiling upper bound.

[powers](supplement/powers.md) `627e0ec3694c` · [tags](supplement/tags.md) `094888c5374b`

### B19 · Finite matching and entropy transport

For finite bipartite relations without isolated inputs, partition successively by minimum neighborhood density into sizes $(a_i,b_i)$. The matching size of a product is $\sum_{\mathbf i}\min\{\prod a_{i_s},\prod b_{i_s}\}$ with one block per factor. For a finite template set on $N>0$ inputs, retaining $N^{r}2^{-o(r)}$ inputs with subexponential advice on prescribed template schedules is possible iff some single template has no isolated input and $\prod_i(b_i/a_i)^{a_i}\ge1$.

Known general results and consequences of Ahlswede–Cai and Maystre. Included for the restricted board applications. The criterion does not produce a template for every board.

[transport](supplement/transport.md) `627e0ec3694c` · [products](supplement/products.md) `83d070db7f3e` · [pivotal](supplement/pivotal.md) `476e9e070804`

### B20 · Coding by complete strip types

Fix two finite layered path networks with a common number of strips, unique start, no dead branches and fixed positive integer arc label multiplicities per strip with equal products. For type-dependent target types and the strip-by-strip coding rule (210)–(211), subexponential overhead is possible iff every source unit flow admits one target unit flow simultaneously dominating all strip conditional entropies, equivalently iff (212) holds for every nonnegative weight vector.

Counting integral types and separating downward-closed entropy sets. Uses standard entropy duality. Fixed cut positions and the type rule are essential.

[slabs](supplement/slabs.md) `be0e42f5b74d` · [batch](supplement/batch.md) `d8b66681fbcb`

### B21 · Eventual exactness at fixed subcritical ratios

For each fixed real $0<\lambda<\varphi$ there exists $s_0(\lambda)$ such that $s\ge s_0$, $1\le m\le\lambda s$ imply $\Lambda(m,n)=L(m,n)$ at both $n=2s$ and $n=2s+1$. At even area $D=\Lambda$ and the maximizing families have precisely the orientations of A04.

Stopping on both ends and compact-slope estimates. This separate mathematical supplement gives no numerical starting length and excludes the critical ratio. Only A04 has the indicated formal long-board coverage.

[even](supplement/even.md) `1639c6625361` · [elementary](supplement/elementary.md) `587f4fe00bd8` · [unified](supplement/unified.md) `edd30992ca54`

## C · Exact computation with proof

### C01 · All lengths at widths 15–22

For $15\le m\le22$, $n\ge m$, $\Lambda=L$ except for the 16 rows of Table 1 with $m\ge15$. All even areas satisfy $D=\Lambda$. Odd-area rows make no assertion about $D$.

A05, 116 placements, 84 direct recurrences, 32 interval trees and the polynomial induction at heights 31,32. Uses archived integer checks. All trees and a full verifier are included. No Lean claim above 14.

[certificates](paper/certificates.tex) `16a727d29162` · [tree index](certificates/index.json) · [checker](check/verify.py)

### C02 · Finite column tests giving infinite families

For $p_0=T=0$, $1\le d\le8$ and either height parity, condition (238) holds for **every** ceiling $b$. Hence (239) and the two-sided bound (241) apply for arbitrary side widths and admissible intervals as in B16 without its three extra restrictions.

D02 and the analytic cutoff in Section 4 of the jumps note. The integer script checks 803,916 intervals across 16 parameter choices, including cases with an empty finite part. The cutoff is essential.

[jumps](supplement/jumps.md) `41bff05485a1` · [first](supplement/first.md) `4ca853eb0628` · [jumps.py](supplement/examples/atg/jumps.py) `0ac3fdc62376`

### C03 · Failure of local swap encoding

On the second specified eight-word $3\times4$ family, allowing one batch of arbitrary disjoint neighboring swaps per word gives best density product $9/16$ over all 11 tilings. Even with subexponential schedules this rule loses exponential rate, although $D=10$.

B19 plus the exact local adjacency and block checks in tiny.py. In the separate label examples, check_tags.py verifies $(E,O,D)=(2,1,4)$ and $(6,15,28)$.

[near](supplement/near.md) `a0530521f3f1` · [transport](supplement/transport.md) `627e0ec3694c` · [tags](supplement/tags.md) `094888c5374b` · [tiny.py](supplement/examples/atg/tiny.py) `a0530521f3f1`

### C04 · Fixed exterior and common-set obstructions

On $15\times6$ two horizontal triples inside the middle two rows give 1,450 paths against at most 1,415 after domino-only replacement fixing the exterior. The obstruction persists at widths $4r+3$ for all sufficiently large $r$. On a separate $9\times6$ square-free graph, forcing the two middle independent sets to coincide reduces the best possible comparison from at least 34 to 33.

Two-row segmentation, interpolation and an analytic end-cut comparison. The 987 tilings and 144 candidate sets are checked by local_rows.py. These obstructions concern replacement rules only.

[two_rows](supplement/two_rows.md) `003c9cab3537` · [local_rows.py](supplement/examples/local_rows.py)

### C05 · A stronger explicit range with integer certificates

For $m\ge20$ put $Q(m)=\min\{m-5,m-\lfloor m/320\rfloor+4\}$. For $n\ge4Q(m)$, $\Lambda(m,n)=L(m,n)$. For even area $D=\Lambda$ and the maximizing graphs and families are exactly those in A04. In particular $n\ge4m-20$ suffices.

A05 and C01 restricted to widths through 19. The proof charges losses from both ends, includes the 3 by 2 transpose and checks 28 Pascal comparisons and two sets of 27 geometric sums with exact tails. The displayed rounded threshold is sufficient. The bare slope 3.9875 is not the stated hypothesis.

[four](supplement/four.md) `1639c6625361` · [four-odd](supplement/four-odd.md) `1639c6625361` · [pascal](supplement/pascal.md) `cee3b601a495` · [slope](supplement/slope.md) `8e55b80ab1be` · [exact checks](check/ratios)

## D · Conditional statements

### D01 · Color-by-color injection

On even width with both dimensions at least two fix a canonical source, a nondecreasing coloring of its reachable chains and a target with one consecutive run of paired vertical levels per column pair as in (218), possibly empty. If for every color and predecessor the source nonempty subchain counts satisfy (220) at every live suffix threshold, the whole source injects into that tiling. For immediate decoding at fixed groups the backward deadlines (221) are exact.

B03, sorted deadlines and induction. Existence of a coloring and target meeting the test is not automatic.

[gates](supplement/gates.md) `dc95a4923fbc` · [channels](supplement/channels.md) `2a71bd92d615` · [shadow](supplement/shadow.md) `7f000247013a`

### D02 · Common thresholds with unrestricted jumps

Take B15 with $d\ge1$, $p_0$ fixed low vertical columns at the left and $0\le T\le b$. Allow arbitrary nonnegative increments, with $\min(T,j)\le a_{j,i}\le j$. Under the signed interval-ratio test (238) for all indicated pairs and steps, a common vector $T\le A_i\le a_{b,i}$ achieves (239). One sufficient regime is $3(2T+\epsilon)^2\ge(d-2)^2$. The test holds at steps $50j\ge21(p_0+2d-1)$.

Real board application (241) requires the correct left margin and lower threshold. The ratio test fails in general at $d=34,j=3,p_0=epsilon=0$. Ordinary stochastic and convex orders are background.

[jumps](supplement/jumps.md) `41bff05485a1` · [neighbors](supplement/neighbors.md) `41bff05485a1` · [adjacent](supplement/adjacent.md) `33560c872696` · [beta](supplement/beta.md) `736f4e4d9f8e`

## E · Computations outside the proofs

**E01**. The [Beta script](supplement/examples/atg/beta.py) prints local ratios on nine inputs as diagnostic examples. The concluding failed unrestricted comparison is outside the high-step hypothesis of D02. The symbolic identities used by D02 are checked separately. These observations imply no threshold sharpness.

## F · Open or withdrawn

**F01**. For even area with $23\le m\le n$ and $n<4Q(m)$ as in C05 no universal conclusion is drawn here.

**F02**. The local comparison (185), an unrestricted common-threshold argument and the existence of a lossless encoding for every source board remain open in this work.

**F03**. A polynomial zero-spacing argument was withdrawn. No substitute is claimed. Fixed-outer-row and arbitrary monotone-weight assertions also supply no proof. See [limitations](LIMITATIONS.md).
