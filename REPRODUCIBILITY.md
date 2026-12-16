# Reproduction guide

Work from a fresh checkout of tag `v1.0.0` or the extracted complete ZIP. Use the repository root as the working directory. Unpack both volumes into the same directory if using the split downloads. Keep LF line endings. No credentials, server process, search engine or private repository is needed to check the mathematics.

## 1. Lowest-cost consistency check

~~~sh
python3 -I -B check/verify.py
python3 -I -B check/lean.py --plan
~~~

Use ordinary Python 3.10+ with the standard library and assertions enabled. The first command checks every file on `SHA256SUMS`, verifies the recorded Lean source IDs and audit statuses, reconstructs physical lower bounds, compares earlier-table prices with the stored inputs, checks every direct upper recurrence, and verifies the tail by forward differences. The second checks the audit plan against module imports, targets and hashes. These commands run without Lean or a new search. **Both rely on recorded proof outcomes where no replay is requested.**

An independent file-integrity check is `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS. The manifest lists all distributed files except itself. Check the outer archive and PDF against the separate release asset `SHA256SUMS.txt`.

## 2. Integer proof replay

A C++20 compiler is required for actual leaf checks. The driver invokes `c++ -O3 -std=c++20`. Set `CXX` to an alternative compiler executable if necessary. No external solver is needed.

~~~sh
python3 -I -B check/verify.py sample
python3 -I -B check/verify.py small
python3 -I -B check/verify.py full
~~~

Choose one mode. The sample covers 4 by 4, 12 by 12, 15 by 17 and 22 by 26. The small run replays all 24 trees through width 14. Full replays all 56 trees, including transposed subtrees. A successful full run must say `Trees replayed in this run: 56 of 56`. It still does not run Lean.

The 56 trees belong to a single induction, with axes valued at one. Process physical boards by increasing side sum. The full driver checks 473 positive sorted pairs $1\le m\le22,\ m\le n\le32$. There are 133 positive pairs in the formal base $m\le14,n\le16$. The verification rectangle also includes widths through 14 at heights 17–32. Those entries follow by the direct recurrence. Of the 116 positive pairs added at widths 15–22, 86 have even area. The additional 30 entries are legitimate square-free problems used by the induction.

* [Table and replay records](certificates/index.json) contain the tree sizes and row profiles. The [paper](paper/certificates.tex) gives all departures from the regular formula, including four odd-area cases.
* Each `m-n.tree` starts with width, height, proposed value and split count. A positive token chooses a unit cell, 0 is a leaf, and −1 only permits the stated root reflection. The stream is preorder. The [format specification](paper/appendix.tex) gives the precise rules.
* For widths above 14 the `.in` files contain proper subproblem prices and a last search-seed row. The seed is never the price of the board being proved. The driver recomputes and checks all 7,679 proper inputs against already established dimensions. It sends the tree header, the strict predecessors and the tree body to [intervals.cpp](check/intervals.cpp). The checker works with signed 64-bit integer prices under explicit bounds. It requires a tight root and exact restoration after backtracking.
* The earlier 24 trees have 18,984 leaves. The 32 later trees have 4,003,282 explicit leaves and 3,599,746 additional reflected leaves. These are workload counts, not counts of distinct theorems.
* For the infinite continuation, the last two heights 31 and 32 agree with the regular formula. Each further step reduces to three identities and a polynomial slack of degree at most $m$. The verifier computes its Newton coefficients at 16 for each width. Nonnegative coefficients prove nonnegativity at every subsequent integer. The paper also gives a Pascal induction. No board beyond the finite table must be searched.

The integer verifier is separate from the original search. The full mode deliberately reconstructs all narrow predecessors as well, so it can run independently of the Lean toolchain. Its result is subject to the implemented rules, compiler and proof of the reduction.

### Separate long-board certificate (C05)

After the finite checks above, run these three small programs with Python 3.10+ and assertions enabled.

~~~sh
python3 -I -B check/ratios/cert.py
python3 -I -B check/ratios/series.py
python3 -I -B check/ratios/slope.py
~~~

The [proof](supplement/four.md), [odd case](supplement/four-odd.md), [rational bounds](supplement/pascal.md) and [extension](supplement/slope.md) give $\Lambda=L$ for $m\ge20$ and $n\ge4\min\{m-5,m-\lfloor m/320\rfloor+4\}$. The even-area maximizing families match A04. The odd-height argument explicitly covers the transposed 3 by 2 subproblem.

Both implementations read the 50 entries of widths 15–19 through height 26 from the same public table. The case formulas also use A05. The first checks the initial Pascal layer and 28 integer comparisons with exact rational tails. The second reconstructs the polynomial numerators independently and checks the recorded values in `checks.txt`. The third checks 54 geometric comparisons for the two stated slopes. Its final signed numerator is negative for the deliberately stronger parameter 318/319. This rules out that step of the argument, without implying failure of the board conjecture. The archived inputs were matched before replacing their file-loading code with reads of the consolidated index. The three resulting outputs were compared against the historical calculations.

## 3. Clean Lean check and axiom audit

The lock specifies Lean **4.36.0** (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use Elan with Lean and Lake on PATH, Git and a POSIX shell. Fetching locked dependencies and the Mathlib cache may require the network. The project source modules are under `v3_resume` to keep the original import paths and file hashes.

~~~sh
lake --version
lake exe cache get
python3 -I -B check/lean.py
~~~

The Lake manifest is preserved for the dependency environment. The original default library is outside the release. Use the explicit driver shown above, which runs `lake env lean` over the 77 modules and audits in order. It reuses installed dependencies only, builds project objects in a clean temporary directory and checks the output of every `#print axioms` against [the stored sets](verification). It stops if a previous project module is on the search path. The allowed logical axioms are `propext`, `Classical.choice` and `Quot.sound`. For example, `python3 -I -B check/lean.py Parity` runs just the parity dependencies and audit. `Bits` alone is a small arithmetic probe.

There are 11 audit groups, 66 mathematical modules and 11 separate audit files. The 144 distinct targets include intermediate results and a probe. The [formal coverage table](paper/reproduce.tex) names the relevant declarations. Sources and metadata are bound via [sources.json](verification/sources.json). The weight and coding notes, eventual open-ratio statement and widths 15–22 do not have these formal checks.

## 4. External replay and rejection tests

This optional, expensive step requires Python 3.11+ and the compatible external tools listed below in the selected toolchain's `bin` directory. The pinned build used Python 3.12.14 on arm64 Darwin. Consult `versions.tools` in each audit JSON for binary digests on that system. Other platforms can have different binary digests. No external binary or Mathlib checkout is redistributed.

~~~sh
for group in Bits First Even Growth Long Families Liu Kit Sharp Widths Parity
do
  python3 -I -B v3_resume/tools/verify.py "$group" || exit 1
done
~~~

Run this in a clean, disposable copy. The archived driver has been adjusted only to remove a two-hour subprocess timeout. It writes temporary builds and two exported streams in `v3_resume/.work` and detailed diagnostics in `v3_resume/logs`. Allow several gigabytes and potentially hours. In particular, the width export alone was 1,104,916,129 bytes. The first timed attempt did not establish success. The completed comparison against stock `leanexport` matched the entire checked stream through EOF, SHA-256 `fcf4dcb6af4bf8f0968c95aed19e37ed4fff670a683f0337085d30a3dd276986`.

The driver builds each group from its source closure, audits logical dependencies, exports named declarations, then runs `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron` and `nanoda_bin`. It also invokes a fresh Lean replay. Each archived unmodified export was accepted. Each negative control substitutes the first target's type for its proof. The driver requires a nonzero result **and** relevant diagnostics on altered input. There are 11 altered exports, not 144. The two leanchecker modes share machinery. Some failures include panic diagnostics. Nanoda stopped at an assertion. Rejection alone does not demonstrate soundness.

The [JSON audit summaries](verification) record statuses, target and object metadata where available, source hashes, UTC times, export sizes, negative mutations and log hashes. They omit workstation paths, raw console transcripts and the multi-gigabyte exported proof terms. The listed original driver hashes identify the versions that produced those records. A new run need not reproduce timestamps or filesystem-dependent log digests.

## 5. Supplementary examples

Run in an ordinary Python environment. SymPy 1.14.0 was used by the label-price, small swap and beta calculations. The remaining commands use the standard library.

~~~sh
python3 -I -B supplement/examples/local_rows.py
python3 -I -B supplement/examples/atg/check_tags.py
python3 -I -B supplement/examples/atg/tiny.py
python3 -I -B supplement/examples/atg/jumps.py
python3 -I -B supplement/examples/atg/beta.py
python3 -I -B supplement/examples/atg/batch.py
~~~

The local obstruction gives 1,450 against 1,415, and 34 against 33 on a different board. The label examples give $(2,1,4)$ and $(6,15,28)$. The local-swap bound is $9/16$. The column script checks 803,916 intervals over both parities. The last `ok False` of the beta script is intentional. At $(x,u,j)=(1,33,3)$, $50j<21(x+2u)$, so the unconditional ratio comparison fails outside the theorem. The script checks the two quotient identities and coefficient signs separately. The strip example includes a comparison that succeeds only after grouping and the inequality $256>243$.

## 6. Paper

The PDF was made with Tectonic 0.17.0, BibTeX and TikZ. In a working copy use `cd paper` followed by `tectonic main.tex`. Alternatively run LaTeX, BibTeX on `main` and LaTeX twice more. Compilation timestamps, fonts and engines can change PDF bytes. The released PDF has 15 pages. Rebuilds need not hash to the distributed PDF.
