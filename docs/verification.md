# Verification

The [manuscript](paper/main.pdf) contains the proofs for the full mathematical iteration. The [result guide](results.md) separates the graph and algorithm arguments from the finite statements in [Lean](declarations.md).

## Reproduce the checks

Use Elan with the pinned [Lean toolchain](../lean-toolchain) and [Lake manifest](../lake-manifest.json), Python 3.10 or later and a Linux installation supporting Bubblewrap for the comparator. Run from the repository root.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=Palomar/comparator.json
bash scripts/check.sh
python3 scripts/check_sync.py
```

* [Challenge](../Palomar/Challenge.lean) imports only mathlib and uses deliberate `sorry` proofs as the comparison targets. [Solution](../Palomar/Solution.lean) imports the library and proves the same statements independently of Challenge.
* [Audit](../scripts/Audit.lean) inspects axiom dependencies of all library and solution declarations, including private and auxiliary ones. It rejects imports of Challenge and dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
* [Comparator](../Palomar/comparator.json) checks the named statements and requests both the Lean and NanoDa kernels. [Formalization metadata](../Palomar/formalization.yaml) gives the scope and source label for each statement.
* [Index checks](../scripts/check_sync.py) compare the module map, audit imports, Lean names, metadata, manuscript labels, numbered results and relative documentation links. To regenerate the [declaration index](declarations.md), run `python3 scripts/check_sync.py --index > docs/declarations.md`.

## What the proofs use

[General.quantitative_witness](../Leiden/General.lean) starts from a finite profitable transfer with symmetric real scores. It produces a minimal witness for that destination or the empty destination. The argument checks eligibility and a quantitative next choice for every nonempty proper part. The proof of the algorithmic upper bound in [Section 9](paper/sections/upper.tex) schedules the choices in the random order and bounds the intervening waiting times.

[Seven.renewal](../Leiden/Seven.lean) starts with a scalar recurrence. The [graph argument](paper/sections/seven.tex) establishes that recurrence. [Nested counts](../Leiden/Robust.lean) take a laminar history as input. [Exposure](../Leiden/Exposure.lean) needs a covering family and bounds for the mass of visits. The written arguments establish these hypotheses from the refinement process.

[Modularity.Cover](../Leiden/Cover.lean) controls the merger price and the final split conditional on sign excursions and exceptional visits. The [two-hub argument](paper/sections/cover.tex) supplies the probability of those conditions. The bounded-degree and restart proofs similarly distinguish finite adaptive trial trees from random orders and requeued visits on a graph.

## Degree reduction for negative cuts

For a simple graph $J$ of order $u$, [`LeidenBounds.padding`](../Palomar/Challenge.lean) uses the centered cost $D_J(X)=\alpha |X|(u-|X|)-E_J(X,\bar X)$. For $\alpha=p/q$ with integers $0<p<q$ and any real $\epsilon>0$, set

$$
t=(u+1)^{\lceil 1/\epsilon\rceil},\qquad N=qt-u,\qquad d=pt,\qquad n=u+2N.
$$

[The construction](../Leiden/Padding.lean) joins each left residue modulo $N$ to the right residues at offsets $0$ through $d-1$. Each offset gives a perfect matching, and the matchings are edge-disjoint. In the disjoint union with $J$, the maximum degree is $d\le\alpha n/2+n^\epsilon$. The strict bound $d<\alpha(n-1)$ gives positive singleton costs.

The proof orients a cut so it contains $k\le N$ added vertices. If it contains $v$ input vertices, restricting it to $J$ lowers the cost by at least $\alpha(N-k)(k+2v)$. Conversely, adding the entire left shore to any input cut preserves its cost. The minima therefore agree, so both graphs admit a cut below the same strict thresholds $z$. Taking $z=0$ gives the [negative-cut reduction](paper/sections/degree-threshold.tex). The matrix construction, the reduction from Max-Cut, the complexity classification and the parameterized search are written arguments.

## Cubic comparison

| Interface | Input | Conclusion |
| --- | --- | --- |
| [PortPlacement.exists_expander](../Leiden/PortPlacement.lean) and [SideCuts.vertex_expansion](../Leiden/SideCuts.lean) | Slot lists with bounded multiplicity, a symmetric exclusion relation and a size inequality | A legal permutation expanding every small chunk set and controlling the boundary of any coloring of the paths |
| [PortOverlay.overlay](../Leiden/PortOverlay.lean) | Prescribed slot lists, free ports and excluded unit pairs | Simultaneous legal link assignments on both sides |
| [GraphWait.graph_wait](../Leiden/GraphWait.lean) | A labelled graph with the specified side drawings, cut data, matching and size conditions | A profitable split, a padded permutation experiment and a horizon valid for all execution trees satisfying the stated rules |
| [Comparison.explicit_wait](../Leiden/Comparison.lean) | The graph data of `GraphWait.Graph` | A concrete finite comparison, an escape bound and a uniform lower bound on its value |
| [FiniteWait.cover and horizon](../Leiden/FiniteWait.lean) | Independent marks, a deficient-count condition on escape, and numerical entry budgets | Bounds for the mass and truncated waiting comparison, including overlapping test sets |

In [the independent statement](../Palomar/Solution.lean), mark each center with probability $1/40$. If the bad event requires fewer than $b/10000$ marks in some test set of size at least $b/50$, the stated size and family bounds give mass $r\le\exp(-153n/10^{18})$. One finite horizon works for every inverse temperature at least $20$ and every permitted entry schedule. The entry product times the truncated sum of $(1-r)^j$ exceeds $\exp(13n/10^{17})$.

[Section 20](paper/sections/cubic.tex) realizes the graph data and relates the independent marks and entry costs to the queue. The graph construction and that coupling are required to conclude the lower bound for Leiden. The comparison itself does not assert that every unrestricted FIFO execution induces such a tree.

## Finite calculations

The [test runner](../scripts/check.sh) invokes each program with assertions enabled and uses only the Python standard library. These tests cover selected finite inputs.

| Program | Check |
| --- | --- |
| [general.py](../scripts/checks/general.py) | Initial orders, tie branches, the triangle recurrence, forced merging and split-graph inequalities |
| [exact.py](../scripts/checks/exact.py) | Exact all-level clique escape probabilities, signed cuts and balanced blocks |
| [labelled.py](../scripts/checks/labelled.py) | Independent labelled computation without quotienting the states by permutation symmetry |
| [padding.py](../scripts/checks/padding.py) | Degree bounds, singleton costs and cut minima on padded graphs, mixed shore bounds and individual gain signs at mediants |
| [modularity.py](../scripts/checks/modularity.py) | Move counts, destinations and finite escape bounds in the hub and dense families |
| [degrees.py](../scripts/checks/degrees.py) | Integer and rational parameter checks without materializing asymptotic graphs |
| [escape.py](../scripts/checks/escape.py) | Cell entry, imbalance, cubic inequalities and leading-constant parameters |
| [cubic.py](../scripts/checks/cubic.py) | Queue and matching tests on a reduced cubic example, switching injection and permutation sampling |

## Build the AMS article

Run `tectonic main.tex` in [docs/paper](paper/) or use the following PDFLaTeX build from the repository root. The latter needs AMS classes and fonts, Latin Modern, microtype, booktabs, TikZ and hyperref.

```sh
mkdir -p .lake/paper
cd docs/paper
for pass in 1 2 3; do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory=../../.lake/paper main.tex
done
```

[CI](../.github/workflows/lean.yml) runs the proof checks and compiles the article. The [mechanical preflight](../.github/workflows/palomar-preflight.yml) is a manual workflow for an authorized maintainer or delegate. It uses the selected commit, the comparator and the metadata.
