# Sharp convergence bounds for Leiden under CPM and modularity

[Paper (PDF)](leiden_escape.pdf) · [LaTeX source](leiden_escape.tex) · [Lean root](Leiden.lean) · [Proof audit](checks/axioms.txt)

**Can exponentially slow convergence survive a fixed maximum degree?** Yes, for standard modularity. At fixed positive temperature, the worst expected number of outer iterations to subset optimality is exponential on connected graphs of maximum degree at most 450,000. For fixed-resolution CPM, bounded degree gives a polynomial upper bound.

The maximum degree here is an explicit sufficient bound. The smallest possible cap remains open. The bounded-degree argument pays for a rare initial order. It proves an expectation lower bound, leaving typical behavior under a degree cap open.

## Results from singleton initialization

The process is the mathematical iteration described in Sections 2 and 12, based on [Traag, Waltman and van Eck, supplementary Algorithm A.2](https://doi.org/10.1038/s41598-019-41695-z). Each outer iteration restarts on the original vertices with the preceding flat partition. Local moves must strictly improve the objective. Refinement uses fresh uniform orders, allows staying at gain zero, and samples eligible targets by exponential weight. A partition is subset optimal when no subset of one community can profit by moving to another community or a new one.

| Connected graph family | Fixed CPM resolution in (0,1) | Standard modularity |
| --- | --- | --- |
| Unrestricted | $n^{\Theta(n)}$ | $n^{\Theta(n)}$ |
| Maximum degree at most 450,000 | Polynomial upper bound | $\exp(\Theta(n))$ |
| Vertex cover at most three | Polynomial upper bound | $\exp(\Theta(n))$ |

Entries are worst-case expected outer iteration counts at fixed positive temperature. These are mathematical sampling results. They do not predict elapsed time in a software library.

### Modularity

Write $m$ for the number of edges, $Q$ for normalized modularity, $H=mQ$, and $\tau$ for the waiting time. Theorem 19 gives sharp bounds for every sufficiently large degree budget $D$ up to $n$. Either maximum degree or average degree may be bounded by $D$. The constants in the exponent are uniform in the budget and temperature.

| Sampling weight | Logarithm of worst expected wait |
| --- | --- |
| $\exp(\Delta H/\theta_H)$ | $\Theta(n\log D+n/\theta_H)$ |
| $\exp(\Delta Q/\theta_Q)$ | $\Theta(n\log D+1/\theta_Q)$ |

The two laws agree when $\theta_H=m\theta_Q$. Uniform refinement is the infinite-temperature case.

- **Section 12** proves a sparse upper bound using the number of nonisolated vertices and edges. The argument sums over legal orders and controls small score deficits by counting residues.
- **Section 13, Theorem 21** gives a connected planar bipartite family where three hubs cover every edge. Even exponentially many restarts can all miss a move worth $1/3200$ in $Q$ with exponentially high probability on the exact-size family.
- **Sections 14–15, Theorem 20** replace high-degree hubs by cliques connected according to an expanding graph. The example uses $r$ ordinary hubs on each side and $120r$ independent vertices called tips. The initial order has probability at least $\exp(-15r)$. More than 90% of the tips must stay separate to escape. With $\lambda=1/\theta_H$, escape has probability at most $\exp(-12r(3/2+\lambda))$ per attempt, giving an expected wait at least $\exp(r(3+12\lambda))$. Here $r$ is proportional to the graph order.
- **Section 16** varies the maximum degree. Tuning a single edge at a time limits how many hubs an improving move can omit. Marking local representatives controls the probability across many cells.
- **Section 17** gives a separate dense example with constant probability of entering a partition that misses a constant modularity gain.

### CPM

For fixed resolution $0<\gamma<1$ and $\beta=(1-\gamma)/\theta$, Theorem 1 proves

$$
\sup_{|V(G)|=n}\mathbb E_G[\tau]
=\exp\!\big(\Theta_\gamma(n\log n+n\beta)\big).
$$

The upper bound holds from any starting partition. The lower bound holds from singletons, even on connected graphs. At any fixed confidence below one, examples retain a move worth order $n^2$ throughout this many iterations with the constant in the exponent adjusted.

| Result | Location |
| --- | --- |
| Seven vertices and over $1.48\times10^{21}$ expected iterations at $\gamma=1/2$, $\theta=0.01$ | Proposition 2 |
| Matching lower bound at every fixed resolution including uniform refinement | Lemmas 3–4 and Theorem 5 |
| Omitting the stay option can destroy convergence | Corollary 6 |
| Independent obstruction based on symmetry | Theorems 7–8 and Proposition 11 |
| Universal, degeneracy and cycle-rank upper bounds | Theorems 12–13 |
| Attaching the example to an arbitrary connected graph, matching structural exponents up to polynomial factors | Lemma 14 and Corollary 15 |
| Fixed-rational-resolution coNP-completeness and Seidel switching minimality | Theorem 16 and Corollaries 17–18 |

## Reproduction

Lean and Mathlib are pinned to v4.26.0. The Python checks use the standard library and require Python 3.10 or later with assertions enabled. Tectonic was used to render the paper. A standard AMS LaTeX setup also works.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 checks/degrees.py
python3 checks/modularity.py
python3 checks/general.py
python3 checks/exact.py
python3 checks/labelled.py
latexmk -pdf leiden_escape.tex
~~~

[Build output](checks/build.txt) and [axiom audit](checks/axioms.txt) cover the 28 modules and 119 audited declarations. The audited proofs use only standard Lean axioms. Each checker has a corresponding text file of expected output.

- [degrees.py](checks/degrees.py) checks the limiting volume, rounding and degree inequalities, 18 single-edge tuning examples in exact arithmetic, and 2,666,600 residue thresholds. It avoids materializing the very large graphs.
- [modularity.py](checks/modularity.py) enumerates 544,365 combinations of move counts and destinations over 11 three-hub and dense examples.
- [general.py](checks/general.py) checks 5,040 starting orders for the seven-vertex example, sums labelled refinement probabilities, and tests 476,952 count pairs.
- [exact.py](checks/exact.py) and [labelled.py](checks/labelled.py) independently test the CPM clique example and additional finite calculations.

## Formal scope

Start with [bounded_convergence](Leiden/Certificate.lean). Its finite model takes the volume conditions, an entry probability lower bound, conditional visit trees, and move data for escapes. It proves a positive missed gain and the exponential mean bound. The escape rate is derived inside Lean.

| Modules in Leiden/ | Verified ingredients |
| --- | --- |
| [Modularity](Leiden/Modularity.lean), [Parameters](Leiden/Parameters.lean), [Bounded](Leiden/Bounded.lean) | Pair-sum identity, volume perturbation, cut and rounding inequalities, exact limiting constants, move restrictions and tip capacity |
| [Waiting](Leiden/Waiting.lean), [Delay](Leiden/Delay.lean), [Certificate](Leiden/Certificate.lean) | Conditional trials with different future subtrees, exponential moments, geometric domination, finite lower bound |
| [Budget](Leiden/Budget.lean), [LocalMarks](Leiden/LocalMarks.lean) | Edge tuning, move shape, useful mass, representative weights and both conditional prices |
| [SparseOrder](Leiden/SparseOrder.lean), [PathBound](Leiden/PathBound.lean) | Small residue count, degree mass, gap ranks, factorial product, order probabilities |
| [Hubs](Leiden/Hubs.lean), [Dense](Leiden/Dense.lean) | Three-hub move comparisons, prefix margins and stay tail, dense limiting gain and capacity estimates |
| [General](Leiden/General.lean) | Improving subsets and eligible seed growth on finite sets with symmetric real scores, local density and cycle rank |
| Split, Barrier, Exposure | CPM move and capacity bounds, sampling costs, marked histories and finite covers |
| Seven, Graph, Ballot, Entry, Queue | Move signs, renewal calculation, sampling without replacement, score comparisons and queue invariants |
| Hierarchy, Labels, Robust, Time, Scale, Mean | Nested packing, label symmetry, large gains, survival and expectation estimates |
| Switch | Anchor inequalities, Gram identity, discrepancy and rounding bounds |

The paper supplies the graph existence and padding constructions, the entry events, the translation from full Leiden runs to the finite histories, the assembly of asymptotic bounds and the full complexity reduction. Those steps remain written proofs. There is no end-to-end Lean verification of a Leiden implementation.
