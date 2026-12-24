# Sharp convergence bounds for Leiden under CPM and modularity

[Paper (PDF)](leiden_escape.pdf) · [LaTeX source](leiden_escape.tex) · [Lean root](Leiden.lean) · [Proof audit](checks/axioms.txt)

**Three is the minimum possible degree cap for exponential expected waiting from singletons at some fixed positive temperature.** On a sequence of connected simple cubic graphs, a fixed binary-label rule and $\lambda \ge 64$ give $\log\mathbb E\tau\ge4\cdot10^{-24} n$. Here the weights are $\exp(\lambda\Delta H)$ with $H=mQ$. This includes $\theta_H=0.01$. Every connected graph of maximum degree two has polynomial expected waiting at fixed temperature.

**Exponential waiting can also be typical at a larger fixed cap.** For standard modularity from singletons, a family of connected simple graphs has $\Pr(\tau > e^{cn}) \ge 1-e^{-cn}$ for some $c>0$. Every delayed output is at least $1/(40\cdot 10^9)$ below an explicit partition in normalized modularity. The construction works for every positive temperature, uniform refinement and every local tie rule. Its degree cap is very large, $3\cdot 10^{30}$.

| Question | Result | Paper |
| --- | --- | --- |
| How small can the degree be? | Degree three is sharp for the existence of an exponential mean from singletons under the rule and temperature above. Supplied cubic partitions give a high-probability result at every temperature. | Theorems 24–26 |
| Can the delay occur on almost every run? | Yes, even with exponentially many restarts at a fixed degree cap. The smaller cap 450,000 suffices for an exponential mean from singletons. | Theorems 20, 23 |
| How much is machine checked? | 67 Lean modules and 334 audited results. Lean checks the constrained matchings and a finite waiting comparison. The full graph assembly and the transfer from Algorithm A.2 remain written proofs. | Sections 20, 22 |
| What is the leading constant? | One in the cold regime in $H=mQ$ units, and for the one-step small-witness result below. At fixed positive inverse temperature the general coefficient lies between one and two. | Theorem 27 |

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

### Stronger modularity bounds

**How much branching is necessary?** On a connected graph put $B=1+\sum_v(\deg(v)-2)_+$ and $\lambda=1/\theta_H$. From any starting partition,

$$
\log(1+\mathbb E\tau)=O\big(B(1+\lambda)\log(2+n/B)\big).
$$

At bounded degree and fixed temperature, an exponential lower bound requires a linear number of vertices of degree at least three. The proof protects the boundary of an improving set over several contraction levels.

**What happens in degree three?** The ring of cubic cores in Section 19 starts with one community per core. A profitable split must put almost every vertex on the correct side of a cut. With exponentially high probability, refinement joins too many disjoint pairs across that cut for any later level to expose the split.

**Entry from singletons.** Section 20 constructs a new cubic family. At a tie between improving destinations the rule minimizes the bitwise exclusive-or of the least vertex labels of the visiting node and target. A fresh destination is last in a tie. This pairs consecutive groups of equal size. On a successful run, 111 levels of pair contractions create units containing equal numbers of vertices from opposite sides of a profitable cut. Once these units assemble into the intended communities, no union of them can expose that cut. The first output has entry probability at least $\exp(-10^{-26}n)$. Each later iteration changes it with probability at most $\exp(-4.05\cdot10^{-24}n)$.

The expected delay includes the cost of this rare initial event. Typical behavior on cubic graphs, robustness to arbitrary tie choices, and the cubic case at fixed $\theta_Q$ or uniform refinement remain open. The constants give an asymptotic existence result. They are not practical running-time estimates.

**How sharp is the unrestricted exponent?** Let $T_n$ be the worst mean on connected graphs from singletons. For $\lambda$ bounded away from zero,

$$
(1-o(1))n(\log n+\lambda)\le\log T_n\le n\lambda+2n\log n+O(\log n).
$$

Hence $\log T_n\sim n\lambda$ when $\lambda/\log n\to\infty$. For input partitions with an improving set of size at most $n/\lfloor\log n\rfloor$, the worst negative log probability of progress in one iteration is asymptotic to $n(\log n+\lambda)$. These refinements use the $H$ scale. They do not settle a leading constant for fixed normalized $Q$ temperature or uniform refinement.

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
python3 checks/cubic.py
python3 checks/escape.py
python3 checks/degrees.py
python3 checks/modularity.py
python3 checks/general.py
python3 checks/exact.py
python3 checks/labelled.py
latexmk -pdf leiden_escape.tex
~~~

[Build output](checks/build.txt) and [axiom audit](checks/axioms.txt) cover the 67 modules and 334 audited declarations. The audited proofs use only standard Lean axioms. Each checker has a corresponding text file of expected output.

- [cubic.py](checks/cubic.py) builds a 3,072-vertex cubic test graph, executes 120 local queues with exact integer comparisons and requeuing, and checks the construction's parameter inequalities. The small graph tests the entry mechanism conditional on successful contractions. Two smaller exhaustive tests cover 9,216 inputs to the switching injection and 80,640 outcomes of the padded shuffle with sampling quarters.
- [escape.py](checks/escape.py) enumerates 23,680 tied or unique best transitions in small cells and tests the two-core constants, cubic spacing and leading-constant construction in exact arithmetic.
- [degrees.py](checks/degrees.py) checks the limiting volume, rounding and degree inequalities, 18 single-edge tuning examples in exact arithmetic, and 2,666,600 residue thresholds. It avoids materializing the very large graphs.
- [modularity.py](checks/modularity.py) enumerates 544,365 combinations of move counts and destinations over 11 three-hub and dense examples.
- [general.py](checks/general.py) checks 5,040 starting orders for the seven-vertex example, sums labelled refinement probabilities, and tests 476,952 count pairs.
- [exact.py](checks/exact.py) and [labelled.py](checks/labelled.py) independently test the CPM clique example and additional finite calculations.

## Formal scope

Start with [Comparison.explicit_wait](Leiden/Comparison.lean). Given a labelled graph satisfying [GraphWait.Graph](Leiden/GraphWait.lean), Lean chooses separated centers, constructs the padded population and derives a finite comparison with no run or probability estimate as input. The comparison counts an immediate escape whenever **any** admissible weighted refinement scan and later hierarchy can expose a strict move for the given shuffle and sampling quarters. The actual process can only be slower after entry.

For this comparison Lean proves a positive missed gain, an escape probability of at most $\exp(-4.05\cdot10^{-24}n)$ and a truncated expected count above $\exp(4\cdot10^{-24}n)$ after charging for entry. The horizon works for every $\lambda\ge64$. [GraphWait.graph_wait](Leiden/GraphWait.lean) also covers arbitrary adaptive execution trees in the specified class.

[PortOverlay.overlay](Leiden/PortOverlay.lean) proves that all five batches of additional links can be chosen jointly given the previously reserved unit pairs and free slot lists. This includes a finite existence proof for the expanding assignments on both sides. It uses a single constrained bijection per side, with 32 incoming and 32 outgoing slots per chunk. [CubicAssembly.expanding](Leiden/CubicAssembly.lean) specializes the side theorem to all complete heap depths $d\ge13$. The leftover port budget uses $d\ge16$. The paper takes $d$ sufficiently large for the heap queue comparisons as well.

For the earlier degree-cap construction see [bounded_convergence](Leiden/Certificate.lean). Its finite model takes the volume conditions, an entry probability lower bound, conditional visit trees, and move data for escapes. It proves a positive missed gain and the exponential mean bound. The escape rate is derived inside Lean.

| Modules in Leiden/ | Verified ingredients |
| --- | --- |
| [SwitchingLaw](Leiden/SwitchingLaw.lean), [ChunkExpansion](Leiden/ChunkExpansion.lean), [PortPlacement](Leiden/PortPlacement.lean) | Switching counts, moment and union bounds for all cuts, legal assignments under bounded exclusions |
| [SideCuts](Leiden/SideCuts.lean), [SideFamily](Leiden/SideFamily.lean), [PortOverlay](Leiden/PortOverlay.lean) | Expansion on actual chunk positions, simultaneous assignments on both sides, completion of free ports |
| [MarkPaths](Leiden/MarkPaths.lean), [SideDrawing](Leiden/SideDrawing.lean), [CubicAssembly](Leiden/CubicAssembly.lean) | Disjoint paths from marked vertices, side and matching cut accounting, actual heap budgets and mixed-unit pairing |
| [BallPacking](Leiden/BallPacking.lean), [PadSlots](Leiden/PadSlots.lean), [Shuffle](Leiden/Shuffle.lean) | Radius bounds, greedy packing, padded injection and joint sampling law from a single permutation |
| [WeightedScan](Leiden/WeightedScan.lean), [ActualScan](Leiden/ActualScan.lean), [ShuffledWait](Leiden/ShuffledWait.lean) | Eligible target weights, shuffled refinement and adaptive truncated waiting time |
| [EntryTree](Leiden/EntryTree.lean), [GraphWait](Leiden/GraphWait.lean), [Comparison](Leiden/Comparison.lean) | Separate first and second visit branches, fair priority bits, finite comparison realized by an execution tree |
| [CubicCuts](Leiden/CubicCuts.lean), [PortGeometry](Leiden/PortGeometry.lean) | Finite-set modularity identity, chunk expansion and marking charges, necessary shape of a profitable set |
| [Layout](Leiden/Layout.lean), [Dyadic](Leiden/Dyadic.lean), [HeapGrowth](Leiden/HeapGrowth.lean) | Binary label comparison, projected local queues, contraction probabilities and priority costs |
| [RefineTrace](Leiden/RefineTrace.lean), [BallTrace](Leiden/BallTrace.lean), [Mask](Leiden/Mask.lean), [Tickets](Leiden/Tickets.lean) | One ordered refinement scan, pair formation and persistence, exact counting of independent rank and quarter samples |
| [CubicProcess](Leiden/CubicProcess.lean), [Singleton](Leiden/Singleton.lean), [CubicLaw](Leiden/CubicLaw.lean) | Original and higher-level move exclusion, adaptive survival, uniform finite horizon and mixtures |
| [CoreEnergy](Leiden/CoreEnergy.lean), [Landscape](Leiden/Landscape.lean), [CellEntry](Leiden/CellEntry.lean) | Two-core cut identity on finite vertex sets, imbalance gap, projected queue and score comparisons |
| [Coarsening](Leiden/Coarsening.lean), [Typical](Leiden/Typical.lean), [Outer](Leiden/Outer.lean) | Singleton attachments, later unions, finite conditional visit trees, quality gap, time and restart bounds |
| [Branching](Leiden/Branching.lean), [Cubic](Leiden/Cubic.lean) | Degree excess, protected neighborhoods, shrinkage, expansion, matching charges and rounding restrictions |
| [Constant](Leiden/Constant.lean) | Edge tuning, rounding costs, attraction by exponential tangents and probability of all stays |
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

### Formal boundary

Two steps of Theorem 26 remain in the paper.

1. Assemble the heap, cycles, port assignments and ring as one connected simple cubic graph and instantiate [GraphWait.Graph](Leiden/GraphWait.lean). In particular, the side drawings still require the edge counts, cycle cut minimum, disjoint marked paths and matching decomposition.
2. Prove the full Algorithm A.2 process dominates the comparison in [Comparison](Leiden/Comparison.lean). This includes the initial FIFO queue with requeuing, the transfer of the draws to that schedule, and the identification of the stopping time. The formal comparison includes explicit pair and priority costs, candidate weights and a finite shuffle law.

For earlier results, the padding and entry constructions, parts of the sampling reductions, the asymptotic assembly and the complexity reduction remain written proofs.
