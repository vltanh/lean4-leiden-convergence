# Sharp worst-case waiting in the Leiden algorithm

[Read the paper](leiden_escape.pdf) · [LaTeX source](leiden_escape.tex) · [Lean root](Leiden.lean) · [Axiom audit](checks/axioms.txt)

**How many iterations does Leiden need to reach subset optimality?** At fixed CPM resolution and temperature, the largest expected number of iterations on general unweighted graphs is **n^Θ(n)**. This is true from singleton initialization, even on connected graphs.

We study the mathematical [Algorithm A.2 of Traag, Waltman and van Eck](https://doi.org/10.1038/s41598-019-41695-z). A full iteration restarts on original vertices. Refinement visits a uniform random order, allows staying at gain zero, and samples admissible targets by exponential weight. Local moving requires strictly positive improvement. The results do not predict the runtime of a particular library.

## Main results

For any fixed $0<\gamma<1$, put $\beta=(1-\gamma)/\theta$ with $\beta=0$ for uniform refinement. Let $\tau$ count outer iterations to subset optimality. Theorem 1 proves

$$
\sup_{|V(G)|=n}\mathbb E_G[\tau]
=\exp\!\big(\Theta_\gamma(n\log n+n\beta)\big).
$$

The upper bound holds on **every** simple graph and from every starting partition. For each fixed confidence below one, connected examples retain a move worth order $n^2$ through this many iterations with at least that confidence, with the constant in the exponent adjusted. The temperature may depend on $n$.

| Result | Where to look |
| --- | --- |
| Seven vertices, exact escape probability and over $1.48\times10^{21}$ expected iterations from singletons at $\gamma=1/2$, $\theta=0.01$ | Proposition 2 |
| Matching worst-case lower bound for every fixed resolution, including uniform sampling | Lemmas 3–4 and Theorem 5 |
| Omitting the option of staying when another merge is admissible can destroy convergence | Corollary 6 |
| A separate two-clique example where the hidden set is invisible to internal refinement | Theorems 7–8 and Proposition 11 |
| Universal upper bound, repeated levels, failure probability, and signed pair objectives | Theorems 12–13 and Section 9.2 |
| Attach the obstruction to any connected graph by one bridge, and obtain matching exponents up to polynomial factors under cycle-rank and degeneracy budgets | Lemma 14 and Corollary 15 |
| Fixed-rational-resolution coNP-completeness and recognition of Seidel switching minimality | Theorem 16 and Corollaries 17–18 |

### Why the largest wait is so long

In the lower-bound family, group T is independent and group S is a clique. They form one parent community and are completely joined. The graph has a second parent with a carefully chosen set of neighbors of S. Any profitable move must take almost all of S and very little of T. Aggregation cannot undo a first-level merge, so most of T must remain singleton nodes of the refinement.

When many targets are attractive, the chance that all those T vertices stay put is tiny. If too few targets remain, many earlier S visitors must already have chosen from a small set of roots. The proof bounds both events while conditioning only on the past. The lower bound survives all later aggregation levels.

## Reproduce

Lean and Mathlib are pinned to v4.26.0. Build in a checkout with Lean's toolchain manager installed.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 checks/general.py
python3 checks/exact.py
python3 checks/labelled.py
latexmk -pdf leiden_escape.tex
```

The Python programs require Python 3.10 or later and use the standard library. Run with assertions enabled. The PDF was rendered with Tectonic. The TeX source uses the standard AMS article class. A prebuilt PDF and check outputs are included.

## Formal scope

The 16 Lean modules compile with no placeholders or custom axioms. [Audit.lean](Audit.lean) checks the dependencies of the principal proofs. They use only `propext`, `Classical.choice` and `Quot.sound`.

| Modules in Leiden/ | Checked results |
| --- | --- |
| [General](Leiden/General.lean) | Minimal improving subset and admissible seed growth for actual finite sets with arbitrary symmetric real pair rewards. Local density and cycle-rank inequalities. |
| [Split](Leiden/Split.lean) | Cut signs, profitable move shape, mixed-block capacity and leakage bound, drift inequalities. |
| [Barrier](Leiden/Barrier.lean) | Useful mass, target weight bounds at a light witness, high attraction stay probability. |
| [Exposure](Leiden/Exposure.lean) | Both per-visit estimates, conditional probability multiplication and finite cover bound for marked histories. |
| [Seven](Leiden/Seven.lean) | All count-based move signs, scalar renewal equation solution, and rigorous numerical inequality. |
| Graph, Ballot, Entry, Queue | Clique-family move algebra, sampling without replacement, score comparisons and deterministic suffix invariant. |
| Hierarchy, Labels, Robust | Nested-block packing, transfer from random labels to a fixed set given mass-preserving bijections, large-gap counts. |
| Time, Scale, Mean | Survival and expectation in the reduced model, potential budgets, softmax and size inequalities. |
| Switch | Anchor inequalities, Gram identity, discrepancy and rounding estimates. |

The formalization is modular. In particular, `Split.escape_certificate` takes a covering family of marked histories and one-step mass bounds. The paper constructs this cover for Algorithm A.2 and justifies the conditional tests. The queue coupling for the independent-set example, the structural attachment, the final asymptotic argument and the full complexity reduction are written proofs. The renewal equation in Seven is derived on paper and solved in Lean. This is not an end-to-end formalization of a Leiden implementation.

## Independent checks

- [general.py](checks/general.py) enumerates all 5,040 initial orders for the seven-vertex graph, branches over improving ties, and computes escape by labelled refinement with repeated levels summed exactly. It also checks 476,952 pairs of move counts on five larger instances.
- [exact.py](checks/exact.py) computes rational escape probabilities for the clique construction and checks the queue, move and reduction calculations.
- [labelled.py](checks/labelled.py) recomputes six small probabilities by explicit permutations and vertex sets and compares exact fractions.

The remaining quantitative question is the optimal leading constant in the worst-case exponent.
