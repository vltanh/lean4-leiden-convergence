# Sharp convergence bounds for Leiden under CPM and modularity

[![Lean Action CI](https://github.com/vltanh/lean4-leiden-convergence/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-leiden-convergence/actions/workflows/lean.yml?query=branch%3Amain)

How long can Leiden miss a profitable move? On a graph with seven vertices, the expected wait from singletons exceeds **$1.48\times10^{21}$ outer iterations** at CPM resolution $1/2$ and temperature $0.01$. On connected graphs with $n$ vertices, both CPM at fixed resolution and modularity have worst expected waiting time $n^{\Theta(n)}$ at fixed positive temperature.

[AMS manuscript (PDF)](docs/paper/main.pdf) · [LaTeX source](docs/paper/main.tex) · [Result guide](docs/results.md) · [Lean declarations](docs/declarations.md)

![A triangle C and a clique D. The orange pair S is the only subset that can profit by moving to D.](docs/figures/seven.svg)

*The outside edges identify the profitable pair $S$. Refinement inside $C$ sees a triangle. If either orange vertex merges with $T$, the pair cannot move alone at any later level of that iteration.*

The Lean 4 library proves the degree reduction for negative cuts and checks finite steps of the convergence proofs, including a quantitative witness, constrained expansion and a waiting-time comparison. The paper constructs the graph families for the waiting bounds, relates their queues to the finite experiments and proves the asymptotic and complexity theorems. [Formal scope](docs/verification.md)

## Definitions

A partition is **subset optimal** if no subset of a community can increase quality by moving together to another community or a fresh one. Let $\tau$ count completed outer iterations until subset optimality. An unchanged iteration can leave a profitable subset hidden.

The [model](docs/paper/sections/model.tex) uses strict local moves, fresh uniform orders and exponential sampling of eligible refinement targets. Staying has weight one. Contraction retains the parent partition. Each outer iteration starts on the original vertices with the last flat partition.

For the Constant Potts Model (CPM), a pair contributes $A_{ij}-\gamma$ with $0<\gamma<1$ and $\beta=(1-\gamma)/\theta$. For modularity, $m>0$ is the number of edges, $Q$ is normalized modularity and $H=mQ$. The weights are $\exp(\lambda\Delta H)$ with $\lambda=1/\theta_H=1/(m\theta_Q)$. Uniform refinement is the infinite-temperature limit. In modularity runs from singletons, isolated vertices are set aside and restored as singletons.

## Results

Worst expected time from singleton vertices on connected simple graphs at fixed positive temperature, with fixed CPM resolution, has the following orders.

| Graph class | CPM | Modularity |
| --- | --- | --- |
| Unrestricted | $n^{\Theta(n)}$ | $n^{\Theta(n)}$ |
| Maximum degree at most $450000$ | Polynomial upper bound | $\exp(\Theta(n))$ |
| Vertex cover at most three | Polynomial upper bound | $\exp(\Theta(n))$ |
| Vertex cover at most two | Polynomial upper bound | Polynomial upper bound |
| Paths and cycles | Polynomial upper bound | Polynomial upper bound |

For CPM, the logarithm of the unrestricted worst mean is $\Theta_\gamma(n\log n+n\beta)$. For modularity, at maximum or average degree budget $D$ between a sufficiently large constant and $n$, it is

$$
\Theta(n\log D+n/\theta_H) \quad\text{or}\quad
\Theta(n\log D+1/\theta_Q)
$$

in the respective units. The [degree-three construction](docs/paper/sections/cubic.tex) gives $\log\mathbb E\tau\ge1.3\cdot10^{-16}n$ along a connected cubic family for $\lambda\ge20$ under a fixed binary-label tie rule. The [typical delay theorem](docs/paper/sections/typical.tex) uses a larger constant degree bound and holds with exponentially high probability for every tie rule and temperature.

Recognizing subset optimality is coNP-complete for every fixed rational CPM resolution in $(0,1)$, even with one community. The [cut reduction](docs/paper/sections/recognition.tex) gives a degree threshold for Seidel switching. See [all results and qualifications](docs/results.md).

### Independent Lean statements

The [Challenge](Palomar/Challenge.lean) imports mathlib. The [Solution](Palomar/Solution.lean) proves the statements from [Leiden](Leiden.lean) in namespace `LeidenBounds`.

| Declaration | Conclusion |
| --- | --- |
| `seedGrowth` | Every profitable transfer contains a witness whose every proper nonempty part can grow with an explicit score margin. |
| `cycleRank` | The community density inequality gives an explicit quadratic upper root. |
| `renewal` | The triangle recurrence determines the exact escape probability and the cold waiting estimate. |
| `hiddenSets` | A laminar history exposes at most two hidden sets at excess one, with a binomial bound at larger excess. |
| `padding` | For rational $0<\alpha<1$ and real $\epsilon>0$, a cyclic bipartite construction preserves the minimum centered cut cost and gives maximum degree at most $\alpha n/2+n^\epsilon$ on the output graph. |
| `modularityGain` | Pair sums give the volume formula for the gain of a transfer. |
| `coverSplit` | Bounded sign excursions and exceptional hub visits force a strictly improving split. |
| `constrainedExpansion` | A legal slot assignment expands small chunk sets and controls the boundary of every vertex cut. |
| `finiteDelay` | Under independent marks and the stated escape condition, a finite horizon suffices for the exponential bound including entry costs. |

## Proof outline

**Finding a move.** A minimal improving set can grow from any seed. If the set has gain $g$ and $r$ vertices remain, some next vertex offers score at least $g/(2r)$. A bound on community size then limits the price of exposing the set.

**Hiding a move.** In the split graph, many independent vertices must stay unmerged. If few attractive targets remain, many earlier choices must already have concentrated on a small set. A separate clique example bounds exposure by counting hidden sets across an entire nested history.

**Paying for entry.** In the cubic graph, the first iteration can pair vertices across a profitable cut. Later refinements are unlikely to expose a sufficiently accurate split. The expectation compares the cost of entering this partition with the probability of leaving it.

## Prior work

[Traag, Waltman and van Eck](https://doi.org/10.1038/s41598-019-41695-z) characterize stability against all iterations. The [literature review](docs/prior-work.md) distinguishes this guarantee from a time bound, compares results on individual moves and global optimization, and traces the cut reduction and related Lean developments.

## Verification

With the pinned Lean toolchain, Python 3 and Bubblewrap on Linux, run

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=Palomar/comparator.json
bash scripts/check.sh
python3 scripts/check_sync.py
```

[Verification guide](docs/verification.md) · [Comparator](Palomar/comparator.json) · [Formalization metadata](Palomar/formalization.yaml)

## Layout

[Library map](docs/layout.md) · [Proof modules](Leiden/) · [Paper and bibliography](docs/paper/) · [Finite checks](scripts/checks/)

## Credits and license

The-Anh Vu-Le maintains this project. [Development and review](docs/CREDITS.md) · [Apache License 2.0](LICENSE)
