# Results and proof guide

[Paper](paper/main.pdf) · [Model](paper/sections/model.tex) · [Lean theorem index](declarations.md) · [Verification](verification.md) · [Prior work](prior-work.md)

Each result link opens its statement in the manuscript. The final column identifies finite components checked in Lean or describes the written proof. A link to a module covers only the component named. See [the verification section](paper/sections/verification.tex) for the hypotheses needed to apply these components.

Let $\tau$ be the first outer iteration at which the flat partition is subset optimal, with $\tau=0$ if it starts there. The graphs are simple and unweighted. CPM uses $\beta=(1-\gamma)/\theta$ at fixed $0<\gamma<1$. For modularity put $H=mQ$ and $\lambda=1/\theta_H=1/(m\theta_Q)$. The infinite-temperature case has inverse temperature zero.

## CPM on general graphs

| Statement | Conclusion | Proof and formal scope |
| --- | --- | --- |
| [Theorem 1](paper/sections/introduction.tex) | The log of the worst mean from singletons is $\Theta_\gamma(n\log n+n\beta)$, even on connected graphs. For any fixed confidence below one, a quadratic gain can persist throughout this time scale. | [Connected copies and amplification](paper/sections/attachment.tex) combine the split construction and the general upper bound in the paper. |
| [Proposition 2](paper/sections/seven.tex) | At $\gamma=1/2$ the seven-vertex example has mean at least $1/(42p)$ from singletons. At $\theta=0.01$ this exceeds $1.48\cdot10^{21}$. | [Seven](../Leiden/Seven.lean) checks move signs, the renewal formula and the numerical bound. The initial queue and recurrence come from the graph argument. |
| [Lemma 3](paper/sections/split.tex) | A profitable transfer in the split graph leaves fewer than $h$ vertices of $S$ behind and takes fewer than $h/3$ vertices of $T$. Moving $S$ alone gains order $n^2$. | [Split](../Leiden/Split.lean) checks cut, shape and leakage inequalities. |
| [Lemma 4](paper/sections/split.tex) | A first local phase reaches the designated parents with probability bounded below independently of size and tie rule. | [Split](../Leiden/Split.lean) checks the score drift. The queue and concentration argument is written. |
| [Theorem 5](paper/sections/split.tex) | One full iteration escapes with probability at most $\exp(-\Omega_\gamma(n(\log n+\beta)))$. | [Barrier](../Leiden/Barrier.lean) prices individual choices. [Exposure](../Leiden/Exposure.lean) bounds the mass given a history cover and conditional bounds. |
| [Corollary 6](paper/sections/split.tex) | If every eligible visitor must merge whenever possible, the designated partition cannot be left. | The paper applies the forced-merger obstruction. |

For the seven-vertex example, put $x=e^\beta$. The probability of escaping from the designated partition in one iteration, allowing arbitrarily many levels, is

$$
p=\frac{2x^3+11x^2+12x+6}{6(x^2+1)(4x^2+6x+3)}.
$$

## Symmetry across levels

The cliques $T,S,D$ have sizes $k,k,k+h$. The initial parents are $C=T\cup S$ and $D$. Permuting the labels inside $C$ leaves its refinement law invariant.

| Statement | Conclusion | Proof and formal scope |
| --- | --- | --- |
| [Theorem 7](paper/sections/symmetry.tex) | For $\gamma\ge1/2$, $k\ge20$ and $1\le h\le k/4$, the entrance probability is at least $1/49152$ and the optimum gap is $(1-\gamma)kh$. At $h=1$, the mean from singletons is at least $\binom{2k}{k}/98304$. | [Entry](paper/sections/entry.tex) and [Queue](../Leiden/Queue.lean) describe entry. [Time](../Leiden/Time.lean) and [Mean](../Leiden/Mean.lean) transfer finite probability hypotheses to tail and mean estimates. |
| [Theorem 8](paper/sections/symmetry.tex) | At every fixed resolution, connected interval graphs can hide a quadratic gain with exponentially small escape probability. | [Scale](../Leiden/Scale.lean) checks numerical inequalities. The graph choice and entry law are in [Section 7](paper/sections/entry.tex). |
| [Lemma 9](paper/sections/shadow.tex) | A strict move must take nearly all of $S$ and little of $T$. For $h=1$ it must take precisely $S$. | [Graph](../Leiden/Graph.lean) and [Robust](../Leiden/Robust.lean) treat the move inequalities. |
| [Lemma 10](paper/sections/shadow.tex) | Conditional on the unlabelled hierarchy, the labels of $S$ are uniform. At excess one at most two hidden sets work. At larger excess the count is at most $4h\sum_{j=0}^{2h}\binom{2k}{j}$. | [Hierarchy](../Leiden/Hierarchy.lean), [Labels](../Leiden/Labels.lean) and [Robust](../Leiden/Robust.lean) check nested counting and relabelling. Suppressing moves until first exposure is a written coupling. |
| [Proposition 11](paper/sections/temperature.tex) | For $h=1$, $k$ a power of two and $\gamma\ge1/2$, the mean at the designated partition is $\exp(\Theta(k))$ at fixed temperature and $\exp(\Theta(k\beta))$ for $\beta\ge10\log(2k)$. | The paper prices a balanced hierarchy and bounds the number of required stays. |

The [finite calculation](paper/sections/verification.tex) sums the self-loops exactly. [Mass-based recursion](../scripts/checks/exact.py) and [labelled enumeration](../scripts/checks/labelled.py) use independent representations.

## Upper bounds and structural budgets

| Statement | Conclusion | Proof and formal scope |
| --- | --- | --- |
| [Theorem 12](paper/sections/upper.tex) | At most $L=(m+1)(\binom n2-m+1)-1$ strict moves occur. Progress has probability at least $e^{-n\beta}/(n!\,n^n)$ per nonoptimal iteration. The expected number of levels per iteration is at most $L+2(n-1)+1$. | [General](../Leiden/General.lean) proves quantitative witness growth. [Time](../Leiden/Time.lean) checks finite choice bounds. Iteration termination and the overall expectation are proved in the paper. |
| [Theorem 13](paper/sections/upper.tex) | Degeneracy and cycle rank bound the size used in the progress probability and give a tail bound. Fixed degeneracy gives polynomial expectation for fixed resolution and temperature. | [General](../Leiden/General.lean) proves the local density and quadratic-root estimates. |
| [Proposition 14](paper/sections/upper.tex) | At any real resolution, strict individual CPM improvements have length at most $2n\binom n2$. | The written proof preserves gain signs using a rational between consecutive breakpoints. |
| [Lemma 15](paper/sections/attachment.tex) | A bridge to an arbitrary connected graph preserves the local entry and escape estimates. | Written comparison of the priority event, external scores and later aggregation. |
| [Corollary 16](paper/sections/attachment.tex) | For cycle rank budget $b$ put $z=\min(n,\sqrt b)$. For degeneracy budget $D$ use $z=\min(n,D)$. The exponential term is $\exp(\Theta_\gamma(z(\log z+\beta)))$ up to a polynomial factor as $z$ grows. | Apply the attachment and local bounds. |

The [symmetric-score extension](paper/sections/upper.tex) gives $\exp(O(n\log n+nB/\theta))$ for arbitrary symmetric real pair scores bounded above by $B\ge0$, with the stated queue and destination conventions. The [growth lemma](../Leiden/General.lean) needs symmetry alone. For a minimal witness with gain $g$, every nonempty proper part $Y$ is eligible and admits a next vertex scoring at least $g/(2|X\setminus Y|)$.

## Recognition and cut problems

| Statement | Conclusion | Proof and formal scope |
| --- | --- | --- |
| [Theorem 17](paper/sections/recognition.tex) | Subset optimality and uniform $\gamma$-density are coNP-complete for fixed rational $\gamma$, even for a single community with safe singleton cuts. | [Switch](../Leiden/Switch.lean) checks terminal inequalities, the rectangle estimate given the Gram bound and the rounding step. The matrix and complexity reduction are written. |
| [Theorem 18](paper/sections/degree-threshold.tex) | For $\alpha=1-\gamma$, a negative complement cut is NP-complete to detect under $\Delta\le\alpha n/2+n^\epsilon$ for fixed rational $0<\epsilon<1$. At $\Delta\le\alpha n/2+c$ minimization takes $2^{O_\alpha(c+1)}n^{O_\alpha(1)}$ time. | [Padding](../Leiden/Padding.lean) constructs the cyclic bipartite graph. The [compared theorem](../Palomar/Solution.lean) proves the degree bound, singleton safety and equality of the cut minima for every real $\epsilon>0$. The complexity classification and search algorithm are written proofs. |
| [Corollary 19](paper/sections/degree-threshold.tex) | Core nonemptiness and Shapley membership are coNP-complete for induced subgraph games with weights $q-p,-p$ and positive weighted degrees, for fixed $\gamma=p/q$. | The paper relates the Shapley slack to half the cut weight. |
| [Corollary 20](paper/sections/recognition.tex) | Strict Seidel reduction is NP-complete and switching minimality coNP-complete, even at bounded positive density or separately under $\Delta\le n/4+n^\epsilon$. The optimum is tractable for logarithmic additive slack above $n/4$. | Specialize the cut to $\gamma=1/2$ and apply the density transfer separately. |
| [Corollary 21](paper/sections/recognition.tex) | An efficient one-sided test with inverse-polynomial probability of changing every nonoptimal input implies $\mathrm{NP}=\mathrm{RP}$. | The written argument repeats the test independently. |

## Modularity

| Statement | Conclusion | Proof and formal scope |
| --- | --- | --- |
| [Theorem 22](paper/sections/modularity.tex) | With maximum or average degree budget $D_0\le D\le n$, the worst log mean is $\Theta(n\log D+n/\theta_H)$ or $\Theta(n\log D+1/\theta_Q)$. | [SparseOrder](../Leiden/SparseOrder.lean) and [PathBound](../Leiden/PathBound.lean) treat order costs. [Budget](../Leiden/Budget.lean) and [LocalMarks](../Leiden/LocalMarks.lean) check the tuned lower-bound inequalities. [Section 16](paper/sections/budgets.tex) assembles the construction. |
| [Theorem 23](paper/sections/modularity.tex) | At degree cap $450000$, the log mean has order $n+n/\theta_H$ or $n+1/\theta_Q$. A single missed move has constant positive gain in $Q$. | [Certificate](../Leiden/Certificate.lean) combines volume, escape and trial data. The [fixed-cap construction](paper/sections/fixed.tex) supplies them. |
| [Theorem 24](paper/sections/modularity.tex) | Connected planar bipartite graphs of cover number three retain a profitable move for exponential time with exponentially high probability, even across exponentially many restarts. | [Hubs](../Leiden/Hubs.lean) checks gain and probability estimates. [Section 13](paper/sections/hubs.tex) handles graph entry and restarts. |
| [Proposition 25](paper/sections/cover.tex) | On graphs without isolates with vertex cover at most two, $1+\mathbb E\tau\le n^{O(1+\lambda)}$ from any partition. | [Cover](../Leiden/Cover.lean) proves the gain criterion, merger estimates and imbalance bound. The fair-sign coupling and its probability are written. |
| [Lemma 26](paper/sections/cells.tex) | Splitting off $h$ ordinary hubs costs at least $kh/2$ or $kh/25000$ in the respective cell designs. | The paper counts boundary edges. [Bounded](../Leiden/Bounded.lean) uses cut data to limit escapes. |
| [Theorem 27](paper/sections/typical.tex) | With maximum degree $3\cdot10^{30}$, delay through $e^{cn}$ iterations has probability at least $1-e^{-cn}$ for all temperatures and tie rules. A benchmark beats each output by at least $1/(40\cdot10^9)$ in $Q$. | [CoreEnergy](../Leiden/CoreEnergy.lean), [Typical](../Leiden/Typical.lean) and [Outer](../Leiden/Outer.lean) check energy, adaptive trials and the finite time comparison under a covering bound. |
| [Theorem 28](paper/sections/branching.tex) | With $B=1+\sum_i(d_i-2)_+$, every connected input satisfies $\log(1+\mathbb E\tau)=O(B(1+\lambda)\log(2+n/B))$. | [Branching](../Leiden/Branching.lean) checks excess, neighborhood, shrinkage and stay estimates. |
| [Theorem 29](paper/sections/branching.tex) | A supplied partition on a connected cubic graph can persist for exponentially many iterations with exponentially high probability uniformly in $\lambda\ge0$. | [Cubic](../Leiden/Cubic.lean) checks expansion charges and profitable-move restrictions. The paper builds the graphs and couples the marks. |
| [Theorem 30](paper/sections/cubic.tex) | From singletons, some connected cubic graphs satisfy $\log\mathbb E\tau\ge1.3\cdot10^{-16}n$ at $\lambda\ge20$ for the stated binary-label tie rule. | [PortOverlay](../Leiden/PortOverlay.lean) proves constrained placement. [GraphWait](../Leiden/GraphWait.lean) and [Comparison](../Leiden/Comparison.lean) take graph data. See the [formal boundary](verification.md#cubic-comparison). |
| [Theorem 31](paper/sections/constant.tex) | For inverse temperature bounded away from zero, $(1-o(1))n(\log n+\lambda)\le\log T_n\le n\lambda+2n\log n+O(\log n)$. The leading constant is one if $\lambda/\log n\to\infty$. | [Constant](../Leiden/Constant.lean) checks tuning, rounding, attraction and the stay product. The paper takes limits. |

### Further estimates

* The [sparse upper bound](paper/sections/modularity.tex) is $\log(1+\mathbb E\tau)=O(N\log(1+2m/N)+N\lambda)$ with $N$ nonisolated vertices. Singleton initialization sets aside isolates and restores them as singletons.
* The [dense example](paper/sections/dense.tex) enters with constant probability and has escape probability at most $\exp(-\Omega(k(\log k+\lambda)))$ on order $53k$. [Dense](../Leiden/Dense.lean) checks the limiting gain comparisons. In the separate finite three-hub instance at $k=20$, the conditional uniform escape bound is $373585604/1099511627776$.
* For an improving set of size at most $n/\lfloor\log n\rfloor$, the worst negative log of one-step progress is asymptotic to $n(\log n+\lambda)$ uniformly for $\lambda\ge\lambda_0>0$. The [leading-constant proof](paper/sections/constant.tex) orders the small witness last.

### Remaining questions

For cubic graphs from singletons the mean bound leaves open typical delay, arbitrary tie rules and fixed positive temperature in normalized $Q$ units. The unrestricted leading coefficient at fixed positive $\lambda$ remains between one and two. The [closing discussion](paper/sections/verification.tex) gives the degree bounds for a uniform statement over both temperature conventions and tie rules.
