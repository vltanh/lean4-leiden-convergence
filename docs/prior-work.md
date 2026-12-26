# Prior work

The quantity in the [manuscript](paper/main.pdf) is the first time a flat partition has **no profitable subset move**. A run can return the same partition many times before reaching this condition. This distinction matters when comparing convergence guarantees, counts of successful moves, and the complexity of computing a best partition.

## What the Leiden guarantee gives

[Blondel, Guillaume, Lambiotte and Lefebvre](https://doi.org/10.1088/1742-5468/2008/10/P10008) alternate local moving with aggregation in Louvain. [Waltman and van Eck](https://doi.org/10.1140/epjb/e2013-40829-0) use local moving inside communities to construct a finer reduced network. In [Leiden](https://doi.org/10.1038/s41598-019-41695-z), randomized refinement chooses which groups become indivisible at the next level. The partition passed to local moving on that network still groups the children of each parent.

The precise comparison is with [Traag, Waltman and van Eck, Algorithm A.2 and Appendix D](https://arxiv.org/pdf/1810.08473). Lemmas 9 and 10 establish the structure and attainability of a minimal improving set. Theorem 11 relates subset optimality to stability under all iterations. The event in this argument has positive probability. To bound the waiting time one needs its magnitude and must account for alternative ways to expose a move at higher levels.

* [Section 9](paper/sections/upper.tex) bounds the gain of a possible next attachment for **every** nonempty proper part of a minimal witness. It then prices a prescribed order, the required stays and growth of the witness. This gives an upper bound uniform over initial partitions.
* [Sections 4](paper/sections/split.tex) and [6](paper/sections/shadow.tex) put upper bounds on the probability of finding **any** profitable move in a full iteration. One construction uses irreversible early mergers. The other counts sets that can appear in a nested history.
* The [sampling convention](paper/sections/model.tex) gives staying its zero-gain weight, as used in the proof of Lemma 10. Forcing a move whenever a different admissible target exists can make a nonoptimal partition absorbing. The iteration bounds concern this mathematical sampling law. Implementation-specific stopping tests, numerical rounding and parallel scheduling require separate analysis.

[Gilbert and Madduri, Lemmas 1 and 2 and Theorem 1](https://arxiv.org/pdf/2608.01503) compare possible refinements in sequential and parallel Leiden. Two laws can give positive probability to the same outcomes while assigning very different mass to the outcomes that allow escape. A comparison of supports alone does not transfer a time bound.

## Individual moves and CPM

[Traag, Van Dooren and Nesterov](https://doi.org/10.1103/PhysRevE.84.016114) introduce the Constant Potts Model with its fixed penalty per internal pair. In a locally stable community of order $k$, each vertex must have internal degree at least $\gamma(k-1)$. This gives the degeneracy and cycle rank bounds in [Theorem 13](paper/sections/upper.tex).

[Felipe, Avrachenkov and Menasché, Theorem 1 and footnote 4](https://arxiv.org/pdf/2509.03834) study CPM as a hedonic game. They bound the length of a sequence of strict individual improvements by $O(qn^2)$ at resolution $p/q$ and raise the irrational case. For these moves a gain has the form $a-\gamma b$ with integral $a,b$ and $|b|\le n-1$. [Proposition 14](paper/sections/upper.tex) uses a rational of denominator at most $2n$ preserving every such sign. This gives a cubic bound for every real resolution in $(0,1)$. It does not bound the number of unsuccessful refinement attempts between improvements.

## Modularity, sparsity and structural parameters

The [Newman and Girvan definition](https://doi.org/10.1103/PhysRevE.69.026113) and [Newman's modularity matrix](https://doi.org/10.1073/pnas.0601602103) use a null term proportional to the product of degrees. A sparse graph can therefore support large locally stable communities. Scaling the objective from $Q$ to $mQ$ preserves improving moves but multiplies their gains by $m$. [Section 12](paper/sections/modularity.tex) distinguishes temperatures on the two scales.

| Question in the literature | Relation to the waiting problem |
| --- | --- |
| [Brandes et al.](https://doi.org/10.1109/TKDE.2007.190689) study the complexity of maximizing modularity. | A local obstruction to stopping needs only a single profitable transfer. The lower bounds exhibit such transfers explicitly. |
| [Meeks and Skerman](https://doi.org/10.1007/s00453-019-00649-7) give a fixed-parameter algorithm for global maximization with vertex cover number as parameter. | At cover number three the optimum is tractable, yet [Theorem 24](paper/sections/hubs.tex) gives exponential waiting for Leiden. [Proposition 25](paper/sections/cover.tex) gives a polynomial bound for cover number at most two at fixed temperature. |
| [Good, de Montjoye and Clauset](https://doi.org/10.1103/PhysRevE.81.046106) study the multiplicity of high-modularity partitions. | The [typical delay example](paper/sections/typical.tex) keeps the outputs a positive distance in quality below an explicit benchmark. |
| [Bhamidi et al.](https://arxiv.org/abs/2605.10911) study the overlap graph property for modularity in a stochastic block model. | Here the graph is deterministic. The randomness comes from queue orders and refinement draws. |

## Recognition, signed cuts and switching

For the partition consisting of the whole vertex set, strict improvement is equivalent to a cut with fewer than $\gamma |X|\,|\bar X|$ edges across it. Equality is safe. This exact threshold connects the following problems.

* **Uniform sparsest cut.** [Veldt, Gleich and Wirth, Theorem 3.2](https://www.cs.purdue.edu/homes/dgleich/publications/Veldt%202018%20-%20lambda-CC.pdf) identify the one-cluster threshold for LambdaCC. [Bonsma, Broersma, Patel and Pyatkin, Theorem 15](https://doi.org/10.1016/j.jda.2011.12.008) treat hardness of unweighted uniform sparsest cut with the threshold supplied in the instance. [Theorem 17](paper/sections/recognition.tex) fixes any rational $\gamma$ strictly between zero and one in advance and ensures that no singleton violates the inequality.
* **Cooperative games.** [Deng and Papadimitriou, Lemmas 1 through 3](https://doi.org/10.1287/moor.19.2.257) give the core criterion for induced subgraph games and the signed terminal construction. The reduction uses their construction with the offset $K-1$ to test a strict negative cut for an integer Max-Cut target $K$. Balanced bipartite blocks then simulate zero weight, and a rounding inequality forces negative cuts to respect the blocks. [Corollary 19](paper/sections/degree-threshold.tex) restricts the game to the prescribed pair weights $q-p$ and $-p$, with positive weighted degrees.
* **Seidel switching.** [Jelínek, Jelínková and Kratochvíl](https://doi.org/10.1002/jgt.70063) prove hardness for an arbitrary edge target and give a density reduction. Their [open questions in Section 5](https://arxiv.org/pdf/1603.00254#page=18) concern strict reduction and maximum degree restrictions. At $\gamma=1/2$, the cut sign decides whether switching the complement removes any edges. [Corollary 20](paper/sections/recognition.tex) gives hardness even at maximum degree $n/4+n^\epsilon$ for each fixed rational $0<\epsilon<1$. The density restriction is a separate consequence of their transfer.
* **Parameterized search.** [Jelínková, Suchý, Hliněný and Kratochvíl](https://doi.org/10.46298/dmtcs.542) parameterize switching by target graph properties such as the desired number of edges or maximum degree. [Theorem 18](paper/sections/degree-threshold.tex) uses the excess of the **input** maximum degree over the automatic safety threshold. For switching, an optimum can be found in $2^{O(c+1)}n^{O(1)}$ time when $\Delta\le n/4+c$.

## Related formalizations

[Formal Network Science's Lean development](https://github.com/formal-network-science/lean4-leiden/tree/0c00300354115f77f58438b397aeb5aa6825d890) treats the qualitative guarantees, the Leiden law and almost sure convergence. The [Meso development](https://github.com/andreswebs/meso/blob/main/verification/lean/Meso/Guarantees.lean#L41-L74) derives structural guarantees from a stability predicate that includes subset stability. The proofs here are independent. The [comparison statements](../Palomar/Challenge.lean) concern finite inequalities, counts and probability laws. Their hypotheses do not give a formal semantics of the full algorithm.

## Search scope

The literature search through 25 December 2026 covered journal articles, arXiv versions and supplements, citation chains for the cut reductions, and public Lean repositories. Queries combined Leiden with subset optimality, refinement, convergence rate, hitting time, worst-case iterations and CPM better responses. The adjacent searches covered modularity and vertex cover, uniform sparsest cut at fixed threshold, negative cuts in induced subgraph games and switching-minimal graphs. The sources above did not yield matching worst-case outer-iteration bounds under the stated sampling law. The comparison is limited to the sources identified in this search.
