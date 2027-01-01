# Credits

The-Anh Vu-Le is the manuscript author and project maintainer. The [bibliography](paper/references.tex) and [prior work](prior-work.md) give the mathematical sources.

## Development and review on 25 December 2026

The preparation session began at 16:52 Pacific time. OpenAI Codex with GPT-6 used the [formalize-math-paper workflow](https://github.com/vltanh/formalize-math-paper) version 4.8.3, Lean 4.37.1, mathlib, Python and Tectonic. The axiom checker uses the library traversal from the workflow's audit template. The repository layout and verification workflows follow the [TSP parity project](https://github.com/vltanh/lean4-tsp-parity).

Separate automated reviews examined CPM, modularity and the relation to prior work. Review covered the sampling convention, the hypotheses of the finite comparisons, parameter choices and the scope of the asymptotic arguments. No independent human review is claimed. Time spent on the original development, token use and expenditure were not tracked.

## Degree threshold reduction on 1 January 2027

The session began at 09:38 Pacific time. Codex with GPT-6 used formalize-math-paper 4.8.3, Lean and mathlib 4.37.1, Python and Tectonic. An independent GPT-6 review checked the statement and proof against Theorem 18, including the choice of shore size, the cyclic offsets and the orientation of cuts. The finite tests enumerated input graphs and cuts of their disjoint sums.
