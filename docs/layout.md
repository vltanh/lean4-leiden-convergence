# Repository layout

[Leiden.lean](../Leiden.lean) imports the proof library. The [declaration index](declarations.md) links directly to each theorem and lemma. The [result guide](results.md) identifies which hypotheses are supplied by the manuscript.

## CPM and recognition

| Modules | Content |
| --- | --- |
| [General](../Leiden/General.lean) | Improving subsets and eligible seed growth on finite sets with symmetric real scores, local density and cycle rank |
| [Split](../Leiden/Split.lean), [Barrier](../Leiden/Barrier.lean), [Exposure](../Leiden/Exposure.lean) | CPM move and capacity bounds, sampling costs, marked histories and finite covers |
| [Seven](../Leiden/Seven.lean), [Graph](../Leiden/Graph.lean), [Ballot](../Leiden/Ballot.lean), [Entry](../Leiden/Entry.lean), [Queue](../Leiden/Queue.lean) | Move signs, renewal calculation, sampling without replacement, score comparisons and queue invariants |
| [Hierarchy](../Leiden/Hierarchy.lean), [Labels](../Leiden/Labels.lean), [Robust](../Leiden/Robust.lean), [Time](../Leiden/Time.lean), [Scale](../Leiden/Scale.lean), [Mean](../Leiden/Mean.lean) | Nested packing, label symmetry, large gains, survival and expectation estimates |
| [Switch](../Leiden/Switch.lean) | Anchor inequalities, Gram identity, discrepancy and rounding bounds |
| [Padding](../Leiden/Padding.lean) | Cyclic bipartite graphs, the degree bound for the disjoint sum and preservation of the minimum centered cut cost |

## Modularity

| Modules | Content |
| --- | --- |
| [CoreEnergy](../Leiden/CoreEnergy.lean), [Landscape](../Leiden/Landscape.lean), [CellEntry](../Leiden/CellEntry.lean) | Two-core cut identity on finite vertex sets, imbalance gap, projected queue and score comparisons |
| [Coarsening](../Leiden/Coarsening.lean), [Typical](../Leiden/Typical.lean), [Outer](../Leiden/Outer.lean) | Singleton attachments, later unions, finite conditional visit trees, quality gap, time and restart bounds |
| [Branching](../Leiden/Branching.lean), [Cubic](../Leiden/Cubic.lean) | Degree excess, protected neighborhoods, shrinkage, expansion, matching charges and rounding restrictions |
| [Constant](../Leiden/Constant.lean) | Edge tuning, rounding costs, attraction by exponential tangents and probability of all stays |
| [Modularity](../Leiden/Modularity.lean), [Parameters](../Leiden/Parameters.lean), [Bounded](../Leiden/Bounded.lean) | Pair-sum identity, volume perturbation, cut and rounding inequalities, exact limiting constants, move restrictions and tip capacity |
| [Waiting](../Leiden/Waiting.lean), [Delay](../Leiden/Delay.lean), [Certificate](../Leiden/Certificate.lean) | Conditional trials with different future subtrees, exponential moments, geometric domination, finite lower bound |
| [Budget](../Leiden/Budget.lean), [LocalMarks](../Leiden/LocalMarks.lean) | Edge tuning, move shape, useful mass, representative weights and both conditional prices |
| [SparseOrder](../Leiden/SparseOrder.lean), [PathBound](../Leiden/PathBound.lean) | Small residue count, degree mass, gap ranks, factorial product, order probabilities |
| [Hubs](../Leiden/Hubs.lean), [Dense](../Leiden/Dense.lean) | Three-hub move comparisons, prefix margins and stay tail, dense limiting gain and capacity estimates |
| [Cover](../Leiden/Cover.lean) | Hub interaction, excursion barriers, balance and strict final gain |

## Cubic construction

| Modules | Content |
| --- | --- |
| [SwitchingLaw](../Leiden/SwitchingLaw.lean), [ChunkExpansion](../Leiden/ChunkExpansion.lean), [PortPlacement](../Leiden/PortPlacement.lean) | Switching counts, moment and union bounds for all cuts, legal assignments under bounded exclusions |
| [SideCuts](../Leiden/SideCuts.lean), [SideFamily](../Leiden/SideFamily.lean), [PortOverlay](../Leiden/PortOverlay.lean) | Expansion on actual chunk positions, simultaneous assignments on both sides, completion of free ports |
| [MarkPaths](../Leiden/MarkPaths.lean), [SideDrawing](../Leiden/SideDrawing.lean), [CubicAssembly](../Leiden/CubicAssembly.lean) | Disjoint paths from marked vertices, side and matching cut accounting, actual heap budgets and mixed-unit pairing |
| [BallPacking](../Leiden/BallPacking.lean), [PadSlots](../Leiden/PadSlots.lean), [Shuffle](../Leiden/Shuffle.lean) | Radius bounds, greedy packing, padded injection and joint sampling law from a single permutation |
| [WeightedScan](../Leiden/WeightedScan.lean), [ActualScan](../Leiden/ActualScan.lean), [ShuffledWait](../Leiden/ShuffledWait.lean) | Eligible target weights, shuffled refinement and adaptive truncated waiting time |
| [EntryTree](../Leiden/EntryTree.lean), [GraphWait](../Leiden/GraphWait.lean), [Comparison](../Leiden/Comparison.lean) | Separate first and second visit branches, fair priority bits, finite comparison realized by an execution tree |
| [CubicCuts](../Leiden/CubicCuts.lean), [PortGeometry](../Leiden/PortGeometry.lean) | Finite-set modularity identity, chunk expansion and marking charges, necessary shape of a profitable set |
| [Layout](../Leiden/Layout.lean), [Dyadic](../Leiden/Dyadic.lean), [HeapGrowth](../Leiden/HeapGrowth.lean) | Binary label comparison, projected local queues, contraction probabilities and priority costs |
| [RefineTrace](../Leiden/RefineTrace.lean), [BallTrace](../Leiden/BallTrace.lean), [Mask](../Leiden/Mask.lean), [Tickets](../Leiden/Tickets.lean) | One ordered refinement scan, pair formation and persistence, exact counting of independent rank and quarter samples |
| [CubicProcess](../Leiden/CubicProcess.lean), [Singleton](../Leiden/Singleton.lean), [CubicLaw](../Leiden/CubicLaw.lean) | Original and higher-level move exclusion, adaptive survival, uniform finite horizon and mixtures |
| [FiniteWait](../Leiden/FiniteWait.lean) | Independent marks, union bound over overlapping sets and a uniform finite horizon |

## Manuscript and checks

| Path | Purpose |
| --- | --- |
| [paper/main.tex](paper/main.tex) | AMS article, theorem environments and reading order |
| [paper/sections](paper/sections/) | Model, results, proofs, figures and formal scope |
| [paper/references.tex](paper/references.tex) | Bibliography with links to editions and preprints |
| [Palomar](../Palomar/) | Independent statements, library proofs, comparator and formalization metadata |
| [scripts](../scripts/) | Axiom audit, index checks and exact finite calculations |
| [Workflows](../.github/workflows/) | Continuous integration and manually dispatched mechanical preflight |
