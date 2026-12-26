module

public meta import Lean.Elab.Command
import all Leiden
import all Leiden.ActualScan
import all Leiden.BallPacking
import all Leiden.BallTrace
import all Leiden.Ballot
import all Leiden.Barrier
import all Leiden.Bounded
import all Leiden.Branching
import all Leiden.Budget
import all Leiden.CellEntry
import all Leiden.Certificate
import all Leiden.ChunkExpansion
import all Leiden.Coarsening
import all Leiden.Comparison
import all Leiden.Constant
import all Leiden.CoreEnergy
import all Leiden.Cover
import all Leiden.Cubic
import all Leiden.CubicAssembly
import all Leiden.CubicCuts
import all Leiden.CubicLaw
import all Leiden.CubicProcess
import all Leiden.Delay
import all Leiden.Dense
import all Leiden.Dyadic
import all Leiden.Entry
import all Leiden.EntryTree
import all Leiden.Exposure
import all Leiden.FiniteWait
import all Leiden.General
import all Leiden.Graph
import all Leiden.GraphWait
import all Leiden.HeapGrowth
import all Leiden.Hierarchy
import all Leiden.Hubs
import all Leiden.Labels
import all Leiden.Landscape
import all Leiden.Layout
import all Leiden.LocalMarks
import all Leiden.MarkPaths
import all Leiden.Mask
import all Leiden.Mean
import all Leiden.Modularity
import all Leiden.Outer
import all Leiden.PadSlots
import all Leiden.Padding
import all Leiden.Parameters
import all Leiden.PathBound
import all Leiden.PortGeometry
import all Leiden.PortOverlay
import all Leiden.PortPlacement
import all Leiden.Queue
import all Leiden.RefineTrace
import all Leiden.Robust
import all Leiden.Scale
import all Leiden.Seven
import all Leiden.Shuffle
import all Leiden.ShuffledWait
import all Leiden.SideCuts
import all Leiden.SideDrawing
import all Leiden.SideFamily
import all Leiden.Singleton
import all Leiden.SparseOrder
import all Leiden.Split
import all Leiden.Switch
import all Leiden.SwitchingLaw
import all Leiden.Tickets
import all Leiden.Time
import all Leiden.Typical
import all Leiden.Waiting
import all Leiden.WeightedScan
import all Palomar.Solution

open Lean Elab Command

/-- Check the axiom dependencies of every constant, including private proofs. -/
elab "#audit" : command => do
  let env ← getEnv
  let mut visited : NameSet := {}
  let mut bad : Array (Name × Array Name) := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m == `Palomar.Challenge then
      throwError "The challenge must be independent of the solution."
    if (`Leiden).isPrefixOf m || m == `Palomar.Solution then
      visited := visited.insert m
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (fun a => !([`propext, `Classical.choice, `Quot.sound].contains a)) then
          bad := bad.push (c, axs)
  unless visited.contains `Palomar.Solution && visited.contains `Leiden do
    throwError "Missing library or solution."
  unless bad.isEmpty do
    throwError m!"Unexpected axiom dependencies in {bad}"
  logInfo "All library and solution declarations use only the standard axioms."

#audit
