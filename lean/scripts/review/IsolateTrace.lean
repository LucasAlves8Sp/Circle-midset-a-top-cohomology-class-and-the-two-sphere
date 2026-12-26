module
-- Read proof bodies from every module in the import closure.
import all CircleMidsets.AfterB
import all CircleMidsets.Band
import all CircleMidsets.BandClaim
import all CircleMidsets.Bing.Access
import all CircleMidsets.Bing.Accumulation
import all CircleMidsets.Bing.ArcTheorem
import all CircleMidsets.Bing.Arcs
import all CircleMidsets.Bing.Augment
import all CircleMidsets.Bing.Batches
import all CircleMidsets.Bing.Break
import all CircleMidsets.Bing.Bridge
import all CircleMidsets.Bing.Budget
import all CircleMidsets.Bing.Carriage
import all CircleMidsets.Bing.Carrier
import all CircleMidsets.Bing.Colors
import all CircleMidsets.Bing.CompactTest
import all CircleMidsets.Bing.Crosscut
import all CircleMidsets.Bing.Detection
import all CircleMidsets.Bing.Detour
import all CircleMidsets.Bing.Equivalence
import all CircleMidsets.Bing.Escape
import all CircleMidsets.Bing.Excursion
import all CircleMidsets.Bing.Expansion
import all CircleMidsets.Bing.Exposure
import all CircleMidsets.Bing.Families
import all CircleMidsets.Bing.Graph
import all CircleMidsets.Bing.Hair
import all CircleMidsets.Bing.Jordan
import all CircleMidsets.Bing.Kline
import all CircleMidsets.Bing.Labels
import all CircleMidsets.Bing.Local
import all CircleMidsets.Bing.LocalChoice
import all CircleMidsets.Bing.Mark
import all CircleMidsets.Bing.Matching
import all CircleMidsets.Bing.Mesh
import all CircleMidsets.Bing.MinimalMark
import all CircleMidsets.Bing.Obstruction
import all CircleMidsets.Bing.Packing
import all CircleMidsets.Bing.Paired
import all CircleMidsets.Bing.Pieces
import all CircleMidsets.Bing.Ports
import all CircleMidsets.Bing.Rank
import all CircleMidsets.Bing.Reduction
import all CircleMidsets.Bing.Refine
import all CircleMidsets.Bing.Region
import all CircleMidsets.Bing.Replace
import all CircleMidsets.Bing.Reroute
import all CircleMidsets.Bing.Round
import all CircleMidsets.Bing.Sides
import all CircleMidsets.Bing.Single
import all CircleMidsets.Bing.Spokes
import all CircleMidsets.Bing.Stage
import all CircleMidsets.Bing.Stops
import all CircleMidsets.Bing.Surgery
import all CircleMidsets.Bing.Tests
import all CircleMidsets.Bing.Transport
import all CircleMidsets.Bing.Uniformize
import all CircleMidsets.Bing.Union
import all CircleMidsets.Bing.Variation
import all CircleMidsets.Bing.Vote
import all CircleMidsets.Bing.Windows
import all CircleMidsets.Bing.Witness
import all CircleMidsets.Boundary
import all CircleMidsets.Carrier
import all CircleMidsets.Cech.Ambient
import all CircleMidsets.Cech.Classes
import all CircleMidsets.Cech.Cochains
import all CircleMidsets.Cech.Continuity
import all CircleMidsets.Cech.Dimension
import all CircleMidsets.Cech.Exact
import all CircleMidsets.Cech.Excision
import all CircleMidsets.Cech.Functor
import all CircleMidsets.Cech.Mayer
import all CircleMidsets.Cech.Model
import all CircleMidsets.Cech.Prism
import all CircleMidsets.Cech.Sphere
import all CircleMidsets.Cech.Triples
import all CircleMidsets.CircleCoh
import all CircleMidsets.CircleComputation
import all CircleMidsets.CircleSupports
import all CircleMidsets.CircleTop
import all CircleMidsets.Coherence
import all CircleMidsets.Cohomology
import all CircleMidsets.Complements
import all CircleMidsets.Components
import all CircleMidsets.Countability
import all CircleMidsets.Crossing
import all CircleMidsets.CrossingPrep
import all CircleMidsets.Defs
import all CircleMidsets.Detect
import all CircleMidsets.Detect2
import all CircleMidsets.Detect3
import all CircleMidsets.Exchange
import all CircleMidsets.Final
import all CircleMidsets.Flat
import all CircleMidsets.Generation
import all CircleMidsets.GenerationPrep
import all CircleMidsets.GlobalCoherence
import all CircleMidsets.Grid
import all CircleMidsets.HcTools
import all CircleMidsets.IndexOpen
import all CircleMidsets.Inputs
import all CircleMidsets.Interface
import all CircleMidsets.Lifts
import all CircleMidsets.Line
import all CircleMidsets.LineVanishing
import all CircleMidsets.LocalIndex
import all CircleMidsets.MinimalCarrier
import all CircleMidsets.Natural
import all CircleMidsets.Normalize
import all CircleMidsets.Observers
import all CircleMidsets.PairSeq
import all CircleMidsets.PointSet
import all CircleMidsets.PointSet2
import all CircleMidsets.Relative
import all CircleMidsets.ResidualSections
import all CircleMidsets.Split
import all CircleMidsets.Statements
import all CircleMidsets.Supports
import all CircleMidsets.SupportsLemmas
import all CircleMidsets.Sweep
import all CircleMidsets.SweepCrux
import all CircleMidsets.SweepStep
import all CircleMidsets.Symmetry
import all CircleMidsets.Taut
import all CircleMidsets.TheoremB
import all CircleMidsets.Transport
import all CircleMidsets.TransportLimit
import all CircleMidsets.TransportPrep
import all CircleMidsets.Triad
import all CircleMidsets.Triod
import all CircleMidsets.TwoCuts
import all CircleMidsets.Vendor.Basic
import all CircleMidsets.Vendor.Classical.ArcMinimal
import all CircleMidsets.Vendor.Classical.ArcParam
import all CircleMidsets.Vendor.Classical.Bump
import all CircleMidsets.Vendor.Classical.PeanoChain
import all CircleMidsets.Vendor.Classical.PeanoLPC
import all CircleMidsets.Vendor.Classical.PeanoPath
import all CircleMidsets.Vendor.Connected
import all CircleMidsets.Vendor.Defs
import all CircleMidsets.Vendor.LocallyConnected
import all CircleMidsets.Wall
import all CircleMidsets.WallSpan
import all CircleMidsets.ZeroInterval
import all Isolation
import Lean
meta import Lean
open Lean
set_option maxHeartbeats 64000000 in
run_cmd do
  let env ← getEnv
  let mut g : NameMap NameSet := {}
  let mut seen : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m == `CircleMidsets.Bing.Characterization then throwError "Imported final theorem"
    unless m == `Isolation || (`CircleMidsets).isPrefixOf m do continue
    for c in d.constants do
      g := g.insert c.name (c.getUsedConstantsAsSet ++ (g.find? c.name).getD {})
  let mut q := [`Isolation.exposed, `CircleMidsets.Bing.Mark.exposed]
  while !q.isEmpty do
    let n := q.head!
    q := q.tail!
    if seen.contains n then continue
    let some deps := g.find? n | continue
    seen := seen.insert n
    for d in deps do q := d :: q
  for n in seen do
    IO.println n
    if (`CircleMidsets.Cech).isPrefixOf n || [`CircleMidsets.Bing.SeparatesCircles,
        `CircleMidsets.Bing.CutLaws,`CircleMidsets.CohomologyData,`CircleMidsets.recognize,
        `CircleMidsets.BingCharacterization,`CircleMidsets.Bing.uniformize,`SphereMidsets.midset,
        `CircleMidsets.Bing.Witness.obstruction,`CircleMidsets.Bing.SideLaw,`CircleMidsets.Bing.FullCarrier,
        `CircleMidsets.Bing.Mark.start_region].contains n then
      throwError "unexpected dependency {n}"
  for n in [`CircleMidsets.Bing.Mark.expose, `CircleMidsets.Bing.Mark.equivSol,
            `CircleMidsets.Bing.Menger.arcs,`CircleMidsets.Bing.Mark.grow_sequence,
            `CircleMidsets.Bing.Mark.Escape.nonseparating,`Isolation.equivSol] do
    unless seen.contains n do throwError "proof bypassed {n}"
  IO.println "PASS"

