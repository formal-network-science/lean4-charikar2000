module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Charikar2000/`
-- (`External/` and the paper's library), the paper's Solution in `palomar/`, and the modules of the
-- libraries this repository requires (of Algorithm Analysis, the real RAM), but no Challenge, which
-- holds a copy of the paper's definitions under the library's names.
-- Generate the lines of this repository with
--   { find Charikar2000 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all AlgorithmAnalysis.RAM
import all AlgorithmAnalysis.RAM.Charges
import all AlgorithmAnalysis.RAM.Compose
import all AlgorithmAnalysis.RAM.Dual
import all AlgorithmAnalysis.RAM.Fragment
import all AlgorithmAnalysis.RAM.HollowHeap
import all AlgorithmAnalysis.RAM.HollowHeap.DeleteMax
import all AlgorithmAnalysis.RAM.HollowHeap.Heap
import all AlgorithmAnalysis.RAM.HollowHeap.Program
import all AlgorithmAnalysis.RAM.HollowHeap.Rank
import all AlgorithmAnalysis.RAM.HollowHeap.Slots
import all AlgorithmAnalysis.RAM.HollowHeap.Trees
import all AlgorithmAnalysis.RAM.Lists
import all AlgorithmAnalysis.RAM.Logic
import all AlgorithmAnalysis.RAM.Loops
import all AlgorithmAnalysis.RAM.Model
import all AlgorithmAnalysis.RAM.Notation
import all AlgorithmAnalysis.RAM.Rename
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciDenseSubgraphs
import all Charikar2000.Basic.LinearAlgebra.LinearProgram
import all Charikar2000.Basic.MeasureTheory.Level
import all Charikar2000.Defs
import all Charikar2000.External.FredmanTarjan1984.Heap
import all Charikar2000.Machine
import all Charikar2000.Programs.Bounds
import all Charikar2000.Programs.DirectedPeel
import all Charikar2000.Programs.Disjoint
import all Charikar2000.Programs.Exact.Balance
import all Charikar2000.Programs.Exact.Code
import all Charikar2000.Programs.Exact.Levels
import all Charikar2000.Programs.Exact.Loads
import all Charikar2000.Programs.Exact.Main
import all Charikar2000.Programs.Exact.Rounding
import all Charikar2000.Programs.Input
import all Charikar2000.Programs.Peel
import all Charikar2000.Programs.Queue
import all Charikar2000.Programs.Setup
import all Charikar2000.Programs.Side
import all Charikar2000.RunningTimes
import all Charikar2000.Section1
import all Charikar2000.Section2.LinearProgram
import all Charikar2000.Section3.Dual
import all Charikar2000.Section3.Greedy
import all Charikar2000.Section4.LinearProgram
import all Charikar2000.Section4.Ratios
import all Charikar2000.Section5.Dual
import all Charikar2000.Section5.Greedy
import all Charikar2000.Section6
import all Charikar2000.Solution
import all Charikar2000.Weighted.Basic
import all Charikar2000.Weighted.Defs

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` compares these routes with the results that
the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the operations of the heap of
Fredman and Tarjan (1984), proved in `AlgorithmAnalysis`. The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("[FT], insert", ``Charikar2000.External.FredmanTarjan1984.insert_time),
   ("[FT], increase", ``Charikar2000.External.FredmanTarjan1984.increase_time),
   ("[FT], delete max", ``Charikar2000.External.FredmanTarjan1984.deleteMax_time)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("sec1:average-degree", ``Charikar2000.two_mul_density),
   ("sec1:average-degree.max", ``Charikar2000.two_mul_maxDensity),
   ("sec1:average-edges", ``Charikar2000.directedDensity_of_card_eq),
   ("sec1:polynomial", ``Charikar2000.maxDirectedDensity_time_polynomial),
   ("lem:1", ``Charikar2000.lemma1),
   ("lem:1, with weights", ``Charikar2000.Weighted.lemma1),
   ("lem:2", ``Charikar2000.lemma2),
   ("lem:2, with weights", ``Charikar2000.Weighted.lemma2),
   ("lem:2.sets", ``Charikar2000.levelSet_eq_empty_or),
   ("lem:2.levels", ``Charikar2000.lemma2_levels),
   ("lem:2.levels, with weights", ``Charikar2000.Weighted.lemma2_levels),
   ("sec2:convex", ``Charikar2000.optimal_eq_convexCombination),
   ("thm:1", ``Charikar2000.theorem1),
   ("thm:1, with weights", ``Charikar2000.Weighted.theorem1),
   ("thm:1.computed", ``Charikar2000.theorem1_computed),
   ("thm:1.computed, with weights", ``Charikar2000.Weighted.theorem1_computed),
   ("lem:3", ``Charikar2000.lemma3),
   ("lem:3, with weights", ``Charikar2000.Weighted.lemma3),
   ("sec3:invariant", ``Charikar2000.Assigns.invariant),
   ("sec3:invariant.end", ``Charikar2000.Assigns.isAssignment),
   ("lem:4", ``Charikar2000.lemma4),
   ("lem:4, with weights", ``Charikar2000.Weighted.lemma4),
   ("thm:2", ``Charikar2000.theorem2),
   ("thm:2, with weights", ``Charikar2000.Weighted.theorem2),
   ("sec3:time.quadratic", ``Charikar2000.greedy_time_quadratic),
   ("heap:insert", ``Charikar2000.External.FredmanTarjan1984.insert_time),
   ("heap:increase", ``Charikar2000.External.FredmanTarjan1984.increase_time),
   ("heap:delete-max", ``Charikar2000.External.FredmanTarjan1984.deleteMax_time),
   ("sec3:time.heap", ``Charikar2000.greedy_time_heap),
   ("sec3:time.sparse", ``Charikar2000.heap_bound_isLittleO),
   ("sec3:dual", ``Charikar2000.dual_feasible_iff),
   ("sec3:dual.assignment", ``Charikar2000.assignmentDual_feasible),
   ("sec4:ratios", ``Charikar2000.ncard_ratios_le),
   ("lem:5", ``Charikar2000.lemma5),
   ("lem:5, with weights", ``Charikar2000.Weighted.lemma5),
   ("lem:6", ``Charikar2000.lemma6),
   ("lem:6, with weights", ``Charikar2000.Weighted.lemma6),
   ("lem:6.sets", ``Charikar2000.levelSet_pair_eq_empty_or),
   ("lem:6.levels", ``Charikar2000.lemma6_levels),
   ("lem:6.levels, with weights", ``Charikar2000.Weighted.lemma6_levels),
   ("sec4:ratio-differs", ``Charikar2000.levelSet_ratio_ne),
   ("thm:3", ``Charikar2000.theorem3),
   ("thm:3, with weights", ``Charikar2000.Weighted.theorem3),
   ("thm:3.computed", ``Charikar2000.theorem3_computed),
   ("thm:3.computed, with weights", ``Charikar2000.Weighted.theorem3_computed),
   ("sec4:rational", ``Charikar2000.directedLPFeasible_iff_rational),
   ("rem:1.guess", ``Charikar2000.guesses_spec),
   ("rem:1.lemma5", ``Charikar2000.Weighted.lemma5_approx),
   ("rem:1", ``Charikar2000.remark1),
   ("rem:1, with weights", ``Charikar2000.Weighted.remark1),
   ("sec5:dual", ``Charikar2000.directedDual_feasible_iff),
   ("sec5:dual.bound", ``Charikar2000.directedDensity_le_directedDualValue),
   ("sec5:dual.assignment", ``Charikar2000.directedAssignmentDual_feasible),
   ("lem:7.dual", ``Charikar2000.lemma7_dual),
   ("lem:7", ``Charikar2000.lemma7),
   ("lem:7, with weights", ``Charikar2000.Weighted.lemma7),
   ("sec5:invariant", ``Charikar2000.DirectedAssigns.invariant),
   ("sec5:invariant.end", ``Charikar2000.DirectedAssigns.isDirectedAssignment),
   ("lem:8", ``Charikar2000.lemma8),
   ("lem:8, with weights", ``Charikar2000.Weighted.lemma8),
   ("lem:9", ``Charikar2000.lemma9),
   ("lem:9, with weights", ``Charikar2000.Weighted.lemma9),
   ("sec5:ratio-differs", ``Charikar2000.greedy_ratio_ne),
   ("thm:4", ``Charikar2000.theorem4),
   ("thm:4, with weights", ``Charikar2000.Weighted.theorem4),
   ("rem:2.ratios", ``Charikar2000.le_ncard_ratios),
   ("rem:2.lemma7", ``Charikar2000.Weighted.lemma7_approx),
   ("rem:2", ``Charikar2000.remark2),
   ("rem:2, with weights", ``Charikar2000.Weighted.remark2),
   ("sec5:time.quadratic", ``Charikar2000.directedGreedy_time_quadratic),
   ("sec5:time.heap", ``Charikar2000.directedGreedy_time_heap),
   ("sec5:time.values", ``Charikar2000.greedy_two_add),
   ("sec6:weights", ``Charikar2000.weights),
   ("sec6:weights.time.quadratic", ``Charikar2000.Weighted.greedy_time_quadratic),
   ("sec6:weights.time.heap", ``Charikar2000.Weighted.greedy_time_heap),
   ("sec6:weights.time.directed.quadratic", ``Charikar2000.Weighted.directedGreedy_time_quadratic),
   ("sec6:weights.time.directed.heap", ``Charikar2000.Weighted.directedGreedy_time_heap),
   ("sec6:disjoint", ``Charikar2000.disjoint_approximation),
   ("sec6:disjoint.time", ``Charikar2000.disjoint_time)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Charikar2000/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Charikar2000Challenge.theorem1,
   ``Charikar2000Challenge.theorem1_computed,
   ``Charikar2000Challenge.theorem2,
   ``Charikar2000Challenge.theorem3,
   ``Charikar2000Challenge.theorem3_computed,
   ``Charikar2000Challenge.theorem4,
   ``Charikar2000Challenge.greedy_two_add,
   ``Charikar2000Challenge.runs_unique,
   ``Charikar2000Challenge.greedy_time_quadratic,
   ``Charikar2000Challenge.greedy_time_heap,
   ``Charikar2000Challenge.directedGreedy_time_quadratic,
   ``Charikar2000Challenge.directedGreedy_time_heap,
   ``Charikar2000Challenge.maxDirectedDensity_time_polynomial]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Charikar2000` (`External/`, the
paper's library and the Solution), but not the Challenge, or of a library that this repository
requires beyond Mathlib. -/
meta def isLibraryModule (m : Name) : Bool :=
  m != `Charikar2000.Challenge &&
    [`Charikar2000, `AlgorithmAnalysis, `NetworkScience, `NetSciDenseSubgraphs].any (·.isPrefixOf m)

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
