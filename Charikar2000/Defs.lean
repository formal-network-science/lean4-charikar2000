module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Nat.Log

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Charikar2000/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Charikar2000

open Finset

/-! ### Undirected graphs -/

section Undirected

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- `E(S)`, the edges of `G` induced by `S`. In particular `E(V)` is the set `E` of all edges. -/
noncomputable def inducedEdges (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ ∀ i ∈ e, i ∈ S}

/-- **Definition 1**. The density `f(S) = |E(S)| / |S|`. The density of the empty set, which the
paper leaves undefined, is `0`. -/
noncomputable def density (G : SimpleGraph V) (S : Finset V) : ℝ := #(inducedEdges G S) / #S

/-- **Definition 1**. The density `f(G)`, the maximum of `f(S)` over `S ⊆ V`. -/
noncomputable def maxDensity (G : SimpleGraph V) : ℝ := ⨆ S : Finset V, density G S

/-- The constraints (2)-(5) of the linear program for `f(G)`. The variable `x_ij` of an edge is
`x s(i, j)`; the values of `x` outside the edges are irrelevant. -/
structure LPFeasible (G : SimpleGraph V) (x : Sym2 V → ℝ) (y : V → ℝ) : Prop where
  edge_le : ∀ i j, G.Adj i j → x s(i, j) ≤ y i ∧ x s(i, j) ≤ y j
  sum_le : ∑ i, y i ≤ 1
  edge_nonneg : ∀ i j, G.Adj i j → 0 ≤ x s(i, j)
  nonneg : ∀ i, 0 ≤ y i

/-- The objective (1) of the linear program: the sum of `x_ij` over the edges. -/
noncomputable def lpValue (G : SimpleGraph V) (x : Sym2 V → ℝ) : ℝ := ∑ e ∈ inducedEdges G univ, x e

/-- `(x, y)` is an optimal solution of the linear program (1)-(5). -/
structure LPOptimal (G : SimpleGraph V) (x : Sym2 V → ℝ) (y : V → ℝ) : Prop where
  feasible : LPFeasible G x y
  le_value : ∀ x' y', LPFeasible G x' y' → lpValue G x' ≤ lpValue G x

open scoped Classical in
/-- The set `{i : y_i ≥ r}`, which the paper writes `S(r)`. -/
noncomputable def levelSet (y : V → ℝ) (r : ℝ) : Finset V := {i | r ≤ y i}

open scoped Classical in
/-- The degree of `i` in the subgraph induced by `S`. -/
noncomputable def degreeIn (G : SimpleGraph V) (S : Finset V) (i : V) : ℕ := #{j ∈ S | G.Adj i j}

open scoped Classical in
/-- The executions of the greedy algorithm of Section 3. `GreedyRun G l` when the algorithm can
have constructed the sets of the list `l`, the last one first: it starts with `S = V`, and each
iteration removes from `S` a vertex of minimum degree in the subgraph induced by `S`. The choice
between several such vertices is left open. -/
inductive GreedyRun (G : SimpleGraph V) : List (Finset V) → Prop
  | start : GreedyRun G [univ]
  | iteration {S : Finset V} {l : List (Finset V)} {i : V} (run : GreedyRun G (S :: l))
      (mem : i ∈ S) (least : ∀ j ∈ S, degreeIn G S i ≤ degreeIn G S j) :
      GreedyRun G (S.erase i :: S :: l)

/-- The greedy algorithm can return `S`: it stops when its set is empty, and returns a set of
maximum density among all the sets constructed. The empty set, whose density the paper leaves
undefined, is not returned unless `V` is empty. -/
def IsGreedyOutput (G : SimpleGraph V) (S : Finset V) : Prop :=
  (Nonempty V → S.Nonempty) ∧
    ∃ l, GreedyRun G l ∧ ∅ ∈ l ∧ S ∈ l ∧ ∀ S' ∈ l, density G S' ≤ density G S

end Undirected

/-! ### Directed graphs -/

section Directed

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- `E(S, T)`, the edges of `G` that go from `S` to `T`. -/
noncomputable def edgesBetween (G : Digraph V) (S T : Finset V) : Finset (V × V) :=
  {e | G.Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∈ T}

/-- **Definition 2**. The density `d(S, T) = |E(S, T)| / √(|S||T|)`. It is `0` when `S` or `T` is
empty, a case that the paper leaves undefined. -/
noncomputable def directedDensity (G : Digraph V) (S T : Finset V) : ℝ :=
  #(edgesBetween G S T) / √(#S * #T)

/-- **Definition 2**. The density `d(G)`, the maximum of `d(S, T)` over `S, T ⊆ V`. -/
noncomputable def maxDirectedDensity (G : Digraph V) : ℝ :=
  ⨆ p : Finset V × Finset V, directedDensity G p.1 p.2

variable (V) in
/-- The possible values of the ratio `|S| / |T|`, for nonempty `S, T ⊆ V`. -/
def ratios : Set ℝ := {c | ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ c = #S / #T}

/-- The constraints (12)-(16) of the linear program `LP(c)`. The values of `x` outside the edges are
irrelevant. -/
structure DirectedLPFeasible (G : Digraph V) (c : ℝ) (x : V → V → ℝ) (s t : V → ℝ) : Prop where
  edge_le_left : ∀ i j, G.Adj i j → x i j ≤ s i
  edge_le_right : ∀ i j, G.Adj i j → x i j ≤ t j
  sum_left_le : ∑ i, s i ≤ √c
  sum_right_le : ∑ j, t j ≤ 1 / √c
  edge_nonneg : ∀ i j, G.Adj i j → 0 ≤ x i j
  left_nonneg : ∀ i, 0 ≤ s i
  right_nonneg : ∀ j, 0 ≤ t j

/-- The objective (11) of `LP(c)`: the sum of `x_ij` over the edges. -/
noncomputable def directedLPValue (G : Digraph V) (x : V → V → ℝ) : ℝ :=
  ∑ e ∈ edgesBetween G univ univ, x e.1 e.2

/-- `(x, s, t)` is an optimal solution of `LP(c)`. -/
structure DirectedLPOptimal (G : Digraph V) (c : ℝ) (x : V → V → ℝ) (s t : V → ℝ) : Prop where
  feasible : DirectedLPFeasible G c x s t
  le_value : ∀ x' s' t', DirectedLPFeasible G c x' s' t' →
    directedLPValue G x' ≤ directedLPValue G x

open scoped Classical in
/-- The executions of the greedy algorithm of Section 5.2 for the value `c`. `DirectedGreedyRun G c
l` when the algorithm can have produced the pairs `(S, T)` of the list `l`, the last one first. It
starts with `S = T = V` (Step 1). As long as `S` and `T` are not empty (Step 5), it takes a vertex
`i` of `S` with the least number `d_S` of edges to `T` and a vertex `j` of `T` with the least number
`d_T` of edges from `S` (Steps 2 and 3), and removes `i` from `S` if `√c d_S ≤ d_T / √c`, and
otherwise `j` from `T` (Step 4). -/
inductive DirectedGreedyRun (G : Digraph V) (c : ℝ) : List (Finset V × Finset V) → Prop
  | start : DirectedGreedyRun G c [(univ, univ)]
  | removeLeft {S T : Finset V} {l : List (Finset V × Finset V)} {i j : V}
      (run : DirectedGreedyRun G c ((S, T) :: l)) (memS : i ∈ S) (memT : j ∈ T)
      (leastS : ∀ i' ∈ S, #(edgesBetween G {i} T) ≤ #(edgesBetween G {i'} T))
      (leastT : ∀ j' ∈ T, #(edgesBetween G S {j}) ≤ #(edgesBetween G S {j'}))
      (le : √c * #(edgesBetween G {i} T) ≤ 1 / √c * #(edgesBetween G S {j})) :
      DirectedGreedyRun G c ((S.erase i, T) :: (S, T) :: l)
  | removeRight {S T : Finset V} {l : List (Finset V × Finset V)} {i j : V}
      (run : DirectedGreedyRun G c ((S, T) :: l)) (memS : i ∈ S) (memT : j ∈ T)
      (leastS : ∀ i' ∈ S, #(edgesBetween G {i} T) ≤ #(edgesBetween G {i'} T))
      (leastT : ∀ j' ∈ T, #(edgesBetween G S {j}) ≤ #(edgesBetween G S {j'}))
      (lt : 1 / √c * #(edgesBetween G S {j}) < √c * #(edgesBetween G {i} T)) :
      DirectedGreedyRun G c ((S, T.erase j) :: (S, T) :: l)

/-- The greedy algorithm, run for each value `c` of the set `C`, can return the pair `(S, T)`: each
run stops when one of its sets is empty, and `(S, T)` has the maximum density among all the pairs
that the runs produce. A pair with an empty set, whose density the paper leaves undefined, is not
returned unless `V` is empty. -/
def IsDirectedGreedyOutput (G : Digraph V) (C : Set ℝ) (S T : Finset V) : Prop :=
  (Nonempty V → S.Nonempty ∧ T.Nonempty) ∧
    ∃ l : ℝ → List (Finset V × Finset V),
      (∀ c ∈ C, DirectedGreedyRun G c (l c) ∧ ∃ p ∈ l c, p.1 = ∅ ∨ p.2 = ∅) ∧
      (∃ c ∈ C, (S, T) ∈ l c) ∧
      ∀ c ∈ C, ∀ p ∈ l c, directedDensity G p.1 p.2 ≤ directedDensity G S T

end Directed

/-! ### The machine

The running times are those of programs on a random-access machine with unit costs. Its memory has
registers and arrays of natural numbers, which can be addresses, and registers and arrays of real
numbers. A program can copy, compare, and address indirectly. On natural numbers it can only add or
subtract one, so that the natural numbers it computes exceed those of the memory at the start by at
most a constant times the number of steps. The four operations on real numbers have unit cost,
whatever the size of the numbers, so that the bounds are those of a real random-access machine:
repeated multiplications make very large numbers in a few steps. No instruction rounds a real number
or turns one into a natural number, and the only real constants are `0` and `1`. As in Lean,
`0 - 1 = 0` for natural numbers, and `a / 0 = 0`. -/

section Machine

/-- The memory of the machine. Registers and arrays have names. -/
@[ext]
structure Memory where
  nat : String → ℕ
  natArray : String → ℕ → ℕ
  real : String → ℝ
  realArray : String → ℕ → ℝ

/-- The expressions whose values are natural numbers. -/
inductive NatExpr
  | zero
  | reg (x : String)
  | get (a : String) (i : NatExpr)
  | succ (e : NatExpr)
  | pred (e : NatExpr)

/-- The value of an expression. -/
def NatExpr.eval (s : Memory) : NatExpr → ℕ
  | zero => 0
  | reg x => s.nat x
  | get a i => s.natArray a (i.eval s)
  | succ e => e.eval s + 1
  | pred e => e.eval s - 1

/-- The expressions whose values are real numbers. -/
inductive RealExpr
  | zero
  | one
  | reg (x : String)
  | get (a : String) (i : NatExpr)
  | add (e e' : RealExpr)
  | sub (e e' : RealExpr)
  | mul (e e' : RealExpr)
  | div (e e' : RealExpr)

/-- The value of an expression. -/
noncomputable def RealExpr.eval (s : Memory) : RealExpr → ℝ
  | zero => 0
  | one => 1
  | reg x => s.real x
  | get a i => s.realArray a (i.eval s)
  | add e e' => e.eval s + e'.eval s
  | sub e e' => e.eval s - e'.eval s
  | mul e e' => e.eval s * e'.eval s
  | div e e' => e.eval s / e'.eval s

/-- The tests: comparisons of two numbers. -/
inductive Test
  | natLt (e e' : NatExpr)
  | natEq (e e' : NatExpr)
  | realLt (e e' : RealExpr)

/-- The test succeeds. -/
def Test.Holds (s : Memory) : Test → Prop
  | natLt e e' => e.eval s < e'.eval s
  | natEq e e' => e.eval s = e'.eval s
  | realLt e e' => e.eval s < e'.eval s

/-- The programs. -/
inductive Program
  | skip
  | setNat (x : String) (e : NatExpr)
  | setNatArray (a : String) (i e : NatExpr)
  | setReal (x : String) (e : RealExpr)
  | setRealArray (a : String) (i : NatExpr) (e : RealExpr)
  | seq (P Q : Program)
  | cond (b : Test) (P Q : Program)
  | loop (b : Test) (P : Program)

/-- `Runs P s t s'`: started on the memory `s`, the program `P` halts after `t` steps with the
memory `s'`. Each assignment, each test and each empty program takes one step. (A program is a fixed
finite text, so that counting the operations inside its expressions would change `t` by a constant
factor only.) -/
inductive Runs : Program → Memory → ℕ → Memory → Prop
  | skip (s) : Runs .skip s 1 s
  | setNat (s x e) : Runs (.setNat x e) s 1 { s with nat := Function.update s.nat x (e.eval s) }
  | setNatArray (s a i e) : Runs (.setNatArray a i e) s 1
      { s with
        natArray := Function.update s.natArray a
          (Function.update (s.natArray a) (i.eval s) (e.eval s)) }
  | setReal (s x e) : Runs (.setReal x e) s 1
      { s with real := Function.update s.real x (e.eval s) }
  | setRealArray (s a i e) : Runs (.setRealArray a i e) s 1
      { s with
        realArray := Function.update s.realArray a
          (Function.update (s.realArray a) (i.eval s) (e.eval s)) }
  | seq {P Q s s' s'' t t'} (first : Runs P s t s') (second : Runs Q s' t' s'') :
      Runs (.seq P Q) s (t + t') s''
  | condTrue {b P Q s s' t} (test : b.Holds s) (branch : Runs P s t s') :
      Runs (.cond b P Q) s (t + 1) s'
  | condFalse {b P Q s s' t} (test : ¬ b.Holds s) (branch : Runs Q s t s') :
      Runs (.cond b P Q) s (t + 1) s'
  | loopTrue {b P s s' s'' t t'} (test : b.Holds s) (body : Runs P s t s')
      (rest : Runs (.loop b P) s' t' s'') : Runs (.loop b P) s (t + t' + 1) s''
  | loopFalse {b P s} (test : ¬ b.Holds s) : Runs (.loop b P) s 1 s

variable {n : ℕ}

/-- The memory holds the graph `G` on the vertices `0, …, n - 1`: the register `n` is the number of
vertices, the register `m` that of edges, and the edge number `k < m` joins the entries `k` of the
arrays `u` and `v`. The rest of the memory is arbitrary. -/
structure Memory.HoldsGraph (s : Memory) (G : SimpleGraph (Fin n)) : Prop where
  vertices : s.nat "n" = n
  edges : Set.BijOn (fun k => s(s.natArray "u" k, s.natArray "v" k)) {k | k < s.nat "m"}
    (Sym2.map Fin.val '' G.edgeSet)

/-- The memory holds the directed graph `G` on the vertices `0, …, n - 1`: the register `n` is the
number of vertices, the register `m` that of edges, and the edge number `k < m` goes from the entry
`k` of the array `u` to that of the array `v`. The rest of the memory is arbitrary. -/
structure Memory.HoldsDigraph (s : Memory) (G : Digraph (Fin n)) : Prop where
  vertices : s.nat "n" = n
  edges : Set.BijOn (fun k => (s.natArray "u" k, s.natArray "v" k)) {k | k < s.nat "m"}
    {p | ∃ i j : Fin n, G.Adj i j ∧ p = (i.val, j.val)}

/-- The set of vertices that the array `a` marks with ones: how a program returns a set. -/
def Memory.marked (s : Memory) (n : ℕ) (a : String) : Finset (Fin n) :=
  {i | s.natArray a i = 1}

end Machine

end Charikar2000

-- END SHARED DEFINITIONS
