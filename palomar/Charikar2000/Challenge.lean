module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Nat.Log

/-! # Charikar 2000: the statements of record

M. Charikar, *Greedy Approximation Algorithms for Finding Dense Components in a Graph*,
APPROX 2000, LNCS 1913, 84–95, <https://doi.org/10.1007/3-540-44436-X_10>.

The density of a set `S` of vertices of an undirected graph `G` is `f(S) = |E(S)| / |S|`, and `f(G)`
is its maximum over `S`. The density of a pair of sets of vertices of a directed graph is
`d(S, T) = |E(S, T)| / √(|S||T|)`, and `d(G)` is its maximum over the pairs. The paper computes both
exactly by linear programming, and within a factor 2 by greedy algorithms. The theorems below are
its main results, with `sorry` proofs.

* An undirected graph is a `SimpleGraph V`, and a directed one a `Digraph V`, which may have loops.
  The type `V` of the vertices is finite. The densities of the empty set, and of a pair with an
  empty set, are `0`: the paper leaves them undefined.
* `theorem1` and `theorem1_computed` are the two parts of Theorem 1: `f(G)` is the optimal value of
  the linear program (1)-(5), and one of the sets `{i : y_i ≥ y_j}` of an optimal solution has the
  maximum density. The second needs a vertex.
* `theorem2`: the greedy algorithm, which removes a vertex of minimum degree again and again and
  returns the densest of the sets on the way, has an approximation ratio of 2 for `f(G)`.
  `GreedyRun` describes its executions, which may choose any of several vertices of minimum degree:
  the theorem is about each of them.
* `theorem3` and `theorem3_computed` are the two parts of Theorem 3: `d(G)` is the largest of the
  optimal values of the linear programs `LP(c)`, (11)-(16), for `c` in a set that contains the
  possible values of `|S| / |T|`, and one of the pairs `{i : s_i ≥ r}, {j : t_j ≥ r}`, where `r` is
  a value of `s` or `t` in an optimal solution of a program with the largest optimal value, has the
  maximum density.
  Both need a vertex.
* `theorem4`: the greedy algorithm for `d(G)`, run for each possible value of `|S| / |T|`, has an
  approximation ratio of 2. This needs a vertex. The algorithms do not return empty sets, unless `V`
  is empty.
* `greedy_two_add`: running it for `O(log n / ε)` values gives a ratio of `2 + ε`. This needs
  `n ≥ 2` and a bound on `ε`, which the paper does not mention.
* The last theorems are the running times: `O(n²)`, and `O(m + n log n)` with a heap, for each of
  the greedy algorithms, for one value of `c` in the directed case; and a polynomial for the exact
  computation of sets that maximize `d(S, T)`, which answers the question of Kannan and Vinay about
  its complexity. A bound `O(f)` means: there are
  one program and one constant `C` such that, on every input, the program halts within `C · f` steps
  with a right output. The programs are those of a random-access machine with unit costs, defined
  below, whose memory outside the input is arbitrary. In these bounds `log` is `Nat.log 2`, the
  integer part of the binary logarithm. A program takes at least one step, so that `f + 1` stands
  for `f`, which can be `0` for a graph with at most one vertex. `runs_unique` says that the machine
  is deterministic.
-/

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

open Charikar2000

namespace Charikar2000Challenge

open Finset Set

/-! ### The undirected density -/

/-- **Theorem 1**. The maximum of `f(S)` is the value of the optimal solution of the linear program
(1)-(5). -/
theorem theorem1 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∃ x y, LPOptimal G x y) ∧ ∀ x y, LPOptimal G x y → maxDensity G = lpValue G x := by
  sorry

/-- **Theorem 1**. A set `S` maximizing `f(S)` can be computed from the optimal solution of the
linear program: one of the sets `S(y_i)`, for `i ∈ V`, maximizes `f`. -/
theorem theorem1_computed {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {x : Sym2 V → ℝ} {y : V → ℝ} (h : LPOptimal G x y) :
    ∃ i, density G (levelSet y (y i)) = maxDensity G := by
  sorry

/-- **Theorem 2**. The greedy algorithm gives a 2-approximation for `f(G)`: it returns a set, and
each set that it can return has at least half of the maximum density. -/
theorem theorem2 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∃ S, IsGreedyOutput G S) ∧ ∀ S, IsGreedyOutput G S → maxDensity G ≤ 2 * density G S := by
  sorry

/-! ### The directed density -/

/-- **Theorem 3**. Each `LP(c)` has an optimal solution, and the maximum of `d(S, T)` is the maximum
over `c` of its value. Here `c` ranges over any set `C` that contains the possible values of the
ratio `|S| / |T|`: over these values, as in the algorithm, or over all positive numbers. -/
theorem theorem3 {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V) {C : Set ℝ}
    (hC : ratios V ⊆ C) :
    (∀ c, ∃ x s t, DirectedLPOptimal G c x s t) ∧
      IsGreatest {v | ∃ c ∈ C, ∃ x s t, DirectedLPOptimal G c x s t ∧ v = directedLPValue G x}
        (maxDirectedDensity G) := by
  sorry

/-- **Theorem 3**. Sets `S, T` maximizing `d(S, T)` can be computed from the optimal solutions to
the linear programs `LP(c)`: for each `c` that maximizes the optimal value, one of the pairs
`S(r), T(r)` of the solution, with `r = s_i` or `r = t_j`, maximizes `d`. -/
theorem theorem3_computed {V : Type*} [Fintype V] [Nonempty V] {G : Digraph V} {C : Set ℝ}
    (hC : ratios V ⊆ C) {x : ℝ → V → V → ℝ} {s t : ℝ → V → ℝ}
    (h : ∀ c ∈ C, DirectedLPOptimal G c (x c) (s c) (t c)) {c : ℝ} (hc : c ∈ C)
    (hmax : ∀ c' ∈ C, directedLPValue G (x c') ≤ directedLPValue G (x c)) :
    ∃ r ∈ range (s c) ∪ range (t c),
      directedDensity G (levelSet (s c) r) (levelSet (t c) r) = maxDirectedDensity G := by
  sorry

/-- **Theorem 4**. The greedy algorithm, run for each possible value of the ratio `|S| / |T|`, gives
a 2-approximation for `d(G)`: it returns a pair of sets, and each pair that it can return has at
least half of the maximum density. -/
theorem theorem4 {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V) :
    (∃ S T, IsDirectedGreedyOutput G (ratios V) S T) ∧
      ∀ S T, IsDirectedGreedyOutput G (ratios V) S T →
        maxDirectedDensity G ≤ 2 * directedDensity G S T := by
  sorry

/-- **Section 5.2**. To get a `(2 + ε)`-approximation, it is enough to run the greedy algorithm for
`O(log n / ε)` values of `c`. -/
theorem greedy_two_add {V : Type*} [Fintype V] {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hV : 2 ≤ Fintype.card V) :
    ∃ C : Finset ℝ, #C ≤ 16 * (Real.log (Fintype.card V) / ε) ∧ (∀ c ∈ C, 0 < c) ∧
      ∀ G : Digraph V, (∃ S T, IsDirectedGreedyOutput G C S T) ∧
        ∀ S T, IsDirectedGreedyOutput G C S T →
          maxDirectedDensity G ≤ (2 + ε) * directedDensity G S T := by
  sorry

/-! ### The running times -/

/-- The machine is deterministic. -/
theorem runs_unique {P : Program} {s s₁ s₂ : Memory} {t₁ t₂ : ℕ} (h₁ : Runs P s t₁ s₁)
    (h₂ : Runs P s t₂ s₂) : t₁ = t₂ ∧ s₁ = s₂ := by
  sorry

/-- **Section 3**. The greedy algorithm for `f(G)` can be implemented to run in `O(n²)` time for a
graph with `n` vertices. The program returns the set `S` as the array `S`. -/
theorem greedy_time_quadratic : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (s : Memory), s.HoldsGraph G → ∃ t s', Runs P s t s' ∧ t ≤ C * (n ^ 2 + 1) ∧
      IsGreedyOutput G (s'.marked n "S") := by
  sorry

/-- **Section 3**. Using a heap, the greedy algorithm for `f(G)` runs in `O(m + n log n)` time for a
graph with `n` vertices and `m` edges. -/
theorem greedy_time_heap : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (s : Memory), s.HoldsGraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (#(inducedEdges G univ) + n * Nat.log 2 n + 1) ∧
        IsGreedyOutput G (s'.marked n "S") := by
  sorry

/-- **Section 5.2**. The greedy algorithm for `d(G)` for a particular value of `c` can be
implemented to run in `O(n²)` time. The value `c` is given in a register, and the program returns
the pair `S, T` as the arrays `S` and `T`. -/
theorem directedGreedy_time_quadratic : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : Digraph (Fin n))
    (c : ℝ), 0 < c → ∀ s : Memory, s.HoldsDigraph G → s.real "c" = c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (n ^ 2 + 1) ∧ IsDirectedGreedyOutput G {c} (s'.marked n "S") (s'.marked n "T") := by
  sorry

/-- **Section 5.2**. Using heaps, the greedy algorithm for `d(G)` for a particular value of `c` runs
in `O(m + n log n)` time. -/
theorem directedGreedy_time_heap : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : Digraph (Fin n))
    (c : ℝ), 0 < c → ∀ s : Memory, s.HoldsDigraph G → s.real "c" = c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (#(edgesBetween G univ univ) + n * Nat.log 2 n + 1) ∧
        IsDirectedGreedyOutput G {c} (s'.marked n "S") (s'.marked n "T") := by
  sorry

/-- **Abstract, Section 1.1**. The complexity of computing `d(G)` exactly: a program finds sets
`S, T` that maximize `d(S, T)` in polynomial time. The paper reduces the computation to the linear
programs of Theorem 3 and gives no argument for the running time. The program that proves this
theorem does not solve linear programs. -/
theorem maxDirectedDensity_time_polynomial : ∃ (P : Program) (C k : ℕ), ∀ (n : ℕ)
    (G : Digraph (Fin n)) (s : Memory), s.HoldsDigraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (n + 1) ^ k ∧
        directedDensity G (s'.marked n "S") (s'.marked n "T") = maxDirectedDensity G := by
  sorry

end Charikar2000Challenge
