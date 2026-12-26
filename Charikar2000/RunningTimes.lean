module

public import Charikar2000.Machine
public import Charikar2000.Programs.DirectedPeel
public import Charikar2000.Programs.Disjoint
public import Charikar2000.Programs.Exact.Main
public import Charikar2000.Programs.Peel
public import Charikar2000.Section6
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The running times

A bound `O(f)` on the running time of a computation is stated as follows: there are one program `P`
and one constant `C` such that, for every input, `P` halts within `C · f` steps with the right
output. The input is a graph on the vertices `0, …, n - 1` with `m` edges, given by the two arrays
of the ends of the edges; the rest of the memory is arbitrary, so that a program has to initialize
what it uses.

A program takes at least one step, and the bounds of the paper are `0` for some graphs with at most
one vertex: `f + 1` stands for `f`. -/

@[expose] public section

namespace Charikar2000

open Finset External.FredmanTarjan1984 Programs Weighted.Programs

variable {n : ℕ}

/-! ### The greedy algorithm for `f(G)` -/

/-- **Section 6** (`sec6:weights.time.quadratic`). For a graph with weights, the greedy algorithm
for `f(G)` can be implemented to run in `O(n²)` time. -/
theorem Weighted.greedy_time_quadratic : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ)
    (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), IsWeight G w →
      ∀ s : Memory, s.HoldsWeightedGraph G w → ∃ t s', Runs P s t s' ∧ t ≤ C * (n ^ 2 + 1) ∧
        IsGreedyOutput G w (s'.marked n "S") := by
  refine ⟨.ofRAM (peel (scanQueue "Q.") "L."), 88, fun n G w hw s hs => ?_⟩
  exact exists_runs ((peel_spec hw (Q := scanQueue "Q.") (fresh_of (by decide))
    (fresh_of (p := "L.") (by decide)) (apart_of (by decide) (by decide)) hs.toRAM).mono
      (peelTime_scan (hs.toRAM.card_edges ▸ card_inducedEdges_le G)) fun _ h => h)

/-- **Section 6** (`sec6:weights.time.heap`). For a graph with weights, the greedy algorithm for
`f(G)` can be implemented to run in `O(m + n log n)` time. -/
theorem Weighted.greedy_time_heap : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ)
    (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), IsWeight G w →
      ∀ s : Memory, s.HoldsWeightedGraph G w → ∃ t s', Runs P s t s' ∧
        t ≤ C * (#(inducedEdges G univ) + n * Nat.log 2 n + 1) ∧
          IsGreedyOutput G w (s'.marked n "S") := by
  obtain ⟨C, hC⟩ := peelTime_heap "Q."
  refine ⟨.ofRAM (peel (heapQueue "Q.") "L."), C, fun n G w hw s hs => ?_⟩
  rw [hs.toRAM.card_edges]
  exact exists_runs ((peel_spec hw (Q := heapQueue "Q.") (fresh_of (by decide))
    (fresh_of (p := "L.") (by decide)) (apart_of (by decide) (by decide)) hs.toRAM).mono
      (hC _ _ (hs.toRAM.card_edges ▸ card_inducedEdges_le G)) fun _ h => h)

/-- **Section 3** (`sec3:time.quadratic`). The greedy algorithm for `f(G)` can be implemented to
run in `O(n²)` time for a graph with `n` vertices. The program returns the set `S` as the array
`S`. -/
theorem greedy_time_quadratic : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (s : Memory), s.HoldsGraph G → ∃ t s', Runs P s t s' ∧ t ≤ C * (n ^ 2 + 1) ∧
      IsGreedyOutput G (s'.marked n "S") := by
  obtain ⟨P, C, h⟩ := Weighted.greedy_time_quadratic
  refine ⟨.seq (.ofRAM unitWeights) P, C + 5, fun n G s hs => ?_⟩
  obtain ⟨t₁, s₁, hr₁, ht₁, hw, hn, hm, ha, -⟩ := exists_runs (s := s) unitWeights_spec
  obtain ⟨t₂, s₂, hr₂, ht₂, hS⟩ := h n G _ (Weighted.isWeight_one G) s₁
    (.of_toRAM (hs.toRAM.weights_one hw hn hm ha))
  have hM := hs.toRAM.card_edges ▸ card_inducedEdges_le G
  exact ⟨_, s₂, .seq hr₁ hr₂, by nlinarith, isGreedyOutput_iff_weighted.2 hS⟩

/-- **Section 3** (`sec3:time.heap`). Using a heap, the greedy algorithm for `f(G)` runs in
`O(m + n log n)` time for a graph with `n` vertices and `m` edges. The heap is a hollow heap, which
has the amortized bounds of the Fibonacci heaps that the paper names. -/
theorem greedy_time_heap : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (s : Memory), s.HoldsGraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (#(inducedEdges G univ) + n * Nat.log 2 n + 1) ∧
        IsGreedyOutput G (s'.marked n "S") := by
  obtain ⟨P, C, h⟩ := Weighted.greedy_time_heap
  refine ⟨.seq (.ofRAM unitWeights) P, C + 3, fun n G s hs => ?_⟩
  obtain ⟨t₁, s₁, hr₁, ht₁, hw, hn, hm, ha, -⟩ := exists_runs (s := s) unitWeights_spec
  obtain ⟨t₂, s₂, hr₂, ht₂, hS⟩ := h n G _ (Weighted.isWeight_one G) s₁
    (.of_toRAM (hs.toRAM.weights_one hw hn hm ha))
  rw [← hs.toRAM.card_edges] at ht₁
  exact ⟨_, s₂, .seq hr₁ hr₂, by nlinarith, isGreedyOutput_iff_weighted.2 hS⟩

/-- **Section 3** (`sec3:time.sparse`). The bound `O(m + n log n)` is better than `O(n²)` for sparse
graphs: if the number of edges is `o(n²)`, then so is the bound. -/
theorem heap_bound_isLittleO {m : ℕ → ℕ}
    (hm : (fun n => (m n : ℝ)) =o[.atTop] fun n => (n : ℝ) ^ 2) :
    (fun n => ((m n + n * Nat.log 2 n + 1 : ℕ) : ℝ)) =o[.atTop] fun n => (n : ℝ) ^ 2 := by
  have h1 : (fun n : ℕ => (Nat.log 2 n : ℝ)) =o[.atTop] fun n : ℕ => (n : ℝ) := by
    have h : (fun n : ℕ => Real.logb 2 n) =o[.atTop] fun n : ℕ => (n : ℝ) := by
      refine ((Real.isLittleO_log_id_atTop.const_mul_left (Real.log 2)⁻¹).comp_tendsto
        tendsto_natCast_atTop_atTop).congr_left fun n => ?_
      simp [Real.logb, div_eq_inv_mul]
    refine Asymptotics.IsBigO.trans_isLittleO (.of_norm_le fun n => ?_) h
    rw [Real.norm_natCast]
    exact Real.natLog_le_logb n 2
  have h2 : (fun n : ℕ => (n : ℝ) * Nat.log 2 n) =o[.atTop] fun n : ℕ => (n : ℝ) ^ 2 :=
    ((Asymptotics.isBigO_refl _ _).mul_isLittleO h1).congr_right fun n => (sq _).symm
  have h3 : (fun _ : ℕ => (1 : ℝ)) =o[.atTop] fun n : ℕ => (n : ℝ) ^ 2 := by
    refine (Asymptotics.isLittleO_const_left.2 (.inr ?_))
    exact tendsto_norm_atTop_atTop.comp
      ((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  exact ((hm.add h2).add h3).congr_left fun n => by push_cast; ring

/-! ### The greedy algorithm for `d(G)` -/

/-- **Section 6** (`sec6:weights.time.directed.quadratic`). For a graph with weights, the greedy
algorithm for `d(G)` for a particular value of `c` can be implemented to run in `O(n²)` time. -/
theorem Weighted.directedGreedy_time_quadratic : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ)
    (G : Digraph (Fin n)) (w : Fin n → Fin n → ℝ), IsDirectedWeight G w → ∀ c : ℝ, 0 < c →
      ∀ s : Memory, s.HoldsWeightedDigraph G w → s.real "c" = c → ∃ t s', Runs P s t s' ∧
        t ≤ C * (n ^ 2 + 1) ∧
          IsDirectedGreedyOutput G w {c} (s'.marked n "S") (s'.marked n "T") := by
  refine ⟨.ofRAM (directedPeel (scanQueue "Q.") (scanQueue "R.") "O." "I."), 300,
    fun n G w hw c hc s hs hsc => ?_⟩
  exact exists_runs ((directedPeel_spec hw hc (P := scanQueue "Q.") (Q := scanQueue "R.")
    (O := "O.") (I := "I.") (fresh_of (by decide)) (fresh_of (by decide)) (fresh_of (by decide))
    (fresh_of (by decide)) (apart_of (by decide) (by decide)) (apart_of (by decide) (by decide))
    (apart_of (by decide) (by decide)) (apart_of (by decide) (by decide))
    (apart_of (by decide) (by decide)) (apart_of (by decide) (by decide)) hs.toRAM hsc).mono
      (directedPeelTime_scan (hs.toRAM.card_edges ▸ card_edgesBetween_le G)) fun _ h => h)

/-- **Section 6** (`sec6:weights.time.directed.heap`). For a graph with weights, the greedy
algorithm for `d(G)` for a particular value of `c` can be implemented to run in `O(m + n log n)`
time. -/
theorem Weighted.directedGreedy_time_heap : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ)
    (G : Digraph (Fin n)) (w : Fin n → Fin n → ℝ), IsDirectedWeight G w → ∀ c : ℝ, 0 < c →
      ∀ s : Memory, s.HoldsWeightedDigraph G w → s.real "c" = c → ∃ t s', Runs P s t s' ∧
        t ≤ C * (#(edgesBetween G univ univ) + n * Nat.log 2 n + 1) ∧
          IsDirectedGreedyOutput G w {c} (s'.marked n "S") (s'.marked n "T") := by
  obtain ⟨C, hC⟩ := directedPeelTime_heap "Q." "R."
  refine ⟨.ofRAM (directedPeel (heapQueue "Q.") (heapQueue "R.") "O." "I."), C,
    fun n G w hw c hc s hs hsc => ?_⟩
  rw [hs.toRAM.card_edges]
  exact exists_runs ((directedPeel_spec hw hc (P := heapQueue "Q.") (Q := heapQueue "R.")
    (O := "O.") (I := "I.") (fresh_of (by decide)) (fresh_of (by decide)) (fresh_of (by decide))
    (fresh_of (by decide)) (apart_of (by decide) (by decide)) (apart_of (by decide) (by decide))
    (apart_of (by decide) (by decide)) (apart_of (by decide) (by decide))
    (apart_of (by decide) (by decide)) (apart_of (by decide) (by decide)) hs.toRAM hsc).mono
      (hC _ _ (hs.toRAM.card_edges ▸ card_edgesBetween_le G)) fun _ h => h)

/-- **Section 5.2** (`sec5:time.quadratic`). The greedy algorithm for `d(G)` for a particular value
of `c` can be implemented to run in `O(n²)` time. The value `c` is given in a register, and the
program returns the pair `S, T` as the arrays `S` and `T`. -/
theorem directedGreedy_time_quadratic : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : Digraph (Fin n))
    (c : ℝ), 0 < c → ∀ s : Memory, s.HoldsDigraph G → s.real "c" = c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (n ^ 2 + 1) ∧ IsDirectedGreedyOutput G {c} (s'.marked n "S") (s'.marked n "T") := by
  obtain ⟨P, C, h⟩ := Weighted.directedGreedy_time_quadratic
  refine ⟨.seq (.ofRAM unitWeights) P, C + 5, fun n G c hc s hs hsc => ?_⟩
  obtain ⟨t₁, s₁, hr₁, ht₁, hw, hn, hm, ha, hr⟩ := exists_runs (s := s) unitWeights_spec
  obtain ⟨t₂, s₂, hr₂, ht₂, hS⟩ := h n G _ (Weighted.isDirectedWeight_one G) c hc s₁
    (.of_toRAM (hs.toRAM.weights_one hw hn hm ha)) ((congrFun hr "c").trans hsc)
  have hM := hs.toRAM.card_edges ▸ card_edgesBetween_le G
  exact ⟨_, s₂, .seq hr₁ hr₂, by nlinarith, isDirectedGreedyOutput_iff_weighted.2 hS⟩

/-- **Section 5.2** (`sec5:time.heap`). Using heaps, the greedy algorithm for `d(G)` for a
particular value of `c` runs in `O(m + n log n)` time. The heaps are hollow heaps, as for
`f(G)`. -/
theorem directedGreedy_time_heap : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : Digraph (Fin n))
    (c : ℝ), 0 < c → ∀ s : Memory, s.HoldsDigraph G → s.real "c" = c → ∃ t s', Runs P s t s' ∧
      t ≤ C * (#(edgesBetween G univ univ) + n * Nat.log 2 n + 1) ∧
        IsDirectedGreedyOutput G {c} (s'.marked n "S") (s'.marked n "T") := by
  obtain ⟨P, C, h⟩ := Weighted.directedGreedy_time_heap
  refine ⟨.seq (.ofRAM unitWeights) P, C + 3, fun n G c hc s hs hsc => ?_⟩
  obtain ⟨t₁, s₁, hr₁, ht₁, hw, hn, hm, ha, hr⟩ := exists_runs (s := s) unitWeights_spec
  obtain ⟨t₂, s₂, hr₂, ht₂, hS⟩ := h n G _ (Weighted.isDirectedWeight_one G) c hc s₁
    (.of_toRAM (hs.toRAM.weights_one hw hn hm ha)) ((congrFun hr "c").trans hsc)
  rw [← hs.toRAM.card_edges] at ht₁
  exact ⟨_, s₂, .seq hr₁ hr₂, by nlinarith, isDirectedGreedyOutput_iff_weighted.2 hS⟩

/-! ### Disjoint sets -/

/-- **Section 6** (`sec6:disjoint.time`). The disjoint sets of `disjoint_approximation` can be
computed from the sets `S` and `T`, given as arrays, in `O(n + m)` time. -/
theorem disjoint_time : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (G : Digraph (Fin n)) (s : Memory),
    s.HoldsDigraph G → ∃ t s', Runs P s t s' ∧ t ≤ C * (n + #(edgesBetween G univ univ) + 1) ∧
      s'.marked n "S'" ⊆ s.marked n "S" ∧ s'.marked n "T'" ⊆ s.marked n "T" ∧
        Disjoint (s'.marked n "S'") (s'.marked n "T'") ∧
          directedDensity (withoutLoops G) (s.marked n "S") (s.marked n "T") ≤
            4 * directedDensity G (s'.marked n "S'") (s'.marked n "T'") := by
  refine ⟨.ofRAM disjointSets, 31, fun n G s hs => ?_⟩
  rw [hs.toRAM.card_edges]
  exact exists_runs ((disjointSets_spec hs.toRAM).mono (by omega) fun _ h => h)

/-! ### The exact computation of `d(G)` -/

/-- **Abstract, Section 1.1** (`sec1:polynomial`). The complexity of computing `d(G)` exactly: a
program finds sets `S, T` that maximize `d(S, T)` in polynomial time.

Departure from the paper: it gives Theorem 3 and no argument for the running time, which rests on
the solution of linear programs in polynomial time, neither stated nor cited there. The program does
not solve the linear programs `LP(c)`. For each pair of sizes `a, b` it assigns copies of the edges
to their ends and balances the loads, weighted by `a` and `b`, by a local search. The loads bound
the densities of the pairs of sets of these sizes as in Lemma 7, and one of the level sets of the
loads attains the bound up to an error less than the gap between two different densities. -/
theorem maxDirectedDensity_time_polynomial : ∃ (P : Program) (C k : ℕ), ∀ (n : ℕ)
    (G : Digraph (Fin n)) (s : Memory), s.HoldsDigraph G → ∃ t s', Runs P s t s' ∧
      t ≤ C * (n + 1) ^ k ∧
        directedDensity G (s'.marked n "S") (s'.marked n "T") = maxDirectedDensity G :=
  ⟨.ofRAM Exact.exactProgram, _, _, fun _ _ _ hs => exists_runs (Exact.exact_time hs.toRAM)⟩

end Charikar2000
