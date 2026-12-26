module

public import Charikar2000.Machine
public import Charikar2000.Weighted.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith

/-! # The arrays of the edges and the graph

What the arrays `u`, `v` and `w` of a memory that holds a graph say on its edges: each edge has one
index below `m`, so that the sums over the indices are sums over the edges. -/

@[expose] public section

namespace Charikar2000

open Finset

variable {n : ℕ}

/-- A sum over the indices, split by the vertex `a k`. -/
theorem sum_fiber {a b : ℕ → ℕ} {f : ℕ → ℝ} {M : ℕ} (ha : ∀ k < M, a k < n) (y : ℕ) :
    ∑ x : Fin n, ∑ k ∈ range M with a k = x ∧ b k = y, f k = ∑ k ∈ range M with b k = y, f k := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_eq_single (⟨a k, ha k (mem_range.1 hk)⟩ : Fin n)]
  · simp
  · exact fun x _ hx => ite_eq_right fun h => hx (Fin.ext h.1.symm)
  · simp

end Charikar2000

namespace AlgorithmAnalysis.RAM.Memory

open Charikar2000 Finset

variable {n : ℕ} {s : Memory}

/-! ### Undirected graphs -/

section Undirected

variable {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}

theorem HoldsGraph.exists_adj (h : s.HoldsGraph G) {k : ℕ} (hk : k < s.nat "m") :
    ∃ i j, G.Adj i j ∧ s.natArray "u" k = i ∧ s.natArray "v" k = j := by
  obtain ⟨e, he, hek⟩ := h.edges.mapsTo hk
  induction e with | _ i j =>
  rw [Sym2.map_mk, Sym2.eq_iff] at hek
  rcases hek with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [⟨i, j, he, h₁.symm, h₂.symm⟩, ⟨j, i, SimpleGraph.Adj.symm he, h₂.symm, h₁.symm⟩]

/-- The number of edges. -/
theorem HoldsGraph.card_edges (h : s.HoldsGraph G) :
    #(inducedEdges G univ) = s.nat "m" := by
  have h1 : (inducedEdges G univ : Set (Sym2 (Fin n))) = G.edgeSet := by
    ext e; simp [mem_inducedEdges]
  have h2 := h.edges.image_eq
  rw [← Set.ncard_coe_finset, h1, ← Set.ncard_image_of_injective G.edgeSet
    (Sym2.map.injective Fin.val_injective), ← h2, Set.InjOn.ncard_image h.edges.injOn]
  have : {k | k < s.nat "m"} = (range (s.nat "m") : Set ℕ) := by ext; simp
  rw [this, Set.ncard_coe_finset, card_range]

theorem HoldsWeightedGraph.weight_nonneg (h : s.HoldsWeightedGraph G w)
    (hw : Weighted.IsWeight G w) {k : ℕ} (hk : k < s.nat "m") : 0 ≤ s.realArray "w" k := by
  obtain ⟨i, j, hij, hu, hv⟩ := h.exists_adj hk
  rw [h.weight i j hij k hk (by rw [hu, hv])]
  exact hw _ hij

open scoped Classical in
/-- The weight between two vertices, as a sum over the indices of the edges. -/
theorem HoldsWeightedGraph.sum_weight (h : s.HoldsWeightedGraph G w) (i j : Fin n) :
    (∑ k ∈ range (s.nat "m") with s.natArray "v" k = j ∧ s.natArray "u" k = i,
        s.realArray "w" k) +
      ∑ k ∈ range (s.nat "m") with s.natArray "u" k = j ∧ s.natArray "v" k = i,
        s.realArray "w" k = if G.Adj i j then w s(i, j) else 0 := by
  have key : ∀ k < s.nat "m", s(s.natArray "u" k, s.natArray "v" k) = s(i.val, j.val) →
      G.Adj i j := by
    intro k hk hij
    obtain ⟨i', j', hadj, hu, hv⟩ := h.exists_adj hk
    rw [hu, hv, Sym2.eq_iff] at hij
    rcases hij with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [← Fin.val_injective h₁, ← Fin.val_injective h₂]
    · rw [← Fin.val_injective h₁, ← Fin.val_injective h₂]; exact hadj.symm
  rw [← sum_union, ← filter_or]
  · split_ifs with hij
    · obtain ⟨k, hk, hk'⟩ := h.edges.surjOn ⟨s(i, j), hij, rfl⟩
      simp only [Sym2.map_mk] at hk'
      rw [← h.weight i j hij k hk hk']
      refine (sum_congr ?_ fun _ _ => rfl).trans (sum_singleton _ k)
      ext l
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hl, hl'⟩
        refine h.edges.injOn hl hk ?_
        simp only [hk', Sym2.eq_iff]
        tauto
      · rintro rfl
        rw [Sym2.eq_iff] at hk'
        exact ⟨hk, by tauto⟩
    · refine sum_eq_zero fun k hk => absurd (key k ?_ ?_) hij
      · exact mem_range.1 (mem_filter.1 hk).1
      · rw [Sym2.eq_iff]
        have := (mem_filter.1 hk).2
        tauto
  · refine disjoint_left.2 fun k hk hk' => ?_
    simp only [mem_filter, mem_range] at hk hk'
    have hij : i = j := Fin.val_injective (hk.2.2.symm.trans hk'.2.1)
    exact G.irrefl (hij ▸ key k hk.1 (by rw [hk.2.1, hk.2.2]))

theorem HoldsGraph.lt (h : s.HoldsGraph G) {k : ℕ} (hk : k < s.nat "m") :
    s.natArray "u" k < n ∧ s.natArray "v" k < n := by
  obtain ⟨i, j, -, hu, hv⟩ := h.exists_adj hk
  exact ⟨hu ▸ i.isLt, hv ▸ j.isLt⟩

/-- The degrees in the whole graph. -/
theorem HoldsWeightedGraph.degreeIn_univ (h : s.HoldsWeightedGraph G w) (i : Fin n) :
    Weighted.degreeIn G w univ i =
      ∑ k ∈ range (s.nat "m") with s.natArray "u" k = i, s.realArray "w" k +
        ∑ k ∈ range (s.nat "m") with s.natArray "v" k = i, s.realArray "w" k := by
  classical
  rw [Weighted.degreeIn, sum_filter, ← sum_fiber (fun k hk => (h.lt hk).2),
    ← sum_fiber (fun k hk => (h.lt hk).1), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [h.sum_weight i j]

/-- The sum of the weights of the edges. -/
theorem HoldsWeightedGraph.sum_weights (h : s.HoldsWeightedGraph G w) :
    ∑ k ∈ range (s.nat "m"), s.realArray "w" k = ∑ e ∈ inducedEdges G univ, w e := by
  have h1 := Weighted.sum_degreeIn G w univ
  have h2 : ∀ a : ℕ → ℕ, (∀ k < s.nat "m", a k < n) →
      ∑ i : Fin n, ∑ k ∈ range (s.nat "m") with a k = i, s.realArray "w" k =
        ∑ k ∈ range (s.nat "m"), s.realArray "w" k := fun a ha => by
    simpa using sum_fiber (n := n) (b := fun _ => 0) (f := s.realArray "w") ha 0
  simp only [h.degreeIn_univ, sum_add_distrib, h2 _ fun k hk => (h.lt hk).1,
    h2 _ fun k hk => (h.lt hk).2] at h1
  linarith

end Undirected

/-! ### Directed graphs -/

section Directed

variable {G : Digraph (Fin n)} {w : Fin n → Fin n → ℝ}

theorem HoldsDigraph.exists_adj (h : s.HoldsDigraph G) {k : ℕ} (hk : k < s.nat "m") :
    ∃ i j, G.Adj i j ∧ s.natArray "u" k = i ∧ s.natArray "v" k = j := by
  obtain ⟨i, j, hij, h⟩ := h.edges.mapsTo hk
  exact ⟨i, j, hij, congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The number of edges. -/
theorem HoldsDigraph.card_edges (h : s.HoldsDigraph G) :
    #(edgesBetween G univ univ) = s.nat "m" := by
  have h1 : {p : ℕ × ℕ | ∃ i j : Fin n, G.Adj i j ∧ p = (i.val, j.val)} =
      (fun e : Fin n × Fin n => (e.1.val, e.2.val)) '' (edgesBetween G univ univ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_coe, mem_edgesBetween, mem_univ, and_true,
      Prod.exists]
    exact ⟨fun ⟨i, j, h, hp⟩ => ⟨i, j, h, hp.symm⟩, fun ⟨i, j, h, hp⟩ => ⟨i, j, h, hp.symm⟩⟩
  have hinj : Function.Injective fun e : Fin n × Fin n => (e.1.val, e.2.val) := fun e e' h =>
    Prod.ext (Fin.val_injective (congrArg Prod.fst h)) (Fin.val_injective (congrArg Prod.snd h))
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hinj, ← h1, ← h.edges.image_eq,
    Set.InjOn.ncard_image h.edges.injOn]
  have : {k | k < s.nat "m"} = (range (s.nat "m") : Set ℕ) := by ext; simp
  rw [this, Set.ncard_coe_finset, card_range]

theorem HoldsWeightedDigraph.weight_nonneg (h : s.HoldsWeightedDigraph G w)
    (hw : Weighted.IsDirectedWeight G w) {k : ℕ} (hk : k < s.nat "m") : 0 ≤ s.realArray "w" k := by
  obtain ⟨i, j, hij, hu, hv⟩ := h.exists_adj hk
  rw [h.weight i j hij k hk hu hv]
  exact hw i j hij

open scoped Classical in
/-- The weight from one vertex to another, as a sum over the indices of the edges. -/
theorem HoldsWeightedDigraph.sum_weight (h : s.HoldsWeightedDigraph G w) (i j : Fin n) :
    ∑ k ∈ range (s.nat "m") with s.natArray "u" k = i ∧ s.natArray "v" k = j,
      s.realArray "w" k = if G.Adj i j then w i j else 0 := by
  split_ifs with hij
  · obtain ⟨k, hk, hk'⟩ := h.edges.surjOn ⟨i, j, hij, rfl⟩
    have hu : s.natArray "u" k = i := congrArg Prod.fst hk'
    have hv : s.natArray "v" k = j := congrArg Prod.snd hk'
    rw [← h.weight i j hij k hk hu hv]
    refine (sum_congr ?_ fun _ _ => rfl).trans (sum_singleton _ k)
    ext l
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hl, hl₁, hl₂⟩
      exact h.edges.injOn hl hk (Prod.ext (hl₁.trans hu.symm) (hl₂.trans hv.symm))
    · rintro rfl
      exact ⟨hk, hu, hv⟩
  · refine sum_eq_zero fun k hk => absurd ?_ hij
    obtain ⟨hk, hu, hv⟩ := mem_filter.1 hk
    obtain ⟨i', j', hadj, hu', hv'⟩ := h.exists_adj (mem_range.1 hk)
    rwa [Fin.val_injective (hu.symm.trans hu'), Fin.val_injective (hv.symm.trans hv')]

theorem HoldsDigraph.lt (h : s.HoldsDigraph G) {k : ℕ} (hk : k < s.nat "m") :
    s.natArray "u" k < n ∧ s.natArray "v" k < n := by
  obtain ⟨i, j, -, hu, hv⟩ := h.exists_adj hk
  exact ⟨hu ▸ i.isLt, hv ▸ j.isLt⟩

/-- The weight of the edges that leave a vertex. -/
theorem HoldsWeightedDigraph.weightBetween_left (h : s.HoldsWeightedDigraph G w)
    (i : Fin n) : Weighted.weightBetween G w {i} univ =
      ∑ k ∈ range (s.nat "m") with s.natArray "u" k = i, s.realArray "w" k := by
  classical
  rw [Weighted.weightBetween_eq, sum_singleton, ← sum_fiber (fun k hk => (h.lt hk).2)]
  refine sum_congr rfl fun j _ => ?_
  rw [← h.sum_weight i j]
  simp only [and_comm]

/-- The weight of the edges that enter a vertex. -/
theorem HoldsWeightedDigraph.weightBetween_right (h : s.HoldsWeightedDigraph G w)
    (j : Fin n) : Weighted.weightBetween G w univ {j} =
      ∑ k ∈ range (s.nat "m") with s.natArray "v" k = j, s.realArray "w" k := by
  classical
  simp only [Weighted.weightBetween_eq, sum_singleton]
  rw [← sum_fiber (fun k hk => (h.lt hk).1)]
  exact sum_congr rfl fun i _ => (h.sum_weight i j).symm

/-- The sum of the weights of the edges. -/
theorem HoldsWeightedDigraph.sum_weights (h : s.HoldsWeightedDigraph G w) :
    ∑ k ∈ range (s.nat "m"), s.realArray "w" k = Weighted.weightBetween G w univ univ := by
  rw [Weighted.weightBetween_eq_sum_left]
  simp only [h.weightBetween_left]
  have := sum_fiber (n := n) (b := fun _ => 0) (f := s.realArray "w") (fun k hk => (h.lt hk).1) 0
  simpa using this.symm

end Directed

/-! ### Graphs without weights -/

/-- A graph is a graph with the weights `1`. -/
theorem HoldsGraph.weights_one {G : SimpleGraph (Fin n)} {s' : Memory} (h : s.HoldsGraph G)
    (hw : ∀ k < s.nat "m", s'.realArray "w" k = 1) (hn : s'.nat "n" = s.nat "n")
    (hm : s'.nat "m" = s.nat "m") (ha : s'.natArray = s.natArray) :
    s'.HoldsWeightedGraph G fun _ => 1 :=
  ⟨⟨hn.trans h.vertices, by rw [hm, ha]; exact h.edges⟩, fun _ _ _ k hk _ => hw k (hm ▸ hk)⟩

/-- A directed graph is a directed graph with the weights `1`. -/
theorem HoldsDigraph.weights_one {G : Digraph (Fin n)} {s' : Memory} (h : s.HoldsDigraph G)
    (hw : ∀ k < s.nat "m", s'.realArray "w" k = 1) (hn : s'.nat "n" = s.nat "n")
    (hm : s'.nat "m" = s.nat "m") (ha : s'.natArray = s.natArray) :
    s'.HoldsWeightedDigraph G fun _ _ => 1 :=
  ⟨⟨hn.trans h.vertices, by rw [hm, ha]; exact h.edges⟩, fun _ _ _ k hk _ _ => hw k (hm ▸ hk)⟩

end AlgorithmAnalysis.RAM.Memory
