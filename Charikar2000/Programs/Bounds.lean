module

public import Charikar2000.External.FredmanTarjan1984.Heap
public import Charikar2000.Programs.Input
public import Charikar2000.Programs.Setup

/-! # The time bounds of the greedy programs

The elementary inequalities that turn the times of the programs into `O(n²)` and `O(m + n log n)`,
the prefixes that the programs use, and the weights `1` for a graph without weights. -/

@[expose] public section

namespace Charikar2000

open Finset

/-! ### Prefixes -/

theorem fresh_of {p : String} (h : ∀ x ∈ mainNames, ¬ p.toList <+: x.toList) : Fresh p :=
  fun x hx => ne_append (h x hx)

theorem apart_of {p q : String} (h₁ : ¬ p.toList <+: q.toList) (h₂ : ¬ q.toList <+: p.toList) :
    Apart p q := by
  intro y z h
  have h := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at h
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append _ _)
    (h ▸ List.prefix_append p.toList y.toList) with h | h
  exacts [h₂ h, h₁ h]

/-! ### Bounds -/

section Bounds

variable {n m : ℕ}

theorem card_inducedEdges_le (G : SimpleGraph (Fin n)) : #(inducedEdges G univ) ≤ n ^ 2 := by
  have h : #(inducedEdges G univ) ≤ #(univ : Finset (Fin n × Fin n)) := by
    refine card_le_card_of_surjOn (fun p => s(p.1, p.2)) fun e _ => ?_
    induction e with | _ i j => exact ⟨(i, j), by simp, rfl⟩
  simpa [sq] using h

theorem card_edgesBetween_le (G : Digraph (Fin n)) : #(edgesBetween G univ univ) ≤ n ^ 2 := by
  have h := card_le_univ (edgesBetween G univ univ)
  simpa [sq] using h

/-- The logarithm of the number of nodes of a heap. -/
theorem log_le {B : ℕ} (hB : B ≤ 4 * n ^ 2) : Nat.log 2 B ≤ 2 * Nat.log 2 n + 3 := by
  refine Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow' (by omega) (hB.trans_lt ?_))
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  calc 4 * n ^ 2 < 4 * (2 ^ (Nat.log 2 n + 1)) ^ 2 := by gcongr
    _ = 2 ^ (2 * Nat.log 2 n + 3 + 1) := by ring

theorem le_mul_log (n : ℕ) : n ≤ n * Nat.log 2 n + 1 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · omega
  · have := Nat.mul_le_mul_left n (Nat.log_pos (by norm_num) h)
    omega

end Bounds

/-! ### Graphs without weights -/

/-- Gives the weight `1` to each edge. -/
def unitWeights : Program := .forLt "k" "m" ("w"⟦"k"⟧ ≔ᵣ .one)

variable {n : ℕ} {s : Memory}

theorem unitWeights_spec : Within unitWeights s (3 * s.nat "m" + 2) fun s' =>
    (∀ k < s.nat "m", s'.realArray "w" k = 1) ∧ s'.nat "n" = s.nat "n" ∧
      s'.nat "m" = s.nat "m" ∧ s'.natArray = s.natArray ∧ s'.real = s.real := by
  refine (Within.frame (Within.forLt (c := 1) (fun j t => ∀ i < j, t.realArray "w" i = 1)
    (by decide) rfl (by simp) ?_)).mono le_rfl fun s' h => ⟨h.1.1, h.2.nat _
      (by simp [Program.forLt, Program.natWrites]), h.1.2.1, funext fun a => h.2.natArray a
      (by simp [Program.forLt, Program.natArrayWrites]), funext fun a => h.2.real a
      (by simp [Program.forLt, Program.realWrites])⟩
  intro j t hj hi hN ht
  refine Within.of_wp ?_
  rw [wp_setRealArray]
  refine ⟨le_rfl, by simpa using hi, by simpa using hN, fun i hi' => ?_⟩
  obtain hi' | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi'
  · simp [Function.update_apply, ht i hi']
  · simp [hi]

/-- A graph is a graph with the weights `1`. -/
theorem Memory.HoldsGraph.weights_one {G : SimpleGraph (Fin n)} {s' : Memory} (h : s.HoldsGraph G)
    (hw : ∀ k < s.nat "m", s'.realArray "w" k = 1) (hn : s'.nat "n" = s.nat "n")
    (hm : s'.nat "m" = s.nat "m") (ha : s'.natArray = s.natArray) :
    s'.HoldsWeightedGraph G fun _ => 1 :=
  ⟨⟨hn.trans h.vertices, by rw [hm, ha]; exact h.edges⟩, fun _ _ _ k hk _ => hw k (hm ▸ hk)⟩

/-- A directed graph is a directed graph with the weights `1`. -/
theorem Memory.HoldsDigraph.weights_one {G : Digraph (Fin n)} {s' : Memory} (h : s.HoldsDigraph G)
    (hw : ∀ k < s.nat "m", s'.realArray "w" k = 1) (hn : s'.nat "n" = s.nat "n")
    (hm : s'.nat "m" = s.nat "m") (ha : s'.natArray = s.natArray) :
    s'.HoldsWeightedDigraph G fun _ _ => 1 :=
  ⟨⟨hn.trans h.vertices, by rw [hm, ha]; exact h.edges⟩, fun _ _ _ k hk _ _ => hw k (hm ▸ hk)⟩

end Charikar2000
