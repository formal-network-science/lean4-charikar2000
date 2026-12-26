module

public import Charikar2000.Programs.Side
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The beginning and the end of the greedy programs

The lists of the edges of each vertex, the degrees, the queue with all the vertices, and at the end
the set that was the best. -/

@[expose] public section

namespace Charikar2000

open Function Finset
open Nagamochi1992.Programs (Chain)

variable {q L a b : String} {n h M k : ℕ} {s : Memory}

/-! ### The lists of entries -/

/-- Makes an empty list for each vertex. The register `L.h` is the number of entries. -/
def emptyLists (L : String) : Program :=
  (L ++ "h") ≔ 𝟎 ;; .forLt (L ++ "i") "n" ((L ++ "head")⟦L ++ "i"⟧ ≔ 𝟎)

/-- Adds an entry for each edge `i`: in the list of `b[i]`, for the vertex `a[i]`. -/
def addEntries (L a b : String) : Program :=
  .forLt (L ++ "i") "m" (
    (L ++ "to")⟦L ++ "h"⟧ ≔ a⟪L ++ "i"⟫ ;;
    (L ++ "wt")⟦L ++ "h"⟧ ≔ᵣ "w"⟪L ++ "i"⟫ᵣ ;;
    (L ++ "next")⟦L ++ "h"⟧ ≔ (L ++ "head")⟪b⟪L ++ "i"⟫⟫ ;;
    (L ++ "h") ≔ .succ (L ++ "h") ;;
    (L ++ "head")⟦b⟪L ++ "i"⟫⟧ ≔ (L ++ "h"))

/-- The lists of the vertices below `n` hold the entries below `h`. The entry `e` is described by
`ent e = (x, y, v)`: it is in the list of `x`, and stands for the vertex `y` with the weight `v`. -/
structure HoldsEntries (s : Memory) (L : String) (n : ℕ) (ent : ℕ → ℕ × ℕ × ℝ) (h : ℕ) : Prop where
  size : s.nat (L ++ "h") = h
  to_eq : ∀ e < h, s.natArray (L ++ "to") e = (ent e).2.1
  wt_eq : ∀ e < h, s.realArray (L ++ "wt") e = (ent e).2.2
  chain : ∀ x < n, ∃ l, Chain (s.natArray (L ++ "next")) (s.natArray (L ++ "head") x) l ∧
    ∀ e, e ∈ l ↔ e < h ∧ (ent e).1 = x

theorem emptyLists_spec (hn : s.nat "n" = n) (hL : ∀ z, "n" ≠ L ++ z) (ent : ℕ → ℕ × ℕ × ℝ) :
    Within (emptyLists L) s (3 * n + 3) fun s' => HoldsEntries s' L n ent 0 ∧ SameOutside L s s' := by
  refine (Within.frame (Within.seq (T := 1) (T' := 3 * n + 2) (R' := fun s' => HoldsEntries s' L n
    ent 0) (R := fun s' => s' = s.setNat (L ++ "h") 0) (Within.setNat rfl) ?_)).mono (by omega)
    fun s' h => ⟨h.1, h.2.sameOutside (by simp [Program.forLt, Program.natWrites])
      (by simp [Program.forLt, Program.natArrayWrites])
      (by simp [Program.forLt, Program.realWrites])
      (by simp [Program.forLt, Program.realArrayWrites])⟩
  rintro _ rfl -
  refine (Within.forLt (N := n) (c := 1) (fun j t => t.nat (L ++ "h") = 0 ∧
    ∀ i < j, t.natArray (L ++ "head") i = 0) (hL _) (by simp [hL, hn]) (by simp) ?_).mono (by omega) ?_
  · intro j t hj hi hN ht
    refine Within.of_wp ?_
    rw [wp_setNatArray]
    refine ⟨le_rfl, by simpa using hi, by simpa using hN, by simpa using ht.1, fun i hi' => ?_⟩
    obtain hi' | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi'
    · simp [update_apply, ht.2 i hi']
    · simp [hi]
  · rintro t ⟨⟨h₁, h₂⟩, -, -⟩
    exact ⟨h₁, by simp, by simp, fun x hx => ⟨[], by simp [h₂ x hx], by simp⟩⟩

/-- The new entry `h` at the beginning of the list of `x`. -/
private theorem chain_newEntry {next head src : ℕ → ℕ}
    (hc : ∀ x < n, ∃ l, Chain next (head x) l ∧ ∀ i, i ∈ l ↔ i < h ∧ src i = x) (y : ℕ)
    (hy : y < n) :
    ∃ l, Chain (update next h (head (src h))) (update head (src h) (h + 1) y) l ∧
      ∀ i, i ∈ l ↔ i < h + 1 ∧ src i = y := by
  obtain ⟨l, hl, hmem⟩ := hc y hy
  have hhl : h ∉ l := fun h' => lt_irrefl _ ((hmem h).1 h').1
  by_cases hyx : y = src h
  · subst hyx
    refine ⟨h :: l, by simpa using hl.push hhl, fun i => ?_⟩
    rw [List.mem_cons, hmem, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro (rfl | h')
      exacts [⟨.inr rfl, rfl⟩, ⟨.inl h'.1, h'.2⟩]
    · rintro ⟨h' | rfl, h''⟩
      exacts [.inr ⟨h', h''⟩, .inl rfl]
  · refine ⟨l, by simpa [hyx] using hl.update hhl, fun i => ?_⟩
    rw [hmem, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · exact fun h' => ⟨.inl h'.1, h'.2⟩
    · rintro ⟨h' | rfl, h''⟩
      exacts [⟨h', h''⟩, absurd h''.symm hyx]

/-- The names that `addEntries` reads: the ends and the weights of the edges. -/
structure EdgeNames (p a b : String) : Prop where
  a : ∀ z, a ≠ p ++ z
  b : ∀ z, b ≠ p ++ z
  w : ∀ z, "w" ≠ p ++ z
  m : ∀ z, "m" ≠ p ++ z

theorem addEntries_spec {ent : ℕ → ℕ × ℕ × ℝ} (hM : s.nat "m" = M)
    (hs : HoldsEntries s L n ent h) (hL : EdgeNames L a b)
    (hent : ∀ j < M, ent (h + j) = (s.natArray b j, s.natArray a j, s.realArray "w" j)) :
    Within (addEntries L a b) s (7 * M + 2) fun s' =>
      HoldsEntries s' L n ent (h + M) ∧ SameOutside L s s' := by
  refine (Within.frame (Within.forLt (c := 5) (fun j t => HoldsEntries t L n ent (h + j) ∧
    t.natArray a = s.natArray a ∧ t.natArray b = s.natArray b ∧ t.realArray "w" = s.realArray "w")
      (hL.m _) hM ?_ ?_)).mono le_rfl fun s' h => ⟨h.1.1.1, h.2.sameOutside
        (by simp [Program.forLt, Program.natWrites])
        (by simp [Program.forLt, Program.natArrayWrites])
        (by simp [Program.forLt, Program.realWrites])
        (by simp [Program.forLt, Program.realArrayWrites])⟩
  · exact ⟨⟨by simpa using hs.size, hs.to_eq, hs.wt_eq, hs.chain⟩, rfl, rfl, rfl⟩
  · rintro j t hj hj' hM' ⟨ht, hta, htb, htw⟩
    have he := hent j hj
    have hsize := ht.size
    have hnew := chain_newEntry ht.chain
    simp only [he] at hnew
    refine Within.of_wp ?_
    simp [hL.a, hL.b, hL.w, hL.m, hj', hM', hsize, hta, htb, htw]
    refine ⟨by simp [add_assoc], fun i hi => ?_, fun i hi => ?_, fun y hy => ?_⟩
    · rcases (by omega : i < h + j ∨ i = h + j) with hi | rfl
      · simpa [hi.ne] using ht.to_eq i hi
      · simp [he]
    · rcases (by omega : i < h + j ∨ i = h + j) with hi | rfl
      · simpa [hi.ne] using ht.wt_eq i hi
      · simp [he]
    · simpa [← add_assoc] using hnew y hy

/-- The lists of the entries, as lists of weights. -/
theorem HoldsEntries.holdsLists {ent : ℕ → ℕ × ℕ × ℝ} (hs : HoldsEntries s L n ent h)
    (hent : ∀ e < h, (ent e).2.1 < n ∧ 0 ≤ (ent e).2.2) :
    HoldsLists (n := n) s L (fun i => #{e ∈ range h | (ent e).1 = i}) fun j i =>
      ∑ e ∈ range h with (ent e).1 = i ∧ (ent e).2.1 = j, (ent e).2.2 := by
  refine ⟨fun i => ?_⟩
  obtain ⟨l, hl, hmem⟩ := hs.chain i i.isLt
  have hset : l.toFinset = {e ∈ range h | (ent e).1 = i} := by ext e; simp [hmem]
  refine ⟨l, hl, ?_, fun e he => ?_, fun j => ?_⟩
  · rw [← hset, List.toFinset_card_of_nodup hl.nodup]
  · have he := ((hmem e).1 he).1
    rw [hs.to_eq e he, hs.wt_eq e he]
    exact hent e he
  · rw [← List.sum_toFinset _ hl.nodup, hset, ← sum_filter, filter_filter]
    refine sum_congr (filter_congr fun e he => ?_) fun e he => ?_
    · rw [hs.to_eq e (mem_range.1 he)]
    · exact hs.wt_eq e (mem_range.1 (mem_filter.1 he).1)

/-- Each entry is in one list. -/
theorem sum_card_entries {ent : ℕ → ℕ × ℕ × ℝ} (hent : ∀ e < h, (ent e).1 < n) :
    ∑ i : Fin n, #{e ∈ range h | (ent e).1 = i} = h := by
  conv_rhs => rw [← card_range h]
  rw [card_eq_sum_card_fiberwise (t := (univ : Finset (Fin n)).map Fin.valEmbedding)
    (f := fun e => (ent e).1), sum_map]
  · rfl
  · intro e he
    simpa using hent e (by simpa using he)

end Charikar2000
