module

public import Charikar2000.Programs.Queue
public import Nagamochi1992.External.FredmanTarjan1984.PriorityQueue

/-! # A heap with constant amortized time for the increase of a key

M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network optimization
algorithms*, J. ACM 34 (1987) 596–615 (FOCS 1984): a heap can be maintained so that the insertion of
an item and the improvement of a key take `O(1)` amortized time, and the deletion of a best item
takes `O(log n)` amortized time.

The programs are those of `Nagamochi1992.External.FredmanTarjan1984` in
<https://github.com/formal-network-science/lean4-nagamochi1992>, where the theorem is proved for the
hollow heaps of T. D. Hansen, H. Kaplan, R. E. Tarjan and U. Zwick, *Hollow heaps*, ACM Trans.
Algorithms 13 (2017), 42:1–42:27. `heapQueue p` runs them under the prefix `p`. -/

@[expose] public section

namespace Charikar2000.External.FredmanTarjan1984

open Function Nagamochi1992.Programs Nagamochi1992.External.FredmanTarjan1984

variable {p : String} {k B Φ : ℕ} {s s' : Memory} {X : Set ℕ} {κ κ' : ℕ → ℝ}

/-- A program that does not write the names of the user of the queue keeps them. -/
theorem kept {P : Nagamochi1992.Program} (hs : SameOutside p s s')
    (h : Nagamochi1992.Frame P (s.view p) (s'.view p)) (h₁ : "cur" ∉ P.natWrites)
    (h₂ : "alive" ∉ P.natArrayWrites) (h₃ : "ord" ∉ P.natArrayWrites)
    (h₄ : "r" ∉ P.realArrayWrites) : Kept p s s' :=
  ⟨hs, h.nat _ h₁, h.natArray _ h₂, h.natArray _ h₃, h.realArray _ h₄⟩

variable (p) in
/-- The heap as a priority queue: `insert` and `increase` take constant amortized time, and
`deleteMax` takes logarithmic amortized time. -/
noncomputable def heapQueue : Queue p where
  init := embed p heapInit
  insert := embed p heapInsert
  increase := embed p heapIncrease
  deleteMax := embed p heapDeleteMax
  Is _ B f s X κ Φ := IsHeap B (s.view p) X κ Φ ∧ s.nat (p ++ "size") + f ≤ B
  initTime N := heapInit_spec.choose * (N + 1)
  opTime := 2 * (heapInsert_spec.choose + heapIncrease_spec.choose)
  deleteTime _ B := heapDeleteMax_spec.choose * (Nat.log 2 B + 1)
  congr {N B f s s' X κ κ' Φ} h hs hκ := by
    refine ⟨h.1.congr (hs.nat _ (by decide) (by decide)) (hs.nat _ (by decide) (by decide))
      (fun a ha => hs.natArray a (by rintro rfl; simp at ha) (by rintro rfl; simp at ha))
      (hs.realArray _ (by decide)) hκ, ?_⟩
    rw [hs.nat _ (by decide) (by decide)]
    exact h.2
  mono h hf := ⟨h.1, by have := h.2; omega⟩
  init_spec {N M k s} κ hN hM hk := by
    have h := heapInit_spec.choose_spec (s.view p) κ
    simp only [Memory.view, hN, hM] at h
    refine wp_embed_of_within h hk ?_
    rintro s' k' ⟨h, h0⟩ hk' hf hs
    exact ⟨⟨h, by simpa [Memory.view] using h0.le⟩,
      kept hs hf (by decide) (by decide) (by decide) (by decide), hk'⟩
  insert_spec {N B f k s X κ Φ} h hy _ hk := by
    refine wp_embed_of_within (heapInsert_spec.choose_spec h.1 hy
      (by have := h.2; simp only [Memory.view]; omega)) (by omega) ?_
    rintro s' k' ⟨h', h0⟩ hk' hf hs
    refine ⟨_, ⟨h', ?_⟩, kept hs hf (by decide) (by decide) (by decide) (by decide),
      by unfold OpCost; omega⟩
    have := h.2
    simp only [Memory.view] at h0
    omega
  increase_spec {N B f k s X κ Φ} h hy hκ hk := by
    refine wp_embed_of_within (heapIncrease_spec.choose_spec h.1 hy hκ
      (by have := h.2; simp only [Memory.view]; omega)) (by omega) ?_
    rintro s' k' ⟨h', h0⟩ hk' hf hs
    refine ⟨_, ⟨h', ?_⟩, kept hs hf (by decide) (by decide) (by decide) (by decide),
      by unfold OpCost; omega⟩
    have := h.2
    simp only [Memory.view] at h0
    omega
  deleteMax_spec {N B f k s X κ Φ} h hX hk := by
    refine wp_embed (heapDeleteMax_spec.choose_spec h.1 hX hk) ?_
    rintro s' k' ⟨Φ', h', hx, hmax, h0, hk'⟩ hf hs
    refine ⟨Φ', ⟨h', ?_⟩, hx, hmax, kept hs hf (by decide) (by decide) (by decide) (by decide), hk'⟩
    have := h.2
    simp only [Memory.view] at h0
    omega

end Charikar2000.External.FredmanTarjan1984
