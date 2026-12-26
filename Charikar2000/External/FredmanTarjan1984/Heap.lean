module

public import Charikar2000.Programs.Queue

/-! # A heap with constant amortized time for the increase of a key

M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network optimization
algorithms*, J. ACM 34 (1987) 596–615 (FOCS 1984): a heap can be maintained so that the insertion of
an item and the improvement of a key take `O(1)` amortized time, and the deletion of a best item
takes `O(log n)` amortized time.

The programs are those of `AlgorithmAnalysis.RAM.HollowHeap` in
<https://github.com/vltanh/lean4-algorithm-analysis>, where the theorem is proved for the hollow
heaps of T. D. Hansen, H. Kaplan, R. E. Tarjan and U. Zwick, *Hollow heaps*, ACM Trans. Algorithms
13 (2017), 42:1–42:27. `heapQueue p` runs them under the prefix `p`. -/

@[expose] public section

namespace Charikar2000.External.FredmanTarjan1984

open Function Programs
open AlgorithmAnalysis RAM RAM.HollowHeap

variable {p : String} {k : ℕ} {s s' : RAM.Memory}

/-- **Fredman and Tarjan (1984)** (`heap:insert`): the insertion of an item takes constant amortized
time. -/
theorem insert_time {B Φ : ℕ} {s : RAM.Memory} {X : Set ℕ} {κ : ℕ → ℝ} (h : IsHeap B s X κ Φ)
    (hy : s.nat "y" ∉ X) (hs : s.nat "size" < B) :
    RAM.Within heapInsert s 18 fun s' => IsHeap B s' (insert (s.nat "y") X)
      (update κ (s.nat "y") (s.realArray "r" (s.nat "y"))) (Φ + 18) ∧
        s'.nat "size" = s.nat "size" + 1 :=
  heapInsert_spec h hy hs

/-- **Fredman and Tarjan (1984)** (`heap:increase`): the increase of a key takes constant amortized
time. -/
theorem increase_time {B Φ : ℕ} {s : RAM.Memory} {X : Set ℕ} {κ : ℕ → ℝ} (h : IsHeap B s X κ Φ)
    (hy : s.nat "y" ∈ X) (hκ : κ (s.nat "y") ≤ s.realArray "r" (s.nat "y"))
    (hs : s.nat "size" < B) :
    RAM.Within heapIncrease s 87 fun s' => IsHeap B s' X
      (update κ (s.nat "y") (s.realArray "r" (s.nat "y"))) (Φ + 87) ∧
        s'.nat "size" = s.nat "size" + 1 :=
  heapIncrease_spec h hy hκ hs

/-- **Fredman and Tarjan (1984)** (`heap:delete-max`): the deletion of an item of largest key takes
logarithmic amortized time. -/
theorem deleteMax_time {B Φ : ℕ} {s : RAM.Memory} {X : Set ℕ} {κ : ℕ → ℝ} (h : IsHeap B s X κ Φ)
    (hX : X.Nonempty) (hk : Φ + 92 * (Nat.log 2 B + 1) ≤ k) :
    wp heapDeleteMax (fun s' k' => ∃ Φ', IsHeap B s' (X \ {s'.nat "x"}) κ Φ' ∧
      s'.nat "x" ∈ X ∧ (∀ y ∈ X, κ y ≤ κ (s'.nat "x")) ∧ s'.nat "size" = s.nat "size" ∧
        k + Φ' ≤ k' + Φ + 92 * (Nat.log 2 B + 1)) s k :=
  heapDeleteMax_spec h hX hk

/-- A program that does not write the names of the user of the queue keeps them. -/
theorem kept {P : RAM.Program} (hs : AgreeOff (named p) s s')
    (h : Frame P (s.comap (p ++ ·)) (s'.comap (p ++ ·))) (h₁ : "cur" ∉ P.natWrites)
    (h₂ : "alive" ∉ P.natArrayWrites) (h₃ : "ord" ∉ P.natArrayWrites)
    (h₄ : "r" ∉ P.realArrayWrites) : Kept p s s' :=
  ⟨hs, h.nat _ h₁, h.natArray _ h₂, h.natArray _ h₃, h.realArray _ h₄⟩

/-- A program with its specification can be run under a prefix: the rule of `Program.withPrefix` for
the budgets of `wp`. -/
theorem wp_withPrefix {P : RAM.Program} {R Q : RAM.Memory → ℕ → Prop}
    (h : wp P R (s.comap (p ++ ·)) k)
    (hQ : ∀ s' k', R (s'.comap (p ++ ·)) k' → Frame P (s.comap (p ++ ·)) (s'.comap (p ++ ·)) →
      AgreeOff (named p) s s' → Q s' k') : wp (P.withPrefix p) Q s k := by
  obtain ⟨t, s₁, hr, ht, hR⟩ := h
  obtain ⟨s', hr', rfl, hs'⟩ := hr.withPrefix p
  exact ⟨t, s', hr', ht, hQ _ _ hR hr.frame hs'⟩

variable (p) in
/-- The heap as a priority queue: `insert` and `increase` take constant amortized time, and
`deleteMax` takes logarithmic amortized time. -/
def heapQueue : Queue p where
  init := heapInit.withPrefix p
  insert := heapInsert.withPrefix p
  increase := heapIncrease.withPrefix p
  deleteMax := heapDeleteMax.withPrefix p
  Is _ B f s X κ Φ := IsHeap B (s.comap (p ++ ·)) X κ Φ ∧ s.nat (p ++ "size") + f ≤ B
  initTime N := 20 * (N + 1)
  opTime := 2 * (18 + 87)
  deleteTime _ B := 92 * (Nat.log 2 B + 1)
  congr {N B f s s' X κ κ' Φ} h hs hκ := by
    refine ⟨h.1.congr (hs.nat _ (by decide) (by decide)) (hs.nat _ (by decide) (by decide))
      (fun a ha => hs.natArray a (by rintro rfl; simp at ha) (by rintro rfl; simp at ha))
      (hs.realArray _ (by decide)) hκ, ?_⟩
    rw [hs.nat _ (by decide) (by decide)]
    exact h.2
  mono h hf := ⟨h.1, by have := h.2; omega⟩
  init_spec {N M k s} κ hN hM hk := by
    have h := heapInit_spec (s.comap (p ++ ·)) κ
    simp only [Memory.nat_comap, hN, hM] at h
    refine wp_withPrefix (h.wp hk fun s' k' h hf hk' => And.intro h hk') ?_
    rintro s' k' ⟨⟨h, h0⟩, hk'⟩ hf hs
    exact ⟨⟨h, by simpa using h0.le⟩,
      kept hs hf (by decide) (by decide) (by decide) (by decide), hk'⟩
  insert_spec {N B f k s X κ Φ} h hy _ hk := by
    refine wp_withPrefix ((insert_time h.1 hy
      (by have := h.2; simp only [Memory.nat_comap]; omega)).wp (k := k) (by omega)
        fun s' k' h hf hk' => And.intro h hk') ?_
    rintro s' k' ⟨⟨h', h0⟩, hk'⟩ hf hs
    refine ⟨_, ⟨h', ?_⟩, kept hs hf (by decide) (by decide) (by decide) (by decide),
      by unfold OpCost; omega⟩
    have := h.2
    simp only [Memory.nat_comap] at h0
    omega
  increase_spec {N B f k s X κ Φ} h hy hκ hk := by
    refine wp_withPrefix ((increase_time h.1 hy hκ
      (by have := h.2; simp only [Memory.nat_comap]; omega)).wp (k := k) (by omega)
        fun s' k' h hf hk' => And.intro h hk') ?_
    rintro s' k' ⟨⟨h', h0⟩, hk'⟩ hf hs
    refine ⟨_, ⟨h', ?_⟩, kept hs hf (by decide) (by decide) (by decide) (by decide),
      by unfold OpCost; omega⟩
    have := h.2
    simp only [Memory.nat_comap] at h0
    omega
  deleteMax_spec {N B f k s X κ Φ} h hX hk := by
    refine wp_withPrefix (deleteMax_time h.1 hX hk) ?_
    rintro s' k' ⟨Φ', h', hx, hmax, h0, hk'⟩ hf hs
    refine ⟨Φ', ⟨h', ?_⟩, hx, hmax, kept hs hf (by decide) (by decide) (by decide) (by decide), hk'⟩
    have := h.2
    simp only [Memory.nat_comap] at h0
    omega

end Charikar2000.External.FredmanTarjan1984
