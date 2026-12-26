module

public import Charikar2000.Machine.Embed
public import Charikar2000.Machine.Loops
public import Charikar2000.Machine.Compose

/-! # Priority queues

The greedy algorithms remove, again and again, a vertex of minimum degree, and lower the degrees of
its neighbors. A priority queue does this for the keys `-d`: it returns an item of maximum key, and
its keys can only increase. `Queue p` is the interface of a priority queue whose registers and
arrays have names that start with `p`, with an amortized analysis of its operations. Two of them are
used: `scanQueue`, which finds the maximum by reading all the keys, for the running time `O(n²)`,
and the heap of `Charikar2000.External.FredmanTarjan1984`, for `O(m + n log n)`. -/

@[expose] public section

namespace Charikar2000

open Function

variable {p : String}

/-! ### The names of a queue and of its user

Under the prefix `p` there are the names of the queue itself and names that belong to its user: the
registers `p.y`, for the item of an operation, and `p.cur`, and the arrays `p.r`, for the new keys,
`p.alive` and `p.ord`. -/

/-- The memories `s` and `s'` agree on the names that start with `p`, but for those of the user. -/
structure SameQueue (p : String) (s s' : Memory) : Prop where
  nat : ∀ z, z ≠ "y" → z ≠ "cur" → s'.nat (p ++ z) = s.nat (p ++ z)
  natArray : ∀ z, z ≠ "alive" → z ≠ "ord" → s'.natArray (p ++ z) = s.natArray (p ++ z)
  real : ∀ z, s'.real (p ++ z) = s.real (p ++ z)
  realArray : ∀ z, z ≠ "r" → s'.realArray (p ++ z) = s.realArray (p ++ z)

/-- What an operation of a queue keeps: the names that do not start with `p`, and those of the user,
but for the register `p.y`. -/
structure Kept (p : String) (s s' : Memory) : Prop extends SameOutside p s s' where
  cur : s'.nat (p ++ "cur") = s.nat (p ++ "cur")
  alive : s'.natArray (p ++ "alive") = s.natArray (p ++ "alive")
  ord : s'.natArray (p ++ "ord") = s.natArray (p ++ "ord")
  r : s'.realArray (p ++ "r") = s.realArray (p ++ "r")

/-- A program whose names start with `p` keeps the others. -/
theorem Frame.sameOutside {P : Program} {s s' : Memory} (h : Frame P s s')
    (h₁ : ∀ x ∈ P.natWrites, ∃ y, x = p ++ y) (h₂ : ∀ x ∈ P.natArrayWrites, ∃ y, x = p ++ y)
    (h₃ : ∀ x ∈ P.realWrites, ∃ y, x = p ++ y) (h₄ : ∀ x ∈ P.realArrayWrites, ∃ y, x = p ++ y) :
    SameOutside p s s' :=
  ⟨fun x hx => h.nat x fun hm => (h₁ x hm).elim hx,
    fun x hx => h.natArray x fun hm => (h₂ x hm).elim hx,
    fun x hx => h.real x fun hm => (h₃ x hm).elim hx,
    fun x hx => h.realArray x fun hm => (h₄ x hm).elim hx⟩

theorem SameQueue.refl (p : String) (s : Memory) : SameQueue p s s :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The post-condition of an operation of a queue: it can cost at most `c` steps, amortized. The
steps saved are `Φ` before and `Φ'` after the operation. -/
def OpCost (k k' Φ Φ' c : ℕ) : Prop := k + Φ' ≤ k' + Φ + c

/-- A priority queue whose names start with `p`.

`Is N B f s X κ Φ` says that the memory `s` holds a queue with the items `X`, which are numbers
below `N`, where the item `x` has the key `κ x`. It can still make `f` insertions and increases of
keys, of the `B` for which it was made, and `Φ` steps are saved for later operations. -/
structure Queue (p : String) where
  /-- Makes a queue for items below `p.N`, for at most `p.N + p.M` insertions and increases. -/
  init : Program
  /-- Inserts the item `p.y` with the key `p.r[p.y]`. -/
  insert : Program
  /-- Increases the key of the item `p.y` to `p.r[p.y]`. -/
  increase : Program
  /-- Removes an item of maximum key, and returns it in the register `p.x`. -/
  deleteMax : Program
  /-- The invariant. -/
  Is : ℕ → ℕ → ℕ → Memory → Set ℕ → (ℕ → ℝ) → ℕ → Prop
  /-- The time of `init`. -/
  initTime : ℕ → ℕ
  /-- The amortized time of `insert` and `increase`. -/
  opTime : ℕ
  /-- The amortized time of `deleteMax`. -/
  deleteTime : ℕ → ℕ → ℕ
  congr {N B f : ℕ} {s s' : Memory} {X : Set ℕ} {κ κ' : ℕ → ℝ} {Φ : ℕ} :
    Is N B f s X κ Φ → SameQueue p s s' → (∀ x ∈ X, κ' x = κ x) → Is N B f s' X κ' Φ
  mono {N B f f' : ℕ} {s : Memory} {X : Set ℕ} {κ : ℕ → ℝ} {Φ : ℕ} :
    Is N B f s X κ Φ → f' ≤ f → Is N B f' s X κ Φ
  init_spec {N M k : ℕ} {s : Memory} (κ : ℕ → ℝ) : s.nat (p ++ "N") = N → s.nat (p ++ "M") = M →
    initTime (N + M) ≤ k → wp init (fun s' k' => Is N (N + M) (N + M) s' ∅ κ 0 ∧
      Kept p s s' ∧ k ≤ k' + initTime (N + M)) s k
  insert_spec {N B f k : ℕ} {s : Memory} {X : Set ℕ} {κ : ℕ → ℝ} {Φ : ℕ} :
    Is N B (f + 1) s X κ Φ → s.nat (p ++ "y") ∉ X → s.nat (p ++ "y") < N → Φ + opTime ≤ k →
      wp insert (fun s' k' => ∃ Φ', Is N B f s' (Insert.insert (s.nat (p ++ "y")) X)
        (update κ (s.nat (p ++ "y")) (s.realArray (p ++ "r") (s.nat (p ++ "y")))) Φ' ∧
          Kept p s s' ∧ OpCost k k' Φ Φ' opTime) s k
  increase_spec {N B f k : ℕ} {s : Memory} {X : Set ℕ} {κ : ℕ → ℝ} {Φ : ℕ} :
    Is N B (f + 1) s X κ Φ → s.nat (p ++ "y") ∈ X →
      κ (s.nat (p ++ "y")) ≤ s.realArray (p ++ "r") (s.nat (p ++ "y")) → Φ + opTime ≤ k →
      wp increase (fun s' k' => ∃ Φ', Is N B f s' X
        (update κ (s.nat (p ++ "y")) (s.realArray (p ++ "r") (s.nat (p ++ "y")))) Φ' ∧
          Kept p s s' ∧ OpCost k k' Φ Φ' opTime) s k
  deleteMax_spec {N B f k : ℕ} {s : Memory} {X : Set ℕ} {κ : ℕ → ℝ} {Φ : ℕ} :
    Is N B f s X κ Φ → X.Nonempty → Φ + deleteTime N B ≤ k →
      wp deleteMax (fun s' k' => ∃ Φ', Is N B f s' (X \ {s'.nat (p ++ "x")}) κ Φ' ∧
        s'.nat (p ++ "x") ∈ X ∧ (∀ y ∈ X, κ y ≤ κ (s'.nat (p ++ "x"))) ∧ Kept p s s' ∧
          OpCost k k' Φ Φ' (deleteTime N B)) s k

/-! ### The queue that reads all the keys -/

section Scan

variable (p : String)

/-- Forgets all the items. -/
def scanInit : Program :=
  .forLt (p ++ "i") (p ++ "N") ((p ++ "in")⟦p ++ "i"⟧ ≔ 𝟎)

/-- Marks an item, and copies its key. -/
def scanInsert : Program :=
  (p ++ "in")⟦p ++ "y"⟧ ≔ 𝟏 ;; (p ++ "key")⟦p ++ "y"⟧ ≔ᵣ (p ++ "r")⟪p ++ "y"⟫ᵣ

/-- Copies a new key. -/
def scanIncrease : Program :=
  (p ++ "key")⟦p ++ "y"⟧ ≔ᵣ (p ++ "r")⟪p ++ "y"⟫ᵣ

/-- Finds an item of maximum key by reading the keys of all the items. The register `p.b` tells
whether an item has been found. -/
def scanDeleteMax : Program :=
  (p ++ "b") ≔ 𝟎 ;;
  .forLt (p ++ "i") (p ++ "N")
    (.cond ((p ++ "in")⟪p ++ "i"⟫ =ₙ 𝟏)
      (.cond ((p ++ "b") =ₙ 𝟎)
        ((p ++ "b") ≔ 𝟏 ;; (p ++ "x") ≔ (p ++ "i"))
        (.cond ((p ++ "key")⟪p ++ "x"⟫ᵣ <ᵣ (p ++ "key")⟪p ++ "i"⟫ᵣ)
          ((p ++ "x") ≔ (p ++ "i"))
          .skip))
      .skip) ;;
  (p ++ "in")⟦p ++ "x"⟧ ≔ 𝟎

/-- The memory holds the marks of the items `X` and their keys. -/
structure IsScan (N : ℕ) (s : Memory) (X : Set ℕ) (κ : ℕ → ℝ) : Prop where
  size : s.nat (p ++ "N") = N
  lt : ∀ x ∈ X, x < N
  mem_iff : ∀ x < N, s.natArray (p ++ "in") x = 1 ↔ x ∈ X
  key : ∀ x ∈ X, s.realArray (p ++ "key") x = κ x

variable {p} {N k : ℕ} {s : Memory} {X : Set ℕ} {κ κ' : ℕ → ℝ}

theorem IsScan.congr {s' : Memory} (h : IsScan p N s X κ) (hs : SameQueue p s s')
    (hκ : ∀ x ∈ X, κ' x = κ x) : IsScan p N s' X κ' := by
  refine ⟨?_, h.lt, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hs.nat _ (by decide) (by decide), h.size]
  · rw [hs.natArray _ (by decide) (by decide), h.mem_iff x hx]
  · rw [hs.realArray _ (by decide), h.key x hx, hκ x hx]

theorem scanInit_spec (κ : ℕ → ℝ) (hN : s.nat (p ++ "N") = N) :
    Within (scanInit p) s (3 * N + 2) fun s' => IsScan p N s' ∅ κ := by
  refine (Within.forLt (N := N) (c := 1) (fun j s' => ∀ i < j, s'.natArray (p ++ "in") i = 0)
    (by simp) hN (by simp) ?_).mono (by omega) ?_
  · intro j s' _ hj hN' h
    refine Within.of_wp ?_
    rw [wp_setNatArray]
    refine ⟨le_rfl, by simpa using hj, by simpa using hN', fun i hi => ?_⟩
    obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
    · simp [Function.update_apply, h i hi]
    · simp [hj]
  · rintro s' ⟨h, hN', -⟩
    exact ⟨hN', by simp, fun x hx => by simp [h x hx], by simp⟩

theorem scanInsert_spec (h : IsScan p N s X κ) (hy : s.nat (p ++ "y") < N) :
    Within (scanInsert p) s 2 fun s' => IsScan p N s' (insert (s.nat (p ++ "y")) X)
      (update κ (s.nat (p ++ "y")) (s.realArray (p ++ "r") (s.nat (p ++ "y")))) := by
  refine Within.of_wp ?_
  simp only [scanInsert, wp_seq, wp_setNatArray, wp_setRealArray]
  refine ⟨by omega, by omega, by simpa using h.size, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rintro x (rfl | hx)
    exacts [hy, h.lt x hx]
  · by_cases hxy : x = s.nat (p ++ "y")
    · simp [hxy]
    · simp [hxy, h.mem_iff x hx]
  · by_cases hxy : x = s.nat (p ++ "y")
    · simp [hxy]
    · simp [hxy, h.key x (hx.resolve_left hxy)]

theorem scanIncrease_spec (h : IsScan p N s X κ) :
    Within (scanIncrease p) s 1 fun s' => IsScan p N s' X
      (update κ (s.nat (p ++ "y")) (s.realArray (p ++ "r") (s.nat (p ++ "y")))) := by
  refine Within.of_wp ?_
  simp only [scanIncrease, wp_setRealArray]
  refine ⟨by omega, by simpa using h.size, h.lt, fun x hx => ?_, fun x hx => ?_⟩
  · simpa using h.mem_iff x hx
  · by_cases hxy : x = s.nat (p ++ "y")
    · simp [hxy]
    · simp [hxy, h.key x hx]

theorem scanDeleteMax_spec (h : IsScan p N s X κ) (hX : X.Nonempty) :
    Within (scanDeleteMax p) s (7 * N + 4) fun s' =>
      IsScan p N s' (X \ {s'.nat (p ++ "x")}) κ ∧ s'.nat (p ++ "x") ∈ X ∧
        ∀ y ∈ X, κ y ≤ κ (s'.nat (p ++ "x")) := by
  refine (Within.seq (T := 1) (T' := 7 * N + 3)
    (R := fun s' => IsScan p N s' X κ ∧ s'.nat (p ++ "b") = 0) (Within.setNat ?_) ?_).mono
      (by omega) fun _ h => h
  · exact ⟨⟨by simpa using h.size, h.lt, by simpa using h.mem_iff, by simpa using h.key⟩, by simp⟩
  rintro s₁ ⟨h₁, hb⟩ -
  refine (Within.seq (T := 7 * N + 2) (T' := 1) (Within.forLt (N := N) (c := 5)
    (fun j s' => IsScan p N s' X κ ∧ (s'.nat (p ++ "b") = 0 → ∀ y ∈ X, j ≤ y) ∧
      (s'.nat (p ++ "b") ≠ 0 → s'.nat (p ++ "x") ∈ X ∧
        ∀ y ∈ X, y < j → κ y ≤ κ (s'.nat (p ++ "x"))))
    (by simp) h₁.size ?_ ?_) ?_).mono (by omega) fun _ h => h
  · exact ⟨⟨by simpa using h₁.size, h₁.lt, by simpa using h₁.mem_iff, by simpa using h₁.key⟩,
      by simp, by simp [hb]⟩
  · rintro j s hj hi hN ⟨h, h0, h1⟩
    refine Within.of_wp ?_
    have keep : ∀ s' : Memory, s'.nat (p ++ "N") = s.nat (p ++ "N") → s'.natArray = s.natArray →
        s'.realArray = s.realArray → IsScan p N s' X κ := fun s' h₁ h₂ h₃ =>
      ⟨h₁.trans h.size, h.lt, h₂ ▸ h.mem_iff, h₃ ▸ h.key⟩
    have hin := h.mem_iff j hj
    simp only [wp_cond, wp_seq, wp_setNat, wp_skip, Test.Holds, NatExpr.eval, RealExpr.eval, hi]
    refine ⟨by omega, fun hm => ⟨by omega, fun hb => ?_, fun hb => ⟨by omega, fun hlt => ?_,
      fun hlt => ?_⟩⟩, fun hm => ?_⟩
    · refine ⟨by omega, by omega, by simp [hi], by simp [hN], keep _ (by simp) rfl rfl, by simp,
        fun _ => ?_⟩
      simp only [Memory.nat_setNat, String.append_right_inj, String.reduceEq, ite_true,
        ite_false, hi]
      refine ⟨hin.1 hm, fun y hy hyj => ?_⟩
      rw [show y = j from le_antisymm (Nat.lt_succ_iff.1 hyj) (h0 hb y hy)]
    · rw [h.key _ (h1 hb).1, h.key _ (hin.1 hm)] at hlt
      refine ⟨by omega, by simp [hi], by simp [hN], keep _ (by simp) rfl rfl, by simp [hb],
        fun _ => ?_⟩
      simp only [Memory.nat_setNat, String.append_right_inj, String.reduceEq, ite_true, ite_false]
      refine ⟨hin.1 hm, fun y hy hyj => ?_⟩
      obtain hyj | rfl := Nat.lt_succ_iff_lt_or_eq.1 hyj
      exacts [((h1 hb).2 y hy hyj).trans hlt.le, le_rfl]
    · rw [h.key _ (h1 hb).1, h.key _ (hin.1 hm)] at hlt
      refine ⟨by omega, trivial, hN, keep _ (by simp) rfl rfl, by simp [hb], fun _ => ?_⟩
      simp only [Memory.nat_setNat, String.append_right_inj, String.reduceEq, ite_false]
      refine ⟨(h1 hb).1, fun y hy hyj => ?_⟩
      obtain hyj | rfl := Nat.lt_succ_iff_lt_or_eq.1 hyj
      exacts [(h1 hb).2 y hy hyj, not_lt.1 hlt]
    · have hj' : j ∉ X := fun h => hm (hin.2 h)
      have hne : ∀ y ∈ X, y ≠ j := fun y hy h => hj' (h ▸ hy)
      refine ⟨by omega, trivial, hN, keep _ (by simp) rfl rfl, fun hb => ?_, fun hb => ?_⟩
      · exact fun y hy => lt_of_le_of_ne (h0 (by simpa using hb) y hy) (hne y hy).symm
      · simp only [Memory.nat_setNat, String.append_right_inj, String.reduceEq, ite_false] at hb ⊢
        exact ⟨(h1 hb).1, fun y hy hyj =>
          (h1 hb).2 y hy (lt_of_le_of_ne (Nat.lt_succ_iff.1 hyj) (hne y hy))⟩
  · rintro s ⟨⟨h, h0, h1⟩, -, -⟩ -
    have hb : s.nat (p ++ "b") ≠ 0 := fun hb =>
      hX.elim fun y hy => absurd (h.lt y hy) (not_lt.2 (h0 hb y hy))
    obtain ⟨hx, hmax⟩ := h1 hb
    refine Within.of_wp ?_
    rw [wp_setNatArray]
    refine ⟨le_rfl,
      ⟨by simpa using h.size, fun x hx => h.lt x hx.1, fun x hx => ?_, fun x hx => ?_⟩,
      by simpa using hx, by simpa using fun y hy => hmax y hy (h.lt y hy)⟩
    · by_cases hxy : x = s.nat (p ++ "x")
      · simp [hxy]
      · simp [hxy, h.mem_iff x hx]
    · simpa using h.key x hx.1

/-- The programs of the scan write only names of the queue. -/
theorem Frame.kept {P : Program} {s s' : Memory} (h : Frame P s s')
    (h₁ : ∀ x ∈ P.natWrites, ∃ y ≠ "cur", x = p ++ y)
    (h₂ : ∀ x ∈ P.natArrayWrites, ∃ y, y ≠ "alive" ∧ y ≠ "ord" ∧ x = p ++ y)
    (h₃ : ∀ x ∈ P.realWrites, ∃ y, x = p ++ y)
    (h₄ : ∀ x ∈ P.realArrayWrites, ∃ y ≠ "r", x = p ++ y) : Kept p s s' where
  toSameOutside := h.sameOutside (fun x hx => (h₁ x hx).imp fun _ h => h.2)
    (fun x hx => (h₂ x hx).imp fun _ h => h.2.2) h₃ fun x hx => (h₄ x hx).imp fun _ h => h.2
  cur := h.nat _ fun hx => by obtain ⟨y, hy, h⟩ := h₁ _ hx; simp_all
  alive := h.natArray _ fun hx => by obtain ⟨y, hy, hy', h⟩ := h₂ _ hx; simp_all
  ord := h.natArray _ fun hx => by obtain ⟨y, hy, hy', h⟩ := h₂ _ hx; simp_all
  r := h.realArray _ fun hx => by obtain ⟨y, hy, h⟩ := h₄ _ hx; simp_all

variable (p) in
/-- The priority queue that reads all the keys: the time of `deleteMax` is `O(N)`. -/
def scanQueue : Queue p where
  init := scanInit p
  insert := scanInsert p
  increase := scanIncrease p
  deleteMax := scanDeleteMax p
  Is N _ _ s X κ Φ := IsScan p N s X κ ∧ Φ = 0
  initTime N := 3 * N + 2
  opTime := 2
  deleteTime N _ := 7 * N + 4
  congr h hs hκ := ⟨h.1.congr hs hκ, h.2⟩
  mono h _ := h
  init_spec {N M k s} κ hN hM hk := (scanInit_spec κ hN).wp (by omega) fun s' k' h hf hk' =>
    ⟨⟨h, rfl⟩, hf.kept (by simp [scanInit, Program.forLt, Program.natWrites])
      (by simp [scanInit, Program.forLt, Program.natArrayWrites])
      (by simp [scanInit, Program.forLt, Program.realWrites])
      (by simp [scanInit, Program.forLt, Program.realArrayWrites]), by omega⟩
  insert_spec h _ hy hk := (scanInsert_spec h.1 hy).wp (by omega) fun s' k' h' hf hk' =>
    ⟨0, ⟨h', rfl⟩, hf.kept (by simp [scanInsert, Program.natWrites])
      (by simp [scanInsert, Program.natArrayWrites]) (by simp [scanInsert, Program.realWrites])
      (by simp [scanInsert, Program.realArrayWrites]), by
        have := h.2; unfold OpCost; omega⟩
  increase_spec h _ _ hk := (scanIncrease_spec h.1).wp (by omega) fun s' k' h' hf hk' =>
    ⟨0, ⟨h', rfl⟩, hf.kept (by simp [scanIncrease, Program.natWrites])
      (by simp [scanIncrease, Program.natArrayWrites]) (by simp [scanIncrease, Program.realWrites])
      (by simp [scanIncrease, Program.realArrayWrites]), by
        have := h.2; unfold OpCost; omega⟩
  deleteMax_spec h hX hk := (scanDeleteMax_spec h.1 hX).wp (by omega) fun s' k' h' hf hk' =>
    ⟨0, ⟨h'.1, rfl⟩, h'.2.1, h'.2.2,
      hf.kept (by simp [scanDeleteMax, Program.forLt, Program.natWrites])
      (by simp [scanDeleteMax, Program.forLt, Program.natArrayWrites])
      (by simp [scanDeleteMax, Program.forLt, Program.realWrites])
      (by simp [scanDeleteMax, Program.forLt, Program.realArrayWrites]), by
        have := h.2; unfold OpCost; omega⟩

end Scan

end Charikar2000
