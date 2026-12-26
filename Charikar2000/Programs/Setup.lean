module

public import Charikar2000.Programs.Side
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The beginning and the end of the greedy programs

The lists of the edges of each vertex, the degrees, the queue with all the vertices, and at the end
the set that was the best. -/

@[expose] public section

namespace Charikar2000.Programs

open Function Finset
open AlgorithmAnalysis RAM

variable {q L a b : String} {n h M k : ℕ} {s : Memory}

/-! ### The names of the programs -/

/-- The registers and arrays that the programs use besides those under their prefixes. -/
def mainNames : List String :=
  ["n", "m", "u", "v", "w", "t", "b", "e", "z", "z'", "bd", "c", "S", "T", "k"]

/-- No main name starts with `p`. -/
def Fresh (p : String) : Prop := ∀ x ∈ mainNames, ∀ z, x ≠ p ++ z

/-- `s` and `s'` agree on the main names. -/
structure SameMain (s s' : Memory) : Prop where
  nat : ∀ x ∈ mainNames, s'.nat x = s.nat x
  natArray : ∀ x ∈ mainNames, s'.natArray x = s.natArray x
  real : ∀ x ∈ mainNames, s'.real x = s.real x
  realArray : ∀ x ∈ mainNames, s'.realArray x = s.realArray x

theorem SameMain.trans {s s' s'' : Memory} (h : SameMain s s') (h' : SameMain s' s'') :
    SameMain s s'' :=
  ⟨fun x hx => (h'.nat x hx).trans (h.nat x hx),
    fun x hx => (h'.natArray x hx).trans (h.natArray x hx),
    fun x hx => (h'.real x hx).trans (h.real x hx),
    fun x hx => (h'.realArray x hx).trans (h.realArray x hx)⟩

theorem _root_.AlgorithmAnalysis.RAM.AgreeOff.sameMain {s s' : Memory}
    (h : AgreeOff (named q) s s') (hq : Fresh q) : SameMain s s' :=
  have hx x (hx : x ∈ mainNames) : x ∉ named q := notMem_named_iff.2 (hq x hx)
  ⟨fun x h' => h.nat x (hx x h'), fun x h' => h.natArray x (hx x h'),
    fun x h' => h.real x (hx x h'), fun x h' => h.realArray x (hx x h')⟩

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
    Within (emptyLists L) s (3 * n + 3) fun s' =>
      HoldsEntries s' L n ent 0 ∧ AgreeOff (named L) s s' := by
  refine (Within.frame (Within.seq (T := 1) (T' := 3 * n + 2) (R' := fun s' => HoldsEntries s' L n
    ent 0) (R := fun s' => s' = s.setNat (L ++ "h") 0) (Within.setNat rfl) ?_)).mono (by omega)
    fun s' h => ⟨h.1, h.2.agreeOff ⟨by simp [named, Program.forLt, Program.natWrites],
      by simp [named, Program.forLt, Program.natArrayWrites],
      by simp [named, Program.forLt, Program.realWrites],
      by simp [named, Program.forLt, Program.realArrayWrites]⟩⟩
  rintro _ rfl -
  refine (Within.forLt (N := n) (c := 1) (fun j t => t.nat (L ++ "h") = 0 ∧
    ∀ i < j, t.natArray (L ++ "head") i = 0) (hL _) (by simp [hL, hn]) (by simp) ?_).mono
    (by omega) ?_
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
      HoldsEntries s' L n ent (h + M) ∧ AgreeOff (named L) s s' := by
  refine (Within.frame (Within.forLt (c := 5) (fun j t => HoldsEntries t L n ent (h + j) ∧
    t.natArray a = s.natArray a ∧ t.natArray b = s.natArray b ∧ t.realArray "w" = s.realArray "w")
      (hL.m _) hM ?_ ?_)).mono le_rfl fun s' h => ⟨h.1.1.1, h.2.agreeOff
        ⟨by simp [named, Program.forLt, Program.natWrites],
        by simp [named, Program.forLt, Program.natArrayWrites],
        by simp [named, Program.forLt, Program.realWrites],
        by simp [named, Program.forLt, Program.realArrayWrites]⟩⟩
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

/-! ### The first degrees -/

/-- The keys `-d i` of all the vertices, for the degrees `d` counted from the ends `a` of the
edges. -/
def zeroKeys (q : String) : Program := .forLt (q ++ "cur") "n" ((q ++ "r")⟦q ++ "cur"⟧ ≔ᵣ .zero)

/-- Subtracts the weight of each edge `i` from the key of its end `a[i]`. -/
def addKeys (q a : String) : Program :=
  .forLt (q ++ "cur") "m" ((q ++ "r")⟦a⟪q ++ "cur"⟫⟧ ≔ᵣ
    (q ++ "r")⟪a⟪q ++ "cur"⟫⟫ᵣ -ᵣ "w"⟪q ++ "cur"⟫ᵣ)

theorem zeroKeys_spec (hn : s.nat "n" = n) (hq : ∀ z, "n" ≠ q ++ z) :
    Within (zeroKeys q) s (3 * n + 2) fun s' =>
      (∀ i < n, s'.realArray (q ++ "r") i = 0) ∧ AgreeOff (named q) s s' := by
  refine (Within.frame (Within.forLt (c := 1) (fun j t => ∀ i < j, t.realArray (q ++ "r") i = 0)
    (hq _) hn (by simp) ?_)).mono le_rfl fun s' h => ⟨h.1.1, h.2.agreeOff
      ⟨by simp [named, Program.forLt, Program.natWrites],
      by simp [named, Program.forLt, Program.natArrayWrites],
      by simp [named, Program.forLt, Program.realWrites],
      by simp [named, Program.forLt, Program.realArrayWrites]⟩⟩
  intro j t hj hi hN ht
  refine Within.of_wp ?_
  rw [wp_setRealArray]
  refine ⟨le_rfl, by simpa using hi, by simpa using hN, fun i hi' => ?_⟩
  obtain hi' | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi'
  · simp [update_apply, ht i hi']
  · simp [hi]

theorem addKeys_spec (hM : s.nat "m" = M) (hq : EdgeNames q a a) :
    Within (addKeys q a) s (3 * M + 2) fun s' =>
      (∀ y, s'.realArray (q ++ "r") y = s.realArray (q ++ "r") y -
        ∑ e ∈ range M with s.natArray a e = y, s.realArray "w" e) ∧ AgreeOff (named q) s s' := by
  refine (Within.frame (Within.forLt (c := 1) (fun j t => t.natArray a = s.natArray a ∧
    t.realArray "w" = s.realArray "w" ∧ ∀ y, t.realArray (q ++ "r") y = s.realArray (q ++ "r") y -
      ∑ e ∈ range j with s.natArray a e = y, s.realArray "w" e)
    (hq.m _) hM (by simp) ?_)).mono le_rfl fun s' h => ⟨h.1.1.2.2, h.2.agreeOff
      ⟨by simp [named, Program.forLt, Program.natWrites],
      by simp [named, Program.forLt, Program.natArrayWrites],
      by simp [named, Program.forLt, Program.realWrites],
      by simp [named, Program.forLt, Program.realArrayWrites]⟩⟩
  rintro j t hj hi hN ⟨hta, htw, ht⟩
  refine Within.of_wp ?_
  rw [wp_setRealArray]
  refine ⟨le_rfl, by simpa using hi, by simpa using hN, by simpa using hta,
    by simpa [hq.w] using htw, fun y => ?_⟩
  simp only [RAM.NatExpr.eval, RAM.RealExpr.eval, hi, hta, htw, Memory.realArray_setNat,
    Memory.realArray_setRealArray, ite_true, ht, range_add_one, filter_insert]
  by_cases hy : s.natArray a j = y
  · subst hy
    rw [ite_eq_left rfl, sum_insert (by simp), update_self]
    ring
  · rw [ite_eq_right hy, update_of_ne (Ne.symm hy), ht]

/-! ### The sizes -/

/-- The register `z` becomes the number of vertices, and the register `e` the sum of the weights. -/
def totals (z : String) : Program :=
  z ≔ᵣ .zero ;; .forLt "k" "n" (z ≔ᵣ z +ᵣ .one) ;;
  "e" ≔ᵣ .zero ;; .forLt "k" "m" ("e" ≔ᵣ "e" +ᵣ "w"⟪"k"⟫ᵣ)

theorem totals_spec {z : String} (hz : z ≠ "e") (hn : s.nat "n" = n) (hM : s.nat "m" = M) :
    Within (totals z) s (3 * n + 3 * M + 6) fun s' => s'.real z = n ∧
      s'.real "e" = ∑ e ∈ range M, s.realArray "w" e := by
  refine Within.of_wp ?_
  rw [totals, wp_seq, wp_setReal, wp_seq]
  refine ⟨by omega, (Within.forLt (c := 1) (fun j t => t.real z = j) (by decide) (by simpa using hn)
    (by simp) ?_).wp (by omega) ?_⟩
  · rintro j t hj hi hN ht
    refine Within.of_wp ?_
    rw [wp_setReal]
    exact ⟨le_rfl, by simpa using hi, by simpa using hN, by simp [ht]⟩
  rintro t k ⟨ht, -, -⟩ hf hk
  have hM' : t.nat "m" = M := by rw [hf.nat "m" (by simp [Program.forLt, Program.natWrites])]; simpa
  have hw : t.realArray "w" = s.realArray "w" := by
    rw [hf.realArray "w" (by simp [Program.forLt, Program.realArrayWrites])]; rfl
  rw [wp_seq, wp_setReal]
  refine ⟨by omega, (Within.forLt (c := 1) (fun j t => t.real z = n ∧ t.realArray "w" =
    s.realArray "w" ∧ t.real "e" = ∑ e ∈ range j, s.realArray "w" e) (by decide)
      (by simpa using hM') (by simp [hz, ht, hw]) ?_).wp (by omega)
        fun _ _ h _ _ => ⟨h.1.1, h.1.2.2⟩⟩
  rintro j t hj hi hN ⟨h₁, h₂, h₃⟩
  refine Within.of_wp ?_
  rw [wp_setReal]
  exact ⟨le_rfl, by simpa using hi, by simpa using hN, by simpa [hz] using h₁, by simpa using h₂,
    by simp [h₂, h₃, hi, sum_range_succ]⟩

/-! ### The queue with all the vertices -/

/-- Marks all the vertices and inserts them into a new queue, for at most `q.M` increases of keys
and further insertions. The keys are given in `q.r`. -/
def start (Q : Queue q) : Program :=
  (q ++ "N") ≔ "n" ;; Q.init ;;
  .forLt (q ++ "cur") "n" (
    (q ++ "alive")⟦q ++ "cur"⟧ ≔ 𝟏 ;; (q ++ "y") ≔ (q ++ "cur") ;; Q.insert)

/-- The time of `start`. -/
def Queue.startTime (Q : Queue q) (n M : ℕ) : ℕ := Q.initTime (n + M) + (Q.opTime + 4) * n + 3

theorem start_spec {Q : Queue q} {d : Fin n → ℝ} (hn : s.nat "n" = n) (hq : ∀ z, "n" ≠ q ++ z)
    (hM : s.nat (q ++ "M") = M) (hr : ∀ i : Fin n, s.realArray (q ++ "r") i = -d i)
    (hk : Q.startTime n M ≤ k) :
    wp (start Q) (fun s' k' => ∃ Φ', Side Q n (n + M) M s' univ univ d Φ' ∧
      AgreeOff (named q) s s' ∧ OpCost k k' 0 Φ' (Q.startTime n M)) s k := by
  unfold Queue.startTime at hk
  rw [start, wp_seq, wp_setNat, wp_seq]
  refine ⟨by omega, wp_mono (Q.init_spec (N := n) (M := M) (s.realArray (q ++ "r")) (by simp [hn])
    (by simp [hM]) (by omega)) ?_⟩
  rintro s₁ k₁ - ⟨hQ, hs₁, hk₁⟩
  have hs₁' : AgreeOff (named q) s s₁ := (agreeOff_setNat _ _ _).trans hs₁.toAgreeOff
  have hr₁ : s₁.realArray (q ++ "r") = s.realArray (q ++ "r") := hs₁.r
  refine wp_forLt (N := n) (fun j t k' => ∃ Φ, Q.Is n (n + M) (n + M - j) t {x | x < j}
      (s.realArray (q ++ "r")) Φ ∧ (∀ i < j, t.natArray (q ++ "alive") i = 1) ∧
        AgreeOff (named q) s t ∧ t.realArray (q ++ "r") = s.realArray (q ++ "r") ∧
          k₁ + Φ + (Q.opTime + 4) * (n - j) + 1 ≤ k' + (Q.opTime + 4) * n + 2)
    (hq _) (by rw [hs₁'.nat _ (notMem_named_iff.2 hq), hn]) ⟨by omega, 0, ?_⟩ ?_ ?_
  · refine ⟨?_, by simp, hs₁'.trans (agreeOff_setNat _ _ _), hr₁, by simp; omega⟩
    simpa using Q.congr hQ (s' := s₁.setNat (q ++ "cur") 0) (κ' := s.realArray (q ++ "r"))
      ⟨fun z _ h => by simp [h], fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ (by simp)
  · rintro j t k' hj hi hN ⟨Φ, hQ, hal, hs, hrt, hk'⟩
    obtain ⟨e, he⟩ : ∃ e, n - j = e + 1 := ⟨n - j - 1, by omega⟩
    have he' : n - (j + 1) = e := by omega
    rw [he, Nat.mul_succ] at hk'
    simp only [wp_seq, wp_setNatArray, wp_setNat, RAM.NatExpr.eval, Memory.nat_setNatArray, hi]
    set t₁ := (t.setNatArray (q ++ "alive") j (0 + 1)).setNat (q ++ "y") j with ht₁
    have hf : n + M - j = n + M - (j + 1) + 1 := by omega
    rw [hf] at hQ
    have hQ₁ : Q.Is n (n + M) (n + M - (j + 1) + 1) t₁ {x | x < j} (s.realArray (q ++ "r")) Φ :=
      Q.congr hQ ⟨fun z h _ => by simp [ht₁, h], fun z h _ => by simp [ht₁, h], fun _ => rfl,
        fun _ _ => rfl⟩ fun _ _ => rfl
    refine ⟨by omega, by omega, by omega,
      wp_mono (Q.insert_spec hQ₁ (by simp [ht₁]) (by simpa [ht₁] using hj) (by omega)) ?_⟩
    rintro t₂ k₂ - ⟨Φ₂, hQ₂, hk, hk₂⟩
    have hr₁ : t₁.realArray (q ++ "r") = s.realArray (q ++ "r") := hrt
    have hs₁ : AgreeOff (named q) s t₁ := (hs.trans (agreeOff_setNatArray _ _ _ _)).trans
      (agreeOff_setNat _ _ _)
    unfold OpCost at hk₂
    refine ⟨by rw [hk.cur]; simpa [ht₁] using hi,
      by rw [(hs₁.trans hk.toAgreeOff).nat _ (notMem_named_iff.2 hq), hn], by omega, Φ₂, ?_,
      fun i hi' => ?_, (hs₁.trans hk.toAgreeOff).trans (agreeOff_setNat _ _ _), ?_, ?_⟩
    · rw [hr₁, update_eq_self] at hQ₂
      have hX : insert (t₁.nat (q ++ "y")) {x | x < j} = {x | x < j + 1} := by
        ext x; simp [ht₁]; omega
      rw [hX] at hQ₂
      exact Q.congr hQ₂ ⟨fun z _ h => by simp [h], fun _ _ _ => rfl, fun _ => rfl,
        fun _ _ => rfl⟩ fun _ _ => rfl
    · rw [Memory.natArray_setNat, hk.alive]
      obtain hi' | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi'
      · simp [ht₁, update_apply, hal i hi']
      · simp [ht₁]
    · rw [Memory.realArray_setNat, hk.r, hr₁]
    · rw [he']; omega
  · rintro t k' - hN ⟨Φ, hQ, hal, hs, hrt, hk'⟩
    rw [Nat.sub_self, Nat.mul_zero] at hk'
    refine ⟨by omega, Φ, ⟨?_, fun i => by simp [hal i i.isLt], fun i _ => by rw [hrt, hr]⟩, hs, ?_⟩
    · rw [hrt]
      have hX : (Fin.val '' ((univ : Finset (Fin n)) : Set (Fin n))) = {x | x < n} := by
        ext x
        simp only [coe_univ, Set.image_univ, Set.mem_range, Set.mem_ofPred_eq]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun h => ⟨⟨x, h⟩, rfl⟩⟩
      rw [hX]
      simpa using hQ
    · unfold OpCost Queue.startTime
      omega

/-! ### The best set -/

/-- The array `out` marks the best set: the vertices left at the end, and those removed at the time
`b` or later. -/
def extract (q out : String) : Program :=
  .forLt (q ++ "cur") "n"
    (.cond ((q ++ "alive")⟪q ++ "cur"⟫ =ₙ 𝟏) (out⟦q ++ "cur"⟧ ≔ 𝟏)
      (.cond ((q ++ "ord")⟪q ++ "cur"⟫ <ₙ "b") (out⟦q ++ "cur"⟧ ≔ 𝟎) (out⟦q ++ "cur"⟧ ≔ 𝟏)))

/-- The bookkeeping of the best set. `S` is the set of the vertices left at the time `t`, and `S₀`
that at the time `b ≤ t`: the vertices of `S₀` are those of `S` and those removed at the time `b` or
later. -/
structure Times (S S₀ : Finset (Fin n)) (ord : ℕ → ℕ) (b t : ℕ) : Prop where
  le : b ≤ t
  lt : ∀ i : Fin n, i ∉ S → ord i < t
  mem_iff : ∀ i : Fin n, i ∈ S₀ ↔ i ∈ S ∨ b ≤ ord i

variable {S S₀ : Finset (Fin n)} {ord : ℕ → ℕ} {b₀ t : ℕ}

/-- At the time `0` all the vertices are left. -/
theorem Times.start (ord : ℕ → ℕ) : Times (univ : Finset (Fin n)) univ ord 0 0 :=
  ⟨le_rfl, by simp, by simp⟩

/-- A vertex is removed at the time `t`. -/
theorem Times.remove (h : Times S S₀ ord b₀ t) {i : Fin n} (hi : i ∈ S) :
    Times (S.erase i) S₀ (update ord i t) b₀ (t + 1) := by
  refine ⟨h.le.trans (Nat.le_succ t), fun j hj => ?_, fun j => ?_⟩
  · by_cases hji : j = i
    · simp [hji]
    · have : (j : ℕ) ≠ i := fun h => hji (Fin.val_injective h)
      rw [update_of_ne this]
      exact (h.lt j fun hj' => hj (mem_erase.2 ⟨hji, hj'⟩)).trans (Nat.lt_succ_self t)
  · by_cases hji : j = i
    · subst hji; simp [h.le, (h.mem_iff j).2 (.inl hi)]
    · have : (j : ℕ) ≠ i := fun h => hji (Fin.val_injective h)
      rw [update_of_ne this, h.mem_iff, mem_erase]
      simp [hji]

/-- An iteration that removes no vertex. -/
theorem Times.keep (h : Times S S₀ ord b₀ t) : Times S S₀ ord b₀ (t + 1) :=
  ⟨h.le.trans (Nat.le_succ t), fun i hi => (h.lt i hi).trans (Nat.lt_succ_self t), h.mem_iff⟩

/-- The set of the vertices left becomes the best one. -/
theorem Times.best (h : Times S S₀ ord b₀ t) : Times S S ord t t :=
  ⟨le_rfl, h.lt, fun i => ⟨.inl, fun hi => by_contra fun hi' =>
    absurd (hi.resolve_left hi') (h.lt i hi').not_ge⟩⟩

theorem extract_spec {out : String} (hn : s.nat "n" = n) (hq : ∀ z, "n" ≠ q ++ z)
    (hb : ∀ z, "b" ≠ q ++ z) (hout : ∀ z, out ≠ q ++ z)
    (hS : ∀ i : Fin n, s.natArray (q ++ "alive") i = 1 ↔ i ∈ S)
    (h : Times S S₀ (s.natArray (q ++ "ord")) (s.nat "b") t) :
    Within (extract q out) s (5 * n + 2) fun s' => s'.marked n out = S₀ := by
  refine (Within.forLt (c := 3) (fun j t => t.nat "b" = s.nat "b" ∧
    t.natArray (q ++ "alive") = s.natArray (q ++ "alive") ∧
    t.natArray (q ++ "ord") = s.natArray (q ++ "ord") ∧
    ∀ i : Fin n, i < j → (t.natArray out i = 1 ↔ i ∈ S₀)) (hq _) hn
    ⟨by simp [hb], rfl, rfl, by simp⟩ ?_).mono (by omega) ?_
  · rintro j t hj hi hN ⟨htb, h₁, h₂, h₃⟩
    have write : ∀ v : ℕ, (v = 1 ↔ (⟨j, hj⟩ : Fin n) ∈ S₀) → ∀ i : Fin n, i < j + 1 →
        (update (t.natArray out) j v i = 1 ↔ i ∈ S₀) := by
      intro v hv i hi'
      obtain hi' | hi' := Nat.lt_succ_iff_lt_or_eq.1 hi'
      · rw [update_of_ne hi'.ne]; exact h₃ i hi'
      · obtain rfl : i = ⟨j, hj⟩ := Fin.ext hi'
        simpa using hv
    have hSj := hS ⟨j, hj⟩
    have hmem := h.mem_iff ⟨j, hj⟩
    simp only at hSj hmem
    refine Within.of_wp ?_
    simp [wp_cond, hi, h₁, h₂, htb, hN, (hout _).symm, hb]
    refine ⟨fun h' => ?_, fun h' => ⟨fun h'' => ?_, fun h'' => ?_⟩⟩ <;>
      refine fun i hi => write _ ?_ i (Nat.lt_succ_of_le hi)
    · simp [hmem, hSj.1 h']
    · simp [hmem, ← hSj, h', h'']
    · simp [hmem, h'']
  · rintro t ⟨⟨-, -, -, h⟩, -, -⟩
    ext i
    simp [RAM.Memory.marked, h i i.isLt]

end Charikar2000.Programs
