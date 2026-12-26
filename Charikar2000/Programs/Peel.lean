module

public import Charikar2000.Programs.Bounds
public import Charikar2000.Section3.Greedy

/-! # The greedy algorithm for `f(G)` as a program

`peel Q L` runs the greedy algorithm of Section 3 with the priority queue `Q`: the vertices left are
in the queue, with their degrees, and each iteration removes one of least degree and lowers the
degrees of its neighbors. The registers `e` and `z` have the weight of the edges left and the number
of vertices left, and `bd` is the best density so far, reached at the time `b`. -/

@[expose] public section

open Function Finset
open AlgorithmAnalysis RAM

variable {q L : String} {n : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}

namespace Charikar2000.Programs

/-- An iteration of the greedy algorithm. -/
def peelStep (Q : Queue q) (L : String) : Program :=
  Q.deleteMax ;; remove q ;;
  "e" ≔ᵣ "e" +ᵣ (q ++ "r")⟪q ++ "x"⟫ᵣ ;; "z" ≔ᵣ "z" -ᵣ .one ;; "t" ≔ .succ "t" ;;
  relax Q L (q ++ "x") ;;
  .cond ("bd" <ᵣ "e" /ᵣ "z") ("bd" ≔ᵣ "e" /ᵣ "z" ;; "b" ≔ "t") .skip

/-- The greedy algorithm for `f(G)`. The array `S` marks the set returned. -/
def peel (Q : Queue q) (L : String) : Program :=
  totals "z" ;; emptyLists L ;; addEntries L "u" "v" ;; addEntries L "v" "u" ;;
  zeroKeys q ;; addKeys q "u" ;; addKeys q "v" ;; (q ++ "M") ≔ (L ++ "h") ;; start Q ;;
  "t" ≔ 𝟎 ;; "b" ≔ 𝟎 ;; "bd" ≔ᵣ "e" /ᵣ "z" ;;
  .loop (.zero <ᵣ "z") (peelStep Q L) ;; extract q "S"

end Charikar2000.Programs

namespace Charikar2000.Weighted.Programs

open Charikar2000.Programs

open scoped Classical in
/-- The removal of a vertex lowers the degrees of its neighbors. -/
theorem degreeIn_erase (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) (j : Fin n) : degreeIn G w (S.erase i) j =
      degreeIn G w S j - if G.Adj j i then w s(j, i) else 0 := by
  simp only [degreeIn, sum_filter]
  rw [← sum_erase_add _ _ hi]
  ring

/-- The removal of a vertex removes its edges. -/
theorem sum_inducedEdges_erase (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    ∑ e ∈ inducedEdges G (S.erase i), w e = ∑ e ∈ inducedEdges G S, w e - degreeIn G w S i := by
  classical
  have h1 := sum_degreeIn G w (S.erase i)
  have h2 := sum_degreeIn G w S
  rw [← sum_erase_add _ _ hi] at h2
  simp only [degreeIn_erase G w hi, sum_sub_distrib] at h1
  have h3 : ∑ j ∈ S.erase i, (if G.Adj j i then w s(j, i) else 0) = degreeIn G w S i := by
    rw [degreeIn, sum_filter, ← sum_erase_add _ _ hi]
    simp [G.adj_comm i, Sym2.eq_swap (a := i)]
  linarith

/-! ### The loop -/

/-- The invariant of the loop: `S` is the set of vertices left, `l` lists the sets before it, and
`S₀` is the best one. `D` bounds the time of an iteration, but for the edges of the vertex that it
removes. -/
structure PeelInv (Q : Queue q) (L : String) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (B : ℕ) (len : Fin n → ℕ) (W : Fin n → Fin n → ℝ) (s : Memory) (S S₀ : Finset (Fin n))
    (l : List (Finset (Fin n))) (Φ : ℕ) : Prop where
  side : Side Q n B (∑ i ∈ S, len i) s S S (degreeIn G w S) Φ
  lists : HoldsLists s L len W
  run : GreedyRun G w (S :: l)
  weight : s.real "e" = ∑ e ∈ inducedEdges G S, w e
  size : s.real "z" = #S
  times : Times S S₀ (s.natArray (q ++ "ord")) (s.nat "b") (s.nat "t")
  best : s.real "bd" = density G w S₀
  mem : S₀ ∈ S :: l
  le : ∀ S' ∈ S :: l, density G w S' ≤ density G w S₀
  nonempty : Nonempty (Fin n) → S₀.Nonempty
  vertices : s.nat "n" = n

open scoped Classical in
/-- An iteration keeps the invariant. -/
theorem peelStep_spec {Q : Queue q} {B k Φ : ℕ} {len : Fin n → ℕ} {s : Memory}
    {S S₀ : Finset (Fin n)} {l : List (Finset (Fin n))} (hw : IsWeight G w) (hq : Fresh q)
    (hL : Fresh L) (hLq : Apart L q)
    (h : PeelInv Q L G w B len (fun j i => if G.Adj j i then w s(j, i) else 0) s S S₀ l Φ)
    (hS : S.Nonempty)
    (hk : Φ + ∑ i ∈ S, ((Q.opTime + 5) * len i + (Q.deleteTime n B + 11)) ≤ k) :
    wp (peelStep Q L) (fun s' k' => ∃ S' S₀' l' Φ', #S' < #S ∧
      PeelInv Q L G w B len (fun j i => if G.Adj j i then w s(j, i) else 0) s' S' S₀' l' Φ' ∧
        k + Φ' + ∑ i ∈ S', ((Q.opTime + 5) * len i + (Q.deleteTime n B + 11)) + 1 ≤
          k' + Φ + ∑ i ∈ S, ((Q.opTime + 5) * len i + (Q.deleteTime n B + 11))) s k := by
  have hside := h.side
  obtain ⟨i₀, hi₀⟩ := hS
  have hk₀ : Q.deleteTime n B + 11 ≤ ∑ i ∈ S, ((Q.opTime + 5) * len i + (Q.deleteTime n B + 11)) :=
    le_trans (Nat.le_add_left _ _) (single_le_sum
      (f := fun i => (Q.opTime + 5) * len i + (Q.deleteTime n B + 11)) (fun _ _ => Nat.zero_le _)
      hi₀)
  rw [peelStep, wp_seq]
  refine wp_mono (pop_spec hside ⟨i₀, hi₀⟩ (by omega)) ?_
  rintro s₁ k₁ - ⟨Φ₁, i, hi, hx₁, hmin, h₁, hs₁, hk₁⟩
  -- the budget: the part of the vertex `i`
  have hsum := sum_erase_add S (fun i => (Q.opTime + 5) * len i + (Q.deleteTime n B + 11)) hi
  have hlen := sum_erase_add S len hi
  rw [← hsum] at hk ⊢
  unfold OpCost at hk₁
  rw [wp_seq]
  refine wp_mono (remove_spec h₁ hx₁ (by omega)) ?_
  rintro s₂ k₂ - ⟨h₂, hs₂, hnat₂, hreal₂, hord₂, hk₂⟩
  have hs₂' : AgreeOff (named q) s s₂ := hs₁.toAgreeOff.trans hs₂
  simp only [wp_seq, wp_setReal, wp_setNat]
  refine ⟨by omega, by omega, by omega, ?_⟩
  set s₅ := (((s₂.setReal "e" _).setReal "z" _).setNat "t" _) with hs₅
  have hq₅ : SameUnder q s₂ s₅ := ((sameUnder_setReal (hq "e" (by simp [mainNames])) _ _).trans
    (sameUnder_setReal (hq "z" (by simp [mainNames])) _ _)).trans
      (sameUnder_setNat (hq "t" (by simp [mainNames])) _ _)
  have hL₅ : SameUnder L s₂ s₅ := ((sameUnder_setReal (hL "e" (by simp [mainNames])) _ _).trans
    (sameUnder_setReal (hL "z" (by simp [mainNames])) _ _)).trans
      (sameUnder_setNat (hL "t" (by simp [mainNames])) _ _)
  have hx₅ : s₅.nat (q ++ "x") = i := by rw [hq₅.nat, hnat₂, hx₁]
  have hr : s₂.realArray (q ++ "r") i = -degreeIn G w S i := by rw [hreal₂, h₁.key i hi]
  rw [← hlen] at h₂
  refine wp_mono (relax_spec hLq (h₂.congr hq₅) ((h.lists.congr (hs₂'.sameUnder hLq)).congr hL₅) hx₅
    (by omega)) ?_
  rintro s₆ k₆ - ⟨Φ₆, h₆, hs₆, hord₆, hk₆⟩
  unfold OpCost at hk₆
  have hd : (fun j => degreeIn G w S j - if G.Adj j i then w s(j, i) else 0) =
      degreeIn G w (S.erase i) := funext fun j => (degreeIn_erase G w hi j).symm
  rw [hd] at h₆
  have main : ∀ x ∈ mainNames, ∀ z, x ≠ q ++ z := hq
  have hm₂ := hs₂'.sameMain hq
  have hm₆ := hs₆.sameMain hq
  have he₆ : s₆.real "e" = ∑ e ∈ inducedEdges G (S.erase i), w e := by
    rw [hm₆.real "e" (by simp [mainNames]), sum_inducedEdges_erase G w hi, ← h.weight,
      ← hm₂.real "e" (by simp [mainNames])]
    simp [hs₅, hnat₂, hx₁, hr, sub_eq_add_neg]
  have hz₆ : s₆.real "z" = #(S.erase i) := by
    rw [hm₆.real "z" (by simp [mainNames]), card_erase_of_mem hi,
      Nat.cast_sub (card_pos.2 ⟨i, hi⟩), Nat.cast_one, ← h.size,
      ← hm₂.real "z" (by simp [mainNames])]
    simp [hs₅]
  have ht₆ : s₆.nat "t" = s.nat "t" + 1 := by
    rw [hm₆.nat "t" (by simp [mainNames]), ← hm₂.nat "t" (by simp [mainNames])]
    simp [hs₅]
  have hb₆ : s₆.nat "b" = s.nat "b" := by
    rw [hm₆.nat "b" (by simp [mainNames]), ← hm₂.nat "b" (by simp [mainNames])]
    simp [hs₅]
  have hbd₆ : s₆.real "bd" = density G w S₀ := by
    rw [hm₆.real "bd" (by simp [mainNames]), ← h.best, ← hm₂.real "bd" (by simp [mainNames])]
    simp [hs₅]
  have hn₆ : s₆.nat "n" = n := by
    rw [hm₆.nat "n" (by simp [mainNames]), ← h.vertices, ← hm₂.nat "n" (by simp [mainNames])]
    simp [hs₅]
  have hL₆ := ((h.lists.congr (hs₂'.sameUnder hLq)).congr hL₅).congr (hs₆.sameUnder hLq)
  have hT₆ : Times (S.erase i) S₀ (s₆.natArray (q ++ "ord")) (s.nat "b") (s.nat "t" + 1) := by
    have := h.times.remove hi
    rwa [hord₆, hq₅.natArray, hord₂, hs₁.ord, (hs₁.sameMain hq).nat "t" (by simp [mainNames])]
  have hrun : GreedyRun G w (S.erase i :: S :: l) := by
    convert GreedyRun.iteration h.run hi hmin
  have hcard : #(S.erase i) < #S := card_erase_lt_of_mem hi
  have hdens : s₆.real "e" / s₆.real "z" = density G w (S.erase i) := by rw [he₆, hz₆, density]
  rw [wp_cond]
  simp only [wp_seq, wp_setReal, wp_setNat, wp_skip, RAM.Test.Holds, RAM.RealExpr.eval,
    RAM.NatExpr.eval, hdens, hbd₆]
  refine ⟨by omega, fun hlt => ⟨by omega, by omega, S.erase i, S.erase i, S :: l, Φ₆, hcard, ?_,
    by omega⟩, fun hle => ⟨by omega, S.erase i, S₀, S :: l, Φ₆, hcard, ?_, by omega⟩⟩
  · have hq₈ := (sameUnder_setReal (hq "bd" (by simp [mainNames])) s₆
      (density G w (S.erase i))).trans (sameUnder_setNat (hq "b" (by simp [mainNames])) _
        ((s₆.setReal "bd" (density G w (S.erase i))).nat "t"))
    have hL₈ := (sameUnder_setReal (hL "bd" (by simp [mainNames])) s₆
      (density G w (S.erase i))).trans (sameUnder_setNat (hL "b" (by simp [mainNames])) _
        ((s₆.setReal "bd" (density G w (S.erase i))).nat "t"))
    refine ⟨h₆.congr hq₈, hL₆.congr hL₈, hrun, by simpa using he₆, by simpa using hz₆, ?_,
      by simp, List.mem_cons_self, ?_, fun _ => ?_, by simpa using hn₆⟩
    · rw [hq₈.natArray]
      simpa [ht₆] using hT₆.best
    · rintro S' hS'
      obtain rfl | hS' := List.mem_cons.1 hS'
      exacts [le_rfl, (h.le S' hS').trans hlt.le]
    · by_contra h0
      rw [not_nonempty_iff_eq_empty] at h0
      rw [h0, density_empty] at hlt
      exact absurd hlt (density_nonneg hw _).not_gt
  · refine ⟨h₆, hL₆, hrun, he₆, hz₆, by rwa [hb₆, ht₆], hbd₆, List.mem_cons_of_mem _ h.mem, ?_,
      h.nonempty, hn₆⟩
    rintro S' hS'
    obtain rfl | hS' := List.mem_cons.1 hS'
    exacts [not_lt.1 hle, h.le S' hS']

/-! ### The whole program -/

/-- The entries of the lists: each edge has one in the list of each of its ends. -/
def entries (s : Memory) (e : ℕ) : ℕ × ℕ × ℝ :=
  if e < s.nat "m" then (s.natArray "v" e, s.natArray "u" e, s.realArray "w" e)
  else (s.natArray "u" (e - s.nat "m"), s.natArray "v" (e - s.nat "m"),
    s.realArray "w" (e - s.nat "m"))

/-- The number of entries of the vertex `i`. -/
noncomputable def entryCount (s : Memory) (i : Fin n) : ℕ :=
  #{e ∈ range (0 + s.nat "m" + s.nat "m") | (entries s e).1 = i}

open scoped Classical in
/-- The lists of the entries hold the weights of the edges. -/
theorem holdsLists_entries {s s' : Memory} (hw : IsWeight G w) (h : s.HoldsWeightedGraph G w)
    (hs : HoldsEntries s' L n (entries s) (0 + s.nat "m" + s.nat "m")) :
    HoldsLists s' L (entryCount (n := n) s) fun j i => if G.Adj j i then w s(j, i) else 0 := by
  have hent : ∀ e < 0 + s.nat "m" + s.nat "m", (entries s e).2.1 < n ∧ 0 ≤ (entries s e).2.2 := by
    intro e he
    unfold entries
    split_ifs with h'
    · exact ⟨(h.lt h').1, h.weight_nonneg hw h'⟩
    · exact ⟨(h.lt (by omega)).2, h.weight_nonneg hw (by omega)⟩
  refine (congrArg (HoldsLists s' L (entryCount (n := n) s)) ?_).mpr (hs.holdsLists hent)
  funext j i
  rw [← h.sum_weight j i]
  simp only [sum_filter]
  rw [zero_add, sum_range_add]
  congr 1
  · exact sum_congr rfl fun k hk => by simp [entries, mem_range.1 hk]
  · exact sum_congr rfl fun k hk => by simp [entries]

theorem sum_entryCount {s : Memory} (h : s.HoldsWeightedGraph G w) :
    ∑ i : Fin n, entryCount s i = 2 * s.nat "m" := by
  refine (sum_card_entries fun e he => ?_).trans (by ring)
  unfold entries
  split_ifs with h'
  · exact (h.lt h').2
  · exact (h.lt (by omega)).1

/-- The time of `peel`, for `n` vertices and `m` edges. -/
def peelTime (Q : Queue q) (n m : ℕ) : ℕ :=
  Q.startTime n (2 * m) + (Q.opTime + 5) * (2 * m) + n * (Q.deleteTime n (n + 2 * m) + 11) +
    14 * n + 23 * m + 30

theorem peel_spec {Q : Queue q} {s : Memory} (hw : IsWeight G w) (hq : Fresh q) (hL : Fresh L)
    (hLq : Apart L q) (h : s.HoldsWeightedGraph G w) :
    Within (peel Q L) s (peelTime Q n (s.nat "m")) fun s' =>
      IsGreedyOutput G w (s'.marked n "S") := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, s.nat "m" = M := ⟨_, rfl⟩
  have hn := h.vertices
  refine Within.of_wp ?_
  rw [peelTime, hM, peel, wp_seq]
  -- the totals and the lists
  refine (totals_spec (by decide) hn hM).wp (by omega) ?_
  rintro s₁ k₁ ⟨hz₁, he₁⟩ hf₁ hk₁
  have hs₁ : ∀ x ∈ ["n", "m", "u", "v", "w"], s₁.nat x = s.nat x ∧ s₁.natArray x = s.natArray x ∧
      s₁.realArray x = s.realArray x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    refine ⟨hf₁.nat _ ?_, hf₁.natArray _ ?_, hf₁.realArray _ ?_⟩ <;>
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        simp [totals, Program.forLt, Program.natWrites, Program.natArrayWrites,
          Program.realArrayWrites]
  obtain ⟨hn₁, -, -⟩ := hs₁ "n" (by simp)
  obtain ⟨hm₁, -, -⟩ := hs₁ "m" (by simp)
  obtain ⟨-, hu₁, -⟩ := hs₁ "u" (by simp)
  obtain ⟨-, hv₁, -⟩ := hs₁ "v" (by simp)
  obtain ⟨-, -, hw₁⟩ := hs₁ "w" (by simp)
  rw [wp_seq]
  refine (emptyLists_spec (hn₁.trans hn) (hL "n" (by simp [mainNames])) (entries s)).wp
    (by omega) ?_
  rintro s₂ k₂ ⟨hE₂, hs₂⟩ - hk₂
  have hs₂ := hs₂.sameMain hL
  have ent₁ : ∀ j < M, entries s (0 + j) = (s₂.natArray "v" j, s₂.natArray "u" j,
      s₂.realArray "w" j) := fun j hj => by
    rw [hs₂.natArray _ (by simp [mainNames]), hs₂.natArray _ (by simp [mainNames]),
      hs₂.realArray _ (by simp [mainNames]), hu₁, hv₁, hw₁]
    simp [entries, hM, hj]
  rw [wp_seq]
  refine (addEntries_spec ((hs₂.nat _ (by simp [mainNames])).trans (hm₁.trans hM)) hE₂
    ⟨hL "u" (by simp [mainNames]), hL "v" (by simp [mainNames]), hL "w" (by simp [mainNames]),
      hL "m" (by simp [mainNames])⟩ ent₁).wp (by omega) ?_
  rintro s₃ k₃ ⟨hE₃, hs₃⟩ - hk₃
  have hs₃ := hs₂.trans (hs₃.sameMain hL)
  have ent₂ : ∀ j < M, entries s (0 + M + j) = (s₃.natArray "u" j, s₃.natArray "v" j,
      s₃.realArray "w" j) := fun j hj => by
    rw [hs₃.natArray _ (by simp [mainNames]), hs₃.natArray _ (by simp [mainNames]),
      hs₃.realArray _ (by simp [mainNames]), hu₁, hv₁, hw₁]
    simp [entries, hM]
  rw [wp_seq]
  refine (addEntries_spec ((hs₃.nat _ (by simp [mainNames])).trans (hm₁.trans hM)) hE₃
    ⟨hL "v" (by simp [mainNames]), hL "u" (by simp [mainNames]), hL "w" (by simp [mainNames]),
      hL "m" (by simp [mainNames])⟩ ent₂).wp (by omega) ?_
  rintro s₄ k₄ ⟨hE₄, hs₄⟩ - hk₄
  have hs₄ := hs₃.trans (hs₄.sameMain hL)
  -- the degrees
  rw [wp_seq]
  refine (zeroKeys_spec ((hs₄.nat _ (by simp [mainNames])).trans (hn₁.trans hn))
    (hq "n" (by simp [mainNames]))).wp (by omega) ?_
  rintro s₅ k₅ ⟨hr₅, hq₅⟩ - hk₅
  have hs₅ := hs₄.trans (hq₅.sameMain hq)
  rw [wp_seq]
  refine (addKeys_spec (a := "u") ((hs₅.nat _ (by simp [mainNames])).trans (hm₁.trans hM))
    ⟨hq "u" (by simp [mainNames]), hq "u" (by simp [mainNames]), hq "w" (by simp [mainNames]),
      hq "m" (by simp [mainNames])⟩).wp (by omega) ?_
  rintro s₆ k₆ ⟨hr₆, hq₆⟩ - hk₆
  have hs₆ := hs₅.trans (hq₆.sameMain hq)
  rw [wp_seq]
  refine (addKeys_spec (a := "v") ((hs₆.nat _ (by simp [mainNames])).trans (hm₁.trans hM))
    ⟨hq "v" (by simp [mainNames]), hq "v" (by simp [mainNames]), hq "w" (by simp [mainNames]),
      hq "m" (by simp [mainNames])⟩).wp (by omega) ?_
  rintro s₇ k₇ ⟨hr₇, hq₇⟩ - hk₇
  have hs₇ := hs₆.trans (hq₇.sameMain hq)
  have hkey : ∀ i : Fin n, s₇.realArray (q ++ "r") i = -degreeIn G w univ i := by
    intro i
    rw [hr₇, hr₆, hr₅ i i.isLt, h.degreeIn_univ i, hM, hs₅.natArray _ (by simp [mainNames]),
      hs₅.realArray _ (by simp [mainNames]), hs₆.natArray _ (by simp [mainNames]),
      hs₆.realArray _ (by simp [mainNames]), hu₁, hv₁, hw₁]
    ring
  -- the queue
  simp only [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  have hLh : s₇.nat (L ++ "h") = 2 * M := by
    rw [(((hq₅.trans hq₆).trans hq₇).sameUnder hLq).nat "h", hE₄.size]; ring
  have hq₈ := agreeOff_setNat (p := q) "M" s₇ (s₇.nat (L ++ "h"))
  have hs₈ := hs₇.trans (hq₈.sameMain hq)
  refine wp_mono (start_spec (n := n) (M := 2 * M) (d := degreeIn G w univ)
    ((hs₈.nat _ (by simp [mainNames])).trans (hn₁.trans hn)) (hq "n" (by simp [mainNames]))
    (by simpa using hLh) hkey (by omega)) ?_
  rintro s₉ k₉ - ⟨Φ, hS₉, hq₉, hk₉⟩
  have hs₉ := hs₈.trans (hq₉.sameMain hq)
  unfold OpCost at hk₉
  have hlists := (holdsLists_entries hw h (hM ▸ hE₄)).congr
    ((((hq₅.trans hq₆).trans hq₇).trans (hq₈.trans hq₉)).sameUnder hLq)
  have hcount := sum_entryCount h
  -- the first best set
  simp only [wp_seq, wp_setNat, wp_setReal]
  refine ⟨by omega, by omega, by omega, ?_⟩
  set s₁₂ := ((s₉.setNat "t" _).setNat "b" _).setReal "bd" _ with hs₁₂
  have he₉ : s₉.real "e" = ∑ e ∈ inducedEdges G univ, w e := by
    rw [hs₉.real _ (by simp [mainNames]), he₁, ← h.sum_weights, hM]
  have hz₉ : s₉.real "z" = #(univ : Finset (Fin n)) := by
    rw [hs₉.real _ (by simp [mainNames]), hz₁, card_univ, Fintype.card_fin]
  have hq₁₂ : SameUnder q s₉ s₁₂ := ((sameUnder_setNat (hq "t" (by simp [mainNames])) _ _).trans
    (sameUnder_setNat (hq "b" (by simp [mainNames])) _ _)).trans
      (sameUnder_setReal (hq "bd" (by simp [mainNames])) _ _)
  have hL₁₂ : SameUnder L s₉ s₁₂ := ((sameUnder_setNat (hL "t" (by simp [mainNames])) _ _).trans
    (sameUnder_setNat (hL "b" (by simp [mainNames])) _ _)).trans
      (sameUnder_setReal (hL "bd" (by simp [mainNames])) _ _)
  have hside : Side Q n (n + 2 * M) (∑ i : Fin n, entryCount s i) s₉ univ univ
      (degreeIn G w univ) Φ := by
    rw [hcount, hM]; exact hS₉
  have hinv : PeelInv Q L G w (n + 2 * M) (entryCount s)
      (fun j i => if G.Adj j i then w s(j, i) else 0) s₁₂ univ univ [] Φ := by
    refine ⟨hside.congr hq₁₂, hlists.congr hL₁₂, .start, by simpa [hs₁₂] using he₉,
      by simpa [hs₁₂] using hz₉, by simpa [hs₁₂] using Times.start _, ?_, List.mem_cons_self,
      by simp, fun _ => univ_nonempty, ?_⟩
    · simp [hs₁₂, he₉, hz₉, density]
    · simpa [hs₁₂] using (hs₉.nat "n" (by simp [mainNames])).trans (hn₁.trans hn)
  -- the loop
  refine wp_loop (fun s' k' => ∃ S S₀ l Φ, PeelInv Q L G w (n + 2 * M) (entryCount s)
    (fun j i => if G.Adj j i then w s(j, i) else 0) s' S S₀ l Φ ∧ Φ + ∑ i ∈ S,
      ((Q.opTime + 5) * entryCount s i + (Q.deleteTime n (n + 2 * M) + 11)) + (5 * n + 3) ≤ k')
    ⟨univ, univ, [], Φ, hinv, ?_⟩ ?_
  · rw [sum_add_distrib, ← mul_sum, hcount, hM]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  rintro s' k' ⟨S, S₀, l, Φ', hI, hk'⟩
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · have hS : S.Nonempty := by
      simpa [RAM.Test.Holds, hI.size, card_pos] using hb
    refine wp_mono (peelStep_spec hw hq hL hLq hI hS (by omega)) ?_
    rintro s'' k'' - ⟨S', S₀', l', Φ'', -, hI', hk''⟩
    exact ⟨S', S₀', l', Φ'', hI', by omega⟩
  · have hS : S = ∅ := by
      simpa [RAM.Test.Holds, hI.size] using hb
    subst hS
    refine (extract_spec hI.vertices (hq "n" (by simp [mainNames])) (hq "b" (by simp [mainNames]))
      (hq "S" (by simp [mainNames])) hI.side.alive hI.times).wp (by omega) ?_
    rintro s'' k'' hS₀ - -
    rw [hS₀]
    exact ⟨hI.nonempty, ∅ :: l, hI.run, List.mem_cons_self, hI.mem, hI.le⟩

/-! ### The time with each priority queue -/

open External.FredmanTarjan1984

theorem peelTime_scan {n m : ℕ} (hm : m ≤ n ^ 2) :
    peelTime (scanQueue q) n m ≤ 88 * (n ^ 2 + 1) := by
  have h := Nat.le_self_pow (n := 2) (by norm_num) n
  simp only [peelTime, Queue.startTime, scanQueue]
  nlinarith

theorem peelTime_heap (q : String) : ∃ C : ℕ, ∀ n m : ℕ, m ≤ n ^ 2 →
    peelTime (heapQueue q) n m ≤ C * (m + n * Nat.log 2 n + 1) := by
  obtain ⟨c₁, h₁⟩ : ∃ c, ∀ N, (heapQueue q).initTime N = c * (N + 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨c₂, h₂⟩ : ∃ c, ∀ N B, (heapQueue q).deleteTime N B = c * (Nat.log 2 B + 1) :=
    ⟨_, fun _ _ => rfl⟩
  refine ⟨4 * c₁ + 3 * (heapQueue q).opTime + 8 * c₂ + 100, fun n m hm => ?_⟩
  have hn := le_mul_log n
  have hB := log_le (n := n) (B := n + 2 * m) (by
    have := Nat.le_self_pow (n := 2) (by norm_num) n
    omega)
  have hl : n * (c₂ * (Nat.log 2 (n + 2 * m) + 1) + 11) ≤
      n * (c₂ * (2 * Nat.log 2 n + 3 + 1) + 11) := by gcongr
  simp only [peelTime, Queue.startTime, h₁, h₂]
  generalize (heapQueue q).opTime = P
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left hl _) _) _) _).trans ?_
  generalize Nat.log 2 n = l at hn
  have h1 : c₁ * n ≤ c₁ * (n * l + 1) := by gcongr
  have h2 : P * n ≤ P * (n * l + 1) := by gcongr
  have h3 : c₂ * n ≤ c₂ * (n * l + 1) := by gcongr
  nlinarith [Nat.zero_le (c₁ * m), Nat.zero_le (P * m), Nat.zero_le (c₂ * m), Nat.zero_le (n * l),
    Nat.zero_le (c₁ * (n * l)), Nat.zero_le (P * (n * l)), Nat.zero_le (c₂ * (n * l))]

end Charikar2000.Weighted.Programs
