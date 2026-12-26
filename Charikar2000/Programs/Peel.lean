module

public import Charikar2000.Programs.Setup
public import Charikar2000.Section3.Greedy

/-! # The greedy algorithm for `f(G)` as a program

`peel Q L` runs the greedy algorithm of Section 3 with the priority queue `Q`: the vertices left are
in the queue, with their degrees, and each iteration removes one of least degree and lowers the
degrees of its neighbors. The registers `e` and `z` have the weight of the edges left and the number
of vertices left, and `bd` is the best density so far, reached at the time `b`. -/

@[expose] public section

namespace Charikar2000

open Function Finset

/-- The registers and arrays that the programs use besides those under their prefixes. -/
def mainNames : List String :=
  ["n", "m", "u", "v", "w", "t", "b", "e", "z", "z'", "bd", "c", "S", "T", "k"]

/-- No main name starts with `p`. -/
def Fresh (p : String) : Prop := ∀ x ∈ mainNames, ∀ z, x ≠ p ++ z

variable {q L : String} {n : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}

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

namespace Weighted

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
      (f := fun i => (Q.opTime + 5) * len i + (Q.deleteTime n B + 11)) (fun _ _ => Nat.zero_le _) hi₀)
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
  have hs₂' : SameOutside q s s₂ := hs₁.toSameOutside.trans hs₂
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
  have he₆ : s₆.real "e" = ∑ e ∈ inducedEdges G (S.erase i), w e := by
    rw [hs₆.real _ (hq "e" (by simp [mainNames])), sum_inducedEdges_erase G w hi, ← h.weight,
      ← hs₂'.real _ (hq "e" (by simp [mainNames]))]
    simp [hs₅, hnat₂, hx₁, hr, sub_eq_add_neg]
  have hz₆ : s₆.real "z" = #(S.erase i) := by
    rw [hs₆.real _ (hq "z" (by simp [mainNames])), card_erase_of_mem hi,
      Nat.cast_sub (card_pos.2 ⟨i, hi⟩), Nat.cast_one, ← h.size,
      ← hs₂'.real _ (hq "z" (by simp [mainNames]))]
    simp [hs₅]
  have ht₆ : s₆.nat "t" = s.nat "t" + 1 := by
    rw [hs₆.nat _ (hq "t" (by simp [mainNames])), ← hs₂'.nat _ (hq "t" (by simp [mainNames]))]
    simp [hs₅]
  have hb₆ : s₆.nat "b" = s.nat "b" := by
    rw [hs₆.nat _ (hq "b" (by simp [mainNames])), ← hs₂'.nat _ (hq "b" (by simp [mainNames]))]
    simp [hs₅]
  have hbd₆ : s₆.real "bd" = density G w S₀ := by
    rw [hs₆.real _ (hq "bd" (by simp [mainNames])), ← h.best,
      ← hs₂'.real _ (hq "bd" (by simp [mainNames]))]
    simp [hs₅]
  have hn₆ : s₆.nat "n" = n := by
    rw [hs₆.nat _ (hq "n" (by simp [mainNames])), ← h.vertices,
      ← hs₂'.nat _ (hq "n" (by simp [mainNames]))]
    simp [hs₅]
  have hL₆ := ((h.lists.congr (hs₂'.sameUnder hLq)).congr hL₅).congr (hs₆.sameUnder hLq)
  have hT₆ : Times (S.erase i) S₀ (s₆.natArray (q ++ "ord")) (s.nat "b") (s.nat "t" + 1) := by
    have := h.times.remove hi
    rwa [hord₆, hq₅.natArray, hord₂, hs₁.ord, hs₁.nat _ (hq "t" (by simp [mainNames]))]
  have hrun : GreedyRun G w (S.erase i :: S :: l) := by
    convert GreedyRun.iteration h.run hi hmin
  have hcard : #(S.erase i) < #S := card_erase_lt_of_mem hi
  have hdens : s₆.real "e" / s₆.real "z" = density G w (S.erase i) := by rw [he₆, hz₆, density]
  rw [wp_cond]
  simp only [wp_seq, wp_setReal, wp_setNat, wp_skip, Test.Holds, RealExpr.eval, NatExpr.eval, hdens,
    hbd₆]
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

end Weighted

end Charikar2000
