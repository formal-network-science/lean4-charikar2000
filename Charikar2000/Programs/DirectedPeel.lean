module

public import Charikar2000.Programs.Bounds

/-! # The greedy algorithm for `d(G)` as a program

`directedPeel P Q O I` runs the greedy algorithm of Section 5.2 for a value `c`. The priority queue
`P` holds the set `S`, with the weights of the edges to `T`, and `Q` holds `T`, with the weights of
the edges from `S`. Each iteration takes a vertex of least degree from both queues, removes one of
the two as Step 4 says, and puts the other one back. The lists under the prefix `O` are those of the
edges that leave each vertex, and the lists under `I` those of the edges that enter it. -/

@[expose] public section

namespace Charikar2000

open Function Finset

variable {p q O I L z : String} {n : ℕ} {G : Digraph (Fin n)} {w : Fin n → Fin n → ℝ}

/-- Removes the vertex `p.x` that `P` has returned, puts the vertex `q.x` back into `Q`, and updates
the weight of the edges, the size in the register `z` and the degrees of the other side. -/
def drop (P : Queue p) (Q : Queue q) (O z : String) : Program :=
  remove p ;; putBack Q ;; "e" ≔ᵣ "e" +ᵣ (p ++ "r")⟪p ++ "x"⟫ᵣ ;; z ≔ᵣ z -ᵣ .one ;;
  relax Q O (p ++ "x")

/-- The effect of `drop` on the names that are not under the prefixes of the queues. -/
structure DropKept (z : String) (s s' : Memory) (v : ℝ) : Prop where
  nat : ∀ x ∈ mainNames, s'.nat x = s.nat x
  natArray : ∀ x ∈ mainNames, s'.natArray x = s.natArray x
  real : ∀ x ∈ mainNames, x ≠ "e" → x ≠ z → s'.real x = s.real x
  weight : s'.real "e" = s.real "e" - v
  size : s'.real z = s.real z - 1

theorem drop_spec {P : Queue p} {Q : Queue q} {B B' f₁ f₂ k Φ₁ Φ₂ : ℕ} {s : Memory}
    {S T : Finset (Fin n)} {i j : Fin n} {d₁ d₂ : Fin n → ℝ} {len : Fin n → ℕ}
    {W : Fin n → Fin n → ℝ} (hp : Fresh p) (hq : Fresh q) (hO : Fresh O) (hpq : Apart p q)
    (hOp : Apart O p) (hOq : Apart O q) (hz : z ∈ mainNames) (hze : z ≠ "e")
    (h₁ : Side P n B f₁ s (S.erase i) S d₁ Φ₁) (hi : i ∈ S) (hx₁ : s.nat (p ++ "x") = i)
    (h₂ : Side Q n B' (f₂ + (len i + 1)) s (T.erase j) T d₂ Φ₂) (hj : j ∈ T)
    (hx₂ : s.nat (q ++ "x") = j) (hL : HoldsLists s O len W)
    (hk : Φ₂ + Q.opTime + (Q.opTime + 5) * len i + 7 ≤ k) :
    wp (drop P Q O z) (fun s' k' => ∃ Φ₂', Side P n B f₁ s' (S.erase i) (S.erase i) d₁ Φ₁ ∧
      Side Q n B' f₂ s' T T (fun j => d₂ j - W j i) Φ₂' ∧
        s'.natArray (p ++ "ord") = update (s.natArray (p ++ "ord")) i (s.nat "t") ∧
          s'.natArray (q ++ "ord") = s.natArray (q ++ "ord") ∧ DropKept z s s' (d₁ i) ∧
            (∀ L, Apart L p → Apart L q → Fresh L → SameUnder L s s') ∧
              k + Φ₂' ≤ k' + Φ₂ + (Q.opTime + (Q.opTime + 5) * len i + 7)) s k := by
  rw [drop, wp_seq]
  refine wp_mono (remove_spec h₁ hx₁ (by omega)) ?_
  rintro s₁ k₁ - ⟨hP₁, hs₁, hnat₁, hreal₁, hord₁, hk₁⟩
  have hq₁ : SameUnder q s s₁ := hs₁.sameUnder hpq.symm
  rw [wp_seq]
  have hQ₁ := h₂.congr hq₁
  rw [← add_assoc] at hQ₁
  refine wp_mono (putBack_spec hQ₁ hj ((hq₁.nat _).trans hx₂) (by omega)) ?_
  rintro s₂ k₂ - ⟨Φ', hQ₂, hs₂, hk₂⟩
  have hp₂ : SameUnder p s₁ s₂ := hs₂.toSameOutside.sameUnder hpq
  unfold OpCost at hk₂
  simp only [wp_seq, wp_setReal]
  refine ⟨by omega, by omega, ?_⟩
  set s₄ := (s₂.setReal "e" _).setReal z _ with hs₄
  have under : ∀ L, Fresh L → SameUnder L s₂ s₄ := fun L hL =>
    (sameUnder_setReal (hL "e" (by simp [mainNames])) _ _).trans (sameUnder_setReal (hL z hz) _ _)
  have hx₄ : s₄.nat (p ++ "x") = i := by rw [(under p hp).nat, hp₂.nat, hnat₁, hx₁]
  have hr : s₂.realArray (p ++ "r") i = -d₁ i := by
    rw [hp₂.realArray, hreal₁, h₁.key i hi]
  have hO₄ : SameUnder O s s₄ := ((hs₁.sameUnder hOp).trans
    (hs₂.toSameOutside.sameUnder hOq)).trans (under O hO)
  refine wp_mono (relax_spec hOq (hQ₂.congr (under q hq)) (hL.congr hO₄) hx₄ (by omega)) ?_
  rintro s₅ k₅ - ⟨Φ₅, hQ₅, hs₅, hord₅, hk₅⟩
  unfold OpCost at hk₅
  have hp₅ : SameUnder p s₂ s₅ := (under p hp).trans (hs₅.sameUnder hpq)
  have hs₁₂ : SameMain s s₂ := (hs₁.sameMain hp).trans (hs₂.toSameOutside.sameMain hq)
  have hs₄₅ : SameMain s₄ s₅ := hs₅.sameMain hq
  refine ⟨Φ₅, hP₁.congr (hp₂.trans hp₅), hQ₅, ?_, ?_, ⟨fun x hx => ?_, fun x hx => ?_,
    fun x hx hxe hxz => ?_, ?_, ?_⟩, fun L hLp hLq hL => ?_, by omega⟩
  · rw [hp₅.natArray, hp₂.natArray, hord₁]
  · rw [hord₅, (under q hq).natArray, hs₂.ord, hq₁.natArray]
  · rw [hs₄₅.nat x hx, ← hs₁₂.nat x hx]; rfl
  · rw [hs₄₅.natArray x hx, ← hs₁₂.natArray x hx]; rfl
  · rw [hs₄₅.real x hx, ← hs₁₂.real x hx]; simp [hs₄, hxe, hxz]
  · have hx₂' : s₂.nat (p ++ "x") = i := by rw [hp₂.nat, hnat₁, hx₁]
    rw [hs₄₅.real _ (by simp [mainNames]), ← hs₁₂.real _ (by simp [mainNames])]
    simp [hs₄, hze.symm, hx₂', hr, sub_eq_add_neg]
  · rw [hs₄₅.real z hz, ← hs₁₂.real z hz]
    simp [hs₄, hze]
  · exact (((hs₁.sameUnder hLp).trans (hs₂.toSameOutside.sameUnder hLq)).trans (under L hL)).trans
      (hs₅.sameUnder hLq)

end Charikar2000
