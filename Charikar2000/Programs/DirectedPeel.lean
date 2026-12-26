module

public import Charikar2000.Programs.Bounds

/-! # The greedy algorithm for `d(G)` as a program

`directedPeel P Q O I` runs the greedy algorithm of Section 5.2 for a value `c`. The priority queue
`P` holds the set `S`, with the weights of the edges to `T`, and `Q` holds `T`, with the weights of
the edges from `S`. Each iteration takes a vertex of least degree from both queues, removes one of
the two as Step 4 says, and puts the other one back. The lists under the prefix `O` are those of the
edges that leave each vertex, and the lists under `I` those of the edges that enter it. -/

@[expose] public section

open Function Finset
open AlgorithmAnalysis RAM

variable {p q O I L z : String} {n : ℕ} {G : Digraph (Fin n)} {w : Fin n → Fin n → ℝ}

namespace Charikar2000.Programs

/-- Removes the vertex `p.x` that the other queue has returned, puts the vertex `q.x` back into `Q`,
and updates the weight of the edges, the size in the register `z` and the degrees of the other
side. -/
def drop (p : String) (Q : Queue q) (O z : String) : Program :=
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
    wp (drop p Q O z) (fun s' k' => ∃ Φ₂', Side P n B f₁ s' (S.erase i) (S.erase i) d₁ Φ₁ ∧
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
  have hp₂ : SameUnder p s₁ s₂ := hs₂.toAgreeOff.sameUnder hpq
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
    (hs₂.toAgreeOff.sameUnder hOq)).trans (under O hO)
  refine wp_mono (relax_spec hOq (hQ₂.congr (under q hq)) (hL.congr hO₄) hx₄ (by omega)) ?_
  rintro s₅ k₅ - ⟨Φ₅, hQ₅, hs₅, hord₅, hk₅⟩
  unfold OpCost at hk₅
  have hp₅ : SameUnder p s₂ s₅ := (under p hp).trans (hs₅.sameUnder hpq)
  have hs₁₂ : SameMain s s₂ := (hs₁.sameMain hp).trans (hs₂.toAgreeOff.sameMain hq)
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
  · exact (((hs₁.sameUnder hLp).trans (hs₂.toAgreeOff.sameUnder hLq)).trans (under L hL)).trans
      (hs₅.sameUnder hLq)

/-- An iteration of the greedy algorithm. With the keys `-d_S` and `-d_T`, the test says that
`d_T < c d_S`, and then the vertex of `T` is removed. -/
def directedStep (P : Queue p) (Q : Queue q) (O I : String) : Program :=
  P.deleteMax ;; Q.deleteMax ;;
  .cond ("c" *ᵣ (p ++ "r")⟪p ++ "x"⟫ᵣ <ᵣ (q ++ "r")⟪q ++ "x"⟫ᵣ)
    (drop q P I "z'") (drop p Q O "z") ;;
  "t" ≔ .succ "t" ;;
  .cond ("bd" <ᵣ "e" *ᵣ "e" /ᵣ ("z" *ᵣ "z'"))
    ("bd" ≔ᵣ "e" *ᵣ "e" /ᵣ ("z" *ᵣ "z'") ;; "b" ≔ "t") .skip

end Charikar2000.Programs

namespace Charikar2000.Weighted.Programs

open Charikar2000.Programs

/-! ### The weights between two sets when a vertex is removed -/

theorem weightBetween_erase_left {S T : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    weightBetween G w (S.erase i) T = weightBetween G w S T - weightBetween G w {i} T := by
  rw [weightBetween_eq_sum_left G w S, ← sum_erase_add _ _ hi, ← weightBetween_eq_sum_left]
  ring

theorem weightBetween_erase_right {S T : Finset (Fin n)} {j : Fin n} (hj : j ∈ T) :
    weightBetween G w S (T.erase j) = weightBetween G w S T - weightBetween G w S {j} := by
  rw [weightBetween_eq_sum_right G w S T, ← sum_erase_add _ _ hj, ← weightBetween_eq_sum_right]
  ring

open scoped Classical in
theorem weightBetween_singleton (i j : Fin n) :
    weightBetween G w {i} {j} = if G.Adj i j then w i j else 0 := by
  simp [weightBetween_eq]

/-! ### The squares of the densities -/

/-- The square of `d(S, T)`, which the program computes. -/
noncomputable def sqDensity (G : Digraph (Fin n)) (w : Fin n → Fin n → ℝ) (S T : Finset (Fin n)) :
    ℝ := weightBetween G w S T * weightBetween G w S T / (#S * #T)

theorem sqDensity_eq (S T : Finset (Fin n)) : sqDensity G w S T = directedDensity G w S T ^ 2 := by
  rw [sqDensity, directedDensity, div_pow, Real.sq_sqrt (by positivity), sq]

/-- The densities compare like their squares. -/
theorem directedDensity_le_iff (hw : IsDirectedWeight G w) {S T S' T' : Finset (Fin n)} :
    directedDensity G w S T ≤ directedDensity G w S' T' ↔
      sqDensity G w S T ≤ sqDensity G w S' T' := by
  rw [sqDensity_eq, sqDensity_eq, sq_le_sq₀ (directedDensity_nonneg hw _ _)
    (directedDensity_nonneg hw _ _)]

/-! ### The loop -/

open scoped Classical in
/-- The invariant of the loop: `S` and `T` are the vertices left, `l` lists the pairs before them,
and `S₀` and `T₀` are the best pair. The queue `P` can still make an insertion for each vertex of
`T` and an increase for each edge that enters it, and `Q` likewise for `S`. -/
structure DirectedInv (P : Queue p) (Q : Queue q) (O I : String) (G : Digraph (Fin n))
    (w : Fin n → Fin n → ℝ) (c : ℝ) (B : ℕ) (lenO lenI : Fin n → ℕ) (s : Memory)
    (S T S₀ T₀ : Finset (Fin n)) (l : List (Finset (Fin n) × Finset (Fin n))) (Φ₁ Φ₂ : ℕ) :
    Prop where
  left : Side P n B (∑ j ∈ T, (lenI j + 1)) s S S (fun i => weightBetween G w {i} T) Φ₁
  right : Side Q n B (∑ i ∈ S, (lenO i + 1)) s T T (fun j => weightBetween G w S {j}) Φ₂
  outLists : HoldsLists s O lenO fun j i => if G.Adj i j then w i j else 0
  inLists : HoldsLists s I lenI fun i j => if G.Adj i j then w i j else 0
  run : DirectedGreedyRun G w c ((S, T) :: l)
  weight : s.real "e" = weightBetween G w S T
  sizeLeft : s.real "z" = #S
  sizeRight : s.real "z'" = #T
  timesLeft : Times S S₀ (s.natArray (p ++ "ord")) (s.nat "b") (s.nat "t")
  timesRight : Times T T₀ (s.natArray (q ++ "ord")) (s.nat "b") (s.nat "t")
  best : s.real "bd" = sqDensity G w S₀ T₀
  mem : (S₀, T₀) ∈ (S, T) :: l
  le : ∀ a ∈ (S, T) :: l, directedDensity G w a.1 a.2 ≤ directedDensity G w S₀ T₀
  nonempty : Nonempty (Fin n) → S₀.Nonempty ∧ T₀.Nonempty
  vertices : s.nat "n" = n
  ratio : s.real "c" = c

/-- The time of an iteration, but for the edges of the vertex that it removes. -/
def stepTime (P : Queue p) (Q : Queue q) (n B : ℕ) : ℕ :=
  P.deleteTime n B + Q.deleteTime n B + P.opTime + Q.opTime + 13

/-- The time of the iterations that are left: each one removes a vertex of `S` or of `T`. -/
def restTime (P : Queue p) (Q : Queue q) (B : ℕ) (lenO lenI : Fin n → ℕ) (S T : Finset (Fin n)) :
    ℕ :=
  ∑ i ∈ S, ((Q.opTime + 5) * lenO i + stepTime P Q n B) +
    ∑ j ∈ T, ((P.opTime + 5) * lenI j + stepTime P Q n B)

variable {P : Queue p} {Q : Queue q} {B k Φ₁ Φ₂ : ℕ} {lenO lenI : Fin n → ℕ} {c : ℝ} {s : Memory}
  {S T S₀ T₀ : Finset (Fin n)} {l : List (Finset (Fin n) × Finset (Fin n))}

/-- Step 4 of the algorithm compares `√c d_S` and `d_T / √c`, and the program compares `c d_S` and
`d_T`. -/
theorem sqrt_mul_le_iff (hc : 0 < c) (a b : ℝ) : √c * a ≤ 1 / √c * b ↔ c * a ≤ b := by
  have h := Real.sqrt_pos.2 hc
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h]
  conv_rhs => rw [← Real.mul_self_sqrt hc.le]
  ring_nf

open scoped Classical in
/-- The end of an iteration: the clock, and the comparison with the best pair. -/
theorem finish_spec (hw : IsDirectedWeight G w) (hp : Fresh p) (hq : Fresh q) (hO : Fresh O)
    (hI : Fresh I)
    (left : Side P n B (∑ j ∈ T, (lenI j + 1)) s S S (fun i => weightBetween G w {i} T) Φ₁)
    (right : Side Q n B (∑ i ∈ S, (lenO i + 1)) s T T (fun j => weightBetween G w S {j}) Φ₂)
    (outLists : HoldsLists s O lenO fun j i => if G.Adj i j then w i j else 0)
    (inLists : HoldsLists s I lenI fun i j => if G.Adj i j then w i j else 0)
    (run : DirectedGreedyRun G w c ((S, T) :: l)) (weight : s.real "e" = weightBetween G w S T)
    (sizeLeft : s.real "z" = #S) (sizeRight : s.real "z'" = #T)
    (timesLeft : Times S S₀ (s.natArray (p ++ "ord")) (s.nat "b") (s.nat "t" + 1))
    (timesRight : Times T T₀ (s.natArray (q ++ "ord")) (s.nat "b") (s.nat "t" + 1))
    (best : s.real "bd" = sqDensity G w S₀ T₀) (mem : (S₀, T₀) ∈ l)
    (le : ∀ a ∈ l, directedDensity G w a.1 a.2 ≤ directedDensity G w S₀ T₀)
    (nonempty : Nonempty (Fin n) → S₀.Nonempty ∧ T₀.Nonempty) (vertices : s.nat "n" = n)
    (ratio : s.real "c" = c) (hk : 4 ≤ k) :
    wp ("t" ≔ .succ "t" ;; .cond ("bd" <ᵣ "e" *ᵣ "e" /ᵣ ("z" *ᵣ "z'"))
      ("bd" ≔ᵣ "e" *ᵣ "e" /ᵣ ("z" *ᵣ "z'") ;; "b" ≔ "t") .skip) (fun s' k' => ∃ S₀' T₀',
        DirectedInv P Q O I G w c B lenO lenI s' S T S₀' T₀' l Φ₁ Φ₂ ∧ k ≤ k' + 4) s k := by
  have hdens : s.real "e" * s.real "e" / (s.real "z" * s.real "z'") = sqDensity G w S T := by
    rw [weight, sizeLeft, sizeRight, sqDensity]
  have ht : ∀ L, Fresh L → SameUnder L s (s.setNat "t" (s.nat "t" + 1)) := fun L hL =>
    sameUnder_setNat (hL "t" (by simp [mainNames])) _ _
  rw [wp_seq, wp_setNat, wp_cond]
  simp only [wp_seq, wp_setReal, wp_setNat, wp_skip, RAM.Test.Holds, RAM.RealExpr.eval,
    RAM.NatExpr.eval, Memory.real_setNat, hdens, best]
  refine ⟨by omega, by omega, fun hlt => ⟨by omega, by omega, S, T, ?_, by omega⟩, fun hle =>
    ⟨by omega, S₀, T₀, ?_, by omega⟩⟩
  · have hu : ∀ L, Fresh L → SameUnder L s (((s.setNat "t" (s.nat "t" + 1)).setReal "bd"
        (sqDensity G w S T)).setNat "b" (((s.setNat "t" (s.nat "t" + 1)).setReal "bd"
          (sqDensity G w S T)).nat "t")) := fun L hL =>
      ((ht L hL).trans (sameUnder_setReal (hL "bd" (by simp [mainNames])) _ _)).trans
        (sameUnder_setNat (hL "b" (by simp [mainNames])) _ _)
    refine ⟨left.congr (hu p hp), right.congr (hu q hq), outLists.congr (hu O hO),
      inLists.congr (hu I hI), run, by simpa using weight, by simpa using sizeLeft,
      by simpa using sizeRight, ?_, ?_, by simp, List.mem_cons_self, ?_, fun _ => ?_,
      by simpa using vertices, by simpa using ratio⟩
    · rw [(hu p hp).natArray]; simpa using timesLeft.best
    · rw [(hu q hq).natArray]; simpa using timesRight.best
    · intro a ha
      obtain rfl | ha := List.mem_cons.1 ha
      exacts [le_rfl, (le a ha).trans ((directedDensity_le_iff hw).2 hlt.le)]
    · have h0 : 0 ≤ sqDensity G w S₀ T₀ := by rw [sqDensity_eq]; positivity
      constructor <;> by_contra h <;> rw [not_nonempty_iff_eq_empty] at h <;>
        simp [sqDensity, h] at hlt h0 <;> exact absurd hlt h0.not_gt
  · refine ⟨left.congr (ht p hp), right.congr (ht q hq), outLists.congr (ht O hO),
      inLists.congr (ht I hI), run, by simpa using weight, by simpa using sizeLeft,
      by simpa using sizeRight, by simpa using timesLeft, by simpa using timesRight,
      by simpa using best, List.mem_cons_of_mem _ mem, ?_, nonempty, by simpa using vertices,
      by simpa using ratio⟩
    intro a ha
    obtain rfl | ha := List.mem_cons.1 ha
    exacts [(directedDensity_le_iff hw).2 (not_lt.1 hle), le a ha]

open scoped Classical in
/-- An iteration keeps the invariant. -/
theorem directedStep_spec (hw : IsDirectedWeight G w) (hc : 0 < c) (hp : Fresh p) (hq : Fresh q)
    (hO : Fresh O) (hI : Fresh I) (hpq : Apart p q) (hOp : Apart O p) (hOq : Apart O q)
    (hIp : Apart I p) (hIq : Apart I q)
    (h : DirectedInv P Q O I G w c B lenO lenI s S T S₀ T₀ l Φ₁ Φ₂) (hS : S.Nonempty)
    (hT : T.Nonempty) (hk : Φ₁ + Φ₂ + restTime P Q B lenO lenI S T ≤ k) :
    wp (directedStep P Q O I) (fun s' k' => ∃ S' T' S₀' T₀' l' Φ₁' Φ₂',
      DirectedInv P Q O I G w c B lenO lenI s' S' T' S₀' T₀' l' Φ₁' Φ₂' ∧
        k + (Φ₁' + Φ₂') + restTime P Q B lenO lenI S' T' + 1 ≤
          k' + (Φ₁ + Φ₂) + restTime P Q B lenO lenI S T) s k := by
  obtain ⟨i₀, hi₀⟩ := hS
  have hk₀ : stepTime P Q n B ≤ restTime P Q B lenO lenI S T :=
    le_trans (Nat.le_add_left _ _) ((single_le_sum
      (f := fun i => (Q.opTime + 5) * lenO i + stepTime P Q n B) (fun _ _ => Nat.zero_le _)
        hi₀).trans (Nat.le_add_right _ _))
  have hstep : stepTime P Q n B =
    P.deleteTime n B + Q.deleteTime n B + P.opTime + Q.opTime + 13 := rfl
  -- the two candidates
  rw [directedStep, wp_seq]
  refine wp_mono (pop_spec h.left ⟨i₀, hi₀⟩ (by omega)) ?_
  rintro s₁ k₁ - ⟨Φ₁', i, hi, hx₁, hmin₁, hP₁, hs₁, hb₁⟩
  rw [wp_seq]
  refine wp_mono (pop_spec (h.right.congr (hs₁.toAgreeOff.sameUnder hpq.symm)) hT
    (by unfold OpCost at hb₁; omega)) ?_
  rintro s₂ k₂ - ⟨Φ₂', j, hj, hx₂, hmin₂, hQ₂, hs₂, hb₂⟩
  unfold OpCost at hb₁ hb₂
  have hp₂ : SameUnder p s₁ s₂ := hs₂.toAgreeOff.sameUnder hpq
  have hP₂ := hP₁.congr hp₂
  have hx₁' : s₂.nat (p ++ "x") = i := (hp₂.nat _).trans hx₁
  have hm₂ : SameMain s s₂ := (hs₁.toAgreeOff.sameMain hp).trans (hs₂.toAgreeOff.sameMain hq)
  have hO₂ := h.outLists.congr ((hs₁.toAgreeOff.sameUnder hOp).trans
    (hs₂.toAgreeOff.sameUnder hOq))
  have hI₂ := h.inLists.congr ((hs₁.toAgreeOff.sameUnder hIp).trans
    (hs₂.toAgreeOff.sameUnder hIq))
  have hord₁ : s₂.natArray (p ++ "ord") = s.natArray (p ++ "ord") := by
    rw [hp₂.natArray, hs₁.ord]
  have hord₂ : s₂.natArray (q ++ "ord") = s.natArray (q ++ "ord") := by
    rw [hs₂.ord, (hs₁.toAgreeOff.sameUnder hpq.symm).natArray]
  have hr₁ : s₂.realArray (p ++ "r") i = -weightBetween G w {i} T := hP₂.key i hi
  have hr₂ : s₂.realArray (q ++ "r") j = -weightBetween G w S {j} := hQ₂.key j hj
  have hlen₁ := sum_erase_add S (fun i => (Q.opTime + 5) * lenO i + stepTime P Q n B) hi
  have hlen₂ := sum_erase_add T (fun j => (P.opTime + 5) * lenI j + stepTime P Q n B) hj
  have hsum₁ := sum_erase_add S (fun i => lenO i + 1) hi
  have hsum₂ := sum_erase_add T (fun j => lenI j + 1) hj
  have htest : ("c" *ᵣ (p ++ "r")⟪p ++ "x"⟫ᵣ <ᵣ (q ++ "r")⟪q ++ "x"⟫ᵣ).Holds s₂ ↔
      weightBetween G w S {j} < c * weightBetween G w {i} T := by
    simp only [RAM.Test.Holds, RAM.RealExpr.eval, RAM.NatExpr.eval, hx₁', hx₂, hr₁, hr₂,
      hm₂.real "c" (by simp [mainNames]), h.ratio]
    constructor <;> intro h <;> linarith
  simp only [restTime] at hk hk₀ ⊢
  rw [wp_seq, wp_cond]
  refine ⟨by omega, fun hlt => ?_, fun hle => ?_⟩
  · -- the vertex `j` is removed from `T`
    rw [htest] at hlt
    rw [← hsum₂] at hP₂
    refine wp_mono (drop_spec (z := "z'") hq hp hI hpq.symm hIq hIp (by simp [mainNames])
      (by decide) hQ₂ hj hx₂ hP₂ hi hx₁' hI₂ (by omega)) ?_
    rintro s₃ k₃ - ⟨Φ₃, hQ₃, hP₃, ho₃, ho₃', hk₃, hu₃, hb₃⟩
    refine wp_mono (finish_spec (P := P) (Q := Q) (c := c) (l := (S, T) :: l) (S := S)
      (T := T.erase j) (S₀ := S₀) (T₀ := T₀)
      (Φ₁ := Φ₃) (Φ₂ := Φ₂') hw hp hq hO hI ?_ hQ₃ (hO₂.congr (hu₃ O hOq hOp hO))
      (hI₂.congr (hu₃ I hIq hIp hI)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h.mem h.le h.nonempty ?_ ?_ (by omega)) ?_
    · convert hP₃ using 1
      funext i'
      rw [weightBetween_erase_right hj, weightBetween_singleton]
    · convert DirectedGreedyRun.removeRight h.run hi hj hmin₁ hmin₂ ?_
      exact not_le.1 fun h => absurd ((sqrt_mul_le_iff hc _ _).1 h) hlt.not_ge
    · rw [hk₃.weight, hm₂.real _ (by simp [mainNames]), h.weight, weightBetween_erase_right hj]
    · rw [hk₃.real _ (by simp [mainNames]) (by decide) (by decide),
        hm₂.real _ (by simp [mainNames]), h.sizeLeft]
    · rw [hk₃.size, hm₂.real _ (by simp [mainNames]), h.sizeRight, card_erase_of_mem hj,
        Nat.cast_sub (card_pos.2 ⟨j, hj⟩), Nat.cast_one]
    · rw [ho₃', hord₁, hk₃.nat _ (by simp [mainNames]), hk₃.nat _ (by simp [mainNames]),
        hm₂.nat _ (by simp [mainNames]), hm₂.nat _ (by simp [mainNames])]
      exact h.timesLeft.keep
    · rw [ho₃, hord₂, hk₃.nat _ (by simp [mainNames]), hk₃.nat _ (by simp [mainNames]),
        hm₂.nat _ (by simp [mainNames]), hm₂.nat _ (by simp [mainNames])]
      convert h.timesRight.remove hj
    · rw [hk₃.real _ (by simp [mainNames]) (by decide) (by decide),
        hm₂.real _ (by simp [mainNames]), h.best]
    · rw [hk₃.nat _ (by simp [mainNames]), hm₂.nat _ (by simp [mainNames]), h.vertices]
    · rw [hk₃.real _ (by simp [mainNames]) (by decide) (by decide),
        hm₂.real _ (by simp [mainNames]), h.ratio]
    · rintro s₄ k₄ - ⟨S₀', T₀', hinv, hb₄⟩
      refine ⟨S, T.erase j, S₀', T₀', _, Φ₃, Φ₂', hinv, ?_⟩
      omega
  · -- the vertex `i` is removed from `S`
    rw [htest, not_lt] at hle
    rw [← hsum₁] at hQ₂
    refine wp_mono (drop_spec (z := "z") hp hq hO hpq hOp hOq (by simp [mainNames])
      (by decide) hP₂ hi hx₁' hQ₂ hj hx₂ hO₂ (by omega)) ?_
    rintro s₃ k₃ - ⟨Φ₃, hP₃, hQ₃, ho₃, ho₃', hk₃, hu₃, hb₃⟩
    refine wp_mono (finish_spec (P := P) (Q := Q) (c := c) (l := (S, T) :: l)
      (S := S.erase i) (T := T) (S₀ := S₀) (T₀ := T₀)
      (Φ₁ := Φ₁') (Φ₂ := Φ₃) hw hp hq hO hI hP₃ ?_ (hO₂.congr (hu₃ O hOp hOq hO))
      (hI₂.congr (hu₃ I hIp hIq hI)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h.mem h.le h.nonempty ?_ ?_ (by omega)) ?_
    · convert hQ₃ using 1
      funext j'
      rw [weightBetween_erase_left hi, weightBetween_singleton]
    · convert DirectedGreedyRun.removeLeft h.run hi hj hmin₁ hmin₂ ?_
      exact (sqrt_mul_le_iff hc _ _).2 hle
    · rw [hk₃.weight, hm₂.real _ (by simp [mainNames]), h.weight, weightBetween_erase_left hi]
    · rw [hk₃.size, hm₂.real _ (by simp [mainNames]), h.sizeLeft, card_erase_of_mem hi,
        Nat.cast_sub (card_pos.2 ⟨i, hi⟩), Nat.cast_one]
    · rw [hk₃.real _ (by simp [mainNames]) (by decide) (by decide),
        hm₂.real _ (by simp [mainNames]), h.sizeRight]
    · rw [ho₃, hord₁, hk₃.nat _ (by simp [mainNames]), hk₃.nat _ (by simp [mainNames]),
        hm₂.nat _ (by simp [mainNames]), hm₂.nat _ (by simp [mainNames])]
      convert h.timesLeft.remove hi
    · rw [ho₃', hord₂, hk₃.nat _ (by simp [mainNames]), hk₃.nat _ (by simp [mainNames]),
        hm₂.nat _ (by simp [mainNames]), hm₂.nat _ (by simp [mainNames])]
      exact h.timesRight.keep
    · rw [hk₃.real _ (by simp [mainNames]) (by decide) (by decide),
        hm₂.real _ (by simp [mainNames]), h.best]
    · rw [hk₃.nat _ (by simp [mainNames]), hm₂.nat _ (by simp [mainNames]), h.vertices]
    · rw [hk₃.real _ (by simp [mainNames]) (by decide) (by decide),
        hm₂.real _ (by simp [mainNames]), h.ratio]
    · rintro s₄ k₄ - ⟨S₀', T₀', hinv, hb₄⟩
      refine ⟨S.erase i, T, S₀', T₀', _, Φ₁', Φ₃, hinv, ?_⟩
      omega

end Charikar2000.Weighted.Programs

namespace Charikar2000.Programs

/-! ### The setup -/

/-- The lists of the vertices `b[k]`, with an entry for each edge `k`, which stands for `a[k]`. -/
def makeLists (L a b : String) : Program := emptyLists L ;; addEntries L a b

/-- The queue `P` with all the vertices, for the degrees counted at the ends `a` of the edges. The
register `L.h` is the number of edges. -/
def makeSide (P : Queue p) (L a : String) : Program :=
  zeroKeys p ;; addKeys p a ;; (p ++ "M") ≔ (L ++ "h") ;;
  .forLt (p ++ "cur") "n" ((p ++ "M") ≔ .succ (p ++ "M")) ;; start P

/-- The greedy algorithm for `d(G)` and the value `c`. The arrays `S` and `T` mark the pair of sets
returned. -/
def directedPeel (P : Queue p) (Q : Queue q) (O I : String) : Program :=
  totals "z" ;; "z'" ≔ᵣ "z" ;; makeLists O "v" "u" ;; makeLists I "u" "v" ;;
  makeSide P O "u" ;; makeSide Q O "v" ;;
  "t" ≔ 𝟎 ;; "b" ≔ 𝟎 ;; "bd" ≔ᵣ "e" *ᵣ "e" /ᵣ ("z" *ᵣ "z'") ;;
  .loop (.zero <ᵣ "z" *ᵣ "z'") (directedStep P Q O I) ;; extract p "S" ;; extract q "T"

/-- The number of edges `k < M` with the end `b k = i`. -/
def endCount (b : ℕ → ℕ) (M : ℕ) (i : Fin n) : ℕ := #{e ∈ range M | b e = i}

theorem makeLists_spec {s : Memory} {M : ℕ} {a b : String} (ha : a ∈ mainNames)
    (hb : b ∈ mainNames) (hL : Fresh L) (hn : s.nat "n" = n) (hM : s.nat "m" = M)
    (h : ∀ k < M, s.natArray a k < n ∧ 0 ≤ s.realArray "w" k) :
    Within (makeLists L a b) s (3 * n + 7 * M + 5) fun s' =>
      HoldsLists (n := n) s' L (endCount (s.natArray b) M) (fun j i =>
        ∑ k ∈ range M with s.natArray b k = i ∧ s.natArray a k = j, s.realArray "w" k) ∧
          s'.nat (L ++ "h") = M ∧ AgreeOff (named L) s s' := by
  set ent : ℕ → ℕ × ℕ × ℝ := fun k => (s.natArray b k, s.natArray a k, s.realArray "w" k) with hent
  refine (Within.seq (emptyLists_spec hn (hL "n" (by simp [mainNames])) ent)
    (T' := 7 * M + 2) fun s₁ ⟨hE, hs₁⟩ _ => ?_).mono (by omega) fun _ h => h
  have hm := hs₁.sameMain hL
  refine (addEntries_spec (M := M) ((hm.nat _ (by simp [mainNames])).trans hM) hE
    ⟨hL a ha, hL b hb, hL "w" (by simp [mainNames]), hL "m" (by simp [mainNames])⟩
      fun k _ => ?_).mono le_rfl ?_
  · rw [hm.natArray a ha, hm.natArray b hb, hm.realArray _ (by simp [mainNames]), zero_add]
  · rintro s₂ ⟨hE₂, hs₂⟩
    refine ⟨?_, by simpa using hE₂.size, hs₁.trans hs₂⟩
    have := hE₂.holdsLists fun k hk => h k (by omega)
    rwa [zero_add] at this

theorem sum_endCount {b : ℕ → ℕ} {M : ℕ} (hb : ∀ k < M, b k < n) :
    ∑ i : Fin n, endCount b M i = M :=
  sum_card_entries (ent := fun k => (b k, 0, 0)) hb

/-- The time of `makeSide`. -/
def Queue.sideTime (P : Queue p) (n M : ℕ) : ℕ := P.startTime n (M + n) + 6 * n + 3 * M + 7

theorem makeSide_spec {P : Queue p} {s : Memory} {M k : ℕ} {a : String} (ha : a ∈ mainNames)
    (hp : Fresh p) (hLp : Apart L p) (hn : s.nat "n" = n) (hM : s.nat "m" = M)
    (hh : s.nat (L ++ "h") = M) (hk : P.sideTime n M ≤ k) :
    wp (makeSide P L a) (fun s' k' => ∃ Φ, Side P n (n + (M + n)) (M + n) s' univ univ
      (fun i => ∑ k ∈ range M with s.natArray a k = i, s.realArray "w" k) Φ ∧
        AgreeOff (named p) s s' ∧ k + Φ ≤ k' + P.sideTime n M) s k := by
  unfold Queue.sideTime at *
  rw [makeSide, wp_seq]
  refine (zeroKeys_spec hn (hp "n" (by simp [mainNames]))).wp (by omega) ?_
  rintro s₁ k₁ ⟨hr₁, hs₁⟩ - hk₁
  have hm₁ := hs₁.sameMain hp
  rw [wp_seq]
  refine (addKeys_spec (a := a) ((hm₁.nat _ (by simp [mainNames])).trans hM)
    ⟨hp a ha, hp a ha, hp "w" (by simp [mainNames]), hp "m" (by simp [mainNames])⟩).wp
      (by omega) ?_
  rintro s₂ k₂ ⟨hr₂, hs₂⟩ - hk₂
  have hs₁₂ := hs₁.trans hs₂
  have hkey : ∀ i : Fin n, s₂.realArray (p ++ "r") i =
      -∑ k ∈ range M with s.natArray a k = i, s.realArray "w" k := fun i => by
    rw [hr₂, hr₁ i i.isLt, hm₁.natArray a ha, hm₁.realArray _ (by simp [mainNames]), zero_sub]
  rw [wp_seq, wp_setNat, wp_seq]
  refine ⟨by omega, (Within.forLt (N := n) (c := 1) (fun j t => t.nat (p ++ "M") = M + j ∧
    AgreeOff (named p) s t ∧ t.realArray = s₂.realArray) (hp "n" (by simp [mainNames]) _)
      ?_ ?_ ?_).wp (by omega) ?_⟩
  · simp [hp "n" (by simp [mainNames]), (hs₁₂.sameMain hp).nat "n" (by simp [mainNames]), hn]
  · refine ⟨?_, (hs₁₂.trans (agreeOff_setNat _ _ _)).trans (agreeOff_setNat _ _ _), rfl⟩
    simp [(hs₁₂.sameUnder hLp).nat "h", hh]
  · rintro j t hj hi hN ⟨h₁, h₂, h₃⟩
    refine Within.of_wp ?_
    rw [wp_setNat]
    refine ⟨le_rfl, by simpa using hi, by simpa [hp "n" (by simp [mainNames])] using hN,
      by simp [h₁, add_assoc], (h₂.trans (agreeOff_setNat _ _ _)).trans
        (agreeOff_setNat _ _ _), h₃⟩
  · rintro s₃ k₃ ⟨⟨h₁, h₂, h₃⟩, hN, -⟩ - hk₃
    refine wp_mono (start_spec (n := n) (M := M + n) hN (hp "n" (by simp [mainNames])) h₁
      (fun i => by rw [h₃]; exact hkey i) (by omega)) ?_
    rintro s₄ k₄ - ⟨Φ, hS, hs₄, hk₄⟩
    unfold OpCost at hk₄
    exact ⟨Φ, hS, h₂.trans hs₄, by omega⟩

end Charikar2000.Programs

namespace Charikar2000.Weighted.Programs

open Charikar2000.Programs

/-- The time of `directedPeel`, for `n` vertices and `M` edges. -/
def directedPeelTime (P : Queue p) (Q : Queue q) (n M : ℕ) : ℕ :=
  P.sideTime n M + Q.sideTime n M + ((Q.opTime + 5) * M + n * stepTime P Q n (n + (M + n)) +
    ((P.opTime + 5) * M + n * stepTime P Q n (n + (M + n)))) + 19 * n + 17 * M + 30

theorem directedPeel_spec {P : Queue p} {Q : Queue q} {s : Memory} {c : ℝ}
    (hw : IsDirectedWeight G w) (hc : 0 < c) (hp : Fresh p) (hq : Fresh q) (hO : Fresh O)
    (hI : Fresh I) (hpq : Apart p q) (hOp : Apart O p) (hOq : Apart O q) (hIp : Apart I p)
    (hIq : Apart I q) (hOI : Apart O I) (h : s.HoldsWeightedDigraph G w) (hsc : s.real "c" = c) :
    Within (directedPeel P Q O I) s (directedPeelTime P Q n (s.nat "m")) fun s' =>
      IsDirectedGreedyOutput G w {c} (s'.marked n "S") (s'.marked n "T") := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, s.nat "m" = M := ⟨_, rfl⟩
  have hn := h.vertices
  refine Within.of_wp ?_
  rw [directedPeelTime, hM, directedPeel, wp_seq]
  -- the totals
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
  have hc₁ : s₁.real "c" = c := by
    rw [hf₁.real _ (by simp [totals, Program.forLt, Program.realWrites]), hsc]
  obtain ⟨hn₁, -, -⟩ := hs₁ "n" (by simp)
  obtain ⟨hm₁, -, -⟩ := hs₁ "m" (by simp)
  obtain ⟨-, hu₁, -⟩ := hs₁ "u" (by simp)
  obtain ⟨-, hv₁, -⟩ := hs₁ "v" (by simp)
  obtain ⟨-, -, hw₁⟩ := hs₁ "w" (by simp)
  rw [wp_seq, wp_setReal, wp_seq]
  refine ⟨by omega, ?_⟩
  simp only [RAM.RealExpr.eval, hz₁]
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = s₁.setReal "z'" n := ⟨_, rfl⟩
  rw [← hs₂]
  have hn₂ : s₂.nat "n" = n := by rw [hs₂]; exact hn₁.trans hn
  have hm₂ : s₂.nat "m" = M := by rw [hs₂]; exact hm₁.trans hM
  have hu₂ : s₂.natArray "u" = s.natArray "u" := by rw [hs₂]; exact hu₁
  have hv₂ : s₂.natArray "v" = s.natArray "v" := by rw [hs₂]; exact hv₁
  have hw₂ : s₂.realArray "w" = s.realArray "w" := by rw [hs₂]; exact hw₁
  -- the lists
  refine (makeLists_spec (a := "v") (b := "u") (by simp [mainNames]) (by simp [mainNames]) hO hn₂
    hm₂ fun k hk => ?_).wp (by omega) ?_
  · rw [hv₂, hw₂]
    exact ⟨(h.lt (hM ▸ hk)).2, h.weight_nonneg hw (hM ▸ hk)⟩
  rintro s₃ k₃ ⟨hO₃, hh₃, ho₃⟩ - hk₃
  have hm₃ := ho₃.sameMain hO
  rw [wp_seq]
  refine (makeLists_spec (a := "u") (b := "v") (by simp [mainNames]) (by simp [mainNames]) hI
    ((hm₃.nat _ (by simp [mainNames])).trans hn₂) ((hm₃.nat _ (by simp [mainNames])).trans hm₂)
      fun k hk => ?_).wp (by omega) ?_
  · rw [hm₃.natArray _ (by simp [mainNames]), hm₃.realArray _ (by simp [mainNames]), hu₂, hw₂]
    exact ⟨(h.lt (hM ▸ hk)).1, h.weight_nonneg hw (hM ▸ hk)⟩
  rintro s₄ k₄ ⟨hI₄, -, ho₄⟩ - hk₄
  have hm₄ := hm₃.trans (ho₄.sameMain hI)
  have hO₄ := ho₄.sameUnder hOI
  -- the queues
  rw [wp_seq]
  refine wp_mono (makeSide_spec (P := P) (M := M) (a := "u") (by simp [mainNames]) hp hOp
    ((hm₄.nat _ (by simp [mainNames])).trans hn₂) ((hm₄.nat _ (by simp [mainNames])).trans hm₂)
      ((hO₄.nat _).trans hh₃) (by omega)) ?_
  rintro s₅ k₅ - ⟨Φ₁, hP₅, ho₅, hk₅⟩
  have hm₅ := hm₄.trans (ho₅.sameMain hp)
  have hO₅ := hO₄.trans (ho₅.sameUnder hOp)
  rw [wp_seq]
  refine wp_mono (makeSide_spec (P := Q) (M := M) (a := "v") (by simp [mainNames]) hq hOq
    ((hm₅.nat _ (by simp [mainNames])).trans hn₂) ((hm₅.nat _ (by simp [mainNames])).trans hm₂)
      ((hO₅.nat _).trans hh₃) (by omega)) ?_
  rintro s₆ k₆ - ⟨Φ₂, hQ₆, ho₆, hk₆⟩
  have hm₆ := hm₅.trans (ho₆.sameMain hq)
  -- the first best pair
  simp only [wp_seq, wp_setNat, wp_setReal]
  refine ⟨by omega, by omega, by omega, ?_⟩
  set s₉ := ((s₆.setNat "t" _).setNat "b" _).setReal "bd" _ with hs₉
  have hu₉ : ∀ L, Fresh L → SameUnder L s₆ s₉ := fun L hL =>
    ((sameUnder_setNat (hL "t" (by simp [mainNames])) _ _).trans
      (sameUnder_setNat (hL "b" (by simp [mainNames])) _ _)).trans
        (sameUnder_setReal (hL "bd" (by simp [mainNames])) _ _)
  have he₆ : s₆.real "e" = weightBetween G w univ univ := by
    rw [hm₆.real _ (by simp [mainNames]), hs₂, ← h.sum_weights, hM]
    simpa using he₁
  have hz₆ : s₆.real "z" = #(univ : Finset (Fin n)) := by
    rw [hm₆.real _ (by simp [mainNames]), hs₂]
    simpa using hz₁
  have hz₆' : s₆.real "z'" = #(univ : Finset (Fin n)) := by
    rw [hm₆.real _ (by simp [mainNames]), hs₂]
    simp
  have hcountO : ∑ i : Fin n, endCount (s.natArray "u") M i = M :=
    sum_endCount fun k hk => (h.lt (hM ▸ hk)).1
  have hcountI : ∑ j : Fin n, endCount (s.natArray "v") M j = M :=
    sum_endCount fun k hk => (h.lt (hM ▸ hk)).2
  have hsumI : ∑ j : Fin n, (endCount (s.natArray "v") M j + 1) = M + n := by
    rw [sum_add_distrib, hcountI]; simp
  have hsumO : ∑ i : Fin n, (endCount (s.natArray "u") M i + 1) = M + n := by
    rw [sum_add_distrib, hcountO]; simp
  have hinv : DirectedInv P Q O I G w c (n + (M + n)) (endCount (s.natArray "u") M)
      (endCount (s.natArray "v") M) s₉ univ univ univ univ [] Φ₁ Φ₂ := by
    refine ⟨?_, ?_, ?_, ?_, .start, by simpa [hs₉] using he₆, by simpa [hs₉] using hz₆,
      by simpa [hs₉] using hz₆', by simpa [hs₉] using Times.start _,
      by simpa [hs₉] using Times.start _, ?_, List.mem_cons_self, by simp,
      fun _ => ⟨univ_nonempty, univ_nonempty⟩, ?_, ?_⟩
    · rw [hsumI]
      convert (hP₅.congr (ho₆.sameUnder hpq)).congr (hu₉ p hp) using 1
      funext i
      rw [h.weightBetween_left, hM, hm₄.natArray _ (by simp [mainNames]),
        hm₄.realArray _ (by simp [mainNames]), hu₂, hw₂]
    · rw [hsumO]
      convert hQ₆.congr (hu₉ q hq) using 1
      funext j
      rw [h.weightBetween_right, hM, hm₅.natArray _ (by simp [mainNames]),
        hm₅.realArray _ (by simp [mainNames]), hv₂, hw₂]
    · convert (hO₃.congr (hO₅.trans (ho₆.sameUnder hOq))).congr (hu₉ O hO) using 1
      · rw [hu₂]
      · funext j i
        rw [← h.sum_weight i j, hM, hu₂, hv₂, hw₂]
    · convert (hI₄.congr ((ho₅.sameUnder hIp).trans (ho₆.sameUnder hIq))).congr (hu₉ I hI) using 1
      · rw [hm₃.natArray _ (by simp [mainNames]), hv₂]
      · funext i j
        rw [← h.sum_weight i j, hM, hm₃.natArray _ (by simp [mainNames]),
          hm₃.natArray _ (by simp [mainNames]), hm₃.realArray _ (by simp [mainNames]), hu₂, hv₂,
          hw₂]
        simp only [and_comm]
    · simp [hs₉, he₆, hz₆, hz₆', sqDensity]
    · simpa [hs₉] using (hm₆.nat "n" (by simp [mainNames])).trans hn₂
    · simpa [hs₉, hs₂] using
        (hm₆.real "c" (by simp [mainNames])).trans (by rw [hs₂]; simpa using hc₁)
  -- the loop
  refine wp_loop (fun s' k' => ∃ S T S₀ T₀ l Φ₁ Φ₂, DirectedInv P Q O I G w c (n + (M + n))
    (endCount (s.natArray "u") M) (endCount (s.natArray "v") M) s' S T S₀ T₀ l Φ₁ Φ₂ ∧
      Φ₁ + Φ₂ + restTime P Q (n + (M + n)) (endCount (s.natArray "u") M)
        (endCount (s.natArray "v") M) S T + (10 * n + 5) ≤ k')
    ⟨univ, univ, univ, univ, [], Φ₁, Φ₂, hinv, ?_⟩ ?_
  · simp only [restTime, sum_add_distrib, ← mul_sum, hcountO, hcountI, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  rintro s' k' ⟨S, T, S₀, T₀, l, Φ₁', Φ₂', hinv', hk'⟩
  have htest : (.zero <ᵣ "z" *ᵣ "z'").Holds s' ↔ S.Nonempty ∧ T.Nonempty := by
    simp only [RAM.Test.Holds, RAM.RealExpr.eval, hinv'.sizeLeft, hinv'.sizeRight, ← card_pos]
    norm_cast
    exact Nat.pos_iff_ne_zero.trans (by rw [Nat.mul_ne_zero_iff]; simp [Nat.pos_iff_ne_zero])
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨hS, hT⟩ := htest.1 hb
    refine wp_mono (directedStep_spec hw hc hp hq hO hI hpq hOp hOq hIp hIq hinv' hS hT
      (by omega)) ?_
    rintro s'' k'' - ⟨S', T', S₀', T₀', l', Φ₁'', Φ₂'', hinv'', hk''⟩
    exact ⟨S', T', S₀', T₀', l', Φ₁'', Φ₂'', hinv'', by omega⟩
  · rw [htest] at hb
    rw [wp_seq]
    refine (extract_spec (out := "S") hinv'.vertices (hp "n" (by simp [mainNames]))
      (hp "b" (by simp [mainNames])) (hp "S" (by simp [mainNames])) hinv'.left.alive
        hinv'.timesLeft).wp (by omega) ?_
    rintro s'' k'' hS₀ hf hk''
    have hnat : ∀ x ∈ mainNames, s''.nat x = s'.nat x := fun x hx =>
      hf.nat x (by simp [extract, Program.forLt, Program.natWrites, hp x hx])
    have harr : ∀ a, s''.natArray (q ++ a) = s'.natArray (q ++ a) := fun a =>
      hf.natArray _ (by simp [extract, Program.forLt, Program.natArrayWrites,
        (hq "S" (by simp [mainNames]) a).symm])
    refine (extract_spec (out := "T") (S₀ := T₀) (t := s'.nat "t")
      ((hnat "n" (by simp [mainNames])).trans hinv'.vertices) (hq "n" (by simp [mainNames]))
        (hq "b" (by simp [mainNames])) (hq "T" (by simp [mainNames]))
          (fun j => by rw [harr]; exact hinv'.right.alive j) ?_).wp (by omega) ?_
    · rw [harr, hnat "b" (by simp [mainNames])]
      exact hinv'.timesRight
    rintro s₀ k₀ hT₀ hf' -
    have hS₀' : s₀.marked n "S" = S₀ := by
      rw [← hS₀, RAM.Memory.marked, RAM.Memory.marked, hf'.natArray "S"
        (by simp [extract, Program.forLt, Program.natArrayWrites])]
    rw [hS₀', hT₀]
    refine ⟨hinv'.nonempty, fun _ => (S, T) :: l, ?_, ⟨c, rfl, hinv'.mem⟩, fun _ _ => hinv'.le⟩
    rintro _ rfl
    refine ⟨hinv'.run, (S, T), List.mem_cons_self, ?_⟩
    rwa [not_and_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hb

/-! ### The time with each priority queue -/

open External.FredmanTarjan1984

theorem directedPeelTime_scan {n m : ℕ} (hm : m ≤ n ^ 2) :
    directedPeelTime (scanQueue p) (scanQueue q) n m ≤ 300 * (n ^ 2 + 1) := by
  have h := Nat.le_self_pow (n := 2) (by norm_num) n
  simp only [directedPeelTime, Queue.sideTime, Queue.startTime, stepTime, scanQueue]
  nlinarith

theorem directedPeelTime_heap (p q : String) : ∃ C : ℕ, ∀ n m : ℕ, m ≤ n ^ 2 →
    directedPeelTime (heapQueue p) (heapQueue q) n m ≤ C * (m + n * Nat.log 2 n + 1) := by
  obtain ⟨c₁, h₁⟩ : ∃ c, ∀ p N, (heapQueue p).initTime N = c * (N + 1) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨c₂, h₂⟩ : ∃ c, ∀ p N B, (heapQueue p).deleteTime N B = c * (Nat.log 2 B + 1) :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨a, h₃⟩ : ∃ a, ∀ p, (heapQueue p).opTime = a := ⟨_, fun _ => rfl⟩
  refine ⟨8 * c₁ + 20 * a + 32 * c₂ + 200, fun n m hm => ?_⟩
  have hn := le_mul_log n
  have hB := log_le (n := n) (B := n + (m + n)) (by
    have := Nat.le_self_pow (n := 2) (by norm_num) n
    omega)
  simp only [directedPeelTime, Queue.sideTime, Queue.startTime, stepTime, h₁, h₂, h₃]
  have hl : n * (c₂ * (Nat.log 2 (n + (m + n)) + 1) + c₂ * (Nat.log 2 (n + (m + n)) + 1) + a + a +
      13) ≤ n * (c₂ * (2 * Nat.log 2 n + 3 + 1) + c₂ * (2 * Nat.log 2 n + 3 + 1) + a + a + 13) := by
    gcongr
  generalize n * (c₂ * (Nat.log 2 (n + (m + n)) + 1) + c₂ * (Nat.log 2 (n + (m + n)) + 1) + a + a +
    13) = E at hl ⊢
  generalize Nat.log 2 n = l at hn hl ⊢
  have h1 : c₁ * n ≤ c₁ * (n * l + 1) := by gcongr
  have h2 : a * n ≤ a * (n * l + 1) := by gcongr
  have h3 : c₂ * n ≤ c₂ * (n * l + 1) := by gcongr
  nlinarith [Nat.zero_le (c₁ * m), Nat.zero_le (a * m), Nat.zero_le (c₂ * m), Nat.zero_le (n * l),
    Nat.zero_le (c₁ * (n * l)), Nat.zero_le (a * (n * l)), Nat.zero_le (c₂ * (n * l))]

end Charikar2000.Weighted.Programs
