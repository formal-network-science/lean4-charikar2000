module

public import Charikar2000.Programs.DirectedPeel
public import Charikar2000.Section6

/-! # Disjoint sets as a program

`disjointSets` computes disjoint subsets of `S` and `T` as in Section 6, without random choices: it
goes through the vertices, and removes each vertex of `S ∩ T` from the set where this keeps the
larger expected number of edges. The two expectations differ by the numbers of edges that leave the
vertex and that enter it, where an edge counts twice when its other end is in one of the two sets
only. -/

@[expose] public section

namespace Charikar2000.Programs

open Function Finset
open AlgorithmAnalysis RAM

variable {n : ℕ}

/-! ### The edges at a vertex of both sets -/

open scoped Classical in
/-- How an edge counts for its end `j`, which has to be in `A`: twice when `j` is not in `B`. -/
noncomputable def endWeight (A B : Finset (Fin n)) (j : Fin n) : ℕ :=
  if j ∈ A then if j ∈ B then 1 else 2 else 0

open scoped Classical in
/-- The numbers of edges that enter and that leave a vertex of `S ∩ T` decide which removal keeps
more. -/
theorem splitWeight_erase_eq {G : Digraph (Fin n)} (hG : ∀ i, ¬ G.Adj i i) {S T : Finset (Fin n)}
    {v : Fin n} (hS : v ∈ S) (hT : v ∈ T) :
    splitWeight G S (T.erase v) + 2 * ∑ i, (if G.Adj i v then endWeight S T i else 0) =
      splitWeight G (S.erase v) T + 2 * ∑ j, if G.Adj v j then endWeight T S j else 0 := by
  have h1 : ∑ i, (if G.Adj i v then endWeight S T i else 0) =
      ∑ i, ∑ j, if j = v then if G.Adj i v then endWeight S T i else 0 else 0 := by simp
  have h2 : ∑ j, (if G.Adj v j then endWeight T S j else 0) =
      ∑ i, ∑ j, if i = v then if G.Adj v j then endWeight T S j else 0 else 0 := by
    rw [sum_comm]; simp
  rw [h1, h2]
  simp only [splitWeight_eq, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i = v
  · by_cases hj : j = v
    · subst hi; subst hj; simp [hG]
    · subst hi
      by_cases hij : G.Adj i j <;> by_cases h₁ : j ∈ S <;> by_cases h₂ : j ∈ T <;>
        simp [hij, hj, h₁, h₂, hS, hT, endWeight]
  · by_cases hj : j = v
    · subst hj
      by_cases hij : G.Adj i j <;> by_cases h₁ : i ∈ S <;> by_cases h₂ : i ∈ T <;>
        simp [hij, hi, h₁, h₂, hS, hT, endWeight]
    · by_cases hij : G.Adj i j <;> by_cases h₁ : i ∈ S <;> by_cases h₂ : i ∈ T <;>
        by_cases h₃ : j ∈ S <;> by_cases h₄ : j ∈ T <;> simp [hij, hi, hj, h₁, h₂, h₃, h₄]

/-! ### The program -/

/-- The register `a` becomes the number of the edges in the list of the vertex `i`, loops aside,
whose other end is marked in the array `A`; those not marked in `B` count twice. -/
def probe (L A B a : String) : Program :=
  a ≔ᵣ .zero ;; "cur" ≔ (L ++ "head")⟪"i"⟫ ;;
  .loop (𝟎 <ₙ "cur") (
    "y" ≔ (L ++ "to")⟪.pred "cur"⟫ ;;
    .cond ("y" =ₙ "i") .skip
      (.cond (A⟪"y"⟫ =ₙ 𝟏)
        (.cond (B⟪"y"⟫ =ₙ 𝟏) (a ≔ᵣ a +ᵣ (L ++ "wt")⟪.pred "cur"⟫ᵣ)
          (a ≔ᵣ a +ᵣ (L ++ "wt")⟪.pred "cur"⟫ᵣ +ᵣ (L ++ "wt")⟪.pred "cur"⟫ᵣ))
        .skip) ;;
    "cur" ≔ (L ++ "next")⟪.pred "cur"⟫)

/-- Copies the marks of the array `A` to the array `A'`. -/
def copyMarks (A A' : String) : Program :=
  .forLt "i" "n" (.cond (A⟪"i"⟫ =ₙ 𝟏) (A'⟦"i"⟧ ≔ 𝟏) (A'⟦"i"⟧ ≔ 𝟎))

/-- If the vertex `i` is in both sets, removes it from the one where this keeps more edges. -/
def disjointStep : Program :=
  .cond ("S'"⟪"i"⟫ =ₙ 𝟏)
    (.cond ("T'"⟪"i"⟫ =ₙ 𝟏)
      (probe "O." "T'" "S'" "out" ;; probe "I." "S'" "T'" "in" ;;
        .cond ("in" <ᵣ "out") ("T'"⟦"i"⟧ ≔ 𝟎) ("S'"⟦"i"⟧ ≔ 𝟎))
      .skip)
    .skip

/-- Computes disjoint subsets `S'` and `T'` of `S` and `T`. -/
def disjointSets : Program :=
  unitWeights ;; makeLists "O." "v" "u" ;; makeLists "I." "u" "v" ;;
  copyMarks "S" "S'" ;; copyMarks "T" "T'" ;;
  .forLt "i" "n" disjointStep

/-- A sum over a list of entries, as a sum over the vertices for which they stand. -/
theorem sum_entries {b : ℕ → ℕ} {f g : ℕ → ℝ} (l : List ℕ) (hl : ∀ e ∈ l, b e < n) :
    (l.map fun e => f e * g (b e)).sum =
      ∑ j : Fin n, (l.map fun e => if b e = j then f e else 0).sum * g j := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    rw [ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')]
    congr 1
    rw [sum_eq_single (⟨b e, hl e List.mem_cons_self⟩ : Fin n)]
    · simp
    · intro j _ hj
      have hj' : b e ≠ j := fun h => hj (Fin.ext h.symm)
      simp [hj']
    · simp

/-- What the entry of a vertex `j` counts for in `probe`, for the marks `f` and `g`. -/
noncomputable def probeWeight (f g : ℕ → ℕ) (i j : ℕ) : ℝ :=
  if j = i then 0 else if f j = 1 then if g j = 1 then 1 else 2 else 0

theorem probe_spec {L A B a : String} {s : Memory} {len : Fin n → ℕ} {W : Fin n → Fin n → ℝ}
    {i : Fin n} (h : HoldsLists s L len W) (hi : s.nat "i" = i) :
    Within (probe L A B a) s (7 * len i + 3) fun s' =>
      s'.real a = ∑ j, W j i * probeWeight (s.natArray A) (s.natArray B) i j := by
  obtain ⟨l, hl, hlen, hlt, hsum⟩ := h.chain i
  simp only [← hsum]
  rw [← sum_entries (g := probeWeight (s.natArray A) (s.natArray B) i) l fun e he => (hlt e he).1]
  refine Within.of_wp ?_
  simp only [probe, wp_seq, wp_setReal, wp_setNat]
  refine ⟨by omega, by omega, wp_loop (fun t k => ∃ l₁,
    Chain (s.natArray (L ++ "next")) (t.nat "cur") l₁ ∧ t.nat "i" = i ∧ t.natArray = s.natArray ∧
      t.realArray = s.realArray ∧ t.real a + (l₁.map fun e => s.realArray (L ++ "wt") e *
        probeWeight (s.natArray A) (s.natArray B) i (s.natArray (L ++ "to") e)).sum =
          (l.map fun e => s.realArray (L ++ "wt") e *
            probeWeight (s.natArray A) (s.natArray B) i (s.natArray (L ++ "to") e)).sum ∧
              7 * l₁.length + 1 ≤ k) ⟨l, by simpa [hi] using hl, by simpa using hi, rfl, rfl,
                by simp, by omega⟩ ?_⟩
  rintro t k ⟨l₁, hc, hti, htn, htr, hts, hk⟩
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · simp only [RAM.Test.Holds, RAM.NatExpr.eval] at hb
    obtain ⟨l₂, rfl, hc₂⟩ := hc.eq_cons hb.ne'
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hk hts
    generalize he : t.nat "cur" - 1 = e at *
    simp only [wp_seq, wp_setNat, wp_cond, wp_setReal, wp_skip, RAM.Test.Holds, RAM.NatExpr.eval,
      RAM.RealExpr.eval, Memory.nat_setNat, Memory.natArray_setNat, Memory.realArray_setNat,
      Memory.nat_setReal, Memory.natArray_setReal, Memory.realArray_setReal, String.reduceEq,
      ite_true, ite_false, he, hti, htn, htr]
    refine ⟨by omega, by omega, fun h₁ => ?_, fun h₁ => ⟨by omega, fun h₂ => ⟨by omega,
      fun h₃ => ?_, fun h₃ => ?_⟩, fun h₂ => ?_⟩⟩
    all_goals
      refine ⟨by omega, by omega, l₂, hc₂, trivial, trivial, trivial, ?_, by omega⟩
      rw [← hts]
      generalize (l₂.map fun e => s.realArray (L ++ "wt") e *
        probeWeight (s.natArray A) (s.natArray B) i (s.natArray (L ++ "to") e)).sum = r
    · simp [probeWeight, h₁]
    · simp [probeWeight, h₁, h₂, h₃]; ring
    · simp [probeWeight, h₁, h₂, h₃]; ring
    · simp [probeWeight, h₁, h₂]
  · have hb : t.nat "cur" = 0 := by simpa using hb
    rw [hb, chain_zero] at hc
    subst hc
    simpa using hts

/-- A program that writes no name under `p` keeps them all. -/
theorem _root_.AlgorithmAnalysis.RAM.Frame.sameUnder {P : Program} {p : String} {s s' : Memory}
    (h : Frame P s s')
    (h₁ : ∀ x ∈ P.natWrites, ∀ z, x ≠ p ++ z) (h₂ : ∀ x ∈ P.natArrayWrites, ∀ z, x ≠ p ++ z)
    (h₃ : ∀ x ∈ P.realWrites, ∀ z, x ≠ p ++ z) (h₄ : ∀ x ∈ P.realArrayWrites, ∀ z, x ≠ p ++ z) :
    SameUnder p s s' :=
  ⟨fun z => h.nat _ fun hx => h₁ _ hx z rfl, fun z => h.natArray _ fun hx => h₂ _ hx z rfl,
    fun z => h.real _ fun hx => h₃ _ hx z rfl, fun z => h.realArray _ fun hx => h₄ _ hx z rfl⟩

theorem copyMarks_spec {A A' : String} {s : Memory} (hA : A ≠ A') (hn : s.nat "n" = n) :
    Within (copyMarks A A') s (4 * n + 2) fun s' =>
      ∀ i < n, (s'.natArray A' i = 1 ↔ s.natArray A i = 1) := by
  refine (Within.forLt (c := 2) (fun j t => t.natArray A = s.natArray A ∧
    ∀ i < j, (t.natArray A' i = 1 ↔ s.natArray A i = 1)) (by decide) hn ⟨rfl, by simp⟩ ?_).mono
      le_rfl fun _ h => h.1.2
  rintro j t hj hi hN ⟨h₁, h₂⟩
  refine Within.of_wp ?_
  have write : ∀ v : ℕ, (v = 1 ↔ s.natArray A j = 1) → ∀ i < j + 1,
      (update (t.natArray A') j v i = 1 ↔ s.natArray A i = 1) := by
    intro v hv i hi'
    obtain hi' | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi'
    · rw [update_of_ne hi'.ne]; exact h₂ i hi'
    · simpa using hv
  simp only [wp_cond, wp_setNatArray, RAM.Test.Holds, RAM.NatExpr.eval, hi, h₁, zero_add]
  refine ⟨by omega, fun h => ⟨by omega, by simpa using hi, by simpa using hN, by simp [hA, h₁], ?_⟩,
    fun h => ⟨by omega, by simpa using hi, by simpa using hN, by simp [hA, h₁], ?_⟩⟩
  · simpa using write 1 (by simp [h])
  · simpa using write 0 (by simp [h])

/-- The removal of the mark of `i`. -/
theorem marks_erase {f : ℕ → ℕ} {A : Finset (Fin n)} (h : ∀ j : Fin n, f j = 1 ↔ j ∈ A)
    (i : Fin n) (j : Fin n) : update f i 0 j = 1 ↔ j ∈ A.erase i := by
  by_cases hj : j = i
  · simp [hj]
  · have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.val_injective h)
    simp [hj, hj', h]

/-- The iterations that are left. -/
theorem sum_rest (g : Fin n → ℕ) {j : ℕ} (hj : j < n) :
    ∑ v : Fin n, (if j ≤ v then g v else 0) =
      g ⟨j, hj⟩ + ∑ v : Fin n, if j + 1 ≤ v then g v else 0 := by
  have h : g ⟨j, hj⟩ = ∑ v : Fin n, if v = ⟨j, hj⟩ then g v else 0 := by simp
  rw [h, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v = ⟨j, hj⟩
  · simp [hv]
  · have hv' : (v : ℕ) ≠ j := fun h => hv (Fin.ext h)
    by_cases h' : j ≤ v
    · simp [hv, h', (by omega : j + 1 ≤ v)]
    · have h'' : ¬ j + 1 ≤ v := by omega
      rw [ite_eq_right hv, ite_eq_right h', ite_eq_right h'']

open scoped Classical in
/-- The invariant of the loop: the sets `A ⊆ S` and `B ⊆ T` have at least the expected number of
edges of `S` and `T`, and no vertex below `j` is in both. -/
structure DisjointInv (G : Digraph (Fin n)) (S T : Finset (Fin n)) (lenO lenI : Fin n → ℕ) (j : ℕ)
    (s : Memory) (A B : Finset (Fin n)) : Prop where
  left : ∀ i : Fin n, s.natArray "S'" i = 1 ↔ i ∈ A
  right : ∀ i : Fin n, s.natArray "T'" i = 1 ↔ i ∈ B
  outLists : HoldsLists s "O." lenO fun j i => if G.Adj i j then 1 else 0
  inLists : HoldsLists s "I." lenI fun i j => if G.Adj i j then 1 else 0
  subset_left : A ⊆ S
  subset_right : B ⊆ T
  le : splitWeight (withoutLoops G) S T ≤ splitWeight (withoutLoops G) A B
  disjoint : ∀ i : Fin n, i < j → i ∉ A ∨ i ∉ B

open scoped Classical in
/-- What `probe` counts, for the marks of `A` and `B`. -/
theorem sum_probeWeight {f g : ℕ → ℕ} {A B : Finset (Fin n)} {i : Fin n} {p p' : Fin n → Prop}
    (hf : ∀ j : Fin n, f j = 1 ↔ j ∈ A) (hg : ∀ j : Fin n, g j = 1 ↔ j ∈ B)
    (hp : ∀ j, p' j ↔ p j ∧ j ≠ i) :
    ∑ j, (if p j then (1 : ℝ) else 0) * probeWeight f g i j =
      ((∑ j, if p' j then endWeight A B j else 0 : ℕ) : ℝ) := by
  push_cast
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj, hp, probeWeight]
  · have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.val_injective h)
    by_cases h₁ : p j <;> by_cases h₂ : j ∈ A <;> by_cases h₃ : j ∈ B <;>
      simp [hp, hj, hj', h₁, h₂, h₃, hf, hg, probeWeight, endWeight]

theorem disjointStep_spec {G : Digraph (Fin n)} {S T A B : Finset (Fin n)} {lenO lenI : Fin n → ℕ}
    {s : Memory} {i : Fin n} (h : DisjointInv G S T lenO lenI i s A B) (hi : s.nat "i" = i) :
    Within disjointStep s (7 * lenO i + 7 * lenI i + 10) fun s' => ∃ A' B',
      DisjointInv G S T lenO lenI (i + 1) s' A' B' := by
  classical
  have loops : ∀ i, ¬ (withoutLoops G).Adj i i := fun i h => h.2 rfl
  -- nothing to do for a vertex that is not in both sets
  have keep : i ∉ A ∨ i ∉ B → DisjointInv G S T lenO lenI (i + 1) s A B := fun hAB =>
    ⟨h.left, h.right, h.outLists, h.inLists, h.subset_left, h.subset_right, h.le, fun j hj => by
      obtain hj | hj := Nat.lt_succ_iff_lt_or_eq.1 hj
      · exact h.disjoint j hj
      · rwa [Fin.val_injective hj]⟩
  refine Within.of_wp ?_
  rw [disjointStep, wp_cond]
  simp only [RAM.Test.Holds, RAM.NatExpr.eval, hi, zero_add, h.left, h.right, wp_cond, wp_skip]
  refine ⟨by omega, fun hA => ⟨by omega, fun hB => ?_, fun hB => ⟨by omega, A, B, keep (.inr hB)⟩⟩,
    fun hA => ⟨by omega, A, B, keep (.inl hA)⟩⟩
  rw [wp_seq]
  refine (probe_spec (A := "T'") (B := "S'") (a := "out") h.outLists hi).wp (by omega) ?_
  rintro s₁ k₁ ho₁ hf₁ hk₁
  have hi₁ : s₁.nat "i" = i := by rw [hf₁.nat _ (by simp [probe, Program.natWrites]), hi]
  have ha₁ : s₁.natArray = s.natArray := funext fun a =>
    hf₁.natArray a (by simp [probe, Program.natArrayWrites])
  have hr₁ : s₁.realArray = s.realArray := funext fun a =>
    hf₁.realArray a (by simp [probe, Program.realArrayWrites])
  have hlists : ∀ {s' : Memory} {L : String} {len : Fin n → ℕ} {W : Fin n → Fin n → ℝ},
      (∀ z, s'.natArray (L ++ z) = s.natArray (L ++ z)) → s'.realArray = s.realArray →
        HoldsLists s L len W → HoldsLists s' L len W := fun h₁ h₂ h =>
    ⟨by simpa only [h₁, h₂] using h.chain⟩
  rw [wp_seq]
  refine (probe_spec (A := "S'") (B := "T'") (a := "in")
    (hlists (fun z => by rw [ha₁]) hr₁ h.inLists) hi₁).wp (by omega) ?_
  rintro s₂ k₂ hi₂ hf₂ hk₂
  have hi₂' : s₂.nat "i" = i := by rw [hf₂.nat _ (by simp [probe, Program.natWrites]), hi₁]
  have ha₂ : s₂.natArray = s.natArray := funext fun a => by
    rw [hf₂.natArray a (by simp [probe, Program.natArrayWrites]), ha₁]
  have hr₂ : s₂.realArray = s.realArray := funext fun a => by
    rw [hf₂.realArray a (by simp [probe, Program.realArrayWrites]), hr₁]
  have ho₂ : s₂.real "out" = s₁.real "out" := hf₂.real _ (by simp [probe, Program.realWrites])
  rw [ha₁, sum_probeWeight (p' := fun j => (withoutLoops G).Adj j i) h.left h.right
    fun j => .rfl] at hi₂
  rw [sum_probeWeight (p' := fun j => (withoutLoops G).Adj i j) h.right h.left
    fun j => and_congr_right fun _ => ne_comm] at ho₁
  have heq := splitWeight_erase_eq loops hA hB
  have hadd : splitWeight (withoutLoops G) A (B.erase i) +
      splitWeight (withoutLoops G) (A.erase i) B =
      2 * splitWeight (withoutLoops G) A B := by
    convert splitWeight_erase_add loops hA hB
  simp only [wp_cond, wp_setNatArray, RAM.Test.Holds, RAM.RealExpr.eval, RAM.NatExpr.eval, hi₂',
    hi₂, ho₂, ho₁, Nat.cast_lt]
  have hO : ∀ (a : String), (∀ z, a ≠ "O." ++ z) → HoldsLists (s₂.setNatArray a i 0) "O." lenO
      fun j i => if G.Adj i j then 1 else 0 := fun a ha =>
    hlists (fun z => by rw [(sameUnder_setNatArray ha s₂ i 0).natArray, ha₂]) hr₂ h.outLists
  have hI : ∀ (a : String), (∀ z, a ≠ "I." ++ z) → HoldsLists (s₂.setNatArray a i 0) "I." lenI
      fun i j => if G.Adj i j then 1 else 0 := fun a ha =>
    hlists (fun z => by rw [(sameUnder_setNatArray ha s₂ i 0).natArray, ha₂]) hr₂ h.inLists
  refine ⟨by omega, fun hlt => ⟨by omega, A, B.erase i, ⟨?_, ?_, hO _ (ne_append (by decide)),
    hI _ (ne_append (by decide)), h.subset_left, (erase_subset _ _).trans h.subset_right, ?_,
      fun j hj => ?_⟩⟩, fun hle => ⟨by omega, A.erase i, B, ⟨?_, ?_,
        hO _ (ne_append (by decide)), hI _ (ne_append (by decide)),
          (erase_subset _ _).trans h.subset_left, h.subset_right, ?_, fun j hj => ?_⟩⟩⟩
  · simpa [ha₂] using h.left
  · simpa [ha₂] using marks_erase h.right i
  · refine h.le.trans ?_
    omega
  · obtain hj | hj := Nat.lt_succ_iff_lt_or_eq.1 hj
    · exact (h.disjoint j hj).imp_right fun h h' => h (mem_of_mem_erase h')
    · simp [Fin.val_injective hj]
  · simpa [ha₂] using marks_erase h.left i
  · simpa [ha₂] using h.right
  · refine h.le.trans ?_
    omega
  · obtain hj | hj := Nat.lt_succ_iff_lt_or_eq.1 hj
    · exact (h.disjoint j hj).imp_left fun h h' => h (mem_of_mem_erase h')
    · simp [Fin.val_injective hj]

theorem DisjointInv.setNat {G : Digraph (Fin n)} {S T A B : Finset (Fin n)} {lenO lenI : Fin n → ℕ}
    {s : Memory} {j : ℕ} (h : DisjointInv G S T lenO lenI j s A B) (v : ℕ) :
    DisjointInv G S T lenO lenI j (s.setNat "i" v) A B :=
  ⟨h.left, h.right, h.outLists.congr (sameUnder_setNat (ne_append (by decide)) _ _),
    h.inLists.congr (sameUnder_setNat (ne_append (by decide)) _ _), h.subset_left, h.subset_right,
    h.le, h.disjoint⟩

theorem disjointSets_spec {G : Digraph (Fin n)} {s : Memory} (h : s.HoldsDigraph G) :
    Within disjointSets s (28 * n + 31 * s.nat "m" + 18) fun s' =>
      s'.marked n "S'" ⊆ s.marked n "S" ∧ s'.marked n "T'" ⊆ s.marked n "T" ∧
        Disjoint (s'.marked n "S'") (s'.marked n "T'") ∧
          directedDensity (withoutLoops G) (s.marked n "S") (s.marked n "T") ≤
            4 * directedDensity G (s'.marked n "S'") (s'.marked n "T'") := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, s.nat "m" = M := ⟨_, rfl⟩
  have hO : Fresh "O." := fresh_of (by decide)
  have hI : Fresh "I." := fresh_of (by decide)
  refine Within.of_wp ?_
  rw [hM, disjointSets, wp_seq]
  -- the lists
  refine unitWeights_spec.wp (by omega) ?_
  rintro s₁ k₁ ⟨hw₁, hn₁, hm₁, ha₁, -⟩ - hk₁
  rw [hM] at hk₁
  have h₁ := h.weights_one hw₁ hn₁ hm₁ ha₁
  have hM₁ := hm₁.trans hM
  rw [wp_seq]
  refine (makeLists_spec (a := "v") (b := "u") (by simp [mainNames]) (by simp [mainNames]) hO
    h₁.vertices hM₁ fun k hk => ⟨(h₁.lt (hM₁ ▸ hk)).2,
      h₁.weight_nonneg (Weighted.isDirectedWeight_one G) (hM₁ ▸ hk)⟩).wp (by omega) ?_
  rintro s₂ k₂ ⟨hO₂, -, ho₂⟩ - hk₂
  have hm₂ := ho₂.sameMain hO
  rw [wp_seq]
  refine (makeLists_spec (a := "u") (b := "v") (by simp [mainNames]) (by simp [mainNames]) hI
    ((hm₂.nat _ (by simp [mainNames])).trans h₁.vertices)
      ((hm₂.nat _ (by simp [mainNames])).trans hM₁) fun k hk => ?_).wp (by omega) ?_
  · rw [hm₂.natArray _ (by simp [mainNames]), hm₂.realArray _ (by simp [mainNames])]
    exact ⟨(h₁.lt (hM₁ ▸ hk)).1,
      h₁.weight_nonneg (Weighted.isDirectedWeight_one G) (hM₁ ▸ hk)⟩
  rintro s₃ k₃ ⟨hI₃, -, ho₃⟩ - hk₃
  have hm₃ := hm₂.trans (ho₃.sameMain hI)
  have hO₃ := hO₂.congr (ho₃.sameUnder (apart_of (by decide) (by decide)))
  -- the copies
  rw [wp_seq]
  refine (copyMarks_spec (A := "S") (A' := "S'") (by decide)
    ((hm₃.nat _ (by simp [mainNames])).trans h₁.vertices)).wp (by omega) ?_
  rintro s₄ k₄ hS₄ hf₄ hk₄
  have hT₄ : s₄.natArray "T" = s₃.natArray "T" :=
    hf₄.natArray _ (by simp [copyMarks, Program.forLt, Program.natArrayWrites])
  have hn₄ : s₄.nat "n" = s₃.nat "n" :=
    hf₄.nat _ (by simp [copyMarks, Program.forLt, Program.natWrites])
  rw [wp_seq]
  refine (copyMarks_spec (A := "T") (A' := "T'") (by decide)
    ((hn₄.trans (hm₃.nat _ (by simp [mainNames]))).trans h₁.vertices)).wp (by omega) ?_
  rintro s₅ k₅ hT₅ hf₅ hk₅
  have hS₅ : s₅.natArray "S'" = s₄.natArray "S'" :=
    hf₅.natArray _ (by simp [copyMarks, Program.forLt, Program.natArrayWrites])
  have hn₅ : s₅.nat "n" = s₄.nat "n" :=
    hf₅.nat _ (by simp [copyMarks, Program.forLt, Program.natWrites])
  have copies : ∀ L, (∀ z, "i" ≠ L ++ z) → (∀ z, "S'" ≠ L ++ z) → (∀ z, "T'" ≠ L ++ z) →
      SameUnder L s₃ s₅ := fun L h₁ h₂ h₃ =>
    (hf₄.sameUnder (by simpa [copyMarks, Program.forLt, Program.natWrites] using h₁)
      (by simpa [copyMarks, Program.forLt, Program.natArrayWrites] using h₂)
      (by simp [copyMarks, Program.forLt, Program.realWrites])
      (by simp [copyMarks, Program.forLt, Program.realArrayWrites])).trans
    (hf₅.sameUnder (by simpa [copyMarks, Program.forLt, Program.natWrites] using h₁)
      (by simpa [copyMarks, Program.forLt, Program.natArrayWrites] using h₃)
      (by simp [copyMarks, Program.forLt, Program.realWrites])
      (by simp [copyMarks, Program.forLt, Program.realArrayWrites]))
  set lenO := endCount (n := n) (s₁.natArray "u") M with hlenO
  set lenI := endCount (n := n) (s₂.natArray "v") M with hlenI
  have hinv : DisjointInv G (s.marked n "S") (s.marked n "T") lenO lenI 0 s₅ (s.marked n "S")
      (s.marked n "T") := by
    refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, subset_rfl, subset_rfl, le_rfl, by simp⟩
    · rw [hS₅, hS₄ i i.isLt, hm₃.natArray _ (by simp [mainNames]), ha₁]
      simp [RAM.Memory.marked]
    · rw [hT₅ i i.isLt, hT₄, hm₃.natArray _ (by simp [mainNames]), ha₁]
      simp [RAM.Memory.marked]
    · convert hO₃.congr (copies "O." (ne_append (by decide)) (ne_append (by decide))
        (ne_append (by decide))) using 1
      funext j i
      rw [← h₁.sum_weight i j, hM₁]
    · convert hI₃.congr (copies "I." (ne_append (by decide)) (ne_append (by decide))
        (ne_append (by decide))) using 1
      funext i j
      rw [← h₁.sum_weight i j, hM₁, hm₂.natArray _ (by simp [mainNames]),
        hm₂.natArray _ (by simp [mainNames]), hm₂.realArray _ (by simp [mainNames])]
      simp only [and_comm]
  have hcountO : ∑ i, lenO i = M := sum_endCount fun k hk => (h₁.lt (hM₁ ▸ hk)).1
  have hcountI : ∑ i, lenI i = M := sum_endCount fun k hk => by
    rw [hm₂.natArray _ (by simp [mainNames])]; exact (h₁.lt (hM₁ ▸ hk)).2
  -- the loop
  refine wp_forLt (N := n) (fun j t k => ∃ A B, DisjointInv G (s.marked n "S") (s.marked n "T")
    lenO lenI j t A B ∧ ∑ v : Fin n, (if j ≤ v then 7 * lenO v + 7 * lenI v + 12 else 0) + 1 ≤ k)
    (by decide) (by rw [hn₅, hn₄, hm₃.nat _ (by simp [mainNames]), h₁.vertices])
    ⟨by omega, _, _, hinv.setNat 0, ?_⟩ ?_ ?_
  · simp only [Nat.zero_le, ite_true, sum_add_distrib, ← mul_sum, hcountO, hcountI, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  · rintro j t k hj hi hN ⟨A, B, hAB, hk⟩
    rw [sum_rest _ hj] at hk
    refine ⟨by omega, (disjointStep_spec (i := ⟨j, hj⟩) hAB hi).wp (by omega) ?_⟩
    rintro t' k' ⟨A', B', hAB'⟩ hf hk'
    refine ⟨?_, ?_, by omega, A', B', hAB'.setNat _, by omega⟩
    · rw [hf.nat _ (by simp [disjointStep, probe, Program.natWrites]), hi]
    · rw [hf.nat _ (by simp [disjointStep, probe, Program.natWrites]), hN]
  · rintro t k - - ⟨A, B, hAB, hk⟩
    have hA : t.marked n "S'" = A := by ext i; simp [RAM.Memory.marked, hAB.left]
    have hB : t.marked n "T'" = B := by ext i; simp [RAM.Memory.marked, hAB.right]
    have hd : Disjoint A B := Finset.disjoint_left.2 fun i hi hi' =>
      (hAB.disjoint i i.isLt).elim (fun h => h hi) fun h => h hi'
    rw [hA, hB]
    refine ⟨by omega, hAB.subset_left, hAB.subset_right, hd,
      directedDensity_le_four_mul hAB.subset_left hAB.subset_right ?_⟩
    rw [← card_edgesBetween_withoutLoops hd, ← splitWeight_of_disjoint _ hd]
    exact (card_le_splitWeight _ _ _).trans hAB.le

end Charikar2000.Programs
