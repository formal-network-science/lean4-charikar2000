module

public import Charikar2000.Programs.Exact.Levels
public import Charikar2000.Weighted.Basic

/-! # The exact computation of `d(G)` in polynomial time

The paper settles the complexity of computing `d(G)` by Theorem 3, which reduces it to linear
programs. The program of this module is an elementary one, which does not solve them. For each pair
`a, b` of possible sizes of the two sets, it splits each edge into copies and assigns them to its
ends. The load of a vertex is the number of its copies, times `a` for a tail and times `b` for a
head. A local search moves copies until the loads of the ends of each edge are balanced. As in
Lemma 7, the largest load bounds the densities of the pairs of sets of sizes `a` and `b`. For a load
`r` just below which there is no other load, the vertices of load at least `r` have a density that
attains the bound up to an error. With enough copies of each edge, the error is smaller than the
difference between the squares of two different densities, so that the best of these pairs has the
maximum density. -/

@[expose] public section

namespace Charikar2000

open Finset

namespace Exact

variable {s : Memory} {u v : ℕ → ℕ} {n m : ℕ}

/-! ### The program on the arrays of the edges -/

/-- The number of copies of each edge. -/
def copies (n : ℕ) : ℕ := 32 * (n + 1) ^ 7

/-- `setup` computes the number of copies and starts with empty sets. -/
theorem setup_spec (hi : Input s u v n m) : Within setup s (5 * n + 5) fun s' =>
    HoldsBest s' u v n m ∧ s'.real "N" = n + 1 ∧ s'.real "K" = copies n := by
  apply Within.of_wp
  rw [setup, wp_seq, wp_setReal, wp_seq]
  refine ⟨by omega, (Within.forLt (c := 3) (fun j t => t.real "N" = j + 1 ∧
    ∀ i < j, t.natArray "S" i = 0 ∧ t.natArray "T" i = 0) (by decide) (by simpa using hi.n_eq)
    (by simp) ?_).wp (by omega) ?_⟩
  · rintro j t hj hjt hn ⟨hN, h⟩
    apply Within.of_wp
    simp only [wp_seq, wp_setReal, wp_setNatArray, RealExpr.eval, NatExpr.eval]
    refine ⟨by omega, by omega, by omega, hjt, hn, by simp [hN], fun i hij => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
    · simpa [hjt, hij.ne] using h i hij
    · simp [hjt]
  · rintro t k ⟨⟨hN, h⟩, -, -⟩ - hk
    simp only [wp_seq, wp_setReal, RealExpr.eval, two]
    refine ⟨by omega, by omega, ?_, by simp [hN], ?_⟩
    · have hS : ∀ a, (∀ i < n, t.natArray a i = 0) → markedBelow t n a = ∅ := fun a ha =>
        filter_eq_empty_iff.2 fun i hi' => by simp [ha i (mem_range.1 hi')]
      refine Eq.trans ?_ (congrArg₂ (sqDensity u v m) (hS "S" fun i hi' => (h i hi').1)
        (hS "T" fun i hi' => (h i hi').2)).symm
      simp [sqDensity]
    · simp [hN, copies]
      ring

/-- The time of `balance` is polynomial. -/
theorem balance_time {b : ℕ} (hm : m ≤ n ^ 2) (hb : b ≤ n) :
    7 * m + 4 * n + 6 + (1 + ((n * (b * (m * copies n) ^ 2) + 1) * (16 * m + 4) + 1)) ≤
      20519 * (n + 1) ^ 22 := by
  have hn : n ≤ n + 1 := Nat.le_succ n
  have hN : 1 ≤ n + 1 := Nat.succ_pos n
  have hm' : m ≤ (n + 1) ^ 2 := hm.trans (Nat.pow_le_pow_left hn 2)
  have hb' := hb.trans hn
  rw [copies]
  generalize n + 1 = N at *
  have h1 : N ≤ N ^ 22 := Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 2 ≤ N ^ 22 := Nat.pow_le_pow_right hN (by norm_num)
  have h3 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
  have h4 : 1 ≤ N ^ 20 := Nat.one_le_pow _ _ hN
  have h5 : n * (b * (m * (32 * N ^ 7)) ^ 2) ≤ 1024 * N ^ 20 :=
    calc n * (b * (m * (32 * N ^ 7)) ^ 2) ≤ N * (N * (N ^ 2 * (32 * N ^ 7)) ^ 2) := by gcongr
      _ = _ := by ring
  have h6 : (n * (b * (m * (32 * N ^ 7)) ^ 2) + 1) * (16 * m + 4) ≤ 20500 * N ^ 22 :=
    calc (n * (b * (m * (32 * N ^ 7)) ^ 2) + 1) * (16 * m + 4)
        ≤ (1025 * N ^ 20) * (20 * N ^ 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  omega

/-- The time of `tryLevels` is polynomial. -/
theorem tryLevels_time (hm : m ≤ n ^ 2) :
    (24 * n + 10 * m + 28) * n + 2 ≤ 64 * (n + 1) ^ 22 := by
  have h1 : (24 * n + 10 * m + 28) * n + 2 ≤ 64 * (n + 1) ^ 3 := by nlinarith [sq_nonneg n]
  exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)))

/-- The square of the density of the sets found so far is at least that of all pairs of sets of the
sizes `a` and `b`. -/
def BestFor (s : Memory) (u v : ℕ → ℕ) (n m a b : ℕ) : Prop :=
  ∀ S T : Finset ℕ, S ⊆ range n → T ⊆ range n → #S = a → #T = b →
    sqDensity u v m S T ≤ s.real "best"

/-- `searchRow` finds sets that are at least as dense as all sets of the sizes `a` and `b`, for all
`b` between `1` and `n`. -/
theorem searchRow_spec {a : ℕ} (hi : Input s u v n m) (hm : m ≤ n ^ 2)
    (hbest : HoldsBest s u v n m) (hN : s.real "N" = n + 1) (hK : s.real "K" = copies n)
    (ha : s.real "a" = a) (ha₀ : 0 < a) (han : a ≤ n) :
    Within searchRow s (20589 * (n + 1) ^ 23) fun s' => HoldsBest s' u v n m ∧
      s.real "best" ≤ s'.real "best" ∧ ∀ b, 0 < b → b ≤ n → BestFor s' u v n m a b := by
  refine (Within.seq (T := 1) (T' := (20584 * (n + 1) ^ 22 + 2) * n + 2)
    (R := fun t => Input t u v n m ∧ HoldsBest t u v n m ∧ Weights t n (copies n) a 0 ∧
      t.real "best" = s.real "best") ?_ ?_).mono ?_ fun _ h => h
  · apply Within.of_wp
    rw [wp_setReal]
    exact ⟨le_rfl, hi.setReal _ _, hbest.setReal (by decide) _,
      ⟨by simp [hN], by simp [hK], by simp [ha], by simp⟩, by simp⟩
  · rintro s₁ ⟨hi₁, hbest₁, hw₁, hb₁⟩ -
    refine (Within.forLt (fun j t => Input t u v n m ∧ HoldsBest t u v n m ∧
      Weights t n (copies n) a j ∧ s.real "best" ≤ t.real "best" ∧
        ∀ b, 0 < b → b ≤ j → BestFor t u v n m a b) (by decide) hi₁.n_eq ?_ ?_).mono le_rfl
      fun t h => ⟨h.1.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩
    · exact ⟨hi₁.setNat (by decide) (by decide) _, hbest₁.setNat _ _, hw₁.setNat _ _,
        by simp [hb₁], fun b h h' => by omega⟩
    · rintro j t hj hjt - ⟨hi₂, hbest₂, hw₂, hle₂, h₂⟩
      apply Within.of_wp
      have hN1 : 1 ≤ (n + 1) ^ 22 := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have ht := tryLevels_time hm
      have hbt := balance_time (b := j + 1) hm hj
      rw [wp_seq, wp_setReal, wp_seq]
      refine ⟨by omega, (balance_spec (K := copies n) (b := j + 1) (hi₂.setReal "b" _)
        ⟨by simp [hw₂.N_eq], by simp [hw₂.K_eq], by simp [hw₂.a_eq], by simp [hw₂.b_eq]⟩ han
        hj).wp (by omega) ?_⟩
      rintro t₃ k₃ ⟨x, y, h₃, hbal⟩ hf₃ hk₃
      have hi₃ := (hi₂.setReal "b" _).frame hf₃ (by decide)
      have hbest₃ := (hbest₂.setReal (x := "b") (by decide) _).frame hf₃ (by decide)
      have hb₃ : t₃.real "best" = t.real "best" := by simpa using hf₃.real "best" (by decide)
      refine (tryLevels_spec hi₃ hbest₃ rfl rfl).wp (by omega) ?_
      rintro t₄ k₄ ⟨hbest₄, hle₄, h₄⟩ hf₄ -
      have hf₃' : ∀ x, x ≠ "b" → x ∉ balance.realWrites → t₃.real x = t.real x := fun x hx hx' => by
        simpa [hx] using hf₃.real x hx'
      have hi₄ := hi₃.frame hf₄ (by decide)
      refine ⟨?_, hi₄.n_eq, hi₄.setNat (by decide) (by decide) _, hbest₄.setNat _ _,
        Weights.setNat ⟨?_, ?_, ?_, ?_⟩ _ _, ?_, ?_⟩
      · exact ((hf₄.nat _ (by decide)).trans (hf₃.nat _ (by decide))).trans hjt
      · exact ((hf₄.real _ (by decide)).trans (hf₃' _ (by decide) (by decide))).trans hw₂.N_eq
      · exact ((hf₄.real _ (by decide)).trans (hf₃' _ (by decide) (by decide))).trans hw₂.K_eq
      · exact ((hf₄.real _ (by decide)).trans (hf₃' _ (by decide) (by decide))).trans hw₂.a_eq
      · rw [hf₄.real _ (by decide), hf₃.real _ (by decide)]
        simp [hw₂.b_eq]
      · exact hle₂.trans (hb₃.symm.le.trans hle₄)
      · intro b hb₀ hbj S T hS hT hSa hTb
        rcases Nat.le_succ_iff.1 hbj with hbj | rfl
        · exact (h₂ b hb₀ hbj S T hS hT hSa hTb).trans (hb₃.symm.le.trans hle₄)
        obtain ⟨r, ⟨i, hin, hir⟩, hr⟩ := exists_level hi₃.u_lt hi₃.v_lt hm le_rfl h₃.add
          (fun k hk => (hbal k hk).left) (fun k hk => (hbal k hk).right) hS hT hSa hTb ha₀ hb₀
        refine (hr.trans_eq ?_).trans (h₄ i hin r ?_)
        · congr 1 <;> ext i <;> simp only [mem_level, mem_filter, mem_range] <;>
            refine and_congr_right fun hi' => ?_
          · rw [h₃.left.loads i hi', Nat.cast_le]
          · rw [h₃.right.loads i hi', Nat.cast_le]
        · rw [h₃.left.loads i hin, h₃.right.loads i hin]
          exact hir.imp (congrArg _) (congrArg _)
  · have hN1 : 1 ≤ (n + 1) ^ 23 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hN2 : (n + 1) ^ 22 * n ≤ (n + 1) ^ 23 := by
      rw [pow_succ _ 22]
      gcongr
      omega
    have hN3 : n ≤ (n + 1) ^ 23 := (Nat.le_succ n).trans (Nat.le_self_pow (by norm_num) _)
    calc 1 + ((20584 * (n + 1) ^ 22 + 2) * n + 2) = 20584 * ((n + 1) ^ 22 * n) + 2 * n + 3 := by
          ring
      _ ≤ 20589 * (n + 1) ^ 23 := by omega

/-- The program finds sets that are at least as dense as all pairs of nonempty sets. -/
theorem exactProgram_spec (hi : Input s u v n m) (hm : m ≤ n ^ 2) :
    Within exactProgram s (20610 * (n + 1) ^ 24) fun s' => HoldsBest s' u v n m ∧
      ∀ a b, 0 < a → a ≤ n → 0 < b → b ≤ n → BestFor s' u v n m a b := by
  refine (Within.seq (T' := 1 + ((20590 * (n + 1) ^ 23 + 2) * n + 2)) (setup_spec hi)
    fun s₁ h₁ hf₁ => ?_).mono ?_ fun _ h => h
  · obtain ⟨hbest₁, hN₁, hK₁⟩ := h₁
    have hi₁ := hi.frame hf₁ (by decide)
    refine Within.seq (R := fun t => Input t u v n m ∧ HoldsBest t u v n m ∧
      t.real "N" = n + 1 ∧ t.real "K" = copies n ∧ t.real "a" = 0) ?_ ?_
    · apply Within.of_wp
      rw [wp_setReal]
      exact ⟨le_rfl, hi₁.setReal _ _, hbest₁.setReal (by decide) _, by simp [hN₁], by simp [hK₁],
        by simp⟩
    rintro s₂ ⟨hi₂, hbest₂, hN₂, hK₂, ha₂⟩ -
    refine (Within.forLt (fun j t => Input t u v n m ∧ HoldsBest t u v n m ∧
      t.real "N" = n + 1 ∧ t.real "K" = copies n ∧ t.real "a" = j ∧
        ∀ a b, 0 < a → a ≤ j → 0 < b → b ≤ n → BestFor t u v n m a b) (by decide) hi₂.n_eq ?_
      ?_).mono le_rfl fun t h => ⟨h.1.2.1, h.1.2.2.2.2.2⟩
    · exact ⟨hi₂.setNat (by decide) (by decide) _, hbest₂.setNat _ _, hN₂, hK₂, by simp [ha₂],
        fun a b h h' => by omega⟩
    · rintro j t hj hjt - ⟨hi₃, hbest₃, hN₃, hK₃, ha₃, h₃⟩
      apply Within.of_wp
      have hN1 : 1 ≤ (n + 1) ^ 23 := Nat.one_le_pow _ _ (Nat.succ_pos n)
      rw [wp_seq, wp_setReal]
      refine ⟨by omega, (searchRow_spec (a := j + 1) (hi₃.setReal "a" _) hm
        (hbest₃.setReal (by decide) _) (by simp [hN₃]) (by simp [hK₃]) (by simp [ha₃])
        (Nat.succ_pos j) hj).wp (by omega) ?_⟩
      rintro t₄ k₄ ⟨hbest₄, hle₄, h₄⟩ hf₄ -
      have hi₄ := (hi₃.setReal "a" _).frame hf₄ (by decide)
      replace hle₄ : t.real "best" ≤ t₄.real "best" := by simpa using hle₄
      refine ⟨(hf₄.nat _ (by decide)).trans hjt, hi₄.n_eq,
        hi₄.setNat (by decide) (by decide) _, hbest₄.setNat _ _, ?_, ?_, ?_, ?_⟩
      · simpa [hN₃] using hf₄.real "N" (by decide)
      · simpa [hK₃] using hf₄.real "K" (by decide)
      · simpa [ha₃] using hf₄.real "a" (by decide)
      · intro a b ha₀ haj hb₀ hbn
        rcases Nat.le_succ_iff.1 haj with haj | rfl
        · exact fun S T hS hT hSa hTb => (h₃ a b ha₀ haj hb₀ hbn S T hS hT hSa hTb).trans hle₄
        · exact h₄ b hb₀ hbn
  · have hN1 : 1 ≤ (n + 1) ^ 24 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hN2 : (n + 1) ^ 23 * n ≤ (n + 1) ^ 24 := by
      rw [pow_succ _ 23]
      gcongr
      omega
    have hN3 : n ≤ (n + 1) ^ 24 := (Nat.le_succ n).trans (Nat.le_self_pow (by norm_num) _)
    calc 5 * n + 5 + (1 + ((20590 * (n + 1) ^ 23 + 2) * n + 2))
        = 20590 * ((n + 1) ^ 23 * n) + 7 * n + 8 := by ring
      _ ≤ 20610 * (n + 1) ^ 24 := by omega

/-! ### The input as a directed graph -/

variable {G : Digraph (Fin n)}

/-- The arrays of a directed graph describe its edges. -/
theorem input_of_holdsDigraph (h : s.HoldsDigraph G) :
    Input s (s.natArray "u") (s.natArray "v") n (s.nat "m") := by
  have key : ∀ k < s.nat "m", s.natArray "u" k < n ∧ s.natArray "v" k < n := fun k hk => by
    obtain ⟨i, j, -, hij⟩ := h.edges.mapsTo hk
    obtain ⟨h1, h2⟩ := Prod.mk.inj hij
    exact ⟨h1 ▸ i.isLt, h2 ▸ j.isLt⟩
  exact ⟨h.vertices, rfl, rfl, rfl, fun k hk => (key k hk).1, fun k hk => (key k hk).2⟩

/-- A directed graph has at most `n²` edges. -/
theorem edges_le_sq (h : s.HoldsDigraph G) : s.nat "m" ≤ n ^ 2 := by
  have hi := input_of_holdsDigraph h
  have := card_le_card_of_injOn (s := range (s.nat "m")) (t := range n ×ˢ range n)
    (fun k => (s.natArray "u" k, s.natArray "v" k))
    (fun k hk => by
      have hk := mem_range.1 hk
      simpa using ⟨hi.u_lt k hk, hi.v_lt k hk⟩)
    (fun k hk l hl => h.edges.injOn (mem_range.1 hk) (mem_range.1 hl))
  simpa [sq] using this

/-- The edges between two sets of vertices, counted in the arrays. -/
theorem card_edgesBetween_eq (h : s.HoldsDigraph G) (S T : Finset (Fin n)) :
    #(edgesBetween G S T) = edgeCount (s.natArray "u") (s.natArray "v") (s.nat "m")
      (S.map Fin.valEmbedding) (T.map Fin.valEmbedding) := by
  classical
  have h1 : #(edgesBetween G S T) =
      #((edgesBetween G S T).image fun e => (e.1.val, e.2.val)) :=
    (card_image_of_injective _ fun e e' he => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)).symm
  rw [h1, edgeCount, ← card_image_of_injOn (f := fun k => (s.natArray "u" k, s.natArray "v" k))
    fun k hk l hl => h.edges.injOn (mem_range.1 (mem_filter.1 hk).1)
      (mem_range.1 (mem_filter.1 hl).1)]
  congr 1
  ext ⟨p, q⟩
  simp only [mem_image, mem_edgesBetween, mem_filter, mem_range, mem_map, Fin.valEmbedding_apply,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hij, hi, hj⟩, rfl, rfl⟩
    obtain ⟨k, hk, hk'⟩ := h.edges.surjOn ⟨i, j, hij, rfl⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hk'
    exact ⟨k, ⟨hk, ⟨i, hi, h1.symm⟩, j, hj, h2.symm⟩, h1, h2⟩
  · rintro ⟨k, ⟨hk, ⟨i, hi, hi'⟩, j, hj, hj'⟩, rfl, rfl⟩
    obtain ⟨i', j', hij, hk'⟩ := h.edges.mapsTo hk
    obtain ⟨h1, h2⟩ := Prod.mk.inj hk'
    obtain rfl : i = i' := Fin.ext (hi'.trans h1)
    obtain rfl : j = j' := Fin.ext (hj'.trans h2)
    exact ⟨(i, j), ⟨hij, hi, hj⟩, hi', hj'⟩

/-- The square of the density `d(S, T)`, computed from the arrays. -/
theorem directedDensity_sq (h : s.HoldsDigraph G) (S T : Finset (Fin n)) :
    directedDensity G S T ^ 2 = sqDensity (s.natArray "u") (s.natArray "v") (s.nat "m")
      (S.map Fin.valEmbedding) (T.map Fin.valEmbedding) := by
  rw [directedDensity, sqDensity, card_edgesBetween_eq h, card_map, card_map, div_pow,
    Real.sq_sqrt (by positivity), sq]

/-- The marked indices are the marked vertices. -/
theorem markedBelow_eq (s : Memory) (n : ℕ) (a : String) :
    markedBelow s n a = (s.marked n a).map Fin.valEmbedding := by
  ext i
  simp only [markedBelow, Memory.marked, mem_filter, mem_range, mem_map, mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hi, h⟩
    exact ⟨⟨i, hi⟩, h, rfl⟩
  · rintro ⟨j, h, rfl⟩
    exact ⟨j.isLt, h⟩

end Exact

open Exact in
/-- A program finds sets `S` and `T` of maximum density in polynomial time. -/
theorem exact_time : ∃ (P : Program) (C k : ℕ), ∀ (n : ℕ) (G : Digraph (Fin n)) (s : Memory),
    s.HoldsDigraph G → ∃ t s', Runs P s t s' ∧ t ≤ C * (n + 1) ^ k ∧
      directedDensity G (s'.marked n "S") (s'.marked n "T") = maxDirectedDensity G := by
  refine ⟨exactProgram, 20610, 24, fun n G s h => ?_⟩
  obtain ⟨t, s', hr, ht, hbest, hall⟩ :=
    exactProgram_spec (input_of_holdsDigraph h) (edges_le_sq h)
  refine ⟨t, s', hr, ht, le_antisymm ?_ ?_⟩
  · rw [directedDensity_eq_weighted, maxDirectedDensity_eq_weighted]
    exact Weighted.directedDensity_le_maxDirectedDensity G _ _ _
  obtain ⟨S, T, hST⟩ : ∃ S T, directedDensity G S T = maxDirectedDensity G := by
    rw [directedDensity_eq_weighted, maxDirectedDensity_eq_weighted]
    exact Weighted.exists_directedDensity_eq_maxDirectedDensity G _
  have h0 : ∀ S T, 0 ≤ directedDensity G S T := fun S T => by
    rw [directedDensity]
    positivity
  rw [← hST]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · refine le_trans (le_of_eq ?_) (h0 _ _)
    simp [directedDensity]
  rcases T.eq_empty_or_nonempty with rfl | hT
  · refine le_trans (le_of_eq ?_) (h0 _ _)
    simp [directedDensity]
  refine (pow_le_pow_iff_left₀ (h0 _ _) (h0 _ _) two_ne_zero).1 ?_
  have hsub : ∀ S : Finset (Fin n), S.map Fin.valEmbedding ⊆ range n := fun S i hi => by
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    exact mem_range.2 j.isLt
  have hcard : ∀ S : Finset (Fin n), #S ≤ n := fun S => by simpa using card_le_univ S
  rw [directedDensity_sq h, directedDensity_sq h, ← markedBelow_eq, ← markedBelow_eq, ← hbest]
  exact hall _ _ hS.card_pos (hcard S) hT.card_pos (hcard T) _ _ (hsub S) (hsub T) (card_map _)
    (card_map _)

end Charikar2000
