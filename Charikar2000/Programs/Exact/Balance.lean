module

public import Charikar2000.Programs.Exact.Code
public import Charikar2000.Programs.Exact.Loads

/-! # The local search for balanced loads

`balance` halts with balanced loads: each move of a copy decreases the energy, so that the number of
scans of the edges is at most the energy at the start plus one. -/

@[expose] public section

namespace Charikar2000.Exact

open Finset
open AlgorithmAnalysis RAM

/-- The memory holds a graph with the vertices `0, …, n - 1`, whose edge number `k < m` goes from
`u k` to `v k`. -/
structure Input (s : Memory) (u v : ℕ → ℕ) (n m : ℕ) : Prop where
  n_eq : s.nat "n" = n
  m_eq : s.nat "m" = m
  u_eq : s.natArray "u" = u
  v_eq : s.natArray "v" = v
  u_lt : ∀ k < m, u k < n
  v_lt : ∀ k < m, v k < n

/-- A program that does not write the input keeps it. -/
theorem Input.frame {s s' : Memory} {u v : ℕ → ℕ} {n m : ℕ} {P : Program} (h : Input s u v n m)
    (hf : Frame P s s') (hP : "n" ∉ P.natWrites ∧ "m" ∉ P.natWrites ∧ "u" ∉ P.natArrayWrites ∧
      "v" ∉ P.natArrayWrites) : Input s' u v n m :=
  ⟨(hf.nat _ hP.1).trans h.n_eq, (hf.nat _ hP.2.1).trans h.m_eq,
    (hf.natArray _ hP.2.2.1).trans h.u_eq, (hf.natArray _ hP.2.2.2).trans h.v_eq, h.u_lt, h.v_lt⟩

theorem Input.setNat {s : Memory} {u v : ℕ → ℕ} {n m : ℕ} (h : Input s u v n m) {i : String}
    (hin : "n" ≠ i) (him : "m" ≠ i) (j : ℕ) : Input (s.setNat i j) u v n m :=
  ⟨by simp [hin, h.n_eq], by simp [him, h.m_eq], h.u_eq, h.v_eq, h.u_lt, h.v_lt⟩

theorem Input.setReal {s : Memory} {u v : ℕ → ℕ} {n m : ℕ} (h : Input s u v n m) (x : String)
    (r : ℝ) : Input (s.setReal x r) u v n m :=
  ⟨h.n_eq, h.m_eq, h.u_eq, h.v_eq, h.u_lt, h.v_lt⟩

/-- The arrays `X` and `A` hold the numbers `x k` of copies of the edges at their ends `u k`, and
the loads of the vertices with the weight `w`. -/
structure Side (s : Memory) (X A : String) (u x : ℕ → ℕ) (n m w : ℕ) : Prop where
  copies : ∀ k < m, s.realArray X k = x k
  loads : ∀ i < n, s.realArray A i = (w * load u x m i : ℕ)

variable {s : Memory} {u v x y : ℕ → ℕ} {n m w w' K k : ℕ}

/-- The memory after an edge loses a copy at its end. -/
theorem Side.remove {s' : Memory} {X A : String} (h : Side s X A u x n m w) (hk : k < m)
    (hx : 0 < x k) (hX : s'.realArray X = Function.update (s.realArray X) k (s.realArray X k - 1))
    (hA : s'.realArray A = Function.update (s.realArray A) (u k) (s.realArray A (u k) - w)) :
    Side s' X A u (Function.update x k (x k - 1)) n m w := by
  constructor
  · intro l hl
    rw [hX]
    by_cases hlk : l = k
    · subst hlk
      simp [h.copies l hl, Nat.cast_pred hx]
    · simp [hlk, h.copies l hl]
  · intro i hi
    have hload := load_update_sub u hk hx i
    rw [hA]
    by_cases hik : i = u k
    · subst hik
      rw [ite_eq_left rfl] at hload
      simp only [Function.update_self, h.loads _ hi, hload]
      push_cast
      ring
    · rw [ite_eq_right hik, add_zero] at hload
      simp [hik, h.loads i hi, hload]

/-- The memory after an edge gets a copy at its end. -/
theorem Side.add {s' : Memory} {X A : String} (h : Side s X A u x n m w) (hk : k < m)
    (hX : s'.realArray X = Function.update (s.realArray X) k (s.realArray X k + 1))
    (hA : s'.realArray A = Function.update (s.realArray A) (u k) (s.realArray A (u k) + w)) :
    Side s' X A u (Function.update x k (x k + 1)) n m w := by
  constructor
  · intro l hl
    rw [hX]
    by_cases hlk : l = k
    · subst hlk
      simp [h.copies l hl]
    · simp [hlk, h.copies l hl]
  · intro i hi
    have hload := load_update_add u x hk i
    rw [hA]
    by_cases hik : i = u k
    · subst hik
      rw [ite_eq_left rfl] at hload
      simp only [Function.update_self, h.loads _ hi, hload]
      push_cast
      ring
    · rw [ite_eq_right hik, add_zero] at hload
      simp [hik, h.loads i hi, hload]

/-- `shift` either moves a copy, which decreases the energy, and sets `moved`, or finds that the
edge `k` has no copy to move from `u k` to `v k`. -/
theorem shift_spec {X Y A B a b U V : String} (hd : [X, Y, A, B].Nodup) (hk : s.nat "k" = k)
    (hkm : k < m) (hU : s.natArray U = u) (hV : s.natArray V = v) (hu : u k < n) (hv : v k < n)
    (hN : s.real "N" = n + 1) (ha : s.real a = w) (hb : s.real b = w') (hw : w ≤ n) (hw' : w' ≤ n)
    (hx : Side s X A u x n m w) (hy : Side s Y B v y n m w') (hxy : ∀ k < m, x k + y k = K)
    (hmoved : s.nat "moved" ≤ 1) :
    Within (shift X Y A B a b U V) s 7 fun s' => ∃ x' y', Side s' X A u x' n m w ∧
      Side s' Y B v y' n m w' ∧ (∀ k < m, x' k + y' k = K) ∧ s'.nat "moved" ≤ 1 ∧
      energy u v n m w w' x' y' + s'.nat "moved" ≤ energy u v n m w w' x y + s.nat "moved" ∧
      (s'.nat "moved" = 0 → s.nat "moved" = 0 ∧ x' = x ∧ y' = y ∧
        (0 < x k → w * load u x m (u k) ≤ w' * load v y m (v k) + (n + 1))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hd
  obtain ⟨⟨hXY, hXA, hXB⟩, ⟨hYA, hYB⟩, hAB⟩ := hd
  have test₁ : ((0 : ℝ) < s.realArray X k) ↔ 0 < x k := by
    rw [hx.copies k hkm]; exact Nat.cast_pos
  have test₂ : (s.realArray B (v k) + (n + 1) < s.realArray A (u k)) ↔
      w' * load v y m (v k) + (n + 1) < w * load u x m (u k) := by
    rw [hx.loads _ hu, hy.loads _ hv]; exact_mod_cast Iff.rfl
  apply Within.of_wp
  rw [shift, wp_cond]
  simp only [RAM.Test.Holds, RAM.RealExpr.eval, RAM.NatExpr.eval, hk, test₁]
  refine ⟨by omega, fun h₁ => ?_, fun h₁ => ?_⟩
  · rw [wp_cond]
    simp only [RAM.Test.Holds, RAM.RealExpr.eval, RAM.NatExpr.eval, hk, hU, hV, hN, test₂]
    refine ⟨by omega, fun h₂ => ?_, fun h₂ => ?_⟩
    · simp only [wp_seq, wp_setRealArray, wp_setNat]
      refine ⟨by omega, by omega, by omega, by omega, by omega,
        Function.update x k (x k - 1), Function.update y k (y k + 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine hx.remove hkm h₁ ?_ ?_ <;>
          simp [hk, hU, ha, hXY, hXA, hXB, hAB, Ne.symm hXA, Ne.symm hYA]
      · refine hy.add hkm ?_ ?_ <;>
          simp [hk, hV, hb, hYA, hYB, Ne.symm hXY, Ne.symm hXB, Ne.symm hYB, Ne.symm hAB]
      · intro l hl
        have := hxy l hl
        by_cases hlk : l = k
        · subst hlk
          simp only [Function.update_self]
          omega
        · simpa [hlk] using this
      · simp
      · have := energy_move (a := w) (b := w') hkm hu hv h₁ (g := n + 1) (by omega) h₂
        simpa using this.trans (Nat.le_add_right _ _)
      · simp
    · rw [wp_skip]
      exact ⟨by omega, x, y, hx, hy, hxy, hmoved, le_rfl, fun h => ⟨h, rfl, rfl, fun _ => by omega⟩⟩
  · rw [wp_skip]
    exact ⟨by omega, x, y, hx, hy, hxy, hmoved, le_rfl,
      fun h => ⟨h, rfl, rfl, fun h => absurd h h₁⟩⟩

/-- The registers that `balance` reads and does not write. -/
structure Weights (s : Memory) (n K a b : ℕ) : Prop where
  N_eq : s.real "N" = n + 1
  K_eq : s.real "K" = K
  a_eq : s.real "a" = a
  b_eq : s.real "b" = b

theorem Weights.frame {s' : Memory} {a b : ℕ} {P : Program} (h : Weights s n K a b)
    (hf : Frame P s s') (hP : "N" ∉ P.realWrites ∧ "K" ∉ P.realWrites ∧ "a" ∉ P.realWrites ∧
      "b" ∉ P.realWrites) : Weights s' n K a b :=
  ⟨(hf.real _ hP.1).trans h.N_eq, (hf.real _ hP.2.1).trans h.K_eq,
    (hf.real _ hP.2.2.1).trans h.a_eq, (hf.real _ hP.2.2.2).trans h.b_eq⟩

theorem Weights.setNat {a b : ℕ} (h : Weights s n K a b) (i : String) (j : ℕ) :
    Weights (s.setNat i j) n K a b := ⟨h.N_eq, h.K_eq, h.a_eq, h.b_eq⟩

/-- The memory holds an assignment of the `K` copies of each edge to its ends, `x k` of them to the
tail and `y k` to the head, and the loads. -/
structure Assigned (s : Memory) (u v : ℕ → ℕ) (n m K a b : ℕ) (x y : ℕ → ℕ) : Prop where
  left : Side s "X" "A" u x n m a
  right : Side s "Y" "B" v y n m b
  add : ∀ k < m, x k + y k = K

theorem Assigned.setNat {a b : ℕ} (h : Assigned s u v n m K a b x y) (i : String) (j : ℕ) :
    Assigned (s.setNat i j) u v n m K a b x y :=
  ⟨⟨h.left.1, h.left.2⟩, ⟨h.right.1, h.right.2⟩, h.add⟩

/-- No copy of the edge `k` is at an end whose load exceeds that of the other end by more than
`n + 1`. -/
structure BalancedAt (u v : ℕ → ℕ) (n m a b : ℕ) (x y : ℕ → ℕ) (k : ℕ) : Prop where
  left : 0 < x k → a * load u x m (u k) ≤ b * load v y m (v k) + (n + 1)
  right : 0 < y k → b * load v y m (v k) ≤ a * load u x m (u k) + (n + 1)

variable {a b : ℕ}

/-- A scan decreases the energy if it moves a copy, and otherwise finds that the loads are
balanced. -/
theorem scan_spec (hi : Input s u v n m) (hw : Weights s n K a b) (ha : a ≤ n) (hb : b ≤ n)
    (h : Assigned s u v n m K a b x y) :
    Within scan s (16 * m + 3) fun s' => ∃ x' y', Assigned s' u v n m K a b x' y' ∧
      s'.nat "moved" ≤ 1 ∧ energy u v n m a b x' y' + s'.nat "moved" ≤ energy u v n m a b x y ∧
      (s'.nat "moved" = 0 → ∀ k < m, BalancedAt u v n m a b x' y' k) := by
  rw [show 16 * m + 3 = 1 + ((14 + 2) * m + 2) by ring]
  refine Within.seq (R := fun s' => Input s' u v n m ∧ Weights s' n K a b ∧
    Assigned s' u v n m K a b x y ∧ s'.nat "moved" = 0) ?_ ?_
  · exact Within.setNat ⟨hi.setNat (by decide) (by decide) _, hw.setNat _ _, h.setNat _ _,
      by simp⟩
  rintro s₁ ⟨hi₁, hw₁, h₁, hmoved₁⟩ -
  refine (Within.forLt (c := 14) (fun j s' => Input s' u v n m ∧ Weights s' n K a b ∧
    s'.nat "moved" ≤ 1 ∧ ∃ x' y', Assigned s' u v n m K a b x' y' ∧
      energy u v n m a b x' y' + s'.nat "moved" ≤ energy u v n m a b x y ∧
      (s'.nat "moved" = 0 → ∀ k < j, BalancedAt u v n m a b x' y' k)) (by decide) hi₁.m_eq ?_
      ?_).mono le_rfl ?_
  · exact ⟨hi₁.setNat (by decide) (by decide) _, hw₁.setNat _ _, by simp [hmoved₁], x, y,
      h₁.setNat _ _, by simp [hmoved₁], by simp⟩
  · rintro j t hj hjt - ⟨hi₂, hw₂, hm₂, x₂, y₂, h₂, he₂, hb₂⟩
    refine (Within.seq (T := 7) (T' := 7) (shift_spec (by decide) hjt hj hi₂.u_eq hi₂.v_eq
      (hi₂.u_lt j hj) (hi₂.v_lt j hj) hw₂.N_eq hw₂.a_eq hw₂.b_eq ha hb h₂.left h₂.right h₂.add
      hm₂).frame (R' := fun s' => s'.nat "k" = j ∧ Input s' u v n m ∧ Weights s' n K a b ∧
        s'.nat "moved" ≤ 1 ∧ ∃ x' y', Assigned s' u v n m K a b x' y' ∧
          energy u v n m a b x' y' + s'.nat "moved" ≤ energy u v n m a b x y ∧
          (s'.nat "moved" = 0 → ∀ k < j + 1, BalancedAt u v n m a b x' y' k)) ?_).mono le_rfl ?_
    · rintro t₃ ⟨⟨x₃, y₃, hx₃, hy₃, hadd₃, hm₃, he₃, hb₃⟩, hf₃⟩ -
      have hi₃ := hi₂.frame hf₃ (by decide)
      have hw₃ := hw₂.frame hf₃ (by decide)
      have hk₃ : t₃.nat "k" = j := (hf₃.nat _ (by decide)).trans hjt
      refine (shift_spec (K := K) (by decide) hk₃ hj hi₃.v_eq hi₃.u_eq (hi₃.v_lt j hj)
        (hi₃.u_lt j hj) hw₃.N_eq hw₃.b_eq hw₃.a_eq hb ha hy₃ hx₃
        (fun k hk => (add_comm _ _).trans (hadd₃ k hk)) hm₃).frame.mono le_rfl ?_
      rintro t₄ ⟨⟨y₄, x₄, hy₄, hx₄, hadd₄, hm₄, he₄, hb₄⟩, hf₄⟩
      rw [energy_swap u v n m a b x₄, energy_swap u v n m a b x₃] at he₄
      refine ⟨(hf₄.nat _ (by decide)).trans hk₃, hi₃.frame hf₄ (by decide),
        hw₃.frame hf₄ (by decide), hm₄, x₄, y₄,
        ⟨hx₄, hy₄, fun k hk => (add_comm _ _).trans (hadd₄ k hk)⟩, by omega, ?_⟩
      intro h0 k hk
      obtain ⟨h0₃, rfl, rfl, hbal⟩ := hb₄ h0
      obtain ⟨h0₂, rfl, rfl, hbal'⟩ := hb₃ h0₃
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact hb₂ h0₂ k hk
      · exact ⟨hbal', hbal⟩
    · rintro t₄ ⟨hk₄, hi₄, hw₄, hm₄, x₄, y₄, h₄, he₄, hb₄⟩
      exact ⟨hk₄, hi₄.m_eq, hi₄.setNat (by decide) (by decide) _, hw₄.setNat _ _,
        by simpa using hm₄, x₄, y₄, h₄.setNat _ _, by simpa using he₄, by simpa using hb₄⟩
  · rintro s' ⟨⟨-, -, hm', x', y', h', he', hb'⟩, -, -⟩
    exact ⟨x', y', h', hm', he', hb'⟩

/-- At the start all copies are at the heads. -/
theorem initLoads_spec (hi : Input s u v n m) (hw : Weights s n K a b) :
    Within initLoads s (7 * m + 4 * n + 6) fun s' =>
      Assigned s' u v n m K a b (fun _ => 0) fun _ => K := by
  rw [show 7 * m + 4 * n + 6 = ((2 + 2) * m + 2) + (((2 + 2) * n + 2) + ((1 + 2) * m + 2)) by ring]
  refine Within.seq (Within.forLt (c := 2) (fun j t => t.real "K" = K ∧ ∀ k < j,
    t.realArray "X" k = 0 ∧ t.realArray "Y" k = K) (by decide) hi.m_eq ?_ ?_) ?_
  · exact ⟨hw.K_eq, by simp⟩
  · rintro j t hj hk hm ⟨hK, h⟩
    apply Within.of_wp
    simp only [wp_seq, wp_setRealArray, RAM.RealExpr.eval, RAM.NatExpr.eval]
    refine ⟨by omega, by omega, hk, hm, hK, fun l hl => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · simpa [hk, hl.ne] using h l hl
    · simp [hk, hK]
  rintro s₁ ⟨⟨hK₁, h₁⟩, -, -⟩ hf₁
  have hi₁ := hi.frame hf₁ (by decide)
  have hw₁ := hw.frame hf₁ (by decide)
  refine Within.seq (Within.forLt (c := 2) (fun j t => ∀ i < j,
    t.realArray "A" i = 0 ∧ t.realArray "B" i = 0) (by decide) hi₁.n_eq ?_ ?_).frame ?_
  · simp
  · rintro j t hj hk hm h
    apply Within.of_wp
    simp only [wp_seq, wp_setRealArray, RAM.RealExpr.eval, RAM.NatExpr.eval]
    refine ⟨by omega, by omega, hk, hm, fun l hl => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · simpa [hk, hl.ne] using h l hl
    · simp [hk]
  rintro s₂ ⟨⟨h₂, -, -⟩, hf₂⟩ -
  have hi₂ := hi₁.frame hf₂ (by decide)
  have hw₂ := hw₁.frame hf₂ (by decide)
  have hX₂ := hf₂.realArray "X" (by decide)
  have hY₂ := hf₂.realArray "Y" (by decide)
  refine (Within.forLt (c := 1) (fun j t => t.natArray "v" = v ∧ t.real "b" = b ∧ t.real "K" = K ∧
    ∀ i < n, t.realArray "B" i = (b * load v (fun _ => K) j i : ℕ)) (by decide) hi₂.m_eq ?_
    ?_).frame.mono le_rfl ?_
  · exact ⟨hi₂.v_eq, hw₂.b_eq, hw₂.K_eq, fun i hi => by simp [load, (h₂ i hi).2]⟩
  · rintro j t hj hk hm ⟨hv, hb, hK, h⟩
    apply Within.of_wp
    simp only [wp_setRealArray, RAM.RealExpr.eval, RAM.NatExpr.eval]
    refine ⟨by omega, hk, hm, hv, hb, hK, fun i hi' => ?_⟩
    have hload : load v (fun _ => K) (j + 1) i =
        load v (fun _ => K) j i + if v j = i then K else 0 := sum_range_succ _ _
    by_cases hij : i = v j
    · subst hij
      simp only [hload, Memory.realArray_setNat, Memory.realArray_setRealArray, ite_true, hk, hv,
        hb, hK, Function.update_self, h _ hi']
      push_cast
      ring
    · simp [hk, hv, hij, Ne.symm hij, hload, h i hi']
  · rintro s₃ ⟨⟨⟨-, -, -, h₃⟩, -, -⟩, hf₃⟩
    refine ⟨⟨fun k hk => ?_, fun i hi => ?_⟩, ⟨fun k hk => ?_, h₃⟩, fun k _ => zero_add K⟩
    · rw [hf₃.realArray "X" (by decide), hX₂, (h₁ k hk).1, Nat.cast_zero]
    · rw [hf₃.realArray "A" (by decide), (h₂ i hi).1]
      simp [load]
    · rw [hf₃.realArray "Y" (by decide), hY₂, (h₁ k hk).2]

/-- `balance` halts with balanced loads. -/
theorem balance_spec (hi : Input s u v n m) (hw : Weights s n K a b) (ha : a ≤ n) (hb : b ≤ n) :
    Within balance s
      (7 * m + 4 * n + 6 + (1 + ((n * (b * (m * K) ^ 2) + 1) * (16 * m + 4) + 1))) fun s' =>
        ∃ x y, Assigned s' u v n m K a b x y ∧ ∀ k < m, BalancedAt u v n m a b x y k := by
  refine Within.seq (initLoads_spec hi hw) fun s₁ h₁ hf₁ => ?_
  have hi₁ := hi.frame hf₁ (by decide)
  have hw₁ := hw.frame hf₁ (by decide)
  refine Within.seq (R := fun s' => s'.nat "moved" = 1 ∧ Input s' u v n m ∧ Weights s' n K a b ∧
    Assigned s' u v n m K a b (fun _ => 0) fun _ => K) ?_ ?_
  · exact Within.setNat ⟨by simp, hi₁.setNat (by decide) (by decide) _, hw₁.setNat _ _,
      h₁.setNat _ _⟩
  rintro s₂ ⟨hm₂, hi₂, hw₂, h₂⟩ -
  apply Within.of_wp
  refine wp_loop (fun t k => Input t u v n m ∧ Weights t n K a b ∧ t.nat "moved" ≤ 1 ∧
    ∃ x y, Assigned t u v n m K a b x y ∧
      (energy u v n m a b x y + t.nat "moved") * (16 * m + 4) + 1 ≤ k ∧
      (t.nat "moved" = 0 → ∀ k < m, BalancedAt u v n m a b x y k)) ?_ ?_
  · refine ⟨hi₂, hw₂, hm₂.le, _, _, h₂, ?_, by simp [hm₂]⟩
    have := energy_le (u := u) (v := v) (n := n) (a := a) (b := b) (m := m) (x := fun _ => 0)
      (y := fun _ => K) (fun _ _ => rfl) fun _ _ => le_rfl
    rw [hm₂]
    gcongr
  · rintro t k ⟨hi₃, hw₃, hm₃, x, y, h₃, hk, hbal⟩
    refine ⟨by omega, fun hmoved => ?_, fun hmoved => ?_⟩
    · simp only [RAM.Test.Holds, RAM.NatExpr.eval, zero_add] at hmoved
      rw [hmoved, add_mul, one_mul] at hk
      refine (scan_spec hi₃ hw₃ ha hb h₃).wp (by omega) ?_
      rintro t' k' ⟨x', y', h', hm', he', hbal'⟩ hf' hk'
      refine ⟨hi₃.frame hf' (by decide), hw₃.frame hf' (by decide), hm', x', y', h', ?_, hbal'⟩
      have := Nat.mul_le_mul_right (16 * m + 4) he'
      omega
    · simp only [RAM.Test.Holds, RAM.NatExpr.eval, zero_add] at hmoved
      exact ⟨x, y, h₃, hbal (by omega)⟩

end Charikar2000.Exact
