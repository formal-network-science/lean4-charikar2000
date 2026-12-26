module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Loads and their energy

The edge number `k < m` goes from `u k` to `v k` and is split into copies: `x k` of them are
assigned to its tail and `y k` to its head. For two positive weights `a` and `b`, the load of `i` as
a tail is `a` times the number of copies assigned to it, and the load of `j` as a head is `b` times
the number of copies assigned to it. The energy is the sum of `a` times the squares of the numbers
of copies at the tails and of `b` times those at the heads. Moving a copy from an end of an edge to
the other one, whose load is smaller by more than the average of `a` and `b`, decreases the
energy. -/

@[expose] public section

namespace Charikar2000.Exact

open Finset

variable {u v x y : ℕ → ℕ} {n m a b k : ℕ}

/-- The number of copies that the vertex `i` gets, when the edge number `k < m` gives `x k` copies to
its end `u k`. -/
def load (u x : ℕ → ℕ) (m i : ℕ) : ℕ := ∑ k ∈ range m, if u k = i then x k else 0

/-- The energy of an assignment of the copies of the edges to their ends. -/
def energy (u v : ℕ → ℕ) (n m a b : ℕ) (x y : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, a * load u x m i ^ 2 + ∑ j ∈ range n, b * load v y m j ^ 2

theorem energy_swap (u v : ℕ → ℕ) (n m a b : ℕ) (x y : ℕ → ℕ) :
    energy v u n m b a y x = energy u v n m a b x y := add_comm _ _

/-- The vertices of a set get the copies of the edges whose end is in the set. -/
theorem sum_load (u x : ℕ → ℕ) (m : ℕ) (S : Finset ℕ) :
    ∑ i ∈ S, load u x m i = ∑ k ∈ range m, if u k ∈ S then x k else 0 := by
  simp only [load]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by simp

theorem load_le {K : ℕ} (hx : ∀ k < m, x k ≤ K) (i : ℕ) : load u x m i ≤ m * K := by
  calc load u x m i ≤ ∑ _k ∈ range m, K := sum_le_sum fun k hk => by
        split_ifs
        exacts [hx k (mem_range.1 hk), Nat.zero_le _]
    _ = m * K := by simp

/-- One more copy of the edge `k`. -/
theorem load_update_add (u x : ℕ → ℕ) (hk : k < m) (i : ℕ) :
    load u (Function.update x k (x k + 1)) m i = load u x m i + if i = u k then 1 else 0 := by
  have hk' := mem_range.2 hk
  simp only [load]
  rw [← add_sum_erase _ _ hk', ← add_sum_erase (range m) (fun l => if u l = i then x l else 0) hk',
    sum_congr rfl (g := fun l => if u l = i then x l else 0) fun l hl => by
      rw [Function.update_of_ne (ne_of_mem_erase hl)]]
  by_cases h : u k = i
  · simp [h]; ring
  · simp [h, Ne.symm h]

/-- One copy of the edge `k` less. -/
theorem load_update_sub (u : ℕ → ℕ) (hk : k < m) (hx : 0 < x k) (i : ℕ) :
    load u x m i = load u (Function.update x k (x k - 1)) m i + if i = u k then 1 else 0 := by
  rw [← load_update_add u _ hk]
  congr
  simp [Nat.sub_add_cancel hx]

/-- The sum of the weighted squares when the entry `p` increases by one. -/
private theorem sum_sq_add (f g : ℕ → ℕ) (a : ℕ) {p : ℕ} (hp : p < n)
    (h : ∀ i, g i = f i + if i = p then 1 else 0) :
    ∑ i ∈ range n, a * g i ^ 2 = ∑ i ∈ range n, a * f i ^ 2 + a * (2 * f p + 1) := by
  have hp' := mem_range.2 hp
  rw [← add_sum_erase _ _ hp', ← add_sum_erase (range n) (fun i => a * f i ^ 2) hp',
    sum_congr rfl (g := fun i => a * f i ^ 2) fun i hi => by
      rw [h, ite_eq_right (ne_of_mem_erase hi), add_zero], h p, ite_eq_left rfl]
  ring

/-- Moving a copy of the edge `k` from its end `u k` to its end `v k` decreases the energy when the
load of `u k` exceeds that of `v k` by more than `(a + b) / 2`. -/
theorem energy_move (hk : k < m) (hu : u k < n) (hv : v k < n) (hx : 0 < x k) {g : ℕ}
    (hab : a + b ≤ 2 * g) (h : b * load v y m (v k) + g < a * load u x m (u k)) :
    energy u v n m a b (Function.update x k (x k - 1)) (Function.update y k (y k + 1)) + 1 ≤
      energy u v n m a b x y := by
  have h1 := sum_sq_add (n := n) _ _ a hu (load_update_sub u hk hx)
  have h2 := sum_sq_add (n := n) _ _ b hv (load_update_add v y hk)
  have h3 := load_update_sub u hk hx (u k)
  rw [ite_eq_left rfl] at h3
  simp only [energy]
  rw [h1, h2]
  rw [h3] at h
  nlinarith

/-- The energy when all copies are at the heads. -/
theorem energy_le {K : ℕ} (hx : ∀ k < m, x k = 0) (hy : ∀ k < m, y k ≤ K) :
    energy u v n m a b x y ≤ n * (b * (m * K) ^ 2) := by
  have h : ∀ i, load u x m i = 0 := fun i =>
    sum_eq_zero fun k hk => by simp [hx k (mem_range.1 hk)]
  have h' : ∑ j ∈ range n, b * load v y m j ^ 2 ≤ ∑ _j ∈ range n, b * (m * K) ^ 2 :=
    sum_le_sum fun j _ => by gcongr; exact load_le hy j
  simpa [energy, h] using h'

end Charikar2000.Exact
