module

public import Charikar2000.Programs.Queue
public import Mathlib.Data.Finset.Basic

/-! # The vertices left, with their degrees

The greedy algorithms keep a set `S` of vertices, and for each of them the weight `d i` of its
edges to the vertices left. `Side Q n B f s S S d Φ` says that the memory holds them under the
prefix `q`: the array `q.alive` marks the vertices of `S` with ones, the priority queue `Q` holds
them, and their keys `-d i` are in the array `q.r`. An iteration takes a vertex of least degree
from the queue (`pop`), and either removes it from `S` (`remove`) or puts it back (`putBack`). In
between, the vertices of the queue are not all those of `S`: the first set of `Side` is that of the
queue. The program `relax` lowers the degrees of the neighbors of a removed vertex. -/

@[expose] public section

namespace Charikar2000.Programs

open Function Finset
open AlgorithmAnalysis RAM

/-! ### Names with different prefixes -/

/-- No name starts with both `p` and `q`. -/
def Apart (p q : String) : Prop := ∀ y z : String, p ++ y ≠ q ++ z

theorem Apart.symm {p q : String} (h : Apart p q) : Apart q p := fun y z => (h z y).symm

/-- `s` and `s'` agree on the names that start with `p`. -/
structure SameUnder (p : String) (s s' : Memory) : Prop where
  nat : ∀ z, s'.nat (p ++ z) = s.nat (p ++ z)
  natArray : ∀ z, s'.natArray (p ++ z) = s.natArray (p ++ z)
  real : ∀ z, s'.real (p ++ z) = s.real (p ++ z)
  realArray : ∀ z, s'.realArray (p ++ z) = s.realArray (p ++ z)

section

variable {p q : String} {s s' s'' : Memory}

theorem SameUnder.trans (h : SameUnder p s s') (h' : SameUnder p s' s'') : SameUnder p s s'' :=
  ⟨fun z => (h'.nat z).trans (h.nat z), fun z => (h'.natArray z).trans (h.natArray z),
    fun z => (h'.real z).trans (h.real z), fun z => (h'.realArray z).trans (h.realArray z)⟩

/-- What a program under the prefix `q` keeps includes the names with another prefix. -/
theorem _root_.AlgorithmAnalysis.RAM.AgreeOff.sameUnder (h : AgreeOff (named q) s s')
    (hpq : Apart p q) : SameUnder p s s' :=
  have hz z : p ++ z ∉ named q := notMem_named_iff.2 (hpq z)
  ⟨fun z => h.nat _ (hz z), fun z => h.natArray _ (hz z), fun z => h.real _ (hz z),
    fun z => h.realArray _ (hz z)⟩

theorem SameUnder.sameQueue (h : SameUnder p s s') : SameQueue p s s' :=
  ⟨fun z _ _ => h.nat z, fun z _ _ => h.natArray z, h.real, fun z _ => h.realArray z⟩

theorem sameUnder_setNat {x : String} (hx : ∀ z, x ≠ p ++ z) (s : Memory) (v : ℕ) :
    SameUnder p s (s.setNat x v) := by
  constructor <;> intro z <;> simp [(hx z).symm]

theorem sameUnder_setNatArray {x : String} (hx : ∀ z, x ≠ p ++ z) (s : Memory) (i v : ℕ) :
    SameUnder p s (s.setNatArray x i v) := by
  constructor <;> intro z <;> simp [(hx z).symm]

theorem sameUnder_setReal {x : String} (hx : ∀ z, x ≠ p ++ z) (s : Memory) (v : ℝ) :
    SameUnder p s (s.setReal x v) := by
  constructor <;> intro z <;> simp [(hx z).symm]

theorem sameUnder_setRealArray {x : String} (hx : ∀ z, x ≠ p ++ z) (s : Memory) (i : ℕ) (v : ℝ) :
    SameUnder p s (s.setRealArray x i v) := by
  constructor <;> intro z <;> simp [(hx z).symm]

theorem agreeOff_setNat (z : String) (s : Memory) (v : ℕ) :
    AgreeOff (named p) s (s.setNat (p ++ z) v) := by
  constructor <;> intro x hx <;> simp [notMem_named_iff.1 hx z]

theorem agreeOff_setNatArray (z : String) (s : Memory) (i v : ℕ) :
    AgreeOff (named p) s (s.setNatArray (p ++ z) i v) := by
  constructor <;> intro x hx <;> simp [notMem_named_iff.1 hx z]

theorem agreeOff_setRealArray (z : String) (s : Memory) (i : ℕ) (v : ℝ) :
    AgreeOff (named p) s (s.setRealArray (p ++ z) i v) := by
  constructor <;> intro x hx <;> simp [notMem_named_iff.1 hx z]

end

/-! ### The vertices left -/

variable {q L x : String} {Q : Queue q} {n B f k Φ : ℕ} {s s' : Memory} {R S : Finset (Fin n)}
  {d : Fin n → ℝ} {i : Fin n}

/-- The queue holds the vertices of `R`, the array `q.alive` marks those of `S`, and the array `q.r`
has the keys `-d i` for the vertices `i` of `S`. -/
structure Side (Q : Queue q) (n B f : ℕ) (s : Memory) (R S : Finset (Fin n)) (d : Fin n → ℝ)
    (Φ : ℕ) : Prop where
  queue : Q.Is n B f s (Fin.val '' (R : Set (Fin n))) (s.realArray (q ++ "r")) Φ
  alive : ∀ i : Fin n, s.natArray (q ++ "alive") i = 1 ↔ i ∈ S
  key : ∀ i ∈ S, s.realArray (q ++ "r") i = -d i

theorem Side.congr (h : Side Q n B f s R S d Φ) (hs : SameUnder q s s') :
    Side Q n B f s' R S d Φ where
  queue := Q.congr h.queue hs.sameQueue fun _ _ => by rw [hs.realArray]
  alive i := by rw [hs.natArray, h.alive]
  key i hi := by rw [hs.realArray, h.key i hi]

/-- An operation of the queue keeps the marks and the keys. -/
theorem Side.of_kept (h : Side Q n B f s R S d Φ) {R' : Finset (Fin n)} {B' f' Φ' : ℕ}
    (hs : Kept q s s') (hQ : Q.Is n B' f' s' (Fin.val '' (R' : Set (Fin n)))
      (s.realArray (q ++ "r")) Φ') : Side Q n B' f' s' R' S d Φ' :=
  ⟨by rwa [hs.r], fun i => by rw [hs.alive, h.alive], fun i hi => by rw [hs.r, h.key i hi]⟩

/-- Takes a vertex of least degree from the queue: `deleteMax`, since the keys are the opposites of
the degrees. The register `q.x` gives the vertex. -/
theorem pop_spec (h : Side Q n B f s S S d Φ) (hS : S.Nonempty) (hk : Φ + Q.deleteTime n B ≤ k) :
    wp Q.deleteMax (fun s' k' => ∃ Φ', ∃ i ∈ S, s'.nat (q ++ "x") = i ∧ (∀ j ∈ S, d i ≤ d j) ∧
      Side Q n B f s' (S.erase i) S d Φ' ∧ Kept q s s' ∧
        OpCost k k' Φ Φ' (Q.deleteTime n B)) s k := by
  refine wp_mono (Q.deleteMax_spec h.queue (hS.to_set.image _) hk) ?_
  rintro s' k' - ⟨Φ', hQ, ⟨i, hi, hx⟩, hmax, hs, hk'⟩
  refine ⟨Φ', i, hi, hx.symm, fun j hj => ?_, h.of_kept hs ?_, hs, hk'⟩
  · have := hmax j ⟨j, hj, rfl⟩
    rw [← hx, h.key j hj, h.key i hi] at this
    exact neg_le_neg_iff.1 this
  · rw [← hx] at hQ
    convert hQ using 1
    ext y
    simp only [coe_erase, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, mem_coe]
    constructor
    · rintro ⟨j, ⟨hj, hne⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, fun h => hne (Fin.val_injective h)⟩
    · rintro ⟨⟨j, hj, rfl⟩, hne⟩
      exact ⟨j, ⟨hj, fun h => hne (h ▸ rfl)⟩, rfl⟩

/-- Removes the vertex `q.x` at the time `t`. -/
def remove (q : String) : Program :=
  (q ++ "alive")⟦q ++ "x"⟧ ≔ 𝟎 ;; (q ++ "ord")⟦q ++ "x"⟧ ≔ "t"

theorem remove_spec (h : Side Q n B f s R S d Φ) (hx : s.nat (q ++ "x") = i) (hk : 2 ≤ k) :
    wp (remove q) (fun s' k' => Side Q n B f s' R (S.erase i) d Φ ∧ AgreeOff (named q) s s' ∧
      s'.nat = s.nat ∧ s'.realArray = s.realArray ∧
      s'.natArray (q ++ "ord") = update (s.natArray (q ++ "ord")) i (s.nat "t") ∧
        k = k' + 2) s k := by
  simp only [remove, wp_seq, wp_setNatArray]
  refine ⟨by omega, by omega, ⟨Q.congr h.queue ?_ fun _ _ => rfl, fun j => ?_, fun j hj => ?_⟩,
    (agreeOff_setNatArray _ _ _ _).trans (agreeOff_setNatArray _ _ _ _), rfl, rfl,
    by simp [hx], by omega⟩
  · exact ⟨fun _ _ _ => rfl, fun z h₁ h₂ => by simp [h₁, h₂], fun _ => rfl, fun _ _ => rfl⟩
  · by_cases hj : j = i
    · simp [hj, hx]
    · have : (j : ℕ) ≠ i := fun h => hj (Fin.val_injective h)
      simp [hj, hx, this, h.alive]
  · exact h.key j (mem_of_mem_erase hj)

/-- Puts the vertex `q.x` back into the queue. -/
def putBack (Q : Queue q) : Program := (q ++ "y") ≔ (q ++ "x") ;; Q.insert

theorem putBack_spec (h : Side Q n B (f + 1) s (S.erase i) S d Φ) (hi : i ∈ S)
    (hx : s.nat (q ++ "x") = i) (hk : Φ + Q.opTime + 1 ≤ k) :
    wp (putBack Q) (fun s' k' => ∃ Φ', Side Q n B f s' S S d Φ' ∧ Kept q s s' ∧
      OpCost k k' Φ Φ' (Q.opTime + 1)) s k := by
  rw [putBack, wp_seq, wp_setNat]
  have hs : SameQueue q s (s.setNat (q ++ "y") i) :=
    ⟨fun z h₁ _ => by simp [h₁], fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have h₁ : Side Q n B (f + 1) (s.setNat (q ++ "y") i) (S.erase i) S d Φ :=
    ⟨Q.congr h.queue hs fun _ _ => rfl, h.alive, h.key⟩
  simp only [RAM.NatExpr.eval, hx]
  refine ⟨by omega, wp_mono (Q.insert_spec h₁.queue ?_ (by simp) (by omega)) ?_⟩
  · rintro ⟨j, hj, hj'⟩
    simp only [Memory.nat_setNat, ite_true] at hj'
    exact ((mem_erase.1 hj).1 (Fin.val_injective hj')).elim
  · rintro s' k' - ⟨Φ', hQ, hs', hk'⟩
    simp only [Memory.nat_setNat, ite_true, update_eq_self] at hQ
    refine ⟨Φ', h₁.of_kept hs' ?_, ⟨(agreeOff_setNat _ _ _).trans hs'.toAgreeOff,
      by simp [hs'.cur], hs'.alive, hs'.ord, hs'.r⟩, by unfold OpCost at *; omega⟩
    convert hQ using 1
    rw [← Set.image_insert_eq, ← coe_insert, insert_erase hi]

/-! ### The neighbors of a removed vertex -/


/-- The memory holds, under the prefix `L`, a list of entries for each vertex `i`: the entry `e`
stands for the vertex `L.to[e]`, with the weight `L.wt[e]`. The entries of the list of `i` that
stand for `j` have the total weight `W j i`, and the list has the length `len i`. -/
structure HoldsLists (s : Memory) (L : String) (len : Fin n → ℕ) (W : Fin n → Fin n → ℝ) :
    Prop where
  chain : ∀ i : Fin n, ∃ l, Chain (s.natArray (L ++ "next")) (s.natArray (L ++ "head") i) l ∧
    l.length = len i ∧ (∀ e ∈ l, s.natArray (L ++ "to") e < n ∧ 0 ≤ s.realArray (L ++ "wt") e) ∧
      ∀ j : Fin n, (l.map fun e => if s.natArray (L ++ "to") e = j then
        s.realArray (L ++ "wt") e else 0).sum = W j i

theorem HoldsLists.congr {len : Fin n → ℕ} {W : Fin n → Fin n → ℝ} (h : HoldsLists s L len W)
    (hs : SameUnder L s s') : HoldsLists s' L len W :=
  ⟨by simpa only [hs.natArray, hs.realArray] using h.chain⟩

/-- Lowers the degrees of the neighbors of the vertex `x`: the program goes through the list of `x`,
and increases the keys of the vertices that are left. -/
def relax (Q : Queue q) (L x : String) : Program :=
  (q ++ "cur") ≔ (L ++ "head")⟪x⟫ ;;
  .loop (𝟎 <ₙ (q ++ "cur")) (
    (q ++ "y") ≔ (L ++ "to")⟪.pred (q ++ "cur")⟫ ;;
    .cond ((q ++ "alive")⟪q ++ "y"⟫ =ₙ 𝟏)
      ((q ++ "r")⟦q ++ "y"⟧ ≔ᵣ (q ++ "r")⟪q ++ "y"⟫ᵣ +ᵣ (L ++ "wt")⟪.pred (q ++ "cur")⟫ᵣ ;;
        Q.increase)
      .skip ;;
    (q ++ "cur") ≔ (L ++ "next")⟪.pred (q ++ "cur")⟫)

/-- An iteration of `relax`, for an entry that stands for the vertex `j` with the weight `v`. -/
theorem relax_step {next : ℕ → ℕ} {e : ℕ} {v : ℝ} {j : Fin n} (hLq : Apart L q)
    (h : Side Q n B (f + 1) s S S d Φ) (hcur : s.nat (q ++ "cur") = e + 1)
    (hto : s.natArray (L ++ "to") e = j) (hwt : s.realArray (L ++ "wt") e = v) (hv : 0 ≤ v)
    (hnext : s.natArray (L ++ "next") = next) (hk : Φ + Q.opTime + 4 ≤ k) :
    wp ((q ++ "y") ≔ (L ++ "to")⟪.pred (q ++ "cur")⟫ ;;
      .cond ((q ++ "alive")⟪q ++ "y"⟫ =ₙ 𝟏)
        ((q ++ "r")⟦q ++ "y"⟧ ≔ᵣ (q ++ "r")⟪q ++ "y"⟫ᵣ +ᵣ (L ++ "wt")⟪.pred (q ++ "cur")⟫ᵣ ;;
          Q.increase)
        .skip ;;
      (q ++ "cur") ≔ (L ++ "next")⟪.pred (q ++ "cur")⟫)
      (fun s' k' => ∃ Φ', Side Q n B f s' S S (update d j (d j - v)) Φ' ∧ AgreeOff (named q) s s' ∧
        s'.natArray (q ++ "ord") = s.natArray (q ++ "ord") ∧ s'.nat (q ++ "cur") = next e ∧
          OpCost k k' Φ Φ' (Q.opTime + 4)) s k := by
  -- the end of the iteration
  have last : ∀ (s₁ : Memory) (k₁ Φ₁ : ℕ), Side Q n B f s₁ S S (update d j (d j - v)) Φ₁ →
      AgreeOff (named q) s s₁ → s₁.natArray (q ++ "ord") = s.natArray (q ++ "ord") →
      s₁.nat (q ++ "cur") = e + 1 → 1 ≤ k₁ → k + Φ₁ + 1 ≤ k₁ + Φ + (Q.opTime + 4) →
      wp ((q ++ "cur") ≔ (L ++ "next")⟪.pred (q ++ "cur")⟫) (fun s' k' => ∃ Φ',
        Side Q n B f s' S S (update d j (d j - v)) Φ' ∧ AgreeOff (named q) s s' ∧
          s'.natArray (q ++ "ord") = s.natArray (q ++ "ord") ∧ s'.nat (q ++ "cur") = next e ∧
            OpCost k k' Φ Φ' (Q.opTime + 4)) s₁ k₁ := by
    intro s₁ k₁ Φ₁ h₁ hs₁ hord hc hk₁ hk'
    rw [wp_setNat]
    refine ⟨hk₁, Φ₁, ⟨Q.congr h₁.queue ?_ fun _ _ => rfl, h₁.alive, h₁.key⟩,
      hs₁.trans (agreeOff_setNat _ _ _), hord, ?_, by unfold OpCost; omega⟩
    · exact ⟨fun z _ h₂ => by simp [h₂], fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    · simp [hc, (hs₁.sameUnder hLq).natArray "next", hnext]
  generalize ((q ++ "cur") ≔ (L ++ "next")⟪.pred (q ++ "cur")⟫) = P at last ⊢
  simp only [wp_seq, wp_setNat, wp_cond, wp_setRealArray, wp_skip, RAM.Test.Holds, RAM.NatExpr.eval,
    RAM.RealExpr.eval, hcur, Nat.add_sub_cancel, hto, Memory.nat_setNat, ite_true,
    Memory.natArray_setNat, Memory.realArray_setNat, String.append_right_inj, String.reduceEq,
    ite_false, hwt, zero_add]
  refine ⟨by omega, by omega, fun hj => ?_, fun hj => ⟨by omega, last _ _ Φ ?_ ?_ rfl ?_ ?_ ?_⟩⟩
  · rw [h.alive] at hj
    refine ⟨by omega, ?_⟩
    have hQ : Q.Is n B (f + 1) ((s.setNat (q ++ "y") j).setRealArray (q ++ "r") j
        (s.realArray (q ++ "r") j + v)) (Fin.val '' (S : Set (Fin n)))
          (s.realArray (q ++ "r")) Φ :=
      Q.congr h.queue ⟨fun z h₁ _ => by simp [h₁], fun _ _ _ => rfl, fun _ => rfl,
        fun z h₁ => by simp [h₁]⟩ fun _ _ => rfl
    refine wp_mono (Q.increase_spec hQ ?_ ?_ (by omega)) ?_
    · exact ⟨j, hj, by simp⟩
    · simpa using hv
    rintro s' k' - ⟨Φ', hQ', hs', hk'⟩
    have hr := hs'.r
    simp only [Memory.nat_setRealArray, Memory.nat_setNat, ite_true, Memory.realArray_setRealArray,
      update_self] at hQ' hr
    unfold OpCost at hk'
    refine last s' k' Φ' ⟨?_, fun i => ?_, fun i hi => ?_⟩ ?_ ?_ ?_ ?_ (by omega)
    · rw [hr]; exact hQ'
    · rw [hs'.alive]; exact h.alive i
    · rw [hr]
      by_cases hij : i = j
      · subst hij; simp [h.key i hi]; ring
      · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.val_injective h)
        simp [hij, hij', h.key i hi]
    · exact ((agreeOff_setNat _ _ _).trans (agreeOff_setRealArray _ _ _ _)).trans
        hs'.toAgreeOff
    · rw [hs'.ord]; rfl
    · rw [hs'.cur]; simpa using hcur
    · omega
  · refine ⟨Q.congr (Q.mono h.queue (Nat.le_succ f)) ?_ fun _ _ => rfl, h.alive, fun i hi => ?_⟩
    · exact ⟨fun z h₁ _ => by simp [h₁], fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    · have : i ≠ j := fun hij => hj ((h.alive j).2 (hij ▸ hi))
      simpa [this] using h.key i hi
  · exact agreeOff_setNat _ _ _
  · simpa using hcur
  · omega
  · omega

theorem relax_spec {len : Fin n → ℕ} {W : Fin n → Fin n → ℝ} (hLq : Apart L q)
    (h : Side Q n B (f + len i) s S S d Φ) (hL : HoldsLists s L len W) (hx : s.nat x = i)
    (hk : Φ + (Q.opTime + 5) * len i + 2 ≤ k) :
    wp (relax Q L x) (fun s' k' => ∃ Φ', Side Q n B f s' S S (fun j => d j - W j i) Φ' ∧
      AgreeOff (named q) s s' ∧ s'.natArray (q ++ "ord") = s.natArray (q ++ "ord") ∧
        OpCost k k' Φ Φ' ((Q.opTime + 5) * len i + 2)) s k := by
  obtain ⟨l, hl, hlen, hlt, hsum⟩ := hL.chain i
  rw [relax, wp_seq, wp_setNat]
  refine ⟨by omega, wp_loop (fun s₁ k₁ => ∃ l₁ d₁ Φ₁,
    Chain (s.natArray (L ++ "next")) (s₁.nat (q ++ "cur")) l₁ ∧ (∀ e ∈ l₁, e ∈ l) ∧
      Side Q n B (f + l₁.length) s₁ S S d₁ Φ₁ ∧ AgreeOff (named q) s s₁ ∧
        s₁.natArray (q ++ "ord") = s.natArray (q ++ "ord") ∧
          (∀ j : Fin n, d₁ j - (l₁.map fun e => if s.natArray (L ++ "to") e = j then
            s.realArray (L ++ "wt") e else 0).sum = d j - W j i) ∧
              k + Φ₁ + (Q.opTime + 5) * l₁.length + 1 ≤ k₁ + Φ + ((Q.opTime + 5) * len i + 2))
    ?_ ?_⟩
  · refine ⟨l, d, Φ, ?_, fun _ h => h, ?_, agreeOff_setNat _ _ _, rfl, fun j => by rw [hsum], ?_⟩
    · simpa [hx] using hl
    · rw [hlen]
      exact ⟨Q.congr h.queue ⟨fun z _ h₂ => by simp [h₂], fun _ _ _ => rfl, fun _ => rfl,
        fun _ _ => rfl⟩ fun _ _ => rfl, h.alive, h.key⟩
    · rw [hlen]; omega
  rintro s₁ k₁ ⟨l₁, d₁, Φ₁, hc, hsub, h₁, hs₁, hord, hd, hk₁⟩
  refine ⟨by omega, fun hb => ?_, fun hb => ?_⟩
  · simp only [RAM.Test.Holds, RAM.NatExpr.eval] at hb
    obtain ⟨l₂, rfl, hc₂⟩ := hc.eq_cons hb.ne'
    set e := s₁.nat (q ++ "cur") - 1
    obtain ⟨hto, hwt⟩ := hlt e (hsub e List.mem_cons_self)
    simp only [List.length_cons, Nat.mul_succ] at h₁ hk₁
    refine wp_mono (relax_step (e := e) (j := ⟨_, hto⟩) (v := s.realArray (L ++ "wt") e) hLq h₁
      (by omega) (by rw [(hs₁.sameUnder hLq).natArray]) (by rw [(hs₁.sameUnder hLq).realArray]) hwt
      ((hs₁.sameUnder hLq).natArray _) (by omega)) ?_
    rintro s₂ k₂ - ⟨Φ₂, h₂, hs₂, hord₂, hcur₂, hk₂⟩
    unfold OpCost at hk₂
    refine ⟨l₂, _, Φ₂, by rwa [hcur₂], fun e he => hsub e (List.mem_cons_of_mem _ he), h₂,
      hs₁.trans hs₂, hord₂.trans hord, fun j => ?_, by omega⟩
    rw [← hd j]
    by_cases hj : j = ⟨_, hto⟩
    · subst hj; simp; ring
    · have hj' : s.natArray (L ++ "to") e ≠ j := fun h => hj (Fin.val_injective h.symm)
      simp [hj, hj']
  · have hb : s₁.nat (q ++ "cur") = 0 := by simpa using hb
    rw [hb, chain_zero] at hc
    subst hc
    refine ⟨Φ₁, ⟨h₁.queue, h₁.alive, fun j hj => ?_⟩, hs₁, hord, ?_⟩
    · rw [h₁.key j hj, ← hd j]; simp
    · simp only [List.length_nil, Nat.mul_zero] at hk₁
      unfold OpCost
      omega

end Charikar2000.Programs
