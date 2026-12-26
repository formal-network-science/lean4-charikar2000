module

public import Charikar2000.Machine.Basic
public import Nagamochi1992.Machine.Basic

/-! # The programs of another machine, under other names

The machine of `lean4-nagamochi1992` differs from the one of this project only in its operations on
real numbers: it can only add. `embed p P` is the program `P` of that machine as a program of this
one, with the prefix `p` before the names of its registers and arrays. It takes the same steps, and
the memory that `P` sees is `s.view p`. So a data structure implemented there can be used here,
several times over, without a clash of names. -/

@[expose] public section

namespace Charikar2000

/-- The registers and arrays of `s` whose names start with `p`, as a memory of the machine of
`lean4-nagamochi1992`, without the prefix. -/
def Memory.view (s : Memory) (p : String) : Nagamochi1992.Memory where
  nat x := s.nat (p ++ x)
  natArray a := s.natArray (p ++ a)
  real x := s.real (p ++ x)
  realArray a := s.realArray (p ++ a)

/-- An expression, with the prefix `p` before the names. -/
def embedNat (p : String) : Nagamochi1992.NatExpr → NatExpr
  | .zero => .zero
  | .reg x => .reg (p ++ x)
  | .get a i => .get (p ++ a) (embedNat p i)
  | .succ e => .succ (embedNat p e)
  | .pred e => .pred (embedNat p e)

/-- An expression, with the prefix `p` before the names. -/
def embedReal (p : String) : Nagamochi1992.RealExpr → RealExpr
  | .zero => .zero
  | .one => .one
  | .reg x => .reg (p ++ x)
  | .get a i => .get (p ++ a) (embedNat p i)
  | .add e e' => .add (embedReal p e) (embedReal p e')

/-- A test, with the prefix `p` before the names. -/
def embedTest (p : String) : Nagamochi1992.Test → Test
  | .natLt e e' => .natLt (embedNat p e) (embedNat p e')
  | .natEq e e' => .natEq (embedNat p e) (embedNat p e')
  | .realLt e e' => .realLt (embedReal p e) (embedReal p e')

/-- A program, with the prefix `p` before the names. -/
def embed (p : String) : Nagamochi1992.Program → Program
  | .skip => .skip
  | .setNat x e => .setNat (p ++ x) (embedNat p e)
  | .setNatArray a i e => .setNatArray (p ++ a) (embedNat p i) (embedNat p e)
  | .setReal x e => .setReal (p ++ x) (embedReal p e)
  | .setRealArray a i e => .setRealArray (p ++ a) (embedNat p i) (embedReal p e)
  | .seq P Q => .seq (embed p P) (embed p Q)
  | .cond b P Q => .cond (embedTest p b) (embed p P) (embed p Q)
  | .loop b P => .loop (embedTest p b) (embed p P)

variable {p : String} {s : Memory} {k : ℕ}

@[simp]
theorem embedNat_eval (e : Nagamochi1992.NatExpr) : (embedNat p e).eval s = e.eval (s.view p) := by
  induction e <;> simp_all [embedNat, Memory.view]

@[simp]
theorem embedReal_eval (e : Nagamochi1992.RealExpr) :
    (embedReal p e).eval s = e.eval (s.view p) := by
  induction e <;> simp_all [embedReal, Memory.view]

@[simp]
theorem embedTest_holds (b : Nagamochi1992.Test) :
    (embedTest p b).Holds s ↔ b.Holds (s.view p) := by
  cases b <;> simp [embedTest]

/-- A name that does not start with `p` is not one with the prefix `p`. -/
theorem ne_append {x : String} (h : ¬ p.toList <+: x.toList) (y : String) : x ≠ p ++ y := by
  rintro rfl
  exact h (by simp)

/-- What a program under the prefix `p` keeps: every register and array whose name does not start
with `p`. -/
structure SameOutside (p : String) (s s' : Memory) : Prop where
  nat : ∀ x, (∀ y, x ≠ p ++ y) → s'.nat x = s.nat x
  natArray : ∀ a, (∀ y, a ≠ p ++ y) → s'.natArray a = s.natArray a
  real : ∀ x, (∀ y, x ≠ p ++ y) → s'.real x = s.real x
  realArray : ∀ a, (∀ y, a ≠ p ++ y) → s'.realArray a = s.realArray a

theorem SameOutside.refl (p : String) (s : Memory) : SameOutside p s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem SameOutside.trans {s₁ s₂ s₃ : Memory} (h : SameOutside p s₁ s₂)
    (h' : SameOutside p s₂ s₃) : SameOutside p s₁ s₃ :=
  ⟨fun x hx => (h'.nat x hx).trans (h.nat x hx),
    fun x hx => (h'.natArray x hx).trans (h.natArray x hx),
    fun x hx => (h'.real x hx).trans (h.real x hx),
    fun x hx => (h'.realArray x hx).trans (h.realArray x hx)⟩

/-- The embedded program makes the steps of the program, on the memory that it sees. -/
theorem Runs.embed {P : Nagamochi1992.Program} {s₀ s₁ : Nagamochi1992.Memory} {t : ℕ}
    (h : Nagamochi1992.Runs P s₀ t s₁) (s : Memory) (hs : s.view p = s₀) :
    ∃ s', Runs (embed p P) s t s' ∧ s'.view p = s₁ ∧ SameOutside p s s' := by
  induction h generalizing s with
  | skip => exact ⟨s, .skip s, hs, .refl p s⟩
  | setNat s₀ x e =>
    subst hs
    refine ⟨_, .setNat s _ _, ?_, ?_⟩
    · ext <;> simp [Memory.view, Function.update_apply]
    · constructor <;> intro y hy <;> simp [hy x]
  | setNatArray s₀ a i e =>
    subst hs
    refine ⟨_, .setNatArray s _ _ _, ?_, ?_⟩
    · ext <;> simp [Memory.view, Function.update_apply]
    · constructor <;> intro y hy <;> simp [hy a]
  | setReal s₀ x e =>
    subst hs
    refine ⟨_, .setReal s _ _, ?_, ?_⟩
    · ext <;> simp [Memory.view, Function.update_apply]
    · constructor <;> intro y hy <;> simp [hy x]
  | setRealArray s₀ a i e =>
    subst hs
    refine ⟨_, .setRealArray s _ _ _, ?_, ?_⟩
    · ext <;> simp [Memory.view, Function.update_apply]
    · constructor <;> intro y hy <;> simp [hy a]
  | seq _ _ ih ih' =>
    obtain ⟨s', h1, h2, h3⟩ := ih s hs
    obtain ⟨s'', h1', h2', h3'⟩ := ih' s' h2
    exact ⟨s'', .seq h1 h1', h2', h3.trans h3'⟩
  | condTrue hb _ ih =>
    subst hs
    obtain ⟨s', h1, h2, h3⟩ := ih s rfl
    exact ⟨s', .condTrue ((embedTest_holds _).2 hb) h1, h2, h3⟩
  | condFalse hb _ ih =>
    subst hs
    obtain ⟨s', h1, h2, h3⟩ := ih s rfl
    exact ⟨s', .condFalse (fun h => hb ((embedTest_holds _).1 h)) h1, h2, h3⟩
  | loopTrue hb _ _ ih ih' =>
    subst hs
    obtain ⟨s', h1, h2, h3⟩ := ih s rfl
    obtain ⟨s'', h1', h2', h3'⟩ := ih' s' h2
    exact ⟨s'', .loopTrue ((embedTest_holds _).2 hb) h1 h1', h2', h3.trans h3'⟩
  | loopFalse hb =>
    subst hs
    exact ⟨s, .loopFalse fun h => hb ((embedTest_holds _).1 h), rfl, .refl p s⟩

/-- A program of the other machine, with its specification, can be run under a prefix. -/
theorem wp_embed {P : Nagamochi1992.Program} {R : Nagamochi1992.Memory → ℕ → Prop}
    {Q : Memory → ℕ → Prop} (h : Nagamochi1992.wp P R (s.view p) k)
    (hQ : ∀ s' k', R (s'.view p) k' → Nagamochi1992.Frame P (s.view p) (s'.view p) →
      SameOutside p s s' → Q s' k') : wp (embed p P) Q s k := by
  obtain ⟨t, s₁, hr, ht, hR⟩ := h
  obtain ⟨s', hr', rfl, hs'⟩ := Runs.embed hr s rfl
  exact ⟨t, s', hr', ht, hQ _ _ hR hr.frame hs'⟩

/-- A program of the other machine that halts within `T` steps can be run under a prefix, and leaves
at least the rest of the budget. -/
theorem wp_embed_of_within {P : Nagamochi1992.Program} {T : ℕ} {R : Nagamochi1992.Memory → Prop}
    {Q : Memory → ℕ → Prop} (h : Nagamochi1992.Within P (s.view p) T R) (hT : T ≤ k)
    (hQ : ∀ s' k', R (s'.view p) → k ≤ k' + T → Nagamochi1992.Frame P (s.view p) (s'.view p) →
      SameOutside p s s' → Q s' k') : wp (embed p P) Q s k := by
  obtain ⟨t, s₁, hr, ht, hR⟩ := h
  obtain ⟨s', hr', rfl, hs'⟩ := Runs.embed hr s rfl
  exact ⟨t, s', hr', ht.trans hT, hQ _ _ hR (by omega) hr.frame hs'⟩

end Charikar2000
