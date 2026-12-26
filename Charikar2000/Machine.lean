module

public import AlgorithmAnalysis.RAM
public import Charikar2000.Weighted.Defs

/-! # The machine

The machine of the statements (`Memory`, `Program`, `Runs`, in [`Defs.lean`](Defs.lean)) is the real
RAM of `AlgorithmAnalysis.RAM`: it has the same operations, and counts the same steps. The programs
are written and analyzed on the machine of that library, which has a program logic for time bounds,
and `exists_runs` brings a time bound back to the machine of the statements. -/

@[expose] public section

namespace Charikar2000

open AlgorithmAnalysis

variable {s s' : Memory} {t : ℕ}

/-! ### The machine of the statements is deterministic -/

/-- The machine is deterministic: a program that halts from a memory halts after one number of steps
and with one memory. -/
theorem runs_unique {P : Program} {s s₁ s₂ : Memory} {t₁ t₂ : ℕ} (h₁ : Runs P s t₁ s₁)
    (h₂ : Runs P s t₂ s₂) : t₁ = t₂ ∧ s₁ = s₂ := by
  induction h₁ generalizing t₂ s₂ with
  | skip | setNat | setNatArray | setReal | setRealArray => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ ih ih' =>
    cases h₂ with
    | seq h h' =>
      obtain ⟨rfl, rfl⟩ := ih h
      obtain ⟨rfl, rfl⟩ := ih' h'
      exact ⟨rfl, rfl⟩
  | condTrue hb _ ih =>
    cases h₂ with
    | condTrue _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
    | condFalse hb' _ => exact absurd hb hb'
  | condFalse hb _ ih =>
    cases h₂ with
    | condTrue hb' _ => exact absurd hb' hb
    | condFalse _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | loopTrue hb _ _ ih ih' =>
    cases h₂ with
    | loopTrue _ h h' =>
      obtain ⟨rfl, rfl⟩ := ih h
      obtain ⟨rfl, rfl⟩ := ih' h'
      exact ⟨rfl, rfl⟩
    | loopFalse hb' => exact absurd hb hb'
  | loopFalse hb =>
    cases h₂ with
    | loopTrue hb' _ _ => exact absurd hb' hb
    | loopFalse _ => exact ⟨rfl, rfl⟩

/-! ### The translation from the machine of the library -/

/-- The memory, as a memory of the library's machine. -/
abbrev Memory.toRAM (s : Memory) : RAM.Memory := ⟨s.nat, s.natArray, s.real, s.realArray⟩

/-- A memory of the library's machine, as a memory of the statements. -/
abbrev Memory.ofRAM (s : RAM.Memory) : Memory := ⟨s.nat, s.natArray, s.real, s.realArray⟩

/-- An expression of the library's machine, as an expression of the statements. -/
def NatExpr.ofRAM : RAM.NatExpr → NatExpr
  | .zero => zero
  | .reg x => reg x
  | .get a i => get a (ofRAM i)
  | .succ e => succ (ofRAM e)
  | .pred e => pred (ofRAM e)

/-- An expression of the library's machine, as an expression of the statements. -/
def RealExpr.ofRAM : RAM.RealExpr → RealExpr
  | .zero => zero
  | .one => one
  | .reg x => reg x
  | .get a i => get a (.ofRAM i)
  | .add e e' => add (ofRAM e) (ofRAM e')
  | .sub e e' => sub (ofRAM e) (ofRAM e')
  | .mul e e' => mul (ofRAM e) (ofRAM e')
  | .div e e' => div (ofRAM e) (ofRAM e')

/-- A test of the library's machine, as a test of the statements. -/
def Test.ofRAM : RAM.Test → Test
  | .natLt e e' => natLt (.ofRAM e) (.ofRAM e')
  | .natEq e e' => natEq (.ofRAM e) (.ofRAM e')
  | .realLt e e' => realLt (.ofRAM e) (.ofRAM e')

/-- A program of the library's machine, as a program of the statements. -/
def Program.ofRAM : RAM.Program → Program
  | .skip => skip
  | .setNat x e => setNat x (.ofRAM e)
  | .setNatArray a i e => setNatArray a (.ofRAM i) (.ofRAM e)
  | .setReal x e => setReal x (.ofRAM e)
  | .setRealArray a i e => setRealArray a (.ofRAM i) (.ofRAM e)
  | .seq P Q => seq (ofRAM P) (ofRAM Q)
  | .cond b P Q => cond (.ofRAM b) (ofRAM P) (ofRAM Q)
  | .loop b P => loop (.ofRAM b) (ofRAM P)

theorem NatExpr.eval_ofRAM (s : RAM.Memory) (e : RAM.NatExpr) :
    (ofRAM e).eval (.ofRAM s) = e.eval s := by
  induction e <;> simp_all [ofRAM, eval, RAM.NatExpr.eval]

theorem RealExpr.eval_ofRAM (s : RAM.Memory) (e : RAM.RealExpr) :
    (ofRAM e).eval (.ofRAM s) = e.eval s := by
  induction e <;> simp_all [ofRAM, eval, RAM.RealExpr.eval, NatExpr.eval_ofRAM]

theorem Test.holds_ofRAM (s : RAM.Memory) (b : RAM.Test) :
    (ofRAM b).Holds (.ofRAM s) ↔ b.Holds s := by
  cases b <;> simp [ofRAM, Holds, RAM.Test.Holds, NatExpr.eval_ofRAM, RealExpr.eval_ofRAM]

/-- A run of the library's machine is a run of the machine of the statements, with the same number
of steps. -/
theorem Runs.ofRAM {P : RAM.Program} {s s' : RAM.Memory} (h : RAM.Runs P s t s') :
    Runs (.ofRAM P) (.ofRAM s) t (.ofRAM s') := by
  induction h with
  | skip => exact .skip _
  | setNat s x e =>
    have h := Runs.setNat (.ofRAM s) x (.ofRAM e)
    rwa [NatExpr.eval_ofRAM] at h
  | setNatArray s a i e =>
    have h := Runs.setNatArray (.ofRAM s) a (.ofRAM i) (.ofRAM e)
    rwa [NatExpr.eval_ofRAM, NatExpr.eval_ofRAM] at h
  | setReal s x e =>
    have h := Runs.setReal (.ofRAM s) x (.ofRAM e)
    rwa [RealExpr.eval_ofRAM] at h
  | setRealArray s a i e =>
    have h := Runs.setRealArray (.ofRAM s) a (.ofRAM i) (.ofRAM e)
    rwa [NatExpr.eval_ofRAM, RealExpr.eval_ofRAM] at h
  | seq _ _ ih ih' => exact .seq ih ih'
  | condTrue hb _ ih => exact .condTrue ((Test.holds_ofRAM _ _).2 hb) ih
  | condFalse hb _ ih => exact .condFalse (mt (Test.holds_ofRAM _ _).1 hb) ih
  | loopTrue hb _ _ ih ih' => exact .loopTrue ((Test.holds_ofRAM _ _).2 hb) ih ih'
  | loopFalse hb => exact .loopFalse (mt (Test.holds_ofRAM _ _).1 hb)

/-- A time bound for a program of the library's machine is one for the machine of the statements. -/
theorem exists_runs {P : RAM.Program} {T : ℕ} {R : RAM.Memory → Prop}
    (h : RAM.Within P s.toRAM T R) :
    ∃ t s', Runs (.ofRAM P) s t s' ∧ t ≤ T ∧ R s'.toRAM := by
  obtain ⟨t, s', hr, ht, hs'⟩ := h
  exact ⟨t, .ofRAM s', .ofRAM hr, ht, hs'⟩

end Charikar2000

/-! ### The inputs and the outputs, in a memory of the library's machine -/

namespace AlgorithmAnalysis.RAM.Memory

variable {n : ℕ}

/-- The memory holds the graph `G`, as in `Charikar2000.Memory.HoldsGraph`. -/
structure HoldsGraph (s : Memory) (G : SimpleGraph (Fin n)) : Prop where
  vertices : s.nat "n" = n
  edges : Set.BijOn (fun k => s(s.natArray "u" k, s.natArray "v" k)) {k | k < s.nat "m"}
    (Sym2.map Fin.val '' G.edgeSet)

/-- The memory holds the directed graph `G`, as in `Charikar2000.Memory.HoldsDigraph`. -/
structure HoldsDigraph (s : Memory) (G : Digraph (Fin n)) : Prop where
  vertices : s.nat "n" = n
  edges : Set.BijOn (fun k => (s.natArray "u" k, s.natArray "v" k)) {k | k < s.nat "m"}
    {p | ∃ i j : Fin n, G.Adj i j ∧ p = (i.val, j.val)}

/-- The memory holds the graph `G` with the weights `w`, as in
`Charikar2000.Memory.HoldsWeightedGraph`. -/
structure HoldsWeightedGraph (s : Memory) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) : Prop
    extends s.HoldsGraph G where
  weight : ∀ i j, G.Adj i j → ∀ k < s.nat "m",
    s(s.natArray "u" k, s.natArray "v" k) = s(i.val, j.val) → s.realArray "w" k = w s(i, j)

/-- The memory holds the directed graph `G` with the weights `w`, as in
`Charikar2000.Memory.HoldsWeightedDigraph`. -/
structure HoldsWeightedDigraph (s : Memory) (G : Digraph (Fin n)) (w : Fin n → Fin n → ℝ) : Prop
    extends s.HoldsDigraph G where
  weight : ∀ i j, G.Adj i j → ∀ k < s.nat "m",
    s.natArray "u" k = i → s.natArray "v" k = j → s.realArray "w" k = w i j

/-- The set of vertices that the array `a` marks with ones, as in `Charikar2000.Memory.marked`. -/
def marked (s : Memory) (n : ℕ) (a : String) : Finset (Fin n) := {i | s.natArray a i = 1}

end AlgorithmAnalysis.RAM.Memory

namespace Charikar2000

namespace Memory

variable {n : ℕ} {s : Memory}

theorem HoldsGraph.toRAM {G : SimpleGraph (Fin n)} (h : s.HoldsGraph G) : s.toRAM.HoldsGraph G :=
  ⟨h.vertices, h.edges⟩

theorem HoldsDigraph.toRAM {G : Digraph (Fin n)} (h : s.HoldsDigraph G) : s.toRAM.HoldsDigraph G :=
  ⟨h.vertices, h.edges⟩

theorem HoldsWeightedGraph.toRAM {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (h : s.HoldsWeightedGraph G w) : s.toRAM.HoldsWeightedGraph G w :=
  ⟨h.toHoldsGraph.toRAM, h.weight⟩

theorem HoldsWeightedDigraph.toRAM {G : Digraph (Fin n)} {w : Fin n → Fin n → ℝ}
    (h : s.HoldsWeightedDigraph G w) : s.toRAM.HoldsWeightedDigraph G w :=
  ⟨h.toHoldsDigraph.toRAM, h.weight⟩

theorem HoldsWeightedGraph.of_toRAM {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (h : s.toRAM.HoldsWeightedGraph G w) : s.HoldsWeightedGraph G w :=
  ⟨⟨h.vertices, h.edges⟩, h.weight⟩

theorem HoldsWeightedDigraph.of_toRAM {G : Digraph (Fin n)} {w : Fin n → Fin n → ℝ}
    (h : s.toRAM.HoldsWeightedDigraph G w) : s.HoldsWeightedDigraph G w :=
  ⟨⟨h.vertices, h.edges⟩, h.weight⟩

end Memory

/-! ### The names of the machine in the modules of the programs

In the namespaces of the programs, `Memory`, `Program` and the like are those of the library's
machine. -/

namespace Programs
export AlgorithmAnalysis.RAM (Memory NatExpr RealExpr Test Program Runs)
end Programs

namespace Weighted.Programs
export AlgorithmAnalysis.RAM (Memory NatExpr RealExpr Test Program Runs)
end Weighted.Programs

namespace Exact
export AlgorithmAnalysis.RAM (Memory NatExpr RealExpr Test Program Runs)
end Exact

end Charikar2000
