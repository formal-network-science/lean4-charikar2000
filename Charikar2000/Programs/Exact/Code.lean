module

public import Charikar2000.Machine

/-! # The text of the program that computes `d(G)`

For each pair `a, b` of numbers between `1` and `n`, which stands for the ratio `a / b` of the sizes
of the two sets, `balance` assigns `K` copies of each edge to its ends, in the arrays `X` and `Y`,
until the loads, in the arrays `A` and `B`, are balanced. Then `tryLevel` compares the level sets of
the loads, for each load, with the best sets found so far, which are in the arrays `S` and `T`. -/

@[expose] public section

namespace Charikar2000.Exact

open AlgorithmAnalysis RAM

/-- The number two, as an expression. -/
def two : RealExpr := .add .one .one

/-- `N := n + 1` and `K := 32 N^7`; the best sets are empty, and the square of their density, in the
register `best`, is zero. -/
def setup : Program :=
  "N" ≔ᵣ .one ;;
  .forLt "i" "n" ("N" ≔ᵣ "N" +ᵣ .one ;; "S"⟦"i"⟧ ≔ 𝟎 ;; "T"⟦"i"⟧ ≔ 𝟎) ;;
  "K" ≔ᵣ two *ᵣ two *ᵣ two *ᵣ two *ᵣ two *ᵣ "N" *ᵣ "N" *ᵣ "N" *ᵣ "N" *ᵣ "N" *ᵣ "N" *ᵣ "N" ;;
  "best" ≔ᵣ .zero

/-- All copies of the edges are assigned to the heads. -/
def initLoads : Program :=
  .forLt "k" "m" ("X"⟦"k"⟧ ≔ᵣ .zero ;; "Y"⟦"k"⟧ ≔ᵣ "K") ;;
  .forLt "i" "n" ("A"⟦"i"⟧ ≔ᵣ .zero ;; "B"⟦"i"⟧ ≔ᵣ .zero) ;;
  .forLt "k" "m" ("B"⟦"v"⟪"k"⟫⟧ ≔ᵣ "B"⟪"v"⟪"k"⟫⟫ᵣ +ᵣ "b" *ᵣ "K")

/-- If the edge `k` has a copy at its end `u[k]`, whose load exceeds that of its end `v[k]` by more
than `N`, move a copy from the former to the latter. The copies at the two ends are counted in the
arrays `X` and `Y`, and the loads are in the arrays `A` and `B`, with the weights `a` and `b`. -/
def shift (X Y A B a b u v : String) : Program :=
  .cond (.zero <ᵣ X⟪"k"⟫ᵣ)
    (.cond (B⟪v⟪"k"⟫⟫ᵣ +ᵣ "N" <ᵣ A⟪u⟪"k"⟫⟫ᵣ)
      (X⟦"k"⟧ ≔ᵣ X⟪"k"⟫ᵣ -ᵣ .one ;; Y⟦"k"⟧ ≔ᵣ Y⟪"k"⟫ᵣ +ᵣ .one ;;
        A⟦u⟪"k"⟫⟧ ≔ᵣ A⟪u⟪"k"⟫⟫ᵣ -ᵣ a ;; B⟦v⟪"k"⟫⟧ ≔ᵣ B⟪v⟪"k"⟫⟫ᵣ +ᵣ b ;; "moved" ≔ 𝟏)
      .skip)
    .skip

/-- One scan of the edges, each of which can give a copy to its other end, in both directions. -/
def scan : Program :=
  "moved" ≔ 𝟎 ;;
  .forLt "k" "m"
    (shift "X" "Y" "A" "B" "a" "b" "u" "v" ;; shift "Y" "X" "B" "A" "b" "a" "v" "u")

/-- Scan the edges until no copy moves. -/
def balance : Program := initLoads ;; "moved" ≔ 𝟏 ;; .loop ("moved" =ₙ 𝟏) scan

/-- The numbers `cs` and `ct` of vertices of load at least `r`, as tails and as heads. -/
def countVertices : Program :=
  "cs" ≔ᵣ .zero ;; "ct" ≔ᵣ .zero ;;
  .forLt "i" "n"
    (.cond ("A"⟪"i"⟫ᵣ <ᵣ "r") .skip ("cs" ≔ᵣ "cs" +ᵣ .one) ;;
      .cond ("B"⟪"i"⟫ᵣ <ᵣ "r") .skip ("ct" ≔ᵣ "ct" +ᵣ .one))

/-- The number `ce` of edges between the vertices of load at least `r`. -/
def countEdges : Program :=
  "ce" ≔ᵣ .zero ;;
  .forLt "k" "m"
    (.cond ("A"⟪"u"⟪"k"⟫⟫ᵣ <ᵣ "r") .skip
      (.cond ("B"⟪"v"⟪"k"⟫⟫ᵣ <ᵣ "r") .skip ("ce" ≔ᵣ "ce" +ᵣ .one)))

/-- The arrays `S` and `T` mark the vertices of load at least `r`. -/
def markLevel : Program :=
  .forLt "i" "n"
    (.cond ("A"⟪"i"⟫ᵣ <ᵣ "r") ("S"⟦"i"⟧ ≔ 𝟎) ("S"⟦"i"⟧ ≔ 𝟏) ;;
      .cond ("B"⟪"i"⟫ᵣ <ᵣ "r") ("T"⟦"i"⟧ ≔ 𝟎) ("T"⟦"i"⟧ ≔ 𝟏))

/-- If the level sets of the threshold `r` are denser than the best sets, they replace them. -/
def tryLevel : Program :=
  countVertices ;; countEdges ;; "d" ≔ᵣ "ce" *ᵣ "ce" /ᵣ ("cs" *ᵣ "ct") ;;
  .cond ("best" <ᵣ "d") ("best" ≔ᵣ "d" ;; markLevel) .skip

/-- The level sets of all thresholds that are loads. -/
def tryLevels : Program :=
  .forLt "j" "n" ("r" ≔ᵣ "A"⟪"j"⟫ᵣ ;; tryLevel ;; "r" ≔ᵣ "B"⟪"j"⟫ᵣ ;; tryLevel)

/-- For the weight `a` and each weight `b` between `1` and `n`, balance the loads and try their
level sets. -/
def searchRow : Program :=
  "b" ≔ᵣ .zero ;; .forLt "q" "n" ("b" ≔ᵣ "b" +ᵣ .one ;; balance ;; tryLevels)

/-- The program that computes sets `S` and `T` of maximum density. -/
def exactProgram : Program :=
  setup ;; "a" ≔ᵣ .zero ;; .forLt "p" "n" ("a" ≔ᵣ "a" +ᵣ .one ;; searchRow)

end Charikar2000.Exact
