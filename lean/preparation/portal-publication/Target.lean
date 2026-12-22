import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-- A finite simple graph is `k`-connected when it has more than `k` vertices and stays
connected after deleting any set of fewer than `k` vertices. -/
def ZhanLongest.IsKConnected {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((↑S : Set V)ᶜ)).Connected

/-- A detour is a path whose length is maximum among all paths of the graph. -/
def ZhanLongest.IsDetour {V : Type} {G : SimpleGraph V} {a b : V} (P : G.Walk a b) : Prop :=
  P.IsPath ∧ ∀ (c d : V) (Q : G.Walk c d), Q.IsPath → Q.length ≤ P.length

/-- A cummerbund is a cycle whose length is maximum among all cycles of the graph. -/
def ZhanLongest.IsCummerbund {V : Type} {G : SimpleGraph V} {v : V} (C : G.Walk v v) : Prop :=
  C.IsCycle ∧ ∀ (u : V) (D : G.Walk u u), D.IsCycle → D.length ≤ C.length

/-- A tag distinguishes the original edge, the duplicate available on a common
edge, and the one new edge joining the endpoints of the longest path. -/
def ZhanLongest.edgeAllowed {V : Type} {G : SimpleGraph V} {a b v : V}
    (P : G.Walk a b) (C : G.Walk v v) (x y : V) (tag : Fin 3) : Prop :=
  if tag = 0 then G.Adj x y
  else if tag = 1 then s(x, y) ∈ P.edges ∧ s(x, y) ∈ C.edges
  else s(x, y) = s(a, b)

/-- The vertex after index i in a cyclic word of positive length. -/
def ZhanLongest.nextIndex {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    2 ≤ k → ZhanLongest.IsKConnected G k →
    ∀ (a b v : V) (P : G.Walk a b) (C : G.Walk v v),
      ZhanLongest.IsDetour P → ZhanLongest.IsCummerbund C →
      ∀ (L : ℕ), 2 ≤ L → ∀ (vertices : Fin L → V) (tag : Fin L → Fin 3),
        Function.Injective vertices →
        Function.Injective (fun i => (s(vertices i, vertices (ZhanLongest.nextIndex i)), tag i)) →
        (∀ i, ZhanLongest.edgeAllowed P C (vertices i) (vertices (ZhanLongest.nextIndex i)) (tag i)) →
        (∑ i : Fin L, if tag i = 2 then (C.length : ℤ) - (P.length : ℤ) else 1) ≤ (C.length : ℤ)
