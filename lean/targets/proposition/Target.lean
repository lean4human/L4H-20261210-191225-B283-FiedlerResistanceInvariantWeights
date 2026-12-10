import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

open Matrix Finset

/-- Definitions from D5/S3/Combinatorics/SpectralGraph/FiedlerResistanceInvariantWeightsRefutation.lean,
    commit 5f1bb01d92f79c036c93b564d2a7931573620ef4, lines 58–101. -/
noncomputable def cruzMenendezResistanceWLap {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → Real) : Matrix (Fin n) (Fin n) Real :=
  fun i j => if i = j then ∑ k with G.Adj i k, w s(i,k)
    else if G.Adj i j then -w s(i,j) else 0

noncomputable def cruzMenendezResistanceLambda2 {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → Real) : Real :=
  sInf {r | ∃ x : Fin n → Real, x ≠ 0 ∧ ∑ i, x i = 0 ∧
    r = dotProduct x (cruzMenendezResistanceWLap G w *ᵥ x) / dotProduct x x}

def cruzMenendezResistanceHarmonic {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → Real) (i j : Fin n) (x : Fin n → Real) : Prop :=
  x i = 1 ∧ x j = 0 ∧ ∀ k, k ≠ i → k ≠ j → (cruzMenendezResistanceWLap G w *ᵥ x) k = 0

noncomputable def cruzMenendezResistanceHarmonicExt {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → Real) (i j : Fin n) : Fin n → Real := by
  classical
  exact if h : ∃ x, cruzMenendezResistanceHarmonic G w i j x then Classical.choose h else 0

noncomputable def cruzMenendezResistanceEffRes {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → Real) (i j : Fin n) : Real :=
  if i = j then 0 else 1 / (cruzMenendezResistanceWLap G w *ᵥ cruzMenendezResistanceHarmonicExt G w i j) i

noncomputable def cruzMenendezResistancePairRes {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → Real) : Sym2 (Fin n) → Real :=
  Sym2.lift ⟨fun i j => cruzMenendezResistanceEffRes G w (min i j) (max i j), by
    intro i j; dsimp; rw [min_comm, max_comm]⟩

noncomputable def cruzMenendezResistanceTotalRes {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → Real) : Real :=
  ∑ p : Sym2 (Fin n) with ¬ p.IsDiag, cruzMenendezResistancePairRes G w p

def cruzMenendezResistanceFeasible {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → Real) : Prop :=
  (∀ e ∈ G.edgeSet, 0 < w e) ∧ cruzMenendezResistanceTotalRes G w = cruzMenendezResistanceTotalRes G 1

def cruzMenendezResistanceAutInvariant {n : Nat} (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → Real) : Prop :=
  ∀ σ : G ≃g G, ∀ e ∈ G.edgeSet, w (e.map σ) = w e

def wishpool_target_prop : Prop :=
  ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → 3 ≤ n →
    ∃ w, cruzMenendezResistanceFeasible G w ∧ cruzMenendezResistanceAutInvariant G w ∧
      ∀ w', cruzMenendezResistanceFeasible G w' → cruzMenendezResistanceLambda2 G w' ≤ cruzMenendezResistanceLambda2 G w
