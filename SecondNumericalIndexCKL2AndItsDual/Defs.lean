/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.GDelta.Basic

set_option autoImplicit false

/-! Core definitions matching `Challenge.lean` byte-for-byte. -/

@[expose] public section

namespace SecondNumericalIndexCKL2AndItsDual

section Defs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A norm-one vector and norm-one functional attaining their dual pairing. -/
def IsNormingPair (x : X) (f : StrongDual ℝ X) : Prop :=
  ‖x‖ = 1 ∧ ‖f‖ = 1 ∧ f x = 1

/-- Numerical radius of a real bounded linear operator on a normed space. -/
noncomputable def numericalRadius (T : X →L[ℝ] X) : ℝ :=
  sSup {a : ℝ | ∃ (x : X) (f : StrongDual ℝ X), IsNormingPair x f ∧ a = |f (T x)|}

/-- Operator-norm distance to the zero-numerical-radius operators. -/
noncomputable def quotientNorm (T : X →L[ℝ] X) : ℝ :=
  sInf {a : ℝ | ∃ K : X →L[ℝ] X, numericalRadius K = 0 ∧ a = ‖T - K‖}

/-- The second numerical index, using the unit sphere of the quotient. -/
noncomputable def secondNumericalIndex (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : ℝ :=
  sInf {a : ℝ | ∃ T : X →L[ℝ] X, quotientNorm T = 1 ∧ a = numericalRadius T}

/-- Banach-space adjoint `T*` acting on `StrongDual ℝ X` by precomposition. -/
noncomputable def dualOp (T : X →L[ℝ] X) : StrongDual ℝ X →L[ℝ] StrongDual ℝ X :=
  (ContinuousLinearMap.compL ℝ X X ℝ).flip T

end Defs

/-- Skew-symmetry of a bounded linear operator on real Euclidean space `ℓ₂ᵈ`. -/
def IsSkewAdjoint {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ u v : EuclideanSpace ℝ (Fin d), inner ℝ u (L v) = -inner ℝ (L u) v

/-- Closed subspace `c₀(ℓ₂ᵈ) = {x ∈ C(ω + 1, ℓ₂ᵈ) : x(∞) = 0}` as the kernel of
evaluation at `∞`. -/
def c0Subspace (d : ℕ) : Submodule ℝ C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) :=
  LinearMap.ker
    ({ toFun := fun x : C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) => x OnePoint.infty
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

/-- Vanishing sequences `c₀(E) ⊆ ℓ∞(ℕ, E)`. -/
def IsVanishingSeq {E : Type*} [NormedAddCommGroup E]
    (x : lp (fun _ : ℕ => E) ⊤) : Prop :=
  Filter.Tendsto (fun n : ℕ => x n) Filter.atTop (nhds 0)

/-- Convergent sequences `c(E) ⊆ ℓ∞(ω + 1, E)` with limit at `∞`. -/
def IsConvergentSeq {E : Type*} [NormedAddCommGroup E]
    (x : lp (fun _ : OnePoint ℕ => E) ⊤) : Prop :=
  Filter.Tendsto (fun n : ℕ => x (n : OnePoint ℕ)) Filter.atTop (nhds (x OnePoint.infty))

end SecondNumericalIndexCKL2AndItsDual
