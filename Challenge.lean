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

/-! Headline statements for KLMM Problems 9.4 and 9.6, the adjoint
quotient-norm drop (answering the KLMM Prop. 5.1 / Lemma 5.2 question), the `c₀(H)` isomorphic contrast, and
Phillips–Whitley noncomplementation of `c₀` and `c(H)` in their biduals. -/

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

/-- Headline Theorem 1(1a): `n'(C(K, l2^d)) >= 1/2` for nonempty compact Hausdorff `K`. -/
theorem secondNumericalIndex_continuousMap_ge_half
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    {d : ℕ} (hd : 2 ≤ d) :
    (1 / 2 : ℝ) ≤ secondNumericalIndex C(K, EuclideanSpace ℝ (Fin d)) := by sorry

/-- Headline Theorem 1(1b): contractive linear projection onto `Z(C(K, l2^d))`,
residual bound `‖T - P T‖ ≤ 2 v(T)`, and skew multiplier characterization. -/
theorem continuousMap_skew_projection
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    {d : ℕ} (hd : 2 ≤ d) :
    (∃ P : (C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))) →L[ℝ]
        (C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d))),
      (∀ T, ‖P T‖ ≤ ‖T‖) ∧
      (∀ T, numericalRadius (P T) = 0) ∧
      (∀ T, numericalRadius T = 0 → P T = T) ∧
      (∀ T, ‖T - P T‖ ≤ 2 * numericalRadius T)) ∧
    (∀ T : C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d)),
      numericalRadius T = 0 ↔
        ∃ L : C(K, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
          (∀ t, IsSkewAdjoint (L t)) ∧ ∀ x t, T x t = L t (x t)) := by
  sorry

/-- Headline Theorem 1(2) (Problem 9.6): equality `1/2` at a non-isolated `G_delta` point. -/
theorem secondNumericalIndex_continuousMap_eq_half
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {t₀ : K} (hni : ¬ IsOpen ({t₀} : Set K)) (hg : IsGδ ({t₀} : Set K))
    {d : ℕ} (hd : 2 ≤ d) :
    secondNumericalIndex C(K, EuclideanSpace ℝ (Fin d)) = 1 / 2 ∧
      secondNumericalIndex C(K, ℂ) = 1 / 2 := by sorry

/-- Headline Theorem 1(2) corollary for infinite compact metrizable spaces. -/
theorem secondNumericalIndex_continuousMap_metrizable_eq_half
    {K : Type*} [MetricSpace K] [CompactSpace K] [Infinite K]
    {d : ℕ} (hd : 2 ≤ d) :
    secondNumericalIndex C(K, EuclideanSpace ℝ (Fin d)) = 1 / 2 ∧
      secondNumericalIndex C(K, ℂ) = 1 / 2 := by sorry

/-- Headline Theorem 1(2) corollary for countably infinite compact Hausdorff spaces. -/
theorem secondNumericalIndex_continuousMap_countable_eq_half
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Countable K] [Infinite K]
    {d : ℕ} (hd : 2 ≤ d) :
    secondNumericalIndex C(K, EuclideanSpace ℝ (Fin d)) = 1 / 2 ∧
      secondNumericalIndex C(K, ℂ) = 1 / 2 := by sorry

/-- Headline Theorem 2(1a): `n'(l1(Gamma, l2^d)) >= 1/sqrt(2)` for nonempty `Gamma`. -/
theorem secondNumericalIndex_ell1_ge_inv_sqrt_two
    {Γ : Type*} [Nonempty Γ] {d : ℕ} (hd : 2 ≤ d) :
    1 / Real.sqrt 2 ≤
      secondNumericalIndex (lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1) := by sorry

/-- Headline Theorem 2(1b): `√2` residual bound and skew-diagonal characterization of
`Z(ℓ₁(Γ, ℓ₂ᵈ))`. -/
theorem ell1_skew_characterization
    {Γ : Type*} [Nonempty Γ] {d : ℕ} (hd : 2 ≤ d) :
    (∀ U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ]
        lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1,
      ∃ W : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ]
          lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1,
        numericalRadius W = 0 ∧ ‖U - W‖ ≤ Real.sqrt 2 * numericalRadius U) ∧
    (∀ U : lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1 →L[ℝ]
        lp (fun _ : Γ => EuclideanSpace ℝ (Fin d)) 1,
      numericalRadius U = 0 ↔
        ∃ L : Γ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
          (∃ C : ℝ, ∀ j, ‖L j‖ ≤ C) ∧
          (∀ j, IsSkewAdjoint (L j)) ∧
          ∀ y j, (U y) j = L j (y j)) := by sorry

/-- Adjoint invariance of the numerical radius `v(T*) = v(T)` on every real normed space. -/
theorem numericalRadius_dualOp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X →L[ℝ] X) :
    numericalRadius (dualOp T) = numericalRadius T := by sorry

/-- Headline Theorem 2(2)-(3) (Problem 9.4 & adjoint quotient-norm drop, answering the KLMM Prop. 5.1 / Lemma 5.2 question) on `c(l2^2)`. -/
theorem klmm_problem_9_4_negative :
    secondNumericalIndex C(OnePoint ℕ, EuclideanSpace ℝ (Fin 2)) = 1 / 2 ∧
      1 / Real.sqrt 2 ≤
        secondNumericalIndex (StrongDual ℝ C(OnePoint ℕ, EuclideanSpace ℝ (Fin 2))) ∧
      secondNumericalIndex C(OnePoint ℕ, EuclideanSpace ℝ (Fin 2)) <
        secondNumericalIndex (StrongDual ℝ C(OnePoint ℕ, EuclideanSpace ℝ (Fin 2))) ∧
      ∃ T : C(OnePoint ℕ, EuclideanSpace ℝ (Fin 2)) →L[ℝ]
          C(OnePoint ℕ, EuclideanSpace ℝ (Fin 2)),
        quotientNorm (dualOp T) = 1 ∧ quotientNorm T = 2 := by sorry

/-- Headline Theorem 2(2) for every countably infinite compact Hausdorff space `K`:
isometric dual `C(K, ℓ₂ᵈ)* ≃ₗᵢ ℓ₁(K, ℓ₂ᵈ)` and strict dual separation `n'(X*) > n'(X)`. -/
theorem klmm_problem_9_4_countable_compact
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Countable K] [Infinite K]
    {d : ℕ} (hd : 2 ≤ d) :
    Nonempty (StrongDual ℝ C(K, EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ]
        lp (fun _ : K => EuclideanSpace ℝ (Fin d)) 1) ∧
      secondNumericalIndex C(K, EuclideanSpace ℝ (Fin d)) = 1 / 2 ∧
      1 / Real.sqrt 2 ≤
        secondNumericalIndex (StrongDual ℝ C(K, EuclideanSpace ℝ (Fin d))) ∧
      secondNumericalIndex C(K, EuclideanSpace ℝ (Fin d)) <
        secondNumericalIndex (StrongDual ℝ C(K, EuclideanSpace ℝ (Fin d))) := by sorry

/-- Headline Theorem 2(4) (`c₀(H)` isomorphic contrast): `c(H) ≃L c₀(H)` with isometric
duals `c₀(H)* ≃ₗᵢ ℓ₁(ℕ, H) ≃ₗᵢ c(H)*`, yet `n'(c₀(H)) ≥ n'(c₀(H)*) ≥ 1/√2 > 1/2 = n'(c(H))`. -/
theorem secondNumericalIndex_c0_contrast
    {d : ℕ} (hd : 2 ≤ d) :
    letI : NormedAddCommGroup ↥(c0Subspace d) := inferInstance
    letI : NormedSpace ℝ ↥(c0Subspace d) := inferInstance
    Nonempty (C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) ≃L[ℝ] ↥(c0Subspace d)) ∧
      Nonempty (StrongDual ℝ ↥(c0Subspace d) ≃ₗᵢ[ℝ]
        lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) 1) ∧
      Nonempty (StrongDual ℝ ↥(c0Subspace d) ≃ₗᵢ[ℝ]
        StrongDual ℝ C(OnePoint ℕ, EuclideanSpace ℝ (Fin d))) ∧
      secondNumericalIndex (StrongDual ℝ ↥(c0Subspace d)) ≤
        secondNumericalIndex ↥(c0Subspace d) ∧
      1 / Real.sqrt 2 ≤ secondNumericalIndex ↥(c0Subspace d) ∧
      secondNumericalIndex C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) <
        secondNumericalIndex ↥(c0Subspace d) := by sorry

/-- Remark R1 (Phillips 1940 / Whitley 1966): neither `c₀(ℝ)` in `ℓ∞(ℕ)` nor `c(ℓ₂ᵈ)` /
`c₀(ℓ₂ᵈ)` in their respective `ℓ∞` biduals admits a bounded linear projection. -/
theorem no_bounded_projection_ellInf_to_c0_and_c
    {d : ℕ} (hd : 2 ≤ d) :
    (¬ ∃ Q : lp (fun _ : ℕ => ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤,
      (∀ x, IsVanishingSeq (Q x)) ∧ (∀ x, IsVanishingSeq x → Q x = x)) ∧
    (¬ ∃ P : lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin d)) ⊤ →L[ℝ]
        lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin d)) ⊤,
      (∀ x, IsConvergentSeq (P x)) ∧ (∀ x, IsConvergentSeq x → P x = x)) ∧
    (¬ ∃ P₀ : lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) ⊤ →L[ℝ]
        lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) ⊤,
      (∀ x, IsVanishingSeq (P₀ x)) ∧ (∀ x, IsVanishingSeq x → P₀ x = x)) := by sorry

end SecondNumericalIndexCKL2AndItsDual
