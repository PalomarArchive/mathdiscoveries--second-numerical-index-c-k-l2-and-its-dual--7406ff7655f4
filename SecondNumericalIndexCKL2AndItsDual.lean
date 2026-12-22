/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexCKL2AndItsDual.Defs
public import SecondNumericalIndexCKL2AndItsDual.Basic
public import SecondNumericalIndexCKL2AndItsDual.Noncomplementation
public import SecondNumericalIndexCKL2AndItsDual.ContinuousMapLower
public import SecondNumericalIndexCKL2AndItsDual.ContinuousMapSharp
public import SecondNumericalIndexCKL2AndItsDual.Ell1Lower
public import SecondNumericalIndexCKL2AndItsDual.DualAndProblem94
public import SecondNumericalIndexCKL2AndItsDual.C0Contrast

/-!
# The Second Numerical Index of `C(K, ℓ₂ᵈ)` and Its Dual

Root library module re-exporting all definitions and theorems establishing:
- Headline Theorem 1(1)–(2) (KLMM Problem 9.6): `n'(C(K, ℓ₂ᵈ)) ≥ 1/2` with contractive linear
  projection onto `Z(C(K, ℓ₂ᵈ))`, and sharp equality `n'(C(K, ℓ₂ᵈ)) = n'(C(K, ℂ)_ℝ) = 1/2`
  (where `C(K, ℂ)_ℝ` is `C(K, ℂ)` regarded as a real Banach space) whenever
  `K` has a non-isolated `G_δ` point (including all infinite compact metrizable and countably
  infinite compact Hausdorff spaces);
- Headline Theorem 2(1)–(4) (KLMM Problem 9.4 & adjoint quotient-norm drop, answering the Prop. 5.1 / Lemma 5.2 question): `n'(ℓ₁(Γ, ℓ₂ᵈ)) ≥ 1/√2`,
  isometric dual `C(K, ℓ₂ᵈ)* ≃ₗᵢ ℓ₁(K, ℓ₂ᵈ)` for countable compact Hausdorff `K`, strict dual
  separation `n'(X*) > n'(X)` for countably infinite compact Hausdorff `K`, explicit adjoint drop `‖T* + Z(X*)‖ = 1 < 2 = ‖T + Z(X)‖` on
  `c(ℓ₂²)`, and the isomorphic contrast `c(H) ≃L c₀(H)` with `n'(c₀(H)) ≥ n'(c₀(H)*) ≥ 1/√2 > 1/2`;
- Elementary adjoint numerical-radius invariance `v(T*) = v(T)` on every real normed space;
- Remark R1: Phillips–Whitley noncomplementation of `c₀(ℝ)`, `c(H)`, and `c₀(H)` in their `ℓ∞`
  biduals.
-/
