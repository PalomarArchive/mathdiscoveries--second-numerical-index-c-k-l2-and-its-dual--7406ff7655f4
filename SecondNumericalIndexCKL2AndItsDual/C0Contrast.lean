/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexCKL2AndItsDual.DualAndProblem94
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Headline Theorem 2(4): Isomorphic Contrast `c(H) ≃L c₀(H)`

Proves:
- Explicit bounded linear isomorphism `cEquivC0 : C(OnePoint ℕ, ℓ₂ᵈ) ≃L[ℝ] ↥(c0Subspace d)`;
- Elementary measure-free isometric dual `c0DualEquivEll1 : StrongDual ℝ ↥(c0Subspace d) ≃ₗᵢ ℓ₁(ℕ, ℓ₂ᵈ)`;
- Isometric equivalence `StrongDual ℝ ↥(c0Subspace d) ≃ₗᵢ StrongDual ℝ C(OnePoint ℕ, ℓ₂ᵈ)`;
- Surjectivity of `dualOp` from `Z(c₀(ℓ₂ᵈ))` onto `Z(c₀(ℓ₂ᵈ)*)` and KLMM Lemma 5.3 giving
  `n'(c₀(ℓ₂ᵈ)) ≥ n'(c₀(ℓ₂ᵈ)*) ≥ 1 / √2 > 1 / 2 = n'(c(ℓ₂ᵈ))`.
-/

@[expose] public section

namespace SecondNumericalIndexCKL2AndItsDual

section C0Contrast


variable {d : ℕ}

/-- Single-site spike inside `c₀(ℓ₂ᵈ)`. -/
def c0Spike (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ↥(c0Subspace d) :=
  ⟨onePointSpike n v, onePointSpike_apply_infty n v⟩

/-- Explicit bounded linear isomorphism `Φ : C(OnePoint ℕ, ℓ₂ᵈ) ≃L[ℝ] ↥(c0Subspace d)`,
`(Φ x)(0) = x(∞)`, `(Φ x)(n + 1) = x(n) - x(∞)`. -/
noncomputable def cEquivC0 : C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) ≃L[ℝ] ↥(c0Subspace d) := by
  letI : NormedAddCommGroup ↥(c0Subspace d) := inferInstance
  letI : NormedSpace ℝ ↥(c0Subspace d) := inferInstance
  let toFun : C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) → ↥(c0Subspace d) := fun x =>
    ⟨OnePoint.continuousMapMkNat
        (fun k => match k with | 0 => x OnePoint.infty | n + 1 => x (n : OnePoint ℕ) - x OnePoint.infty)
        0
        (by
          have hx : Filter.Tendsto (fun n : ℕ => x (n : OnePoint ℕ) - x OnePoint.infty)
              Filter.atTop (nhds 0) := by
            have h1 := (OnePoint.continuous_iff_from_nat x).mp x.continuous
            simpa [sub_self] using h1.sub (tendsto_const_nhds (x := x OnePoint.infty))
          exact (Filter.tendsto_add_atTop_iff_nat 1).mp hx),
      rfl⟩
  let invFun : ↥(c0Subspace d) → C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) := fun y =>
    OnePoint.continuousMapMkNat
      (fun n => y.1 ((0 : ℕ) : OnePoint ℕ) + y.1 ((n + 1 : ℕ) : OnePoint ℕ))
      (y.1 ((0 : ℕ) : OnePoint ℕ))
      (by
        have hy : Filter.Tendsto (fun k : ℕ => y.1 (k : OnePoint ℕ)) Filter.atTop (nhds 0) := by
          have h1 := (OnePoint.continuous_iff_from_nat y.1).mp y.1.continuous
          have hy0 : y.1 OnePoint.infty = 0 := y.2
          rwa [hy0] at h1
        have hy_shift : Filter.Tendsto (fun n : ℕ => y.1 ((n + 1 : ℕ) : OnePoint ℕ))
            Filter.atTop (nhds 0) := (Filter.tendsto_add_atTop_iff_nat 1).mpr hy
        simpa [add_zero] using (tendsto_const_nhds (x := y.1 ((0 : ℕ) : OnePoint ℕ))).add hy_shift)
  let Φ : C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) →L[ℝ] ↥(c0Subspace d) :=
    LinearMap.mkContinuous
      { toFun := toFun
        map_add' := fun x y => by
          apply Subtype.ext; apply ContinuousMap.ext; intro t
          induction t using OnePoint.rec with
          | infty =>
            change (0 : EuclideanSpace ℝ (Fin d)) = 0 + 0
            simp
          | coe k =>
            cases k with
            | zero => rfl
            | succ n =>
              change (x (n : OnePoint ℕ) + y (n : OnePoint ℕ)) - (x OnePoint.infty + y OnePoint.infty) =
                (x (n : OnePoint ℕ) - x OnePoint.infty) + (y (n : OnePoint ℕ) - y OnePoint.infty)
              abel
        map_smul' := fun c x => by
          apply Subtype.ext; apply ContinuousMap.ext; intro t
          induction t using OnePoint.rec with
          | infty =>
            change (0 : EuclideanSpace ℝ (Fin d)) = c • 0
            simp
          | coe k =>
            cases k with
            | zero => rfl
            | succ n =>
              change c • x (n : OnePoint ℕ) - c • x OnePoint.infty =
                c • (x (n : OnePoint ℕ) - x OnePoint.infty)
              rw [smul_sub] }
      2
      (fun x => by
        change ‖(toFun x).1‖ ≤ 2 * ‖x‖
        refine (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg x))).mpr fun t => ?_
        induction t using OnePoint.rec with
        | infty =>
          change ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ 2 * ‖x‖
          rw [norm_zero]; positivity
        | coe k =>
          cases k with
          | zero =>
            change ‖x OnePoint.infty‖ ≤ 2 * ‖x‖
            linarith [ContinuousMap.norm_coe_le_norm x OnePoint.infty, norm_nonneg x]
          | succ n =>
            change ‖x (n : OnePoint ℕ) - x OnePoint.infty‖ ≤ 2 * ‖x‖
            calc ‖x (n : OnePoint ℕ) - x OnePoint.infty‖
                ≤ ‖x (n : OnePoint ℕ)‖ + ‖x OnePoint.infty‖ := norm_sub_le _ _
              _ ≤ ‖x‖ + ‖x‖ := add_le_add (ContinuousMap.norm_coe_le_norm x _)
                  (ContinuousMap.norm_coe_le_norm x _)
              _ = 2 * ‖x‖ := by ring)
  let Ψ : ↥(c0Subspace d) →L[ℝ] C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) :=
    LinearMap.mkContinuous
      { toFun := invFun
        map_add' := fun x y => by
          apply ContinuousMap.ext; intro t
          induction t using OnePoint.rec with
          | infty => rfl
          | coe n =>
            change (x.1 ((0 : ℕ) : OnePoint ℕ) + y.1 ((0 : ℕ) : OnePoint ℕ)) +
                (x.1 ((n + 1 : ℕ) : OnePoint ℕ) + y.1 ((n + 1 : ℕ) : OnePoint ℕ)) =
              (x.1 ((0 : ℕ) : OnePoint ℕ) + x.1 ((n + 1 : ℕ) : OnePoint ℕ)) +
                (y.1 ((0 : ℕ) : OnePoint ℕ) + y.1 ((n + 1 : ℕ) : OnePoint ℕ))
            abel
        map_smul' := fun c x => by
          apply ContinuousMap.ext; intro t
          induction t using OnePoint.rec with
          | infty => rfl
          | coe n =>
            change c • x.1 ((0 : ℕ) : OnePoint ℕ) + c • x.1 ((n + 1 : ℕ) : OnePoint ℕ) =
              c • (x.1 ((0 : ℕ) : OnePoint ℕ) + x.1 ((n + 1 : ℕ) : OnePoint ℕ))
            rw [smul_add] }
      2
      (fun y => by
        change ‖invFun y‖ ≤ 2 * ‖y.1‖
        refine (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg y.1))).mpr fun t => ?_
        induction t using OnePoint.rec with
        | infty =>
          change ‖y.1 ((0 : ℕ) : OnePoint ℕ)‖ ≤ 2 * ‖y.1‖
          linarith [ContinuousMap.norm_coe_le_norm y.1 ((0 : ℕ) : OnePoint ℕ), norm_nonneg y.1]
        | coe n =>
          change ‖y.1 ((0 : ℕ) : OnePoint ℕ) + y.1 ((n + 1 : ℕ) : OnePoint ℕ)‖ ≤ 2 * ‖y.1‖
          calc ‖y.1 ((0 : ℕ) : OnePoint ℕ) + y.1 ((n + 1 : ℕ) : OnePoint ℕ)‖
              ≤ ‖y.1 ((0 : ℕ) : OnePoint ℕ)‖ + ‖y.1 ((n + 1 : ℕ) : OnePoint ℕ)‖ := norm_add_le _ _
            _ ≤ ‖y.1‖ + ‖y.1‖ := add_le_add (ContinuousMap.norm_coe_le_norm y.1 _)
                (ContinuousMap.norm_coe_le_norm y.1 _)
            _ = 2 * ‖y.1‖ := by ring)
  exact ContinuousLinearEquiv.equivOfInverse Φ Ψ
    (fun x => by
      apply ContinuousMap.ext; intro t
      induction t using OnePoint.rec with
      | infty => rfl
      | coe n =>
        change x OnePoint.infty + (x (n : OnePoint ℕ) - x OnePoint.infty) = x (n : OnePoint ℕ)
        abel)
    (fun y => by
      apply Subtype.ext; apply ContinuousMap.ext; intro t
      induction t using OnePoint.rec with
      | infty =>
        have hy0 : y.1 OnePoint.infty = 0 := y.2
        exact hy0.symm
      | coe k =>
        cases k with
        | zero => rfl
        | succ n =>
          change (y.1 ((0 : ℕ) : OnePoint ℕ) + y.1 ((n + 1 : ℕ) : OnePoint ℕ)) -
            y.1 ((0 : ℕ) : OnePoint ℕ) = y.1 ((n + 1 : ℕ) : OnePoint ℕ)
          abel)

/-- Linear evaluation map `Ψ₀ : ℓ₁(ℕ, ℓ₂ᵈ) → c₀(ℓ₂ᵈ)*`. -/
noncomputable def ell1ToC0DualFun (φ : lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) 1) : StrongDual ℝ ↥(c0Subspace d) :=
  letI : NormedAddCommGroup ↥(c0Subspace d) := inferInstance
  letI : NormedSpace ℝ ↥(c0Subspace d) := inferInstance
  LinearMap.mkContinuous
    { toFun := fun x => ∑' n : ℕ, inner ℝ (φ n) (x.1 (n : OnePoint ℕ))
      map_add' := fun x y => by
        have hsx : Summable (fun n : ℕ => inner ℝ (φ n) (x.1 (n : OnePoint ℕ))) := by
          refine Summable.of_norm ?_
          refine ((ell1_summable_norm φ).mul_right ‖x.1‖).of_nonneg_of_le
            (fun n => norm_nonneg _) fun n => ?_
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x.1 _) (norm_nonneg _))
        have hsy : Summable (fun n : ℕ => inner ℝ (φ n) (y.1 (n : OnePoint ℕ))) := by
          refine Summable.of_norm ?_
          refine ((ell1_summable_norm φ).mul_right ‖y.1‖).of_nonneg_of_le
            (fun n => norm_nonneg _) fun n => ?_
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm y.1 _) (norm_nonneg _))
        have hadd : ∀ n : ℕ, (x + y).1 (n : OnePoint ℕ) = x.1 (n : OnePoint ℕ) + y.1 (n : OnePoint ℕ) :=
          fun _ => rfl
        simp_rw [hadd, inner_add_right]
        exact hsx.tsum_add hsy
      map_smul' := fun c x => by
        have hsmul : ∀ n : ℕ, (c • x).1 (n : OnePoint ℕ) = c • x.1 (n : OnePoint ℕ) := fun _ => rfl
        simp_rw [hsmul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]
        exact tsum_mul_left }
    ‖φ‖
    (fun x => by
      change ‖∑' n : ℕ, inner ℝ (φ n) (x.1 (n : OnePoint ℕ))‖ ≤ ‖φ‖ * ‖x.1‖
      have hsn : Summable (fun n : ℕ => ‖inner ℝ (φ n) (x.1 (n : OnePoint ℕ))‖) := by
        refine ((ell1_summable_norm φ).mul_right ‖x.1‖).of_nonneg_of_le
          (fun n => norm_nonneg _) fun n => ?_
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x.1 _) (norm_nonneg _))
      calc ‖∑' n : ℕ, inner ℝ (φ n) (x.1 (n : OnePoint ℕ))‖
          ≤ ∑' n : ℕ, ‖inner ℝ (φ n) (x.1 (n : OnePoint ℕ))‖ := norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' n : ℕ, ‖φ n‖ * ‖x.1‖ :=
            hsn.tsum_le_tsum (fun n => by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x.1 _) (norm_nonneg _)))
              ((ell1_summable_norm φ).mul_right ‖x.1‖)
        _ = ‖φ‖ * ‖x.1‖ := by rw [tsum_mul_right, ← ell1_norm_eq_tsum])

private theorem norm_ell1ToC0DualFun_le (φ : lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) 1) :
    letI : NormedAddCommGroup ↥(c0Subspace d) := inferInstance
    letI : NormedSpace ℝ ↥(c0Subspace d) := inferInstance
    ‖ell1ToC0DualFun φ‖ ≤ ‖φ‖ :=
  letI : NormedAddCommGroup ↥(c0Subspace d) := inferInstance
  letI : NormedSpace ℝ ↥(c0Subspace d) := inferInstance
  LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _

/-- Forward linear isometry `ℓ₁(ℕ, ℓ₂ᵈ) →ₗᵢ c₀(ℓ₂ᵈ)*`. -/
noncomputable def ell1ToC0Dual :
    letI : NormedAddCommGroup ↥(c0Subspace d) := inferInstance
    letI : NormedSpace ℝ ↥(c0Subspace d) := inferInstance
    lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) 1 →ₗᵢ[ℝ] StrongDual ℝ ↥(c0Subspace d) :=
  letI : NormedAddCommGroup ↥(c0Subspace d) := inferInstance
  letI : NormedSpace ℝ ↥(c0Subspace d) := inferInstance
  { toFun := ell1ToC0DualFun
    map_add' := fun φ ψ => by
      ext x
      change ∑' n : ℕ, inner ℝ (φ n + ψ n) (x.1 (n : OnePoint ℕ)) =
        (∑' n : ℕ, inner ℝ (φ n) (x.1 (n : OnePoint ℕ))) +
        ∑' n : ℕ, inner ℝ (ψ n) (x.1 (n : OnePoint ℕ))
      have hsφ : Summable (fun n : ℕ => inner ℝ (φ n) (x.1 (n : OnePoint ℕ))) := by
        refine Summable.of_norm ?_
        refine ((ell1_summable_norm φ).mul_right ‖x.1‖).of_nonneg_of_le
          (fun n => norm_nonneg _) fun n => ?_
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x.1 _) (norm_nonneg _))
      have hsψ : Summable (fun n : ℕ => inner ℝ (ψ n) (x.1 (n : OnePoint ℕ))) := by
        refine Summable.of_norm ?_
        refine ((ell1_summable_norm ψ).mul_right ‖x.1‖).of_nonneg_of_le
          (fun n => norm_nonneg _) fun n => ?_
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x.1 _) (norm_nonneg _))
      simp_rw [inner_add_left]
      exact hsφ.tsum_add hsψ
    map_smul' := fun c φ => by
      ext x
      change ∑' n : ℕ, inner ℝ (c • φ n) (x.1 (n : OnePoint ℕ)) =
        c * ∑' n : ℕ, inner ℝ (φ n) (x.1 (n : OnePoint ℕ))
      simp_rw [real_inner_smul_left]
      exact tsum_mul_left
    norm_map' := fun φ => by
      refine le_antisymm (norm_ell1ToC0DualFun_le φ) ?_
      refine le_of_tendsto (ell1_hasSum_norm φ).tendsto_sum_nat (Filter.Eventually.of_forall fun N => ?_)
      let u : ℕ → EuclideanSpace ℝ (Fin d) := fun n => if φ n = 0 then 0 else ‖φ n‖⁻¹ • φ n
      let xN : ↥(c0Subspace d) := ∑ n ∈ Finset.range N, c0Spike n (u n)
      have hxN_val : ∀ m : ℕ, xN.1 (m : OnePoint ℕ) = if m < N then u m else 0 := by
        intro m
        have hcoe : xN.1 = ∑ n ∈ Finset.range N, onePointSpike n (u n) := by
          simp [xN, c0Spike]
        rw [hcoe, ContinuousMap.coe_sum, Finset.sum_apply]
        split_ifs with hm
        · rw [Finset.sum_eq_single m]
          · simp [onePointSpike_apply_coe]
          · intro n _ hne; simp [onePointSpike_apply_coe, Ne.symm hne]
          · intro h; exact absurd (Finset.mem_range.mpr hm) h
        · rw [Finset.sum_eq_zero]
          intro n hn
          have hne : m ≠ n := by have := Finset.mem_range.mp hn; omega
          simp [onePointSpike_apply_coe, hne]
      have hxN_norm : ‖xN‖ ≤ 1 := by
        change ‖xN.1‖ ≤ 1
        refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t => ?_
        induction t using OnePoint.rec with
        | infty =>
          have hx0 : xN.1 OnePoint.infty = 0 := xN.2
          rw [hx0, norm_zero]
          exact zero_le_one
        | coe m =>
          rw [hxN_val m]
          split_ifs
          · dsimp only [u]
            split_ifs with h0
            · simp
            · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
          · simp
      have hval : ell1ToC0DualFun φ xN = ∑ n ∈ Finset.range N, ‖φ n‖ := by
        change ∑' n : ℕ, inner ℝ (φ n) (xN.1 (n : OnePoint ℕ)) = _
        rw [tsum_eq_sum (s := Finset.range N)]
        · refine Finset.sum_congr rfl fun n hn => ?_
          simp only [hxN_val n, Finset.mem_range.mp hn, ↓reduceIte]
          dsimp only [u]
          split_ifs with h0
          · simp [h0]
          · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
            have hn' : ‖φ n‖ ≠ 0 := norm_ne_zero_iff.mpr h0
            field_simp [hn']
        · intro n hn
          have hge : ¬ n < N := by simpa [Finset.mem_range] using hn
          simp only [hxN_val n, hge, ↓reduceIte, inner_zero_right]
      change ∑ n ∈ Finset.range N, ‖φ n‖ ≤ ‖ell1ToC0DualFun φ‖
      calc ∑ n ∈ Finset.range N, ‖φ n‖ = ell1ToC0DualFun φ xN := hval.symm
        _ ≤ ‖ell1ToC0DualFun φ xN‖ := le_abs_self _
        _ ≤ ‖ell1ToC0DualFun φ‖ * ‖xN‖ := (ell1ToC0DualFun φ).le_opNorm xN
        _ ≤ ‖ell1ToC0DualFun φ‖ * 1 := mul_le_mul_of_nonneg_left hxN_norm (norm_nonneg (ell1ToC0DualFun φ))
        _ = ‖ell1ToC0DualFun φ‖ := mul_one _ }

/-- Elementary measure-free isometric dual `StrongDual ℝ ↥(c0Subspace d) ≃ₗᵢ ℓ₁(ℕ, ℓ₂ᵈ)`. -/
noncomputable def c0DualEquivEll1 :
    letI : NormedAddCommGroup ↥(c0Subspace d) := inferInstance
    letI : NormedSpace ℝ ↥(c0Subspace d) := inferInstance
    StrongDual ℝ ↥(c0Subspace d) ≃ₗᵢ[ℝ] lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) 1 :=
  letI : NormedAddCommGroup ↥(c0Subspace d) := inferInstance
  letI : NormedSpace ℝ ↥(c0Subspace d) := inferInstance
  (LinearIsometryEquiv.ofSurjective (ell1ToC0Dual (d := d))
    (by
      intro Λ
      let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k => EuclideanSpace.single k (1 : ℝ)
      let φn : ℕ → EuclideanSpace ℝ (Fin d) := fun n => ∑ k : Fin d, Λ (c0Spike n (e k)) • e k
      have hφn_inner : ∀ (n : ℕ) (v : EuclideanSpace ℝ (Fin d)), inner ℝ (φn n) v = Λ (c0Spike n v) := by
        intro n v
        have hv : v = ∑ k : Fin d, v.ofLp k • e k := by
          ext i; simp [e, Pi.single_apply]
        have hsp : c0Spike n v = ∑ k : Fin d, v.ofLp k • c0Spike n (e k) := by
          apply Subtype.ext
          have hcoe : (∑ k : Fin d, v.ofLp k • c0Spike n (e k)).1 =
              ∑ k : Fin d, v.ofLp k • onePointSpike n (e k) := by
            simp [c0Spike]
          rw [hcoe]
          apply ContinuousMap.ext; intro t
          induction t using OnePoint.rec with
          | infty => simp [c0Spike, ContinuousMap.coe_sum, Finset.sum_apply, onePointSpike_apply_infty]
          | coe m =>
            simp only [c0Spike, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
              onePointSpike_apply_coe]
            by_cases hm : m = n
            · subst hm; simp only [↓reduceIte]; exact hv
            · simp [hm]
        rw [hsp, map_sum]
        simp_rw [map_smul, smul_eq_mul]
        dsimp only [φn]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [real_inner_smul_left]
        have hk : inner ℝ (e k) v = v.ofLp k := by simp [e, EuclideanSpace.inner_single_left]
        rw [hk, mul_comm]
      have hφn_summ_norm : Summable (fun n : ℕ => ‖φn n‖) := by
        refine summable_of_sum_range_le (c := ‖Λ‖) (fun n => norm_nonneg _) fun N => ?_
        let u : ℕ → EuclideanSpace ℝ (Fin d) := fun n => if φn n = 0 then 0 else ‖φn n‖⁻¹ • φn n
        let xN : ↥(c0Subspace d) := ∑ n ∈ Finset.range N, c0Spike n (u n)
        have hxN_norm : ‖xN‖ ≤ 1 := by
          change ‖xN.1‖ ≤ 1
          refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t => ?_
          have hcoe : xN.1 = ∑ n ∈ Finset.range N, onePointSpike n (u n) := by simp [xN, c0Spike]
          rw [hcoe]
          induction t using OnePoint.rec with
          | infty =>
            rw [ContinuousMap.coe_sum, Finset.sum_apply]
            simp [onePointSpike_apply_infty]
          | coe m =>
            rw [ContinuousMap.coe_sum, Finset.sum_apply]
            by_cases hm : m < N
            · rw [Finset.sum_eq_single m]
              · simp only [onePointSpike_apply_coe, ↓reduceIte]
                dsimp only [u]
                split_ifs with h0
                · simp
                · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
              · intro n _ hne; simp [onePointSpike_apply_coe, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_range.mpr hm) h
            · rw [Finset.sum_eq_zero]
              · simp
              · intro n hn
                have hne : m ≠ n := by have := Finset.mem_range.mp hn; omega
                simp [onePointSpike_apply_coe, hne]
        have hval : ∑ n ∈ Finset.range N, ‖φn n‖ = Λ xN := by
          dsimp only [xN]
          rw [map_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← hφn_inner n (u n)]
          dsimp only [u]
          split_ifs with h0
          · simp [h0]
          · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
            have hn : ‖φn n‖ ≠ 0 := norm_ne_zero_iff.mpr h0
            field_simp [hn]
        calc ∑ n ∈ Finset.range N, ‖φn n‖ = Λ xN := hval
          _ ≤ ‖Λ xN‖ := le_abs_self _
          _ ≤ ‖Λ‖ * ‖xN‖ := Λ.le_opNorm xN
          _ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left hxN_norm (norm_nonneg Λ)
          _ = ‖Λ‖ := mul_one _
      have hφ_mem : Memℓp φn 1 := by
        rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)]
        simpa using hφn_summ_norm
      let φ : lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) 1 := ⟨φn, hφ_mem⟩
      refine ⟨φ, ?_⟩
      ext x
      let z : ℕ → ↥(c0Subspace d) := fun N => ∑ n ∈ Finset.range N, c0Spike n (x.1 (n : OnePoint ℕ))
      have hz_tend : Filter.Tendsto z Filter.atTop (nhds x) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hx_tend : Filter.Tendsto (fun n : ℕ => x.1 (n : OnePoint ℕ)) Filter.atTop (nhds 0) := by
          have h1 := (OnePoint.continuous_iff_from_nat x.1).mp x.1.continuous
          have hx0 : x.1 OnePoint.infty = 0 := x.2
          rwa [hx0] at h1
        have hev := Metric.tendsto_nhds.mp hx_tend (ε / 2) (by linarith)
        rw [Filter.eventually_atTop] at hev
        obtain ⟨N₀, hN₀⟩ := hev
        refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
        rw [dist_eq_norm]
        have hle : ‖(z N - x).1‖ ≤ ε / 2 := by
          refine (ContinuousMap.norm_le _ (by linarith)).mpr fun t => ?_
          have hcoe : (z N).1 = ∑ n ∈ Finset.range N, onePointSpike n (x.1 (n : OnePoint ℕ)) := by
            simp [z, c0Spike]
          change ‖(z N).1 t - x.1 t‖ ≤ ε / 2
          rw [hcoe]
          induction t using OnePoint.rec with
          | infty =>
            have hx0 : x.1 OnePoint.infty = 0 := x.2
            rw [ContinuousMap.coe_sum, Finset.sum_apply]
            simp [onePointSpike_apply_infty, hx0]; linarith
          | coe m =>
            rw [ContinuousMap.coe_sum, Finset.sum_apply]
            by_cases hm : m < N
            · rw [Finset.sum_eq_single m]
              · simp [onePointSpike_apply_coe]; linarith
              · intro n _ hne; simp [onePointSpike_apply_coe, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_range.mpr hm) h
            · rw [Finset.sum_eq_zero]
              · rw [zero_sub, norm_neg]
                have hlt := hN₀ m (by omega)
                rw [dist_zero_right] at hlt
                exact hlt.le
              · intro n hn
                have hne : m ≠ n := by have := Finset.mem_range.mp hn; omega
                simp [onePointSpike_apply_coe, hne]
        exact lt_of_le_of_lt hle (by linarith)
      have hΛz_tend : Filter.Tendsto (fun N => Λ (z N)) Filter.atTop (nhds (Λ x)) :=
        (Λ.continuous.tendsto x).comp hz_tend
      have hΛz_eq : ∀ N, Λ (z N) = ∑ n ∈ Finset.range N, inner ℝ (φn n) (x.1 (n : OnePoint ℕ)) := by
        intro N
        dsimp only [z]
        rw [map_sum]
        exact Finset.sum_congr rfl fun n _ => (hφn_inner n _).symm
      have hterm_summ : Summable (fun n : ℕ => inner ℝ (φn n) (x.1 (n : OnePoint ℕ))) := by
        refine Summable.of_norm ?_
        refine (hφn_summ_norm.mul_right ‖x.1‖).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x.1 _) (norm_nonneg _))
      have hΛz_tend2 : Filter.Tendsto (fun N => Λ (z N)) Filter.atTop
          (nhds (∑' n : ℕ, inner ℝ (φn n) (x.1 (n : OnePoint ℕ)))) := by
        simp_rw [hΛz_eq]
        exact hterm_summ.hasSum.tendsto_sum_nat
      exact (tendsto_nhds_unique hΛz_tend hΛz_tend2).symm)).symm

/-- Bijection `ℕ ≃ OnePoint ℕ` sending `0 ↦ ∞` and `n + 1 ↦ some n`. -/
def natEquivOnePoint : ℕ ≃ OnePoint ℕ where
  toFun n := match n with | 0 => OnePoint.infty | k + 1 => (k : OnePoint ℕ)
  invFun t := OnePoint.elim t 0 (fun k => k + 1)
  left_inv n := by cases n <;> rfl
  right_inv t := by induction t using OnePoint.rec <;> rfl

/-- Linear isometric reindexing `ℓ₁(α, ℓ₂ᵈ) ≃ₗᵢ ℓ₁(β, ℓ₂ᵈ)` along `e : α ≃ β`. -/
noncomputable def ell1Reindex {α β : Type*} (e : α ≃ β) : lp (fun _ : α => EuclideanSpace ℝ (Fin d)) 1 ≃ₗᵢ[ℝ] lp (fun _ : β => EuclideanSpace ℝ (Fin d)) 1 where
  toFun y := ⟨fun b => y (e.symm b),
    memℓp_gen (by
      simp only [ENNReal.toReal_one, Real.rpow_one]
      exact (e.symm.summable_iff (f := fun a => ‖y a‖)).mpr (ell1_summable_norm y))⟩
  invFun z := ⟨fun a => z (e a),
    memℓp_gen (by
      simp only [ENNReal.toReal_one, Real.rpow_one]
      exact (e.summable_iff (f := fun b => ‖z b‖)).mpr (ell1_summable_norm z))⟩
  map_add' y₁ y₂ := by apply lp.ext; funext b; rfl
  map_smul' c y := by apply lp.ext; funext b; rfl
  left_inv y := by apply lp.ext; funext a; simp
  right_inv z := by apply lp.ext; funext b; simp
  norm_map' y := by
    change ‖(⟨fun b => y (e.symm b), _⟩ : lp (fun _ : β => EuclideanSpace ℝ (Fin d)) 1)‖ = ‖y‖
    rw [ell1_norm_eq_tsum, ell1_norm_eq_tsum]
    exact e.symm.tsum_eq (fun a => ‖y a‖)

/-- Bounded diagonal operator `(M x)(n) = M n (x n)` on `c₀(ℓ₂ᵈ)`. -/
noncomputable def c0DiagOp (M : ℕ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ n, ‖M n‖ ≤ C) : ↥(c0Subspace d) →L[ℝ] ↥(c0Subspace d) :=
  letI : NormedAddCommGroup ↥(c0Subspace d) := inferInstance
  letI : NormedSpace ℝ ↥(c0Subspace d) := inferInstance
  let toFun : ↥(c0Subspace d) → ↥(c0Subspace d) := fun x =>
    ⟨OnePoint.continuousMapMkNat (fun n => M n (x.1 (n : OnePoint ℕ))) 0
      (by
        have hx : Filter.Tendsto (fun n : ℕ => x.1 (n : OnePoint ℕ)) Filter.atTop (nhds 0) := by
          have h1 := (OnePoint.continuous_iff_from_nat x.1).mp x.1.continuous
          have hx0 : x.1 OnePoint.infty = 0 := x.2
          rwa [hx0] at h1
        have hxn : Filter.Tendsto (fun n : ℕ => ‖x.1 (n : OnePoint ℕ)‖) Filter.atTop (nhds 0) := by
          simpa using hx.norm
        have hbound : Filter.Tendsto (fun n : ℕ => C * ‖x.1 (n : OnePoint ℕ)‖) Filter.atTop (nhds 0) := by
          simpa using hxn.const_mul C
        exact squeeze_zero_norm (fun n =>
          ((M n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))) hbound),
      rfl⟩
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun x y => by
        apply Subtype.ext; apply ContinuousMap.ext; intro t
        induction t using OnePoint.rec with
        | infty =>
          change (0 : EuclideanSpace ℝ (Fin d)) = 0 + 0
          simp
        | coe n => exact map_add (M n) _ _
      map_smul' := fun c x => by
        apply Subtype.ext; apply ContinuousMap.ext; intro t
        induction t using OnePoint.rec with
        | infty =>
          change (0 : EuclideanSpace ℝ (Fin d)) = c • 0
          simp
        | coe n => exact map_smul (M n) c _ }
    C
    (fun x => by
      change ‖(toFun x).1‖ ≤ C * ‖x.1‖
      refine (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg x.1))).mpr fun t => ?_
      induction t using OnePoint.rec with
      | infty => change ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ C * ‖x.1‖; rw [norm_zero]; positivity
      | coe n =>
        change ‖M n (x.1 (n : OnePoint ℕ))‖ ≤ C * ‖x.1‖
        calc ‖M n (x.1 (n : OnePoint ℕ))‖
            ≤ ‖M n‖ * ‖x.1 (n : OnePoint ℕ)‖ := (M n).le_opNorm _
          _ ≤ C * ‖x.1‖ := mul_le_mul (hM n) (ContinuousMap.norm_coe_le_norm x.1 _)
              (norm_nonneg _) hC)

/-- Any bounded skew-diagonal operator on `c₀(ℓ₂ᵈ)` has zero numerical radius. -/
theorem numericalRadius_c0DiagOp_eq_zero (M : ℕ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ n, ‖M n‖ ≤ C) (hskew : ∀ n, IsSkewAdjoint (M n)) :
    letI : NormedAddCommGroup ↥(c0Subspace d) := inferInstance
    letI : NormedSpace ℝ ↥(c0Subspace d) := inferInstance
    numericalRadius (c0DiagOp M hC hM) = 0 := by
  let : NormedAddCommGroup ↥(c0Subspace d) := inferInstance
  let : NormedSpace ℝ ↥(c0Subspace d) := inferInstance
  refine le_antisymm ?_ (numericalRadius_nonneg _)
  refine numericalRadius_le_of_norm_id_add_smul_le le_rfl (sq_nonneg C)
    (fun s hs => ?_) (fun s hs => ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    change ‖((ContinuousLinearMap.id ℝ ↥(c0Subspace d) + s • c0DiagOp M hC hM) x).1‖ ≤ _
    refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x.1))).mpr fun t => ?_
    induction t using OnePoint.rec with
    | infty =>
      have hx0 : x.1 OnePoint.infty = 0 := x.2
      change ‖x.1 OnePoint.infty + s • (0 : EuclideanSpace ℝ (Fin d))‖ ≤ _
      rw [hx0, smul_zero, add_zero, norm_zero]
      positivity
    | coe n =>
      change ‖x.1 (n : OnePoint ℕ) + s • M n (x.1 (n : OnePoint ℕ))‖ ≤ _
      have hrad : 0 ≤ 1 + 2 * 0 * s + C ^ 2 * s ^ 2 := by positivity
      have hsq : ‖x.1 (n : OnePoint ℕ) + s • M n (x.1 (n : OnePoint ℕ))‖ ^ 2 ≤
          (Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x.1‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrad, norm_add_sq_real, real_inner_smul_right,
          inner_self_eq_zero_of_isSkewAdjoint (hskew n), mul_zero, mul_zero, add_zero,
          norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
        have hxn : ‖x.1 (n : OnePoint ℕ)‖ ^ 2 ≤ ‖x.1‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x.1 _) 2
        have hMn : ‖M n (x.1 (n : OnePoint ℕ))‖ ^ 2 ≤ (C * ‖x.1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (((M n).le_opNorm _).trans
              (mul_le_mul (hM n) (ContinuousMap.norm_coe_le_norm x.1 _) (norm_nonneg _) hC)) 2
        nlinarith only [hxn, hMn, sq_nonneg s]
      have hnn : 0 ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x.1‖ := by positivity
      exact le_of_sq_le_sq hsq hnn
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    change ‖((ContinuousLinearMap.id ℝ ↥(c0Subspace d) - s • c0DiagOp M hC hM) x).1‖ ≤ _
    refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x.1))).mpr fun t => ?_
    induction t using OnePoint.rec with
    | infty =>
      have hx0 : x.1 OnePoint.infty = 0 := x.2
      change ‖x.1 OnePoint.infty - s • (0 : EuclideanSpace ℝ (Fin d))‖ ≤ _
      rw [hx0, smul_zero, sub_zero, norm_zero]
      positivity
    | coe n =>
      change ‖x.1 (n : OnePoint ℕ) - s • M n (x.1 (n : OnePoint ℕ))‖ ≤ _
      have hrad : 0 ≤ 1 + 2 * 0 * s + C ^ 2 * s ^ 2 := by positivity
      have hsq : ‖x.1 (n : OnePoint ℕ) - s • M n (x.1 (n : OnePoint ℕ))‖ ^ 2 ≤
          (Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x.1‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrad, norm_sub_sq_real, real_inner_smul_right,
          inner_self_eq_zero_of_isSkewAdjoint (hskew n), mul_zero, mul_zero, sub_zero,
          norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
        have hxn : ‖x.1 (n : OnePoint ℕ)‖ ^ 2 ≤ ‖x.1‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x.1 _) 2
        have hMn : ‖M n (x.1 (n : OnePoint ℕ))‖ ^ 2 ≤ (C * ‖x.1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (((M n).le_opNorm _).trans
              (mul_le_mul (hM n) (ContinuousMap.norm_coe_le_norm x.1 _) (norm_nonneg _) hC)) 2
        nlinarith only [hxn, hMn, sq_nonneg s]
      have hnn : 0 ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x.1‖ := by positivity
      exact le_of_sq_le_sq hsq hnn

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
        secondNumericalIndex ↥(c0Subspace d) := by
  let : NormedAddCommGroup ↥(c0Subspace d) := inferInstance
  let : NormedSpace ℝ ↥(c0Subspace d) := inferInstance
  have : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))
  let e₀ : StrongDual ℝ ↥(c0Subspace d) ≃ₗᵢ[ℝ] lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) 1 := c0DualEquivEll1
  let eDual : StrongDual ℝ ↥(c0Subspace d) ≃ₗᵢ[ℝ] StrongDual ℝ C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) :=
    (e₀.trans (ell1Reindex natEquivOnePoint)).trans cDualEquivEll1.symm
  have : Nontrivial ↥(c0Subspace d) := by
    refine ⟨⟨0, c0Spike 0 (stdE0 hd), fun h => ?_⟩⟩
    have h0 := congrArg (fun x : ↥(c0Subspace d) => x.1 ((0 : ℕ) : OnePoint ℕ)) h
    change (0 : EuclideanSpace ℝ (Fin d)) = stdE0 hd at h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖) h0
    rw [norm_zero, norm_stdE0] at h1
    norm_num at h1
  have hsurj : ∀ W : StrongDual ℝ ↥(c0Subspace d) →L[ℝ] StrongDual ℝ ↥(c0Subspace d),
      numericalRadius W = 0 →
        ∃ S : ↥(c0Subspace d) →L[ℝ] ↥(c0Subspace d), numericalRadius S = 0 ∧ dualOp S = W := by
    intro W hW
    let U := conjOperator
      (X := StrongDual ℝ ↥(c0Subspace d))
      (Y := lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) 1) e₀ W
    have hU : numericalRadius U = 0 := by
      rw [numericalRadius_conjOperator
        (X := StrongDual ℝ ↥(c0Subspace d))
        (Y := lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) 1) e₀ W, hW]
    obtain ⟨L, ⟨C, hC⟩, hskew, hUeq⟩ := ((ell1_skew_characterization (Γ := ℕ) hd).2 U).mp hU
    have hC' : 0 ≤ max C 0 := le_max_right _ _
    have hnegL_norm : ∀ n, ‖-L n‖ ≤ max C 0 := fun n => by
      rw [norm_neg]; exact (hC n).trans (le_max_left _ _)
    have hnegL_skew : ∀ n, IsSkewAdjoint (-L n) := fun n u v => by
      simp only [neg_apply, inner_neg_right, inner_neg_left]
      rw [hskew n u v]
    let S : ↥(c0Subspace d) →L[ℝ] ↥(c0Subspace d) := c0DiagOp (fun n => -L n) hC' hnegL_norm
    refine ⟨S, numericalRadius_c0DiagOp_eq_zero (fun n => -L n) hC' hnegL_norm hnegL_skew, ?_⟩
    ext Λ x
    set φ : lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) 1 := e₀ Λ
    have hΛ_eq : Λ = e₀.symm φ := (e₀.symm_apply_apply Λ).symm
    have hW_eq : W Λ = e₀.symm (U φ) := by
      have h1 : U φ = e₀ (W (e₀.symm φ)) :=
        conjOperator_apply
          (X := StrongDual ℝ ↥(c0Subspace d))
          (Y := lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) 1) e₀ W φ
      rw [h1, ← hΛ_eq, e₀.symm_apply_apply]
    rw [dualOp_apply, hW_eq, hΛ_eq]
    have he_symm : ∀ (ψ : lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) 1) (y : ↥(c0Subspace d)), e₀.symm ψ y = ell1ToC0DualFun ψ y :=
      fun _ _ => rfl
    rw [he_symm, he_symm]
    change (∑' n : ℕ, inner ℝ (φ n) (-L n (x.1 (n : OnePoint ℕ)))) =
      ∑' n : ℕ, inner ℝ (U φ n) (x.1 (n : OnePoint ℕ))
    refine tsum_congr fun n => ?_
    rw [hUeq φ n, inner_neg_right, hskew n (φ n) (x.1 (n : OnePoint ℕ)), neg_neg]
  have hlemma53 : secondNumericalIndex (StrongDual ℝ ↥(c0Subspace d)) ≤
      secondNumericalIndex ↥(c0Subspace d) :=
    secondNumericalIndex_ge_dual_of_skew_surj hsurj
  have hDual_ge : 1 / Real.sqrt 2 ≤ secondNumericalIndex (StrongDual ℝ ↥(c0Subspace d)) := by
    rw [secondNumericalIndex_congr
      (X := StrongDual ℝ ↥(c0Subspace d))
      (Y := lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) 1) e₀]
    exact secondNumericalIndex_ell1_ge_inv_sqrt_two (Γ := ℕ) hd
  have hX₀_ge : 1 / Real.sqrt 2 ≤ secondNumericalIndex ↥(c0Subspace d) := hDual_ge.trans hlemma53
  have hX_eq : secondNumericalIndex C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) = 1 / 2 :=
    (secondNumericalIndex_continuousMap_countable_eq_half (K := OnePoint ℕ) hd).1
  have hstrict : secondNumericalIndex C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) < secondNumericalIndex ↥(c0Subspace d) := by
    linarith [half_lt_inv_sqrt_two]
  exact ⟨⟨cEquivC0⟩, ⟨e₀⟩, ⟨eDual⟩, hlemma53, hX₀_ge, hstrict⟩

end C0Contrast

end SecondNumericalIndexCKL2AndItsDual
