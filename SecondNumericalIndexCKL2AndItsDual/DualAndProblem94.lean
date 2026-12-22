/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexCKL2AndItsDual.ContinuousMapSharp
public import SecondNumericalIndexCKL2AndItsDual.Ell1Lower
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Headline Theorem 2(2)-(3): Isometric Dual, Negative Answer to Problem 9.4, and Adjoint Drop

Proves:
- Forward linear isometry `ell1ToContinuousMapDual : ℓ₁(K, ℓ₂ᵈ) →ₗᵢ C(K, ℓ₂ᵈ)*` for every compact
  Hausdorff space `K` via pairwise-disjoint Urysohn bumps;
- Elementary measure-free surjectivity on `K = OnePoint ℕ`, yielding
  `cDualEquivEll1 : StrongDual ℝ C(OnePoint ℕ, ℓ₂ᵈ) ≃ₗᵢ ℓ₁(OnePoint ℕ, ℓ₂ᵈ)`;
- Headline Theorem 2(2)-(3) (`klmm_problem_9_4_negative`), including the explicit adjoint
  quotient-norm drop `‖T* + Z(X*)‖ = 1 < 2 = ‖T + Z(X)‖` on `c(ℓ₂²)`;
- Riesz–Kantorovich Jordan decomposition + `RealRMK.integral_rieszMeasure` + `integral_countable`
  for general countable compact Hausdorff `K`, yielding `countableCompactDualEquivEll1` and
  Headline Theorem 2(2) (`klmm_problem_9_4_countable_compact`).
-/

@[expose] public section

namespace SecondNumericalIndexCKL2AndItsDual

open scoped CompactlySupported

section ForwardIsometry


variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] {d : ℕ}

/-- Linear evaluation map `Ψ : ℓ₁(K, ℓ₂ᵈ) → C(K, ℓ₂ᵈ)*`, `(Ψ φ) x = ∑' t, ⟪φ t, x t⟫`. -/
noncomputable def ell1DualFun (φ : lp (fun _ : K => EuclideanSpace ℝ (Fin d)) 1) : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin d)) :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' t : K, inner ℝ (φ t) (x t)
      map_add' := fun x y => by
        have hsx : Summable (fun t : K => inner ℝ (φ t) (x t)) := by
          refine Summable.of_norm ?_
          refine ((ell1_summable_norm φ).mul_right ‖x‖).of_nonneg_of_le
            (fun t => norm_nonneg _) fun t => ?_
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _))
        have hsy : Summable (fun t : K => inner ℝ (φ t) (y t)) := by
          refine Summable.of_norm ?_
          refine ((ell1_summable_norm φ).mul_right ‖y‖).of_nonneg_of_le
            (fun t => norm_nonneg _) fun t => ?_
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm y t) (norm_nonneg _))
        simp_rw [ContinuousMap.add_apply, inner_add_right]
        exact hsx.tsum_add hsy
      map_smul' := fun c x => by
        simp_rw [ContinuousMap.smul_apply, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]
        exact tsum_mul_left }
    ‖φ‖
    (fun x => by
      change ‖∑' t : K, inner ℝ (φ t) (x t)‖ ≤ ‖φ‖ * ‖x‖
      have hsn : Summable (fun t : K => ‖inner ℝ (φ t) (x t)‖) := by
        refine ((ell1_summable_norm φ).mul_right ‖x‖).of_nonneg_of_le
          (fun t => norm_nonneg _) fun t => ?_
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _))
      calc ‖∑' t : K, inner ℝ (φ t) (x t)‖
          ≤ ∑' t : K, ‖inner ℝ (φ t) (x t)‖ := norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' t : K, ‖φ t‖ * ‖x‖ :=
            hsn.tsum_le_tsum (fun t => by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _)))
              ((ell1_summable_norm φ).mul_right ‖x‖)
        _ = ‖φ‖ * ‖x‖ := by rw [tsum_mul_right, ← ell1_norm_eq_tsum])

omit [T2Space K] in
theorem ell1DualFun_apply (φ : lp (fun _ : K => EuclideanSpace ℝ (Fin d)) 1) (x : C(K, EuclideanSpace ℝ (Fin d))) :
    ell1DualFun φ x = ∑' t : K, inner ℝ (φ t) (x t) := rfl

omit [T2Space K] in
private theorem norm_ell1DualFun_le (φ : lp (fun _ : K => EuclideanSpace ℝ (Fin d)) 1) :
    ‖ell1DualFun φ‖ ≤ ‖φ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _

-- Pairwise disjoint open neighborhoods for a finite subset `F` of a Hausdorff space `K`.
omit [CompactSpace K] in
private theorem exists_disjoint_open_nhds (F : Finset K) :
    ∃ U : K → Set K, (∀ t ∈ F, IsOpen (U t) ∧ t ∈ U t) ∧
      ∀ t₁ ∈ F, ∀ t₂ ∈ F, t₁ ≠ t₂ → Disjoint (U t₁) (U t₂) := by
  classical
  have hsep : ∀ t₁ t₂ : K, ∃ V W : Set K, IsOpen V ∧ IsOpen W ∧
      (t₁ ≠ t₂ → t₁ ∈ V ∧ t₂ ∈ W ∧ Disjoint V W) := by
    intro t₁ t₂
    by_cases h : t₁ = t₂
    · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, fun hne => absurd h hne⟩
    · obtain ⟨V, W, hVo, hWo, ht₁, ht₂, hdisj⟩ := t2_separation h
      exact ⟨V, W, hVo, hWo, fun _ => ⟨ht₁, ht₂, hdisj⟩⟩
  choose V W hVo hWo hVW using hsep
  let U : K → Set K := fun t => ⋂ s ∈ F.erase t, V t s ∩ W s t
  refine ⟨U, fun t ht => ⟨?_, ?_⟩, fun t₁ ht₁ t₂ ht₂ hne => ?_⟩
  · exact isOpen_biInter_finset fun s _ => (hVo t s).inter (hWo s t)
  · simp only [U, Set.mem_iInter, Set.mem_inter_iff]
    intro s hs
    have hst : t ≠ s := (Finset.mem_erase.mp hs).1.symm
    exact ⟨(hVW t s hst).1, (hVW s t hst.symm).2.1⟩
  · have hsub₁ : U t₁ ⊆ V t₁ t₂ := by
      intro x hx
      simp only [U, Set.mem_iInter, Set.mem_inter_iff] at hx
      exact (hx t₂ (Finset.mem_erase.mpr ⟨hne.symm, ht₂⟩)).1
    have hsub₂ : U t₂ ⊆ W t₁ t₂ := by
      intro x hx
      simp only [U, Set.mem_iInter, Set.mem_inter_iff] at hx
      exact (hx t₁ (Finset.mem_erase.mpr ⟨hne, ht₁⟩)).2
    exact (hVW t₁ t₂ hne).2.2.mono hsub₁ hsub₂

/-- Forward linear isometry `Ψ : ℓ₁(K, ℓ₂ᵈ) →ₗᵢ C(K, ℓ₂ᵈ)*`. -/
noncomputable def ell1ToContinuousMapDual :
    lp (fun _ : K => EuclideanSpace ℝ (Fin d)) 1 →ₗᵢ[ℝ] StrongDual ℝ C(K, EuclideanSpace ℝ (Fin d)) where
  toFun := ell1DualFun
  map_add' φ ψ := by
    ext x
    change ∑' t : K, inner ℝ (φ t + ψ t) (x t) =
      (∑' t : K, inner ℝ (φ t) (x t)) + ∑' t : K, inner ℝ (ψ t) (x t)
    have hsφ : Summable (fun t : K => inner ℝ (φ t) (x t)) := by
      refine Summable.of_norm ?_
      refine ((ell1_summable_norm φ).mul_right ‖x‖).of_nonneg_of_le
        (fun t => norm_nonneg _) fun t => ?_
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _))
    have hsψ : Summable (fun t : K => inner ℝ (ψ t) (x t)) := by
      refine Summable.of_norm ?_
      refine ((ell1_summable_norm ψ).mul_right ‖x‖).of_nonneg_of_le
        (fun t => norm_nonneg _) fun t => ?_
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _))
    simp_rw [inner_add_left]
    exact hsφ.tsum_add hsψ
  map_smul' c φ := by
    ext x
    change ∑' t : K, inner ℝ (c • φ t) (x t) = c * ∑' t : K, inner ℝ (φ t) (x t)
    simp_rw [real_inner_smul_left]
    exact tsum_mul_left
  norm_map' φ := by
    classical
    refine le_antisymm (norm_ell1DualFun_le φ) ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hsum : HasSum (fun t : K => ‖φ t‖) ‖φ‖ := ell1_hasSum_norm φ
    have hev := (Metric.tendsto_nhds.mp hsum) (ε / 2) (by linarith)
    obtain ⟨F, hF⟩ := hev.exists
    have hF_low : ‖φ‖ - ε / 2 < ∑ t ∈ F, ‖φ t‖ := by
      rw [Real.dist_eq] at hF
      have := (abs_lt.mp hF).1
      linarith
    obtain ⟨U, hUopen, hUdisj⟩ := exists_disjoint_open_nhds F
    have hbump : ∀ t : K, ∃ ρ : C(K, ℝ),
        (t ∈ F → ρ t = 1 ∧ ∀ s, s ∉ U t → ρ s = 0) ∧ ∀ s, 0 ≤ ρ s ∧ ρ s ≤ 1 := by
      intro t
      by_cases ht : t ∈ F
      · have hdisj : Disjoint (U t)ᶜ ({t} : Set K) := by
          rw [Set.disjoint_singleton_right]
          exact fun h => h (hUopen t ht).2
        obtain ⟨ρ, hρ0, hρ1, hρIcc⟩ :=
          exists_continuous_zero_one_of_isClosed (hUopen t ht).1.isClosed_compl
            isClosed_singleton hdisj
        exact ⟨ρ, fun _ => ⟨hρ1 (Set.mem_singleton t), fun s hs => hρ0 hs⟩,
          fun s => ⟨(hρIcc s).1, (hρIcc s).2⟩⟩
      · exact ⟨0, fun h => absurd h ht, fun _ => ⟨le_rfl, zero_le_one⟩⟩
    choose ρ hρspec hρ01 using hbump
    let u : K → EuclideanSpace ℝ (Fin d) := fun t => if φ t = 0 then 0 else ‖φ t‖⁻¹ • φ t
    have hu_norm : ∀ t, ‖u t‖ ≤ 1 := by
      intro t
      dsimp only [u]
      split_ifs with h0
      · simp
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    have hu_inner : ∀ t, inner ℝ (φ t) (u t) = ‖φ t‖ := by
      intro t
      dsimp only [u]
      split_ifs with h0
      · simp [h0]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hn : ‖φ t‖ ≠ 0 := norm_ne_zero_iff.mpr h0
        field_simp [hn]
    let x : C(K, EuclideanSpace ℝ (Fin d)) :=
      ⟨fun s => ∑ t ∈ F, ρ t s • u t,
        continuous_finsetSum F fun t _ => (ρ t).continuous.smul continuous_const⟩
    have hx_norm : ‖x‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ zero_le_one).mpr fun s => ?_
      change ‖∑ t ∈ F, ρ t s • u t‖ ≤ 1
      by_cases hex : ∃ t ∈ F, s ∈ U t
      · obtain ⟨t₀, ht₀, hs₀⟩ := hex
        have hsum_eq : (∑ t ∈ F, ρ t s • u t) = ρ t₀ s • u t₀ := by
          refine Finset.sum_eq_single t₀ (fun t ht hne => ?_) (fun h => absurd ht₀ h)
          have hsnot : s ∉ U t := fun hs =>
            Set.disjoint_left.mp (hUdisj t₀ ht₀ t ht hne.symm) hs₀ hs
          rw [(hρspec t ht).2 s hsnot, zero_smul]
        rw [hsum_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ01 t₀ s).1]
        calc ρ t₀ s * ‖u t₀‖ ≤ 1 * 1 :=
              mul_le_mul (hρ01 t₀ s).2 (hu_norm t₀) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · push Not at hex
        have hsum_eq : (∑ t ∈ F, ρ t s • u t) = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [(hρspec t ht).2 s (hex t ht), zero_smul]
        rw [hsum_eq, norm_zero]
        exact zero_le_one
    have hx_at : ∀ t ∈ F, x t = u t := by
      intro t ht
      change ∑ t' ∈ F, ρ t' t • u t' = u t
      rw [Finset.sum_eq_single t]
      · rw [(hρspec t ht).1, one_smul]
      · intro t' ht' hne
        have hnot : t ∉ U t' := fun h =>
          Set.disjoint_left.mp (hUdisj t ht t' ht' hne.symm) (hUopen t ht).2 h
        rw [(hρspec t' ht').2 t hnot, zero_smul]
      · intro h; exact absurd ht h
    have hs_inner : Summable (fun t : K => inner ℝ (φ t) (x t)) := by
      refine Summable.of_norm ?_
      refine (ell1_summable_norm φ).of_nonneg_of_le (fun t => norm_nonneg _) fun t => ?_
      rw [Real.norm_eq_abs]
      calc |inner ℝ (φ t) (x t)| ≤ ‖φ t‖ * ‖x t‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖φ t‖ * 1 := mul_le_mul_of_nonneg_left
            ((ContinuousMap.norm_coe_le_norm x t).trans hx_norm) (norm_nonneg _)
        _ = ‖φ t‖ := mul_one _
    have hs_tail : Summable (fun t : K => if t ∈ F then (0 : ℝ) else inner ℝ (φ t) (x t)) := by
      refine Summable.of_norm ?_
      refine (ell1_summable_norm φ).of_nonneg_of_le (fun t => norm_nonneg _) fun t => ?_
      split_ifs
      · simp
      · rw [Real.norm_eq_abs]
        calc |inner ℝ (φ t) (x t)| ≤ ‖φ t‖ * ‖x t‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖φ t‖ * 1 := mul_le_mul_of_nonneg_left
              ((ContinuousMap.norm_coe_le_norm x t).trans hx_norm) (norm_nonneg _)
          _ = ‖φ t‖ := mul_one _
    have hs_norm_tail : Summable (fun t : K => if t ∈ F then (0 : ℝ) else ‖φ t‖) :=
      (ell1_summable_norm φ).of_nonneg_of_le
        (fun t => by split_ifs <;> positivity)
        (fun t => by split_ifs; exact norm_nonneg _; exact le_rfl)
    have hsplit_inner : ell1DualFun φ x =
        (∑ t ∈ F, ‖φ t‖) + ∑' t : K, (if t ∈ F then (0 : ℝ) else inner ℝ (φ t) (x t)) := by
      rw [ell1DualFun_apply]
      have hdecomp : ∀ t : K, inner ℝ (φ t) (x t) =
          (if t ∈ F then ‖φ t‖ else 0) + (if t ∈ F then (0 : ℝ) else inner ℝ (φ t) (x t)) := by
        intro t
        by_cases ht : t ∈ F
        · simp [ht, hx_at t ht, hu_inner t]
        · simp [ht]
      rw [tsum_congr hdecomp]
      have hs_fin : Summable (fun t : K => if t ∈ F then ‖φ t‖ else 0) :=
        summable_of_ne_finset_zero (s := F) fun t ht => by simp [ht]
      rw [hs_fin.tsum_add hs_tail, tsum_eq_sum (s := F) (fun t ht => by simp [ht])]
      congr 1
      exact Finset.sum_congr rfl fun t ht => by simp [ht]
    have hsplit_norm : ‖φ‖ = (∑ t ∈ F, ‖φ t‖) + ∑' t : K, (if t ∈ F then (0 : ℝ) else ‖φ t‖) := by
      rw [ell1_norm_eq_tsum]
      have hdecomp : ∀ t : K, ‖φ t‖ =
          (if t ∈ F then ‖φ t‖ else 0) + (if t ∈ F then (0 : ℝ) else ‖φ t‖) := by
        intro t; by_cases ht : t ∈ F <;> simp [ht]
      have hs_fin : Summable (fun t : K => if t ∈ F then ‖φ t‖ else 0) :=
        summable_of_ne_finset_zero (s := F) fun t ht => by simp [ht]
      rw [tsum_congr hdecomp]
      rw [hs_fin.tsum_add hs_norm_tail, tsum_eq_sum (s := F) (fun t ht => by simp [ht])]
      congr 1
      exact Finset.sum_congr rfl fun t ht => by simp [ht]
    have htail_le : |∑' t : K, (if t ∈ F then (0 : ℝ) else inner ℝ (φ t) (x t))| ≤
        ∑' t : K, (if t ∈ F then (0 : ℝ) else ‖φ t‖) := by
      have h1 : ‖∑' t : K, (if t ∈ F then (0 : ℝ) else inner ℝ (φ t) (x t))‖ ≤
          ∑' t : K, ‖if t ∈ F then (0 : ℝ) else inner ℝ (φ t) (x t)‖ :=
        norm_tsum_le_tsum_norm hs_tail.norm
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (hs_tail.norm.tsum_le_tsum (fun t => ?_) hs_norm_tail)
      split_ifs
      · simp
      · rw [Real.norm_eq_abs]
        calc |inner ℝ (φ t) (x t)| ≤ ‖φ t‖ * ‖x t‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖φ t‖ * 1 := mul_le_mul_of_nonneg_left
              ((ContinuousMap.norm_coe_le_norm x t).trans hx_norm) (norm_nonneg _)
          _ = ‖φ t‖ := mul_one _
    have hval_le : ell1DualFun φ x ≤ ‖ell1DualFun φ‖ := by
      calc ell1DualFun φ x ≤ |ell1DualFun φ x| := le_abs_self _
        _ = ‖ell1DualFun φ x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ell1DualFun φ‖ * ‖x‖ := (ell1DualFun φ).le_opNorm x
        _ ≤ ‖ell1DualFun φ‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg (ell1DualFun φ))
        _ = ‖ell1DualFun φ‖ := mul_one _
    have htail_lb := (abs_le.mp htail_le).1
    change ‖φ‖ ≤ ‖ell1DualFun φ‖ + ε
    linarith

end ForwardIsometry

section OnePointDual

variable {d : ℕ}

/-- Single-site spike function `δ_n ⊗ v ∈ C(OnePoint ℕ, ℓ₂ᵈ)`. -/
def onePointSpike (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) : C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) :=
  OnePoint.continuousMapMkNat (fun k => if k = n then v else 0) 0
    (tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨n + 1, fun k hk => by
      have hne : k ≠ n := by omega
      simp [hne]⟩))

theorem onePointSpike_apply_coe (n k : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    onePointSpike n v (k : OnePoint ℕ) = if k = n then v else 0 := rfl

theorem onePointSpike_apply_infty (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    onePointSpike n v OnePoint.infty = 0 := rfl

/-- Constant continuous map on `OnePoint ℕ`. -/
def onePointConst (v : EuclideanSpace ℝ (Fin d)) : C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) :=
  ContinuousMap.const (OnePoint ℕ) v

/-- Equivalence `OnePoint ℕ ≃ ℕ ⊕ PUnit.{1}` sending `some n ↦ inl n` and `∞ ↦ inr ()`. -/
private def onePointEquivSum : OnePoint ℕ ≃ ℕ ⊕ PUnit.{1} where
  toFun t := OnePoint.elim t (Sum.inr PUnit.unit) Sum.inl
  invFun s := Sum.elim (fun n : ℕ => (n : OnePoint ℕ)) (fun _ => OnePoint.infty) s
  left_inv t := by induction t using OnePoint.rec <;> rfl
  right_inv s := by rcases s with n | ⟨⟩ <;> rfl

private theorem summable_onePoint_of_nat {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f : OnePoint ℕ → M} (hf : Summable (fun n : ℕ => f (n : OnePoint ℕ))) :
    Summable f := by
  rw [← onePointEquivSum.symm.summable_iff]
  have h1 : Summable ((f ∘ onePointEquivSum.symm) ∘ Sum.inl) := hf.congr fun _ => rfl
  have h2 : Summable ((f ∘ onePointEquivSum.symm) ∘ Sum.inr) := (hasSum_fintype _).summable
  exact Summable.sum _ h1 h2

private theorem tsum_onePoint_eq {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] [T2Space M] {f : OnePoint ℕ → M}
    (hf : Summable (fun n : ℕ => f (n : OnePoint ℕ))) :
    ∑' t : OnePoint ℕ, f t = f OnePoint.infty + ∑' n : ℕ, f (n : OnePoint ℕ) := by
  rw [← onePointEquivSum.symm.tsum_eq f]
  have h1 : Summable ((f ∘ onePointEquivSum.symm) ∘ Sum.inl) := hf.congr fun _ => rfl
  have h2 : Summable ((f ∘ onePointEquivSum.symm) ∘ Sum.inr) := (hasSum_fintype _).summable
  change ∑' c : ℕ ⊕ PUnit.{1}, (f ∘ onePointEquivSum.symm) c = _
  rw [Summable.tsum_sum h1 h2, add_comm]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [tsum_eq_single PUnit.unit (fun b hb => by cases b; exact absurd rfl hb)]
  rfl

/-- Elementary measure-free isometric dual `C(OnePoint ℕ, ℓ₂ᵈ)* ≃ₗᵢ ℓ₁(OnePoint ℕ, ℓ₂ᵈ)`. -/
noncomputable def cDualEquivEll1 :
    StrongDual ℝ C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin d)) 1 :=
  (LinearIsometryEquiv.ofSurjective (ell1ToContinuousMapDual (K := OnePoint ℕ) (d := d))
    (by
      intro Λ
      let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k => EuclideanSpace.single k (1 : ℝ)
      let φn : ℕ → EuclideanSpace ℝ (Fin d) := fun n => ∑ k : Fin d, Λ (onePointSpike n (e k)) • e k
      let ψinf : EuclideanSpace ℝ (Fin d) := ∑ k : Fin d, Λ (onePointConst (e k)) • e k
      have hφn_inner : ∀ (n : ℕ) (v : EuclideanSpace ℝ (Fin d)), inner ℝ (φn n) v = Λ (onePointSpike n v) := by
        intro n v
        have hv : v = ∑ k : Fin d, v.ofLp k • e k := by
          ext i
          simp [e, Pi.single_apply]
        have hsp : onePointSpike n v = ∑ k : Fin d, v.ofLp k • onePointSpike n (e k) := by
          apply ContinuousMap.ext; intro t
          induction t using OnePoint.rec with
          | infty =>
            simp [ContinuousMap.coe_sum, Finset.sum_apply, onePointSpike_apply_infty]
          | coe m =>
            simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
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
        have hk : inner ℝ (e k) v = v.ofLp k := by
          simp [e, EuclideanSpace.inner_single_left]
        rw [hk, mul_comm]
      have hψinf_inner : ∀ v : EuclideanSpace ℝ (Fin d), inner ℝ ψinf v = Λ (onePointConst v) := by
        intro v
        have hv : v = ∑ k : Fin d, v.ofLp k • e k := by
          ext i
          simp [e, Pi.single_apply]
        have hc : onePointConst v = ∑ k : Fin d, v.ofLp k • onePointConst (e k) := by
          apply ContinuousMap.ext; intro t
          simp only [onePointConst, ContinuousMap.const_apply, ContinuousMap.coe_sum,
            Finset.sum_apply, ContinuousMap.smul_apply]
          exact hv
        rw [hc, map_sum]
        simp_rw [map_smul, smul_eq_mul]
        dsimp only [ψinf]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [real_inner_smul_left]
        have hk : inner ℝ (e k) v = v.ofLp k := by
          simp [e, EuclideanSpace.inner_single_left]
        rw [hk, mul_comm]
      -- Summability of `‖φn n‖` via finite spike combinations of norm `≤ 1`.
      have hφn_summable_norm : Summable (fun n : ℕ => ‖φn n‖) := by
        refine summable_of_sum_range_le (c := ‖Λ‖) (fun n => norm_nonneg _) fun N => ?_
        let u : ℕ → EuclideanSpace ℝ (Fin d) := fun n => if φn n = 0 then 0 else ‖φn n‖⁻¹ • φn n
        let xN : C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) := ∑ n ∈ Finset.range N, onePointSpike n (u n)
        have hxN_norm : ‖xN‖ ≤ 1 := by
          refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t => ?_
          induction t using OnePoint.rec with
          | infty =>
            dsimp only [xN]
            rw [ContinuousMap.coe_sum, Finset.sum_apply]
            simp [onePointSpike_apply_infty]
          | coe m =>
            dsimp only [xN]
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
      have hφn_summable : Summable φn := hφn_summable_norm.of_norm
      let φinf : EuclideanSpace ℝ (Fin d) := ψinf - ∑' n : ℕ, φn n
      let Φfun : OnePoint ℕ → EuclideanSpace ℝ (Fin d) := fun t => OnePoint.elim t φinf φn
      have hΦ_mem : Memℓp Φfun 1 := by
        rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one]
        exact summable_onePoint_of_nat (f := fun t => ‖Φfun t‖) hφn_summable_norm
      let Φ : lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin d)) 1 := ⟨Φfun, hΦ_mem⟩
      refine ⟨Φ, ?_⟩
      ext x
      -- Truncations `zN` converge to `x` in `C(OnePoint ℕ, EuclideanSpace ℝ (Fin d))`.
      let z : ℕ → C(OnePoint ℕ, EuclideanSpace ℝ (Fin d)) := fun N =>
        onePointConst (x OnePoint.infty) +
          ∑ n ∈ Finset.range N, onePointSpike n (x (n : OnePoint ℕ) - x OnePoint.infty)
      have hz_tend : Filter.Tendsto z Filter.atTop (nhds x) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hx_tend : Filter.Tendsto (fun n : ℕ => x (n : OnePoint ℕ)) Filter.atTop
            (nhds (x OnePoint.infty)) :=
          (OnePoint.continuous_iff_from_nat x).mp x.continuous
        have hev := Metric.tendsto_nhds.mp hx_tend (ε / 2) (by linarith)
        rw [Filter.eventually_atTop] at hev
        obtain ⟨N₀, hN₀⟩ := hev
        refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
        rw [dist_eq_norm]
        have hle : ‖z N - x‖ ≤ ε / 2 := by
          refine (ContinuousMap.norm_le _ (by linarith)).mpr fun t => ?_
          induction t using OnePoint.rec with
          | infty =>
            dsimp only [z]
            rw [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.coe_sum,
              Finset.sum_apply]
            simp [onePointConst, onePointSpike_apply_infty]; linarith
          | coe m =>
            dsimp only [z]
            rw [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.coe_sum,
              Finset.sum_apply]
            simp only [onePointConst, ContinuousMap.const_apply]
            by_cases hm : m < N
            · rw [Finset.sum_eq_single m]
              · simp only [onePointSpike_apply_coe, ↓reduceIte]
                rw [show x OnePoint.infty + (x (m : OnePoint ℕ) - x OnePoint.infty) - x (m : OnePoint ℕ) = 0 by abel,
                  norm_zero]
                linarith
              · intro n _ hne; simp [onePointSpike_apply_coe, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_range.mpr hm) h
            · rw [Finset.sum_eq_zero]
              · rw [add_zero, norm_sub_rev]
                have hlt := hN₀ m (by omega)
                rw [dist_eq_norm] at hlt
                exact hlt.le
              · intro n hn
                have hne : m ≠ n := by have := Finset.mem_range.mp hn; omega
                simp [onePointSpike_apply_coe, hne]
        linarith
      have hΛz_tend : Filter.Tendsto (fun N => Λ (z N)) Filter.atTop (nhds (Λ x)) :=
        (Λ.continuous.tendsto x).comp hz_tend
      have hΛz_eq : ∀ N : ℕ, Λ (z N) =
          inner ℝ ψinf (x OnePoint.infty) +
            ∑ n ∈ Finset.range N, inner ℝ (φn n) (x (n : OnePoint ℕ) - x OnePoint.infty) := by
        intro N
        dsimp only [z]
        rw [map_add, map_sum, hψinf_inner]
        congr 1
        exact Finset.sum_congr rfl fun n _ => (hφn_inner n _).symm
      have hterm_summ : Summable (fun n : ℕ => inner ℝ (φn n) (x (n : OnePoint ℕ) - x OnePoint.infty)) := by
        refine Summable.of_norm ?_
        refine (hφn_summable_norm.mul_right (2 * ‖x‖)).of_nonneg_of_le
          (fun n => norm_nonneg _) fun n => ?_
        rw [Real.norm_eq_abs]
        calc |inner ℝ (φn n) (x (n : OnePoint ℕ) - x OnePoint.infty)|
            ≤ ‖φn n‖ * ‖x (n : OnePoint ℕ) - x OnePoint.infty‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖φn n‖ * (2 * ‖x‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              calc ‖x (n : OnePoint ℕ) - x OnePoint.infty‖
                  ≤ ‖x (n : OnePoint ℕ)‖ + ‖x OnePoint.infty‖ := norm_sub_le _ _
                _ ≤ ‖x‖ + ‖x‖ := add_le_add (ContinuousMap.norm_coe_le_norm x _)
                    (ContinuousMap.norm_coe_le_norm x _)
                _ = 2 * ‖x‖ := by ring
      have hΛz_tend2 : Filter.Tendsto (fun N => Λ (z N)) Filter.atTop
          (nhds (inner ℝ ψinf (x OnePoint.infty) +
            ∑' n : ℕ, inner ℝ (φn n) (x (n : OnePoint ℕ) - x OnePoint.infty))) := by
        simp_rw [hΛz_eq]
        exact tendsto_const_nhds.add hterm_summ.hasSum.tendsto_sum_nat
      have hΛx_eq : Λ x = inner ℝ ψinf (x OnePoint.infty) +
          ∑' n : ℕ, inner ℝ (φn n) (x (n : OnePoint ℕ) - x OnePoint.infty) :=
        tendsto_nhds_unique hΛz_tend hΛz_tend2
      have h1_summ : Summable (fun n : ℕ => inner ℝ (φn n) (x (n : OnePoint ℕ))) := by
        refine Summable.of_norm ?_
        refine (hφn_summable_norm.mul_right ‖x‖).of_nonneg_of_le
          (fun n => norm_nonneg _) fun n => ?_
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x _) (norm_nonneg _))
      have h2_hasSum : HasSum (fun n : ℕ => inner ℝ (φn n) (x OnePoint.infty))
          (inner ℝ (∑' n : ℕ, φn n) (x OnePoint.infty)) := by
        have hmap := hφn_summable.hasSum.map ((innerSL ℝ (x OnePoint.infty)).toLinearMap)
          (innerSL ℝ (x OnePoint.infty)).continuous
        convert hmap using 1
        · funext n; exact real_inner_comm _ _
        · exact real_inner_comm _ _
      have htsum_sub : (∑' n : ℕ, inner ℝ (φn n) (x (n : OnePoint ℕ) - x OnePoint.infty)) =
          (∑' n : ℕ, inner ℝ (φn n) (x (n : OnePoint ℕ))) -
            inner ℝ (∑' n : ℕ, φn n) (x OnePoint.infty) := by
        simp_rw [inner_sub_right]
        rw [h1_summ.tsum_sub h2_hasSum.summable, h2_hasSum.tsum_eq]
      have hopt_tsum : ell1ToContinuousMapDual Φ x =
          inner ℝ φinf (x OnePoint.infty) + ∑' n : ℕ, inner ℝ (φn n) (x (n : OnePoint ℕ)) := by
        change ∑' t : OnePoint ℕ, inner ℝ (Φfun t) (x t) = _
        exact tsum_onePoint_eq (f := fun t => inner ℝ (Φfun t) (x t)) h1_summ
      rw [hopt_tsum, hΛx_eq, htsum_sub]
      dsimp only [φinf]
      rw [inner_sub_left]
      ring)).symm

end OnePointDual

section Problem94

/-- Standard inequality `1 / 2 < 1 / √2`. -/
theorem half_lt_inv_sqrt_two : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    have hsq : (Real.sqrt 2) ^ 2 < 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  rw [one_div_lt_one_div (by norm_num) hsqrt_pos]
  exact hsqrt_lt

/-- Headline Theorem 2(2)-(3) (Problem 9.4 & adjoint quotient-norm drop, answering the KLMM Prop. 5.1 / Lemma 5.2 question) on `c(l2^2)`. -/
theorem klmm_problem_9_4_negative :
    secondNumericalIndex C(OnePoint ℕ, EuclideanSpace ℝ (Fin 2)) = 1 / 2 ∧
      1 / Real.sqrt 2 ≤
        secondNumericalIndex (StrongDual ℝ C(OnePoint ℕ, EuclideanSpace ℝ (Fin 2))) ∧
      secondNumericalIndex C(OnePoint ℕ, EuclideanSpace ℝ (Fin 2)) <
        secondNumericalIndex (StrongDual ℝ C(OnePoint ℕ, EuclideanSpace ℝ (Fin 2))) ∧
      ∃ T : C(OnePoint ℕ, EuclideanSpace ℝ (Fin 2)) →L[ℝ]
          C(OnePoint ℕ, EuclideanSpace ℝ (Fin 2)),
        quotientNorm (dualOp T) = 1 ∧ quotientNorm T = 2 := by
  have : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))
  let X := C(OnePoint ℕ, EuclideanSpace ℝ (Fin 2))
  have hX_idx : secondNumericalIndex X = 1 / 2 :=
    (secondNumericalIndex_continuousMap_countable_eq_half (K := OnePoint ℕ) (d := 2) le_rfl).1
  have hDual_ge : 1 / Real.sqrt 2 ≤ secondNumericalIndex (StrongDual ℝ X) := by
    rw [secondNumericalIndex_congr (cDualEquivEll1 (d := 2))]
    exact secondNumericalIndex_ell1_ge_inv_sqrt_two (Γ := OnePoint ℕ) (d := 2) le_rfl
  have hstrict : secondNumericalIndex X < secondNumericalIndex (StrongDual ℝ X) := by
    linarith [half_lt_inv_sqrt_two]
  -- Construct the explicit extremal operator on `X = C(OnePoint ℕ, ℓ₂²)`.
  let a : OnePoint ℕ → ℝ := fun t => OnePoint.elim t 0 (fun n => (-1 : ℝ) ^ n)
  have ha_bound : ∀ t, |a t| ≤ 1 := fun t => by
    induction t using OnePoint.rec with
    | infty => simp [a]
    | coe n => simp [a]
  have ha_cont : ContinuousOn a {t : OnePoint ℕ | t ≠ OnePoint.infty} := by
    intro t ht
    obtain ⟨n, rfl⟩ := OnePoint.ne_infty_iff_exists.mp ht
    have hopen : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
      have h : ((↑) '' ({n} : Set ℕ) : Set (OnePoint ℕ)) = {(n : OnePoint ℕ)} := Set.image_singleton
      rw [← h, OnePoint.isOpen_image_coe]
      exact isOpen_discrete _
    have hca : ContinuousAt a (n : OnePoint ℕ) :=
      continuousAt_const.congr (Filter.eventually_of_mem (hopen.mem_nhds rfl) fun s hs => by
        rw [Set.mem_singleton_iff.mp hs])
    exact hca.continuousWithinAt
  let T : X →L[ℝ] X := extremalOp (K := OnePoint ℕ) le_rfl OnePoint.infty a ha_bound ha_cont
  have hseq_tend : Filter.Tendsto (fun n : ℕ => (n : OnePoint ℕ)) Filter.atTop
      (nhds OnePoint.infty) :=
    (OnePoint.continuous_iff_from_nat (id : OnePoint ℕ → OnePoint ℕ)).mp continuous_id
  have hqT : quotientNorm T = 2 :=
    quotientNorm_extremalOp_eq_two le_rfl hseq_tend (fun n => OnePoint.coe_ne_infty n)
      ha_bound (fun n => rfl) ha_cont
  -- Direct witness `1 ≤ v(T)` using `x(0) = e₀`, `x(t) = e₁` (`t ≠ 0`), and `φ = δ_0 ⊗ e₀`.
  have hvT_ge : 1 ≤ numericalRadius T := by
    let x0 : X := OnePoint.continuousMapMkNat
      (fun n => if n = 0 then stdE0 le_rfl else stdE1 le_rfl) (stdE1 le_rfl)
      (tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨1, fun n hn => by
        have hne : n ≠ 0 := by omega
        simp [hne]⟩))
    have hx0_norm : ‖x0‖ = 1 := by
      refine le_antisymm ?_ ?_
      · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t => ?_
        induction t using OnePoint.rec with
        | infty => exact (norm_stdE1 le_rfl).le
        | coe n =>
          change ‖if n = 0 then stdE0 le_rfl else stdE1 le_rfl‖ ≤ 1
          split_ifs
          · exact (norm_stdE0 le_rfl).le
          · exact (norm_stdE1 le_rfl).le
      · calc (1 : ℝ) = ‖stdE0 le_rfl‖ := (norm_stdE0 le_rfl).symm
          _ = ‖x0 ((0 : ℕ) : OnePoint ℕ)‖ := rfl
          _ ≤ ‖x0‖ := ContinuousMap.norm_coe_le_norm x0 _
    have hx0_0 : x0 ((0 : ℕ) : OnePoint ℕ) = stdE0 le_rfl := by
      change (if (0 : ℕ) = 0 then stdE0 le_rfl else stdE1 le_rfl) = stdE0 le_rfl
      simp
    have hx0_inf : x0 OnePoint.infty = stdE1 le_rfl := rfl
    let φ0 : StrongDual ℝ X := evalInnerDual ((0 : ℕ) : OnePoint ℕ) (stdE0 le_rfl)
    have hpair : IsNormingPair x0 φ0 := by
      refine ⟨hx0_norm, norm_evalInnerDual_eq (norm_stdE0 le_rfl), ?_⟩
      change inner ℝ (stdE0 le_rfl) (x0 ((0 : ℕ) : OnePoint ℕ)) = 1
      rw [hx0_0]
      exact inner_stdE0_stdE0 le_rfl
    have hval : φ0 (T x0) = 1 := by
      change inner ℝ (stdE0 le_rfl)
        (a ((0 : ℕ) : OnePoint ℕ) • quarterTurn le_rfl (x0 ((0 : ℕ) : OnePoint ℕ) - x0 OnePoint.infty)) = 1
      have ha0 : a ((0 : ℕ) : OnePoint ℕ) = 1 := by simp [a]
      rw [ha0, hx0_0, hx0_inf, one_smul, map_sub, quarterTurn_stdE0, quarterTurn_stdE1,
        sub_neg_eq_add, inner_add_right, inner_stdE0_stdE1, inner_stdE0_stdE0, zero_add]
    have hle := le_numericalRadius T hpair
    rw [hval, abs_one] at hle
    exact hle
  -- Skew-diagonal approximation `U` on `ℓ₁(OnePoint ℕ, ℓ₂²)` giving `‖T* - U'‖ ≤ 1`.
  let L : OnePoint ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun t =>
    OnePoint.elim t 0 (fun n => ((-1 : ℝ) ^ (n + 1)) • quarterTurn le_rfl)
  have hL_norm : ∀ t, ‖L t‖ ≤ 1 := fun t => by
    induction t using OnePoint.rec with
    | infty => simp [L]
    | coe n =>
      change ‖((-1 : ℝ) ^ (n + 1)) • quarterTurn le_rfl‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]; exact norm_quarterTurn_apply_le le_rfl v
  have hL_skew : ∀ t, IsSkewAdjoint (L t) := fun t => by
    induction t using OnePoint.rec with
    | infty => intro u v; simp [L]
    | coe n =>
      intro u v
      change inner ℝ u (((-1 : ℝ) ^ (n + 1)) • quarterTurn le_rfl v) =
        -inner ℝ (((-1 : ℝ) ^ (n + 1)) • quarterTurn le_rfl u) v
      rw [real_inner_smul_right, real_inner_smul_left, isSkewAdjoint_quarterTurn le_rfl]
      ring
  let U : lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin 2)) 1 →L[ℝ] lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin 2)) 1 := ell1DiagOp L zero_le_one hL_norm
  let e : StrongDual ℝ X ≃ₗᵢ[ℝ] lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin 2)) 1 := cDualEquivEll1 (d := 2)
  let U' := conjOperator
    (X := lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin 2)) 1)
    (Y := StrongDual ℝ X) e.symm U
  have hU'_zero : numericalRadius U' = 0 := by
    rw [numericalRadius_conjOperator
      (X := lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin 2)) 1)
      (Y := StrongDual ℝ X) e.symm U]
    exact numericalRadius_ell1DiagOp_eq_zero L zero_le_one hL_norm hL_skew
  have hdiff_le : ‖dualOp T - U'‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Λ => ?_
    set φ : lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin 2)) 1 := e Λ
    have hΛ_eq : Λ = e.symm φ := (e.symm_apply_apply Λ).symm
    have hφ_norm : ‖φ‖ = ‖Λ‖ := e.norm_map Λ
    have hU'_apply : U' Λ = e.symm (U φ) := by
      change conjOperator
        (X := lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin 2)) 1)
        (Y := StrongDual ℝ X) e.symm U Λ = e.symm (U φ)
      rw [conjOperator_apply
        (X := lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin 2)) 1)
        (Y := StrongDual ℝ X) e.symm U Λ, LinearIsometryEquiv.symm_symm]
    rw [sub_apply, hU'_apply, one_mul, ← hφ_norm, hΛ_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x => ?_
    have he_symm : ∀ (ψ : lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin 2)) 1) (y : X), e.symm ψ y = ell1DualFun ψ y := fun _ _ => rfl
    change ‖e.symm φ (T x) - e.symm (U φ) x‖ ≤ ‖φ‖ * ‖x‖
    rw [he_symm, he_symm, ell1DualFun_apply, ell1DualFun_apply, Real.norm_eq_abs]
    have hs1 : Summable (fun t : OnePoint ℕ => inner ℝ (φ t) (T x t)) := by
      refine Summable.of_norm ?_
      refine ((ell1_summable_norm φ).mul_right ‖T x‖).of_nonneg_of_le
        (fun t => norm_nonneg _) fun t => ?_
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (T x) t) (norm_nonneg _))
    have hs2 : Summable (fun t : OnePoint ℕ => inner ℝ (U φ t) (x t)) := by
      refine Summable.of_norm ?_
      refine ((ell1_summable_norm (U φ)).mul_right ‖x‖).of_nonneg_of_le
        (fun t => norm_nonneg _) fun t => ?_
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _))
    rw [← hs1.tsum_sub hs2]
    have hterm : ∀ t : OnePoint ℕ,
        inner ℝ (φ t) (T x t) - inner ℝ (U φ t) (x t) =
          OnePoint.elim t 0 (fun n => (-1 : ℝ) ^ (n + 1) * inner ℝ (φ (n : OnePoint ℕ))
            (quarterTurn le_rfl (x OnePoint.infty))) := by
      intro t
      induction t using OnePoint.rec with
      | infty =>
        dsimp only [U]
        rw [ell1DiagOp_apply]
        change inner ℝ (φ OnePoint.infty) ((0 : ℝ) • quarterTurn le_rfl (x OnePoint.infty - x OnePoint.infty)) -
          inner ℝ ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (φ OnePoint.infty)) (x OnePoint.infty) = 0
        simp
      | coe n =>
        dsimp only [U]
        rw [ell1DiagOp_apply]
        change inner ℝ (φ (n : OnePoint ℕ))
            (((-1 : ℝ) ^ n) • quarterTurn le_rfl (x (n : OnePoint ℕ) - x OnePoint.infty)) -
          inner ℝ ((((-1 : ℝ) ^ (n + 1)) • quarterTurn le_rfl) (φ (n : OnePoint ℕ)))
            (x (n : OnePoint ℕ)) =
          (-1 : ℝ) ^ (n + 1) * inner ℝ (φ (n : OnePoint ℕ)) (quarterTurn le_rfl (x OnePoint.infty))
        rw [map_sub, smul_sub, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          smul_apply, real_inner_smul_left,
          isSkewAdjoint_quarterTurn le_rfl (φ (n : OnePoint ℕ)) (x (n : OnePoint ℕ)), pow_succ]
        ring
    simp_rw [hterm]
    have hs3 : Summable (fun t : OnePoint ℕ =>
        ‖OnePoint.elim t (0 : ℝ) (fun n => (-1 : ℝ) ^ (n + 1) *
          inner ℝ (φ (n : OnePoint ℕ)) (quarterTurn le_rfl (x OnePoint.infty)))‖) := by
      refine ((ell1_summable_norm φ).mul_right ‖x‖).of_nonneg_of_le
        (fun t => norm_nonneg _) fun t => ?_
      induction t using OnePoint.rec with
      | infty =>
        change ‖(0 : ℝ)‖ ≤ ‖φ OnePoint.infty‖ * ‖x‖
        rw [norm_zero]
        exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
      | coe n =>
        change ‖(-1 : ℝ) ^ (n + 1) *
          inner ℝ (φ (n : OnePoint ℕ)) (quarterTurn le_rfl (x OnePoint.infty))‖ ≤
          ‖φ (n : OnePoint ℕ)‖ * ‖x‖
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        calc |inner ℝ (φ (n : OnePoint ℕ)) (quarterTurn le_rfl (x OnePoint.infty))|
            ≤ ‖φ (n : OnePoint ℕ)‖ * ‖quarterTurn le_rfl (x OnePoint.infty)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖φ (n : OnePoint ℕ)‖ * ‖x OnePoint.infty‖ :=
              mul_le_mul_of_nonneg_left (norm_quarterTurn_apply_le le_rfl _) (norm_nonneg _)
          _ ≤ ‖φ (n : OnePoint ℕ)‖ * ‖x‖ :=
              mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x _) (norm_nonneg _)
    calc |∑' t : OnePoint ℕ, OnePoint.elim t (0 : ℝ) (fun n => (-1 : ℝ) ^ (n + 1) *
            inner ℝ (φ (n : OnePoint ℕ)) (quarterTurn le_rfl (x OnePoint.infty)))|
        = ‖∑' t : OnePoint ℕ, OnePoint.elim t (0 : ℝ) (fun n => (-1 : ℝ) ^ (n + 1) *
            inner ℝ (φ (n : OnePoint ℕ)) (quarterTurn le_rfl (x OnePoint.infty)))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' t : OnePoint ℕ, ‖OnePoint.elim t (0 : ℝ) (fun n => (-1 : ℝ) ^ (n + 1) *
            inner ℝ (φ (n : OnePoint ℕ)) (quarterTurn le_rfl (x OnePoint.infty)))‖ :=
          norm_tsum_le_tsum_norm hs3
      _ ≤ ∑' t : OnePoint ℕ, ‖φ t‖ * ‖x‖ :=
          hs3.tsum_le_tsum (fun t => by
            induction t using OnePoint.rec with
            | infty =>
              change ‖(0 : ℝ)‖ ≤ ‖φ OnePoint.infty‖ * ‖x‖
              rw [norm_zero]
              exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
            | coe n =>
              change ‖(-1 : ℝ) ^ (n + 1) *
                inner ℝ (φ (n : OnePoint ℕ)) (quarterTurn le_rfl (x OnePoint.infty))‖ ≤
                ‖φ (n : OnePoint ℕ)‖ * ‖x‖
              rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              calc |inner ℝ (φ (n : OnePoint ℕ)) (quarterTurn le_rfl (x OnePoint.infty))|
                  ≤ ‖φ (n : OnePoint ℕ)‖ * ‖quarterTurn le_rfl (x OnePoint.infty)‖ :=
                    abs_real_inner_le_norm _ _
                _ ≤ ‖φ (n : OnePoint ℕ)‖ * ‖x OnePoint.infty‖ :=
                    mul_le_mul_of_nonneg_left (norm_quarterTurn_apply_le le_rfl _) (norm_nonneg _)
                _ ≤ ‖φ (n : OnePoint ℕ)‖ * ‖x‖ :=
                    mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x _) (norm_nonneg _))
            ((ell1_summable_norm φ).mul_right ‖x‖)
      _ = ‖φ‖ * ‖x‖ := by rw [tsum_mul_right, ← ell1_norm_eq_tsum]
  have hqTdual : quotientNorm (dualOp T) = 1 := by
    refine le_antisymm ((quotientNorm_le hU'_zero).trans hdiff_le) ?_
    exact hvT_ge.trans ((le_numericalRadius_dualOp T).trans (numericalRadius_le_quotientNorm (dualOp T)))
  exact ⟨hX_idx, hDual_ge, hstrict, ⟨T, hqTdual, hqT⟩⟩

end Problem94

section CountableCompactDual

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Pointwise nonnegative part `f⁺(t) = max (f t) 0`. -/
private def posCont (f : C(K, ℝ)) : C(K, ℝ) :=
  ⟨fun t => max (f t) 0, f.continuous.max continuous_const⟩

/-- Pointwise negative part `f⁻(t) = max (-f t) 0`. -/
private def negCont (f : C(K, ℝ)) : C(K, ℝ) :=
  ⟨fun t => max (-f t) 0, f.continuous.neg.max continuous_const⟩

omit [CompactSpace K] in
private theorem posCont_nonneg (f : C(K, ℝ)) (t : K) : 0 ≤ posCont f t := le_max_right _ _
omit [CompactSpace K] in
private theorem negCont_nonneg (f : C(K, ℝ)) (t : K) : 0 ≤ negCont f t := le_max_right _ _

omit [CompactSpace K] in
private theorem posCont_sub_negCont (f : C(K, ℝ)) : posCont f - negCont f = f := by
  ext t
  change max (f t) 0 - max (-f t) 0 = f t
  rcases le_total 0 (f t) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- Riesz–Kantorovich positive part on nonnegative functions in `C(K, ℝ)`. -/
private noncomputable def posPartAux (μ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) : ℝ :=
  sSup {a : ℝ | ∃ g : C(K, ℝ), (∀ t, 0 ≤ g t ∧ g t ≤ f t) ∧ a = μ g}

private theorem posPartAux_bddAbove (μ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) :
    BddAbove {a : ℝ | ∃ g : C(K, ℝ), (∀ t, 0 ≤ g t ∧ g t ≤ f t) ∧ a = μ g} := by
  refine ⟨‖μ‖ * ‖f‖, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hgnorm : ‖g‖ ≤ ‖f‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hg t).1]
    exact (hg t).2.trans ((le_abs_self (f t)).trans (ContinuousMap.norm_coe_le_norm f t))
  calc μ g ≤ |μ g| := le_abs_self _
    _ = ‖μ g‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖μ‖ * ‖g‖ := μ.le_opNorm g
    _ ≤ ‖μ‖ * ‖f‖ := mul_le_mul_of_nonneg_left hgnorm (norm_nonneg μ)

omit [CompactSpace K] in
private theorem posPartAux_nonempty (μ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)}
    (hf : ∀ t, 0 ≤ f t) :
    {a : ℝ | ∃ g : C(K, ℝ), (∀ t, 0 ≤ g t ∧ g t ≤ f t) ∧ a = μ g}.Nonempty :=
  ⟨0, 0, fun t => ⟨le_rfl, hf t⟩, by simp⟩

private theorem le_posPartAux (μ : StrongDual ℝ C(K, ℝ)) {f g : C(K, ℝ)}
    (hg : ∀ t, 0 ≤ g t ∧ g t ≤ f t) : μ g ≤ posPartAux μ f :=
  le_csSup (posPartAux_bddAbove μ f) ⟨g, hg, rfl⟩

private theorem posPartAux_nonneg (μ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)}
    (hf : ∀ t, 0 ≤ f t) : 0 ≤ posPartAux μ f := by
  simpa using le_posPartAux μ (f := f) (g := 0) (fun t => ⟨le_rfl, hf t⟩)

private theorem apply_le_posPartAux (μ : StrongDual ℝ C(K, ℝ)) {f : C(K, ℝ)}
    (hf : ∀ t, 0 ≤ f t) : μ f ≤ posPartAux μ f :=
  le_posPartAux μ (f := f) (g := f) (fun t => ⟨hf t, le_rfl⟩)

private theorem posPartAux_zero (μ : StrongDual ℝ C(K, ℝ)) : posPartAux μ 0 = 0 := by
  refine le_antisymm ?_ (posPartAux_nonneg μ fun _ => le_rfl)
  refine csSup_le (posPartAux_nonempty μ fun _ => le_rfl) ?_
  rintro _ ⟨g, hg, rfl⟩
  have hg0 : g = 0 := by ext t; exact le_antisymm (hg t).2 (hg t).1
  simp [hg0]

private theorem posPartAux_add (μ : StrongDual ℝ C(K, ℝ)) {f₁ f₂ : C(K, ℝ)}
    (hf₁ : ∀ t, 0 ≤ f₁ t) (hf₂ : ∀ t, 0 ≤ f₂ t) :
    posPartAux μ (f₁ + f₂) = posPartAux μ f₁ + posPartAux μ f₂ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (posPartAux_nonempty μ fun t => add_nonneg (hf₁ t) (hf₂ t)) ?_
    rintro _ ⟨g, hg, rfl⟩
    let g₁ : C(K, ℝ) := ⟨fun t => min (g t) (f₁ t), g.continuous.min f₁.continuous⟩
    let g₂ : C(K, ℝ) := g - g₁
    have hg₁ : ∀ t, 0 ≤ g₁ t ∧ g₁ t ≤ f₁ t := fun t =>
      ⟨le_min (hg t).1 (hf₁ t), min_le_right _ _⟩
    have hg₂ : ∀ t, 0 ≤ g₂ t ∧ g₂ t ≤ f₂ t := fun t => by
      change 0 ≤ g t - min (g t) (f₁ t) ∧ g t - min (g t) (f₁ t) ≤ f₂ t
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      rcases le_total (g t) (f₁ t) with h | h
      · rw [min_eq_left h, sub_self]; exact hf₂ t
      · rw [min_eq_right h]
        have hg2 : g t ≤ f₁ t + f₂ t := (hg t).2
        linarith
    have hsum : g = g₁ + g₂ := by ext t; simp [g₂]
    rw [hsum, map_add]
    exact add_le_add (le_posPartAux μ hg₁) (le_posPartAux μ hg₂)
  · have h1 : ∀ a ∈ {a : ℝ | ∃ g : C(K, ℝ), (∀ t, 0 ≤ g t ∧ g t ≤ f₁ t) ∧ a = μ g},
        a ≤ posPartAux μ (f₁ + f₂) - posPartAux μ f₂ := by
      rintro _ ⟨g₁, hg₁, rfl⟩
      have h2 : posPartAux μ f₂ ≤ posPartAux μ (f₁ + f₂) - μ g₁ := by
        refine csSup_le (posPartAux_nonempty μ hf₂) ?_
        rintro _ ⟨g₂, hg₂, rfl⟩
        have h12 : ∀ t, 0 ≤ (g₁ + g₂) t ∧ (g₁ + g₂) t ≤ (f₁ + f₂) t := fun t =>
          ⟨add_nonneg (hg₁ t).1 (hg₂ t).1, add_le_add (hg₁ t).2 (hg₂ t).2⟩
        have := le_posPartAux μ h12
        rw [map_add] at this
        linarith
      linarith
    have hle : posPartAux μ f₁ ≤ posPartAux μ (f₁ + f₂) - posPartAux μ f₂ :=
      csSup_le (posPartAux_nonempty μ hf₁) h1
    linarith

private theorem posPartAux_smul (μ : StrongDual ℝ C(K, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    {f : C(K, ℝ)} (hf : ∀ t, 0 ≤ f t) :
    posPartAux μ (c • f) = c * posPartAux μ f := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [posPartAux_zero]
  · refine le_antisymm ?_ ?_
    · refine csSup_le (posPartAux_nonempty μ fun t => mul_nonneg hcpos.le (hf t)) ?_
      rintro _ ⟨g, hg, rfl⟩
      have hscaled : ∀ t, 0 ≤ (c⁻¹ • g) t ∧ (c⁻¹ • g) t ≤ f t := fun t => by
        change 0 ≤ c⁻¹ * g t ∧ c⁻¹ * g t ≤ f t
        refine ⟨mul_nonneg (inv_nonneg.mpr hcpos.le) (hg t).1, ?_⟩
        rw [inv_mul_le_iff₀ hcpos]
        exact (hg t).2
      have hle := le_posPartAux μ hscaled
      rw [map_smul, smul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hcpos.le
      rwa [mul_inv_cancel_left₀ hcpos.ne'] at hmul
    · rw [← le_div_iff₀' hcpos]
      refine csSup_le (posPartAux_nonempty μ hf) ?_
      rintro _ ⟨g, hg, rfl⟩
      have hscaled : ∀ t, 0 ≤ (c • g) t ∧ (c • g) t ≤ (c • f) t := fun t =>
        ⟨mul_nonneg hcpos.le (hg t).1, mul_le_mul_of_nonneg_left (hg t).2 hcpos.le⟩
      have hle := le_posPartAux μ hscaled
      rw [map_smul, smul_eq_mul] at hle
      exact (le_div_iff₀' hcpos).mpr hle

/-- Positive part `μ⁺ : C_c(K, ℝ) →ₚ[ℝ] ℝ` of a bounded linear functional `μ : C(K, ℝ)*`. -/
private noncomputable def posPartMap (μ : StrongDual ℝ C(K, ℝ)) : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
  let extVal : C(K, ℝ) → ℝ := fun f => posPartAux μ (posCont f) - posPartAux μ (negCont f)
  have hext_eq : ∀ {f a b : C(K, ℝ)}, (∀ t, 0 ≤ a t) → (∀ t, 0 ≤ b t) → f = a - b →
      extVal f = posPartAux μ a - posPartAux μ b := by
    intro f a b ha hb hfab
    have hsum : posCont f + b = a + negCont f := by
      have h1 := posCont_sub_negCont f
      ext t
      have ht1 := congrArg (fun h : C(K, ℝ) => h t) h1
      have ht2 := congrArg (fun h : C(K, ℝ) => h t) hfab
      change posCont f t - negCont f t = f t at ht1
      change f t = a t - b t at ht2
      change posCont f t + b t = a t + negCont f t
      linarith
    have hadd := congrArg (posPartAux μ) hsum
    rw [posPartAux_add μ (posCont_nonneg f) hb, posPartAux_add μ ha (negCont_nonneg f)] at hadd
    dsimp only [extVal]
    linarith
  have hext_nonneg : ∀ {f : C(K, ℝ)}, (∀ t, 0 ≤ f t) → extVal f = posPartAux μ f := by
    intro f hf
    have h := hext_eq (f := f) (a := f) (b := 0) hf (fun _ => le_rfl) (sub_zero f).symm
    rwa [posPartAux_zero, sub_zero] at h
  have hext_add : ∀ f₁ f₂ : C(K, ℝ), extVal (f₁ + f₂) = extVal f₁ + extVal f₂ := by
    intro f₁ f₂
    have hf : f₁ + f₂ = (posCont f₁ + posCont f₂) - (negCont f₁ + negCont f₂) := by
      have h1 := posCont_sub_negCont f₁
      have h2 := posCont_sub_negCont f₂
      ext t
      have ht1 := congrArg (fun h : C(K, ℝ) => h t) h1
      have ht2 := congrArg (fun h : C(K, ℝ) => h t) h2
      change posCont f₁ t - negCont f₁ t = f₁ t at ht1
      change posCont f₂ t - negCont f₂ t = f₂ t at ht2
      change f₁ t + f₂ t = (posCont f₁ t + posCont f₂ t) - (negCont f₁ t + negCont f₂ t)
      linarith
    rw [hext_eq (fun t => add_nonneg (posCont_nonneg f₁ t) (posCont_nonneg f₂ t))
      (fun t => add_nonneg (negCont_nonneg f₁ t) (negCont_nonneg f₂ t)) hf,
      posPartAux_add μ (posCont_nonneg f₁) (posCont_nonneg f₂),
      posPartAux_add μ (negCont_nonneg f₁) (negCont_nonneg f₂)]
    dsimp only [extVal]
    ring
  have hext_smul : ∀ (c : ℝ) (f : C(K, ℝ)), extVal (c • f) = c * extVal f := by
    intro c f
    by_cases hc : 0 ≤ c
    · have hf : c • f = c • posCont f - c • negCont f := by
        rw [← smul_sub, posCont_sub_negCont]
      rw [hext_eq (fun t => mul_nonneg hc (posCont_nonneg f t))
        (fun t => mul_nonneg hc (negCont_nonneg f t)) hf,
        posPartAux_smul μ hc (posCont_nonneg f), posPartAux_smul μ hc (negCont_nonneg f)]
      dsimp only [extVal]
      ring
    · push Not at hc
      have hnc : 0 ≤ -c := by linarith
      have hf : c • f = (-c) • negCont f - (-c) • posCont f := by
        ext t
        have ht := congrArg (fun h : C(K, ℝ) => h t) (posCont_sub_negCont f)
        change posCont f t - negCont f t = f t at ht
        change c * f t = (-c) * negCont f t - (-c) * posCont f t
        rw [← ht]; ring
      rw [hext_eq (fun t => mul_nonneg hnc (negCont_nonneg f t))
        (fun t => mul_nonneg hnc (posCont_nonneg f t)) hf,
        posPartAux_smul μ hnc (negCont_nonneg f), posPartAux_smul μ hnc (posCont_nonneg f)]
      dsimp only [extVal]
      ring
  { toFun := fun f => extVal f.toContinuousMap
    map_add' := fun f g => hext_add f.toContinuousMap g.toContinuousMap
    map_smul' := fun c f => hext_smul c f.toContinuousMap
    monotone' := fun f g hfg => by
      have hdiff : g.toContinuousMap = f.toContinuousMap + (g - f).toContinuousMap := by
        ext t; simp
      have hsub_nn : ∀ t, 0 ≤ (g - f).toContinuousMap t := fun t => sub_nonneg.mpr (hfg t)
      dsimp only
      rw [hdiff, hext_add, hext_nonneg hsub_nn]
      linarith [posPartAux_nonneg μ hsub_nn] }

/-- Negative part `μ⁻ = μ⁺ - μ : C_c(K, ℝ) →ₚ[ℝ] ℝ`. -/
private noncomputable def negPartMap (μ : StrongDual ℝ C(K, ℝ)) : C_c(K, ℝ) →ₚ[ℝ] ℝ where
  toFun f := posPartMap μ f - μ f.toContinuousMap
  map_add' f g := by
    have h1 := map_add (posPartMap μ) f g
    have h2 : (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl
    rw [h1, h2, map_add]
    ring
  map_smul' c f := by
    have h1 := map_smul (posPartMap μ) c f
    have h2 : (c • f).toContinuousMap = c • f.toContinuousMap := rfl
    rw [h1, h2, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
    ring
  monotone' f g hfg := by
    have hsub_nn : ∀ t, 0 ≤ (g - f).toContinuousMap t := fun t => sub_nonneg.mpr (hfg t)
    have hpos_ge : μ (g - f).toContinuousMap ≤ posPartMap μ (g - f) := by
      have h1 : posPartMap μ (g - f) = posPartAux μ (posCont (g - f).toContinuousMap) -
          posPartAux μ (negCont (g - f).toContinuousMap) := rfl
      have hpc : posCont (g - f).toContinuousMap = (g - f).toContinuousMap := by
        ext t; exact max_eq_left (hsub_nn t)
      have hnc : negCont (g - f).toContinuousMap = 0 := by
        ext t; exact max_eq_right (by linarith [hsub_nn t])
      rw [h1, hpc, hnc, posPartAux_zero, sub_zero]
      exact apply_le_posPartAux μ hsub_nn
    have hdiff1 : posPartMap μ (g - f) = posPartMap μ g - posPartMap μ f := by
      have hadd := map_add (posPartMap μ) f (g - f)
      rw [add_sub_cancel] at hadd
      linarith
    have hdiff2 : μ (g - f).toContinuousMap = μ g.toContinuousMap - μ f.toContinuousMap := by
      have h : (g - f).toContinuousMap = g.toContinuousMap - f.toContinuousMap := rfl
      rw [h, map_sub]
    linarith

variable [T2Space K]

/-- Scalar Riesz–Markov–Kakutani atomic representation on a countable compact Hausdorff space `K`. -/
private theorem scalarFunctional_eq_tsum [Countable K] (μ : StrongDual ℝ C(K, ℝ)) :
    ∃ c : K → ℝ, Summable (fun t : K => |c t|) ∧
      ∀ f : C(K, ℝ), μ f = ∑' t : K, c t * f t := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let ν₁ : MeasureTheory.Measure K := RealRMK.rieszMeasure (posPartMap μ)
  let ν₂ : MeasureTheory.Measure K := RealRMK.rieszMeasure (negPartMap μ)
  have : MeasureTheory.IsFiniteMeasure ν₁ := inferInstance
  have : MeasureTheory.IsFiniteMeasure ν₂ := inferInstance
  have h1_summ : Summable (fun t : K => ν₁.real {t}) := by
    have hlt : ∑' t : K, ν₁ {t} ≠ ⊤ := by
      have hEq : (∑' t : K, ν₁ {t}) = ν₁ Set.univ := by
        have hsum := MeasureTheory.measure_iUnion (μ := ν₁)
          (f := fun t : K => ({t} : Set K))
          (fun a b hab => Set.disjoint_singleton.mpr hab)
          (fun a => MeasurableSet.singleton a)
        have huniv : (⋃ t : K, ({t} : Set K)) = Set.univ := by ext x; simp
        rw [huniv] at hsum
        exact hsum.symm
      rw [hEq]
      exact MeasureTheory.measure_ne_top ν₁ Set.univ
    exact ENNReal.summable_toReal hlt
  have h2_summ : Summable (fun t : K => ν₂.real {t}) := by
    have hlt : ∑' t : K, ν₂ {t} ≠ ⊤ := by
      have hEq : (∑' t : K, ν₂ {t}) = ν₂ Set.univ := by
        have hsum := MeasureTheory.measure_iUnion (μ := ν₂)
          (f := fun t : K => ({t} : Set K))
          (fun a b hab => Set.disjoint_singleton.mpr hab)
          (fun a => MeasurableSet.singleton a)
        have huniv : (⋃ t : K, ({t} : Set K)) = Set.univ := by ext x; simp
        rw [huniv] at hsum
        exact hsum.symm
      rw [hEq]
      exact MeasureTheory.measure_ne_top ν₂ Set.univ
    exact ENNReal.summable_toReal hlt
  let c : K → ℝ := fun t => ν₁.real {t} - ν₂.real {t}
  have hc_summ : Summable (fun t : K => |c t|) := by
    refine (h1_summ.add h2_summ).of_nonneg_of_le (fun t => abs_nonneg _) fun t => ?_
    dsimp only [c]
    calc |ν₁.real {t} - ν₂.real {t}|
        ≤ |ν₁.real {t}| + |ν₂.real {t}| := abs_sub _ _
      _ = ν₁.real {t} + ν₂.real {t} := by
          rw [abs_of_nonneg MeasureTheory.measureReal_nonneg,
            abs_of_nonneg MeasureTheory.measureReal_nonneg]
  refine ⟨c, hc_summ, fun f => ?_⟩
  let fc : C_c(K, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
  have hdiff : μ f = posPartMap μ fc - negPartMap μ fc := by
    change μ f = posPartMap μ fc - (posPartMap μ fc - μ f)
    ring
  rw [hdiff, ← RealRMK.integral_rieszMeasure (posPartMap μ) fc,
    ← RealRMK.integral_rieszMeasure (negPartMap μ) fc]
  have hf1 : MeasureTheory.Integrable (fun t : K => f t) ν₁ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hf2 : MeasureTheory.Integrable (fun t : K => f t) ν₂ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  change (∫ t, f t ∂ν₁) - (∫ t, f t ∂ν₂) = ∑' t : K, c t * f t
  rw [MeasureTheory.integral_countable hf1, MeasureTheory.integral_countable hf2]
  have hs1 : Summable (fun t : K => ν₁.real {t} * f t) := by
    refine Summable.of_norm ?_
    refine (h1_summ.mul_right ‖f‖).of_nonneg_of_le (fun t => norm_nonneg _) fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg MeasureTheory.measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm f t)
      MeasureTheory.measureReal_nonneg
  have hs2 : Summable (fun t : K => ν₂.real {t} * f t) := by
    refine Summable.of_norm ?_
    refine (h2_summ.mul_right ‖f‖).of_nonneg_of_le (fun t => norm_nonneg _) fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg MeasureTheory.measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (by rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm f t)
      MeasureTheory.measureReal_nonneg
  simp only [smul_eq_mul]
  rw [← hs1.tsum_sub hs2]
  refine tsum_congr fun t => ?_
  dsimp only [c]
  ring

/-- Isometric dual `C(K, ℓ₂ᵈ)* ≃ₗᵢ ℓ₁(K, ℓ₂ᵈ)` for every countable compact Hausdorff space `K`. -/
noncomputable def countableCompactDualEquivEll1 [Countable K] {d : ℕ} :
    StrongDual ℝ C(K, EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] lp (fun _ : K => EuclideanSpace ℝ (Fin d)) 1 :=
  (LinearIsometryEquiv.ofSurjective (ell1ToContinuousMapDual (K := K) (d := d))
    (by
      intro Λ
      let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k => EuclideanSpace.single k (1 : ℝ)
      have hcoord : ∀ k : Fin d, ∃ c : K → ℝ, Summable (fun t : K => |c t|) ∧
          ∀ f : C(K, ℝ), Λ ⟨fun t => f t • e k, f.continuous.smul continuous_const⟩ =
            ∑' t : K, c t * f t := by
        intro k
        let μk : StrongDual ℝ C(K, ℝ) :=
          LinearMap.mkContinuous
            { toFun := fun f => Λ ⟨fun t => f t • e k, f.continuous.smul continuous_const⟩
              map_add' := fun f g => by
                have h : (⟨fun t => (f + g) t • e k, (f + g).continuous.smul continuous_const⟩ :
                    C(K, EuclideanSpace ℝ (Fin d))) =
                    ⟨fun t => f t • e k, f.continuous.smul continuous_const⟩ +
                    ⟨fun t => g t • e k, g.continuous.smul continuous_const⟩ := by
                  apply ContinuousMap.ext; intro t; exact add_smul (f t) (g t) (e k)
                rw [h, map_add]
              map_smul' := fun r f => by
                have h : (⟨fun t => (r • f) t • e k, (r • f).continuous.smul continuous_const⟩ :
                    C(K, EuclideanSpace ℝ (Fin d))) =
                    r • ⟨fun t => f t • e k, f.continuous.smul continuous_const⟩ := by
                  apply ContinuousMap.ext; intro t; exact mul_smul r (f t) (e k)
                rw [h, map_smul, RingHom.id_apply] }
            ‖Λ‖
            (fun f => by
              have hfn : ‖(⟨fun t => f t • e k, f.continuous.smul continuous_const⟩ :
                  C(K, EuclideanSpace ℝ (Fin d)))‖ ≤ ‖f‖ := by
                refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t => ?_
                change ‖f t • e k‖ ≤ ‖f‖
                rw [norm_smul, Real.norm_eq_abs, show ‖e k‖ = 1 by simp [e, PiLp.norm_single],
                  mul_one]
                exact ContinuousMap.norm_coe_le_norm f t
              exact (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hfn (norm_nonneg Λ)))
        exact scalarFunctional_eq_tsum μk
      choose c hc_summ hc_eq using hcoord
      let φfun : K → EuclideanSpace ℝ (Fin d) := fun t => ∑ k : Fin d, c k t • e k
      have hφ_mem : Memℓp φfun 1 := by
        rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one]
        have hsum_fin : Summable (fun t : K => ∑ k : Fin d, |c k t|) :=
          summable_sum fun k _ => hc_summ k
        refine hsum_fin.of_nonneg_of_le (fun t => norm_nonneg _) fun t => ?_
        calc ‖∑ k : Fin d, c k t • e k‖
            ≤ ∑ k : Fin d, ‖c k t • e k‖ := norm_sum_le _ _
          _ = ∑ k : Fin d, |c k t| := Finset.sum_congr rfl fun k _ => by
              rw [norm_smul, Real.norm_eq_abs,
                show ‖e k‖ = 1 by simp [e, PiLp.norm_single], mul_one]
      let φ : lp (fun _ : K => EuclideanSpace ℝ (Fin d)) 1 := ⟨φfun, hφ_mem⟩
      refine ⟨φ, ?_⟩
      ext x
      have hx_decomp : x = ∑ k : Fin d,
          (⟨fun t => (x t).ofLp k • e k,
            ((EuclideanSpace.proj k).continuous.comp x.continuous).smul continuous_const⟩ :
            C(K, EuclideanSpace ℝ (Fin d))) := by
        apply ContinuousMap.ext; intro t
        have hstep : (∑ k : Fin d,
            (⟨fun t => (x t).ofLp k • e k,
              ((EuclideanSpace.proj k).continuous.comp x.continuous).smul continuous_const⟩ :
              C(K, EuclideanSpace ℝ (Fin d)))) t = ∑ k : Fin d, (x t).ofLp k • e k := by
          rw [ContinuousMap.coe_sum, Finset.sum_apply]
          rfl
        rw [hstep]
        ext i
        simp [e, Pi.single_apply]
      have hΛx : Λ x = ∑ k : Fin d, ∑' t : K, c k t * (x t).ofLp k := by
        conv_lhs => rw [hx_decomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact hc_eq k ⟨fun t => (x t).ofLp k, (EuclideanSpace.proj k).continuous.comp x.continuous⟩
      have hsk : ∀ k : Fin d, Summable (fun t : K => c k t * (x t).ofLp k) := by
        intro k
        refine Summable.of_norm ?_
        refine ((hc_summ k).mul_right ‖x‖).of_nonneg_of_le (fun t => norm_nonneg _) fun t => ?_
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hcoord_le : |(x t).ofLp k| ≤ ‖x t‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x t) k
        exact hcoord_le.trans (ContinuousMap.norm_coe_le_norm x t)
      rw [hΛx, ← Summable.tsum_finsetSum (fun k _ => hsk k)]
      change ∑' t : K, inner ℝ (φfun t) (x t) = ∑' t : K, ∑ k : Fin d, c k t * (x t).ofLp k
      refine tsum_congr fun t => ?_
      dsimp only [φfun]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left]
      have hk : inner ℝ (e k) (x t) = (x t).ofLp k := by
        simp [e, EuclideanSpace.inner_single_left]
      rw [hk])).symm

end CountableCompactDual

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
        secondNumericalIndex (StrongDual ℝ C(K, EuclideanSpace ℝ (Fin d))) := by
  let e : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] lp (fun _ : K => EuclideanSpace ℝ (Fin d)) 1 := countableCompactDualEquivEll1
  have hX : secondNumericalIndex C(K, EuclideanSpace ℝ (Fin d)) = 1 / 2 :=
    (secondNumericalIndex_continuousMap_countable_eq_half (K := K) hd).1
  have hDual : 1 / Real.sqrt 2 ≤ secondNumericalIndex (StrongDual ℝ C(K, EuclideanSpace ℝ (Fin d))) := by
    rw [secondNumericalIndex_congr e]
    exact secondNumericalIndex_ell1_ge_inv_sqrt_two (Γ := K) hd
  exact ⟨⟨e⟩, hX, hDual, by linarith [half_lt_inv_sqrt_two]⟩

end SecondNumericalIndexCKL2AndItsDual
