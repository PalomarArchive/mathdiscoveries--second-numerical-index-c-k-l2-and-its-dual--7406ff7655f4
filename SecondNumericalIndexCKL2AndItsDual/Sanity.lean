/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexCKL2AndItsDual
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Kernel Sanity & Calibration Tests (`SecondNumericalIndexCKL2AndItsDual.Sanity`)

Provides:
- 11 hypothesis-satisfiability witnesses for all 11 quantified compared theorems in
  `Challenge.lean` (`klmm_problem_9_4_negative` is ground with 0 hypotheses);
- Affirmative and negative calibration tests for all 9 definitions in `Challenge.lean`
  (`IsNormingPair`, `numericalRadius`, `quotientNorm`, `secondNumericalIndex`, `dualOp`,
  `IsSkewAdjoint`, `c0Subspace`, `IsVanishingSeq`, `IsConvergentSeq`).
-/

@[expose] public section

namespace SecondNumericalIndexCKL2AndItsDual

/-! ## Hypothesis-satisfiability witnesses -/

theorem secondNumericalIndex_continuousMap_ge_half_nonvacuous :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Nonempty K) (d : ℕ) (_ : 2 ≤ d), True :=
  ⟨OnePoint ℕ, inferInstance, inferInstance, inferInstance, inferInstance, 2, le_rfl, trivial⟩

theorem continuousMap_skew_projection_nonvacuous :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Nonempty K) (d : ℕ) (_ : 2 ≤ d), True :=
  secondNumericalIndex_continuousMap_ge_half_nonvacuous

theorem secondNumericalIndex_continuousMap_eq_half_nonvacuous :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (t₀ : K) (_ : ¬ IsOpen ({t₀} : Set K)) (_ : IsGδ ({t₀} : Set K))
      (d : ℕ) (_ : 2 ≤ d), True := by
  refine ⟨OnePoint ℕ, inferInstance, inferInstance, inferInstance, OnePoint.infty, ?_, ?_,
    2, le_rfl, trivial⟩
  · intro hopen
    have htend : Filter.Tendsto (fun n : ℕ => (n : OnePoint ℕ)) Filter.atTop
        (nhds OnePoint.infty) :=
      (OnePoint.continuous_iff_from_nat (id : OnePoint ℕ → OnePoint ℕ)).mp continuous_id
    obtain ⟨n, hn⟩ := (htend.eventually (hopen.mem_nhds rfl)).exists
    exact OnePoint.coe_ne_infty n hn
  · have hset : ({OnePoint.infty} : Set (OnePoint ℕ)) =
        ⋂ n : ℕ, ({(n : OnePoint ℕ)} : Set (OnePoint ℕ))ᶜ := by
      ext x
      induction x using OnePoint.rec with
      | infty =>
        simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff, true_iff]
        intro n h
        exact OnePoint.coe_ne_infty n h.symm
      | coe m =>
        simp only [Set.mem_singleton_iff, OnePoint.coe_ne_infty, false_iff,
          Set.mem_iInter, Set.mem_compl_iff, not_forall, not_not]
        exact ⟨m, rfl⟩
    rw [hset]
    exact IsGδ.iInter_of_isOpen fun n => isClosed_singleton.isOpen_compl

theorem secondNumericalIndex_continuousMap_metrizable_eq_half_nonvacuous :
    ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K) (_ : Infinite K)
      (d : ℕ) (_ : 2 ≤ d), True := by
  have : Infinite (Set.Icc (0 : ℝ) 1) := by
    refine Infinite.of_injective (fun n : ℕ =>
        (⟨(n + 1 : ℝ)⁻¹, by positivity,
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩ :
          Set.Icc (0 : ℝ) 1)) ?_
    intro m n h
    have h1 := congrArg Subtype.val h
    have h2 : (m + 1 : ℝ) = (n + 1 : ℝ) := inv_injective h1
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  exact ⟨Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance, 2, le_rfl, trivial⟩

theorem secondNumericalIndex_continuousMap_countable_eq_half_nonvacuous :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Countable K) (_ : Infinite K) (d : ℕ) (_ : 2 ≤ d), True :=
  ⟨OnePoint ℕ, inferInstance, inferInstance, inferInstance,
    inferInstanceAs (Countable (Option ℕ)), inferInstanceAs (Infinite (Option ℕ)),
    2, le_rfl, trivial⟩

theorem secondNumericalIndex_ell1_ge_inv_sqrt_two_nonvacuous :
    ∃ (Γ : Type) (_ : Nonempty Γ) (d : ℕ) (_ : 2 ≤ d), True :=
  ⟨ℕ, inferInstance, 2, le_rfl, trivial⟩

theorem ell1_skew_characterization_nonvacuous :
    ∃ (Γ : Type) (_ : Nonempty Γ) (d : ℕ) (_ : 2 ≤ d), True :=
  secondNumericalIndex_ell1_ge_inv_sqrt_two_nonvacuous

theorem numericalRadius_dualOp_nonvacuous :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : X →L[ℝ] X), True :=
  ⟨ℝ, inferInstance, inferInstance, ContinuousLinearMap.id ℝ ℝ, trivial⟩

theorem klmm_problem_9_4_countable_compact_nonvacuous :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Countable K) (_ : Infinite K) (d : ℕ) (_ : 2 ≤ d), True :=
  secondNumericalIndex_continuousMap_countable_eq_half_nonvacuous

theorem secondNumericalIndex_c0_contrast_nonvacuous :
    ∃ (d : ℕ) (_ : 2 ≤ d), True :=
  ⟨2, le_rfl, trivial⟩

theorem no_bounded_projection_ellInf_to_c0_and_c_nonvacuous :
    ∃ (d : ℕ) (_ : 2 ≤ d), True :=
  ⟨2, le_rfl, trivial⟩

/-! ## Affirmative and negative calibration tests for all 9 Spec definitions -/

theorem sanity_IsNormingPair_pos :
    IsNormingPair (1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) :=
  ⟨norm_one, ContinuousLinearMap.norm_id, rfl⟩

theorem sanity_IsNormingPair_neg :
    ¬ IsNormingPair (-1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) := by
  intro h
  have h1 : (-1 : ℝ) = 1 := h.2.2
  norm_num at h1

theorem sanity_numericalRadius_pos :
    numericalRadius (ContinuousLinearMap.id ℝ ℝ) = 1 := by
  refine le_antisymm ?_ ?_
  · calc numericalRadius (ContinuousLinearMap.id ℝ ℝ) ≤ ‖ContinuousLinearMap.id ℝ ℝ‖ :=
          numericalRadius_le_norm _
      _ = 1 := ContinuousLinearMap.norm_id
  · simpa using le_numericalRadius (ContinuousLinearMap.id ℝ ℝ) sanity_IsNormingPair_pos

theorem sanity_numericalRadius_neg :
    numericalRadius (ContinuousLinearMap.id ℝ ℝ) ≠ 0 := by
  rw [sanity_numericalRadius_pos]
  norm_num

theorem sanity_quotientNorm_pos :
    quotientNorm (ContinuousLinearMap.id ℝ ℝ) = 1 :=
  quotientNorm_id

theorem sanity_quotientNorm_neg :
    quotientNorm (ContinuousLinearMap.id ℝ ℝ) ≠ 0 := by
  rw [sanity_quotientNorm_pos]
  norm_num

theorem sanity_secondNumericalIndex_pos :
    secondNumericalIndex ℝ = 1 := by
  refine le_antisymm ?_ ?_
  · have h := secondNumericalIndex_le (T := ContinuousLinearMap.id ℝ ℝ) quotientNorm_id
    rwa [sanity_numericalRadius_pos] at h
  · refine le_secondNumericalIndex fun T => ?_
    rw [one_mul]
    have hnorm : ‖T‖ = |T 1| := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_
        have hx : T x = x * T 1 := by
          have e := T.map_smul x 1
          simp only [smul_eq_mul, mul_one] at e
          exact e
        rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
      · have h1 := T.le_opNorm (1 : ℝ)
        simpa [Real.norm_eq_abs] using h1
    have hv : |T 1| ≤ numericalRadius T := by
      simpa using le_numericalRadius T sanity_IsNormingPair_pos
    exact (quotientNorm_le_norm T).trans (hnorm.le.trans hv)

theorem sanity_secondNumericalIndex_neg :
    secondNumericalIndex ℝ ≠ 1 / 2 := by
  rw [sanity_secondNumericalIndex_pos]
  norm_num

theorem sanity_dualOp_pos :
    dualOp (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = 1 := rfl

theorem sanity_dualOp_neg :
    dualOp ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) ≠ 1 := by
  simp only [dualOp_apply, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, mul_one]
  norm_num

theorem sanity_IsSkewAdjoint_pos :
    IsSkewAdjoint (quarterTurn (d := 2) le_rfl) :=
  isSkewAdjoint_quarterTurn le_rfl

theorem sanity_IsSkewAdjoint_neg :
    ¬ IsSkewAdjoint (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have h0 := h (stdE0 (d := 2) le_rfl) (stdE0 (d := 2) le_rfl)
  simp only [ContinuousLinearMap.id_apply, inner_stdE0_stdE0] at h0
  norm_num at h0

theorem sanity_c0Subspace_pos :
    onePointSpike 0 (stdE0 (d := 2) le_rfl) ∈ c0Subspace 2 :=
  onePointSpike_apply_infty 0 (stdE0 (d := 2) le_rfl)

theorem sanity_c0Subspace_neg :
    ¬ (onePointConst (stdE0 (d := 2) le_rfl) ∈ c0Subspace 2) := by
  intro h
  change stdE0 (d := 2) le_rfl = 0 at h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖) h
  rw [norm_stdE0, norm_zero] at h1
  norm_num at h1

theorem sanity_IsVanishingSeq_pos :
    IsVanishingSeq (0 : lp (fun _ : ℕ => ℝ) ⊤) := by
  change Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0)
  exact tendsto_const_nhds

theorem sanity_IsVanishingSeq_neg :
    ¬ IsVanishingSeq (⟨fun _ : ℕ => (1 : ℝ), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩ :
        lp (fun _ : ℕ => ℝ) ⊤) := by
  intro h
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at h1

theorem sanity_IsConvergentSeq_pos :
    IsConvergentSeq (0 : lp (fun _ : OnePoint ℕ => ℝ) ⊤) := by
  change Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0)
  exact tendsto_const_nhds

theorem sanity_IsConvergentSeq_neg :
    ¬ IsConvergentSeq (⟨fun t : OnePoint ℕ => OnePoint.elim t (0 : ℝ) (fun _ => 1),
        memℓp_infty ⟨1, by
          rintro _ ⟨t, rfl⟩
          induction t using OnePoint.rec <;> simp⟩⟩ :
        lp (fun _ : OnePoint ℕ => ℝ) ⊤) := by
  intro h
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at h1

end SecondNumericalIndexCKL2AndItsDual
