/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexCKL2AndItsDual.ContinuousMapLower
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Headline Theorem 1(2): Sharpness `n'(C(K, ℓ₂ᵈ)) = n'(C(K, ℂ)_ℝ) = 1/2` at a Non-Isolated `G_δ` Point

Proves:
- Existence of a continuous separator `p : C(K, ℝ)` with `0 ≤ p ≤ 1` and `p⁻¹({0}) = {t₀}`;
- Converging sequence `t_n → t₀` (`t_n ≠ t₀`) with `p(t_{n+1}) < p(t_n) / 2` and a continuous
  alternating coefficient `a : K → ℝ` on `K \ {t₀}` with `|a| ≤ 1` and `a(t_n) = (-1)^n`
  via disjoint locally finite tent functions;
- Extremal operator `(T x) t = a(t) J(x(t) - x(t₀))` (`t ≠ t₀`), `(T x) t₀ = 0`, satisfying
  `v(T) = 1` and `‖T + Z(X)‖ = ‖T‖ = 2`;
- Isometric equivalence `C(K, ℓ₂²) ≃ₗᵢ[ℝ] C(K, ℂ)`;
- Headline Theorem 1(2) and its infinite compact metrizable and countably infinite compact
  Hausdorff corollaries.
-/

@[expose] public section

namespace SecondNumericalIndexCKL2AndItsDual

section PartialQuarterTurn


/-- First standard basis vector `e₀ ∈ ℓ₂ᵈ` for `2 ≤ d`. -/
noncomputable def stdE0 {d : ℕ} (hd : 2 ≤ d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)

/-- Second standard basis vector `e₁ ∈ ℓ₂ᵈ` for `2 ≤ d`. -/
noncomputable def stdE1 {d : ℕ} (hd : 2 ≤ d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)

theorem norm_stdE0 {d : ℕ} (hd : 2 ≤ d) : ‖stdE0 hd‖ = 1 := by
  simp [stdE0, PiLp.norm_single]

theorem norm_stdE1 {d : ℕ} (hd : 2 ≤ d) : ‖stdE1 hd‖ = 1 := by
  simp [stdE1, PiLp.norm_single]

theorem inner_stdE0_stdE0 {d : ℕ} (hd : 2 ≤ d) : inner ℝ (stdE0 hd) (stdE0 hd) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_stdE0, one_pow]

theorem inner_stdE1_stdE1 {d : ℕ} (hd : 2 ≤ d) : inner ℝ (stdE1 hd) (stdE1 hd) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_stdE1, one_pow]

theorem inner_stdE0_stdE1 {d : ℕ} (hd : 2 ≤ d) : inner ℝ (stdE0 hd) (stdE1 hd) = 0 := by
  simp [stdE0, stdE1, EuclideanSpace.inner_single_left]

theorem inner_stdE1_stdE0 {d : ℕ} (hd : 2 ≤ d) : inner ℝ (stdE1 hd) (stdE0 hd) = 0 := by
  rw [real_inner_comm, inner_stdE0_stdE1]

/-- Skew-symmetric partial quarter-turn `J v = ⟪e₀, v⟫ e₁ - ⟪e₁, v⟫ e₀` on `ℓ₂ᵈ` (`d ≥ 2`). -/
noncomputable def quarterTurn {d : ℕ} (hd : 2 ≤ d) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun v => inner ℝ (stdE0 hd) v • stdE1 hd - inner ℝ (stdE1 hd) v • stdE0 hd
      map_add' := fun u v => by
        simp only [inner_add_right, add_smul]
        abel
      map_smul' := fun c v => by
        simp only [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul] }
    1
    (fun v => by
      rw [one_mul]
      have hsq : ‖inner ℝ (stdE0 hd) v • stdE1 hd - inner ℝ (stdE1 hd) v • stdE0 hd‖ ^ 2 ≤
          ‖v‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, inner_stdE1_stdE0,
          mul_zero, mul_zero, mul_zero, sub_zero, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, norm_stdE0, norm_stdE1, mul_one, mul_one,
          sq_abs, sq_abs]
        have h0 : inner ℝ (stdE0 hd) v = v.ofLp ⟨0, by omega⟩ := by
          simp [stdE0, EuclideanSpace.inner_single_left]
        have h1 : inner ℝ (stdE1 hd) v = v.ofLp ⟨1, by omega⟩ := by
          simp [stdE1, EuclideanSpace.inner_single_left]
        rw [h0, h1, EuclideanSpace.norm_sq_eq]
        have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
          intro h; exact absurd (congrArg Fin.val h) (by norm_num)
        have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => sq_nonneg (‖v.ofLp i‖))
        rw [Finset.sum_pair hne] at hsum
        simpa [Real.norm_eq_abs, sq_abs] using hsum
      change ‖inner ℝ (stdE0 hd) v • stdE1 hd - inner ℝ (stdE1 hd) v • stdE0 hd‖ ≤ ‖v‖
      nlinarith [norm_nonneg (inner ℝ (stdE0 hd) v • stdE1 hd - inner ℝ (stdE1 hd) v • stdE0 hd),
        norm_nonneg v])

theorem quarterTurn_apply {d : ℕ} (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    quarterTurn hd v = inner ℝ (stdE0 hd) v • stdE1 hd - inner ℝ (stdE1 hd) v • stdE0 hd := rfl

theorem norm_quarterTurn_apply_le {d : ℕ} (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖quarterTurn hd v‖ ≤ ‖v‖ := by
  have h : ‖quarterTurn hd‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖quarterTurn hd v‖ ≤ ‖quarterTurn hd‖ * ‖v‖ := (quarterTurn hd).le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg v)
    _ = ‖v‖ := one_mul _

theorem isSkewAdjoint_quarterTurn {d : ℕ} (hd : 2 ≤ d) : IsSkewAdjoint (quarterTurn hd) := by
  intro u v
  simp only [quarterTurn_apply, inner_sub_right, inner_sub_left, real_inner_smul_right,
    real_inner_smul_left]
  rw [real_inner_comm u (stdE1 hd), real_inner_comm u (stdE0 hd)]
  ring

theorem quarterTurn_stdE0 {d : ℕ} (hd : 2 ≤ d) : quarterTurn hd (stdE0 hd) = stdE1 hd := by
  rw [quarterTurn_apply, inner_stdE0_stdE0, inner_stdE1_stdE0, one_smul, zero_smul, sub_zero]

theorem quarterTurn_stdE1 {d : ℕ} (hd : 2 ≤ d) : quarterTurn hd (stdE1 hd) = -stdE0 hd := by
  rw [quarterTurn_apply, inner_stdE0_stdE1, inner_stdE1_stdE1, zero_smul, one_smul, zero_sub]

end PartialQuarterTurn

section ComplexIsometry

/-- Linear isometric equivalence `ℓ₂² ≃ₗᵢ[ℝ] ℂ`. -/
noncomputable def euc2EquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun v := ⟨v.ofLp 0, v.ofLp 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' u v := by apply Complex.ext <;> simp
  map_smul' c v := by apply Complex.ext <;> simp
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv z := by
    apply Complex.ext <;> rfl
  norm_map' v := by
    have hsq : ‖(⟨v.ofLp 0, v.ofLp 1⟩ : ℂ)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, pow_two]
    change ‖(⟨v.ofLp 0, v.ofLp 1⟩ : ℂ)‖ = ‖v‖
    nlinarith [norm_nonneg (⟨v.ofLp 0, v.ofLp 1⟩ : ℂ), norm_nonneg v]

/-- Induced linear isometric equivalence `C(K, ℓ₂²) ≃ₗᵢ[ℝ] C(K, ℂ)`. -/
noncomputable def continuousMapEuc2EquivComplex (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    C(K, EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] C(K, ℂ) where
  toFun f := ⟨fun t => euc2EquivComplex (f t), euc2EquivComplex.continuous.comp f.continuous⟩
  invFun g := ⟨fun t => euc2EquivComplex.symm (g t),
    euc2EquivComplex.symm.continuous.comp g.continuous⟩
  map_add' f₁ f₂ := by apply ContinuousMap.ext; intro t; exact map_add euc2EquivComplex (f₁ t) (f₂ t)
  map_smul' c f := by apply ContinuousMap.ext; intro t; exact map_smul euc2EquivComplex c (f t)
  left_inv f := by apply ContinuousMap.ext; intro t; exact euc2EquivComplex.symm_apply_apply (f t)
  right_inv g := by apply ContinuousMap.ext; intro t; exact euc2EquivComplex.apply_symm_apply (g t)
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t => ?_
      change ‖euc2EquivComplex (f t)‖ ≤ ‖f‖
      rw [euc2EquivComplex.norm_map]
      exact ContinuousMap.norm_coe_le_norm f t
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
      rw [← euc2EquivComplex.norm_map (f t)]
      exact ContinuousMap.norm_coe_le_norm
        (⟨fun s => euc2EquivComplex (f s), euc2EquivComplex.continuous.comp f.continuous⟩ : C(K, ℂ)) t

end ComplexIsometry

section SharpConstruction

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- Continuous separator `p : C(K, ℝ)` with `0 ≤ p ≤ 1` and `p t = 0 ↔ t = t₀` for a `G_δ`
point `t₀` in a compact Hausdorff space `K`. -/
private theorem exists_gdelta_separator {t₀ : K} (hg : IsGδ ({t₀} : Set K)) :
    ∃ p : C(K, ℝ), (∀ t, 0 ≤ p t ∧ p t ≤ 1) ∧ ∀ t, p t = 0 ↔ t = t₀ := by
  rw [isGδ_iff_eq_iInter_nat] at hg
  obtain ⟨W, hWopen, hWinter⟩ := hg
  have hpick : ∀ n : ℕ, ∃ pₙ : C(K, ℝ),
      pₙ t₀ = 0 ∧ (∀ t, t ∉ W n → pₙ t = 1) ∧ ∀ t, 0 ≤ pₙ t ∧ pₙ t ≤ 1 := by
    intro n
    have ht₀W : t₀ ∈ W n := by
      have : t₀ ∈ ⋂ k, W k := by rw [← hWinter]; exact Set.mem_singleton t₀
      exact Set.mem_iInter.mp this n
    have hdisj : Disjoint ({t₀} : Set K) (W n)ᶜ := by
      rw [Set.disjoint_singleton_left]
      exact fun h => h ht₀W
    obtain ⟨f, hf0, hf1, hfIcc⟩ :=
      exists_continuous_zero_one_of_isClosed isClosed_singleton (hWopen n).isClosed_compl hdisj
    exact ⟨f, hf0 (Set.mem_singleton t₀), fun t ht => hf1 ht, fun t => ⟨(hfIcc t).1, (hfIcc t).2⟩⟩
  choose pₙ hpₙ0 hpₙ1 hpₙ01 using hpick
  have hgeom : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1))) := by
    have h := summable_geometric_two
    exact (summable_nat_add_iff 1).mpr h
  have hcont : Continuous (fun t : K => ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * pₙ n t) := by
    refine continuous_tsum (fun n => continuous_const.mul (pₙ n).continuous) hgeom fun n t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hpₙ01 n t).1]
    exact mul_le_of_le_one_right (by positivity) (hpₙ01 n t).2
  refine ⟨⟨fun t => ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * pₙ n t, hcont⟩, fun t => ?_, fun t => ?_⟩
  · have hsumm : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * pₙ n t) :=
      hgeom.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hpₙ01 n t).1)
        (fun n => mul_le_of_le_one_right (by positivity) (hpₙ01 n t).2)
    refine ⟨tsum_nonneg fun n => mul_nonneg (by positivity) (hpₙ01 n t).1, ?_⟩
    calc (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * pₙ n t)
        ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
          hsumm.tsum_le_tsum (fun n => mul_le_of_le_one_right (by positivity) (hpₙ01 n t).2) hgeom
      _ = 1 := by
          have h := tsum_geometric_two
          have h1 : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
            rw [← tsum_mul_left]
            refine tsum_congr fun n => ?_
            ring
          rw [h1, h]
          norm_num
  · constructor
    · intro hpt
      by_contra hne
      have hnot : t ∉ ⋂ n, W n := by
        rw [← hWinter]
        exact hne
      rw [Set.mem_iInter] at hnot
      push Not at hnot
      obtain ⟨n₀, hn₀⟩ := hnot
      have hsumm : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * pₙ n t) :=
        hgeom.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hpₙ01 n t).1)
          (fun n => mul_le_of_le_one_right (by positivity) (hpₙ01 n t).2)
      have hterm : (1 / 2 : ℝ) ^ (n₀ + 1) ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * pₙ n t := by
        have hle := hsumm.le_tsum n₀ (fun n _ => mul_nonneg (by positivity) (hpₙ01 n t).1)
        rw [hpₙ1 n₀ t hn₀, mul_one] at hle
        exact hle
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n₀ + 1) := by positivity
      change (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * pₙ n t) = 0 at hpt
      linarith
    · rintro rfl
      change (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * pₙ n t) = 0
      simp [hpₙ0]

/-- Tent function centered at `r > 0` with half-width `r / 4`. -/
private noncomputable def tent (r x : ℝ) : ℝ :=
  max 0 (1 - |x - r| / (r / 4))

private theorem tent_nonneg (r x : ℝ) : 0 ≤ tent r x := le_max_left _ _

private theorem tent_le_one {r : ℝ} (hr : 0 < r) (x : ℝ) : tent r x ≤ 1 := by
  dsimp only [tent]
  refine max_le zero_le_one ?_
  have : 0 ≤ |x - r| / (r / 4) := div_nonneg (abs_nonneg _) (by linarith)
  linarith

private theorem tent_self {r : ℝ} (_hr : 0 < r) : tent r r = 1 := by
  dsimp only [tent]
  simp

private theorem tent_eq_zero_of_abs_ge {r x : ℝ} (hr : 0 < r) (h : r / 4 ≤ |x - r|) :
    tent r x = 0 := by
  dsimp only [tent]
  refine max_eq_left ?_
  have h1 : 1 ≤ |x - r| / (r / 4) := (one_le_div (by linarith)).mpr h
  linarith

private theorem continuous_tent (r : ℝ) : Continuous (tent r) :=
  continuous_const.max (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const _))

/-- Alternating coefficient on `K \ {t₀}` constructed via disjoint locally finite tents on
`p(t_n)` with `p(t_{n+1}) < p(t_n) / 2`. -/
private theorem exists_alternating_coeff {t₀ : K}
    (hni : ¬ IsOpen ({t₀} : Set K)) (hg : IsGδ ({t₀} : Set K)) :
    ∃ (seq : ℕ → K) (a : K → ℝ),
      Filter.Tendsto seq Filter.atTop (nhds t₀) ∧
      (∀ n, seq n ≠ t₀) ∧
      (∀ t, |a t| ≤ 1) ∧
      (∀ n, a (seq n) = (-1 : ℝ) ^ n) ∧
      ContinuousOn a {t : K | t ≠ t₀} := by
  obtain ⟨p, hp01, hp0⟩ := exists_gdelta_separator hg
  -- Any open neighborhood of `t₀` contains a point `t ≠ t₀`.
  have hex_ne : ∀ U : Set K, IsOpen U → t₀ ∈ U → ∃ t ∈ U, t ≠ t₀ := by
    intro U hUopen ht₀U
    by_contra hall
    push Not at hall
    have hEq : U = {t₀} := by
      ext t
      exact ⟨fun ht => hall t ht, fun ht => by rw [Set.mem_singleton_iff.mp ht]; exact ht₀U⟩
    rw [hEq] at hUopen
    exact hni hUopen
  -- Recursive sequence `seq : ℕ → K` with `p (seq (n+1)) < p (seq n) / 2` and `p (seq n) < 1 / (n+1)`
  have hstep : ∀ ε : ℝ, 0 < ε → ∃ t : K, t ≠ t₀ ∧ p t < ε := by
    intro ε hε
    let U : Set K := {t : K | p t < ε}
    have hUopen : IsOpen U := isOpen_lt p.continuous continuous_const
    have ht₀U : t₀ ∈ U := by
      change p t₀ < ε
      rw [(hp0 t₀).mpr rfl]
      exact hε
    obtain ⟨t, htU, hne⟩ := hex_ne U hUopen ht₀U
    exact ⟨t, hne, htU⟩
  let nextPt : {t : K // t ≠ t₀} → {t : K // t ≠ t₀} := fun ⟨t, ht⟩ =>
    let r := p t
    have hr : 0 < r := lt_of_le_of_ne (hp01 t).1 (fun h => ht ((hp0 t).mp h.symm))
    let chosen := Classical.choose (hstep (r / 2) (by linarith))
    ⟨chosen, (Classical.choose_spec (hstep (r / 2) (by linarith))).1⟩
  let t0_pt : {t : K // t ≠ t₀} :=
    ⟨Classical.choose (hstep 1 zero_lt_one), (Classical.choose_spec (hstep 1 zero_lt_one)).1⟩
  let seqSub : ℕ → {t : K // t ≠ t₀} := Nat.rec t0_pt (fun _ prev => nextPt prev)
  let seq : ℕ → K := fun n => (seqSub n).1
  have hseq_ne : ∀ n, seq n ≠ t₀ := fun n => (seqSub n).2
  let r : ℕ → ℝ := fun n => p (seq n)
  have hr_pos : ∀ n, 0 < r n := fun n =>
    lt_of_le_of_ne (hp01 (seq n)).1 (fun h => hseq_ne n ((hp0 (seq n)).mp h.symm))
  have hr_half : ∀ n, r (n + 1) < r n / 2 := fun n =>
    (Classical.choose_spec (hstep (r n / 2) (by linarith [hr_pos n]))).2
  have hr_le_pow : ∀ n, r n ≤ (1 / 2 : ℝ) ^ n * r 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 := hr_half k
      have h2 : (1 / 2 : ℝ) ^ (k + 1) * r 0 = ((1 / 2 : ℝ) ^ k * r 0) / 2 := by ring
      linarith
  have hr_lt_of_lt : ∀ {m n : ℕ}, m < n → r n < r m / 2 := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
      · exact hr_half m
      · have h1 := hr_half k
        have h2 := ih hlt
        linarith [hr_pos k]
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => (hr_pos n).le) hr_le_pow ?_
    have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hpow.mul_const (r 0)
  -- Verify `seq n → t₀` using compactness of `K \ U`.
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds t₀) := by
    rw [(nhds_basis_opens t₀).tendsto_right_iff]
    intro U ⟨ht₀U, hUopen⟩
    by_cases hcompl : (Uᶜ : Set K).Nonempty
    · have hcomp : IsCompact (Uᶜ : Set K) := hUopen.isClosed_compl.isCompact
      obtain ⟨smin, hsmin_mem, hsmin_le⟩ := hcomp.exists_isMinOn hcompl p.continuous.continuousOn
      have hsmin_ne : smin ≠ t₀ := fun h => hsmin_mem (h ▸ ht₀U)
      have hδ : 0 < p smin :=
        lt_of_le_of_ne (hp01 smin).1 (fun h => hsmin_ne ((hp0 smin).mp h.symm))
      have hev := hr_tendsto.eventually (gt_mem_nhds hδ)
      refine hev.mono fun n hn => ?_
      by_contra hnotU
      have hle : p smin ≤ r n := hsmin_le hnotU
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hcompl
      refine Filter.Eventually.of_forall fun n => ?_
      by_contra hnotU
      have : seq n ∈ (∅ : Set K) := hcompl ▸ hnotU
      exact this
  -- Disjointness of tent supports for distinct `m ≠ n`.
  have htent_disj : ∀ {m n : ℕ} {x : ℝ}, m ≠ n → tent (r m) x ≠ 0 → tent (r n) x = 0 := by
    intro m n x hne hm
    have hxm : |x - r m| < r m / 4 := by
      by_contra hge
      push Not at hge
      exact hm (tent_eq_zero_of_abs_ge (hr_pos m) hge)
    have hxm_bounds := abs_lt.mp hxm
    refine tent_eq_zero_of_abs_ge (hr_pos n) ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hhalf := hr_lt_of_lt hlt
      have h1 : r n / 4 ≤ x - r n := by linarith [hr_pos m, hr_pos n]
      exact h1.trans (le_abs_self _)
    · have hhalf := hr_lt_of_lt hgt
      have h1 : r n / 4 ≤ r n - x := by linarith [hr_pos m, hr_pos n]
      have h2 : r n - x ≤ |x - r n| := by
        rw [abs_sub_comm]; exact le_abs_self _
      exact h1.trans h2
  -- Define `ψ(x) = ∑' n, (-1)^n * tent (r n) x` and `a(t) = ψ(p t)`.
  let ψ : ℝ → ℝ := fun x => ∑' n : ℕ, (-1 : ℝ) ^ n * tent (r n) x
  have hψ_bound : ∀ x : ℝ, |ψ x| ≤ 1 := by
    intro x
    by_cases hex : ∃ n : ℕ, tent (r n) x ≠ 0
    · obtain ⟨n₀, hn₀⟩ := hex
      have hEq : ψ x = (-1 : ℝ) ^ n₀ * tent (r n₀) x := by
        dsimp only [ψ]
        rw [tsum_eq_single n₀]
        intro n hne
        rw [htent_disj hne.symm hn₀, mul_zero]
      rw [hEq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (tent_nonneg _ _)]
      exact tent_le_one (hr_pos n₀) x
    · push Not at hex
      have h0 : ψ x = 0 := by
        dsimp only [ψ]
        simp [hex]
      rw [h0, abs_zero]
      exact zero_le_one
  have hψ_at_r : ∀ k : ℕ, ψ (r k) = (-1 : ℝ) ^ k := by
    intro k
    have hk : tent (r k) (r k) ≠ 0 := by rw [tent_self (hr_pos k)]; norm_num
    dsimp only [ψ]
    rw [tsum_eq_single k]
    · rw [tent_self (hr_pos k), mul_one]
    · intro n hne
      rw [htent_disj hne.symm hk, mul_zero]
  have hψ_cont : ContinuousOn ψ {x : ℝ | 0 < x} := by
    intro x₀ hx₀
    have hx₀_pos : 0 < x₀ := hx₀
    have hev := hr_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < x₀ / 4 by linarith))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hagree : ∀ x ∈ Set.Ioi (x₀ / 2),
        ψ x = ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * tent (r n) x := by
      intro x hx
      have hx' : x₀ / 2 < x := hx
      dsimp only [ψ]
      rw [tsum_eq_sum]
      intro n hn
      have hge : N ≤ n := by simpa [Finset.mem_range] using hn
      have hrn : r n < x₀ / 4 := hN n hge
      have hdiff : r n / 4 ≤ |x - r n| := by
        have h1 : r n / 4 ≤ x - r n := by linarith [hr_pos n]
        exact h1.trans (le_abs_self _)
      rw [tent_eq_zero_of_abs_ge (hr_pos n) hdiff, mul_zero]
    have hfin_cont : Continuous (fun x : ℝ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * tent (r n) x) :=
      continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_tent (r n))
    have hnhds : Set.Ioi (x₀ / 2) ∈ nhds x₀ := Ioi_mem_nhds (by linarith)
    have hca : ContinuousAt ψ x₀ := by
      refine (hfin_cont.continuousAt).congr ?_
      filter_upwards [hnhds] with x hx
      exact (hagree x hx).symm
    exact hca.continuousWithinAt
  let a : K → ℝ := fun t => ψ (p t)
  refine ⟨seq, a, hseq_tendsto, hseq_ne, fun t => hψ_bound (p t), fun n => hψ_at_r n, ?_⟩
  refine hψ_cont.comp p.continuous.continuousOn fun t ht => ?_
  have hne : t ≠ t₀ := ht
  exact lt_of_le_of_ne (hp01 t).1 (fun h => hne ((hp0 t).mp h.symm))

/-- Extremal operator `(T x) t = a(t) J(x(t) - x(t₀))` (`t ≠ t₀`), `0` at `t₀`. -/
noncomputable def extremalOp {d : ℕ} (hd : 2 ≤ d) (t₀ : K) (a : K → ℝ)
    (ha_bound : ∀ t, |a t| ≤ 1) (ha_cont : ContinuousOn a {t : K | t ≠ t₀}) :
    C(K, EuclideanSpace ℝ (Fin d)) →L[ℝ] C(K, EuclideanSpace ℝ (Fin d)) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun t => a t • quarterTurn hd (x t - x t₀), by
          rw [continuous_iff_continuousAt]
          intro t
          by_cases ht : t = t₀
          · subst ht
            rw [ContinuousAt, Metric.tendsto_nhds]
            intro ε hε
            have hxc := Metric.tendsto_nhds.mp (x.continuous.tendsto t) ε hε
            refine hxc.mono fun s hs => ?_
            rw [sub_self, map_zero, smul_zero, dist_zero_right]
            calc ‖a s • quarterTurn hd (x s - x t)‖
                = |a s| * ‖quarterTurn hd (x s - x t)‖ := by
                  rw [norm_smul, Real.norm_eq_abs]
              _ ≤ 1 * ‖x s - x t‖ :=
                  mul_le_mul (ha_bound s) (norm_quarterTurn_apply_le hd _)
                    (norm_nonneg _) zero_le_one
              _ = dist (x s) (x t) := by rw [one_mul, dist_eq_norm]
              _ < ε := hs
          · have hopen : IsOpen {s : K | s ≠ t₀} := isOpen_ne
            have hac : ContinuousAt a t := ha_cont.continuousAt (hopen.mem_nhds ht)
            have hJc : ContinuousAt (fun s => quarterTurn hd (x s - x t₀)) t :=
              ((quarterTurn hd).continuous.comp (x.continuous.sub continuous_const)).continuousAt
            exact hac.smul hJc⟩
      map_add' := fun x y => by
        apply ContinuousMap.ext; intro t
        change a t • quarterTurn hd ((x t + y t) - (x t₀ + y t₀)) =
          a t • quarterTurn hd (x t - x t₀) + a t • quarterTurn hd (y t - y t₀)
        rw [show (x t + y t) - (x t₀ + y t₀) = (x t - x t₀) + (y t - y t₀) by abel,
          map_add, smul_add]
      map_smul' := fun c x => by
        apply ContinuousMap.ext; intro t
        change a t • quarterTurn hd (c • x t - c • x t₀) =
          c • (a t • quarterTurn hd (x t - x t₀))
        rw [← smul_sub, map_smul, smul_comm] }
    2
    (fun x => by
      refine (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg x))).mpr fun t => ?_
      change ‖a t • quarterTurn hd (x t - x t₀)‖ ≤ 2 * ‖x‖
      calc ‖a t • quarterTurn hd (x t - x t₀)‖
          = |a t| * ‖quarterTurn hd (x t - x t₀)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖x t - x t₀‖ :=
            mul_le_mul (ha_bound t) (norm_quarterTurn_apply_le hd _) (norm_nonneg _) zero_le_one
        _ = ‖x t - x t₀‖ := one_mul _
        _ ≤ ‖x t‖ + ‖x t₀‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖x‖ := add_le_add (ContinuousMap.norm_coe_le_norm x t)
            (ContinuousMap.norm_coe_le_norm x t₀)
        _ = 2 * ‖x‖ := by ring)

theorem norm_extremalOp_le {d : ℕ} (hd : 2 ≤ d) (t₀ : K) (a : K → ℝ)
    (ha_bound : ∀ t, |a t| ≤ 1) (ha_cont : ContinuousOn a {t : K | t ≠ t₀}) :
    ‖extremalOp hd t₀ a ha_bound ha_cont‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

theorem numericalRadius_extremalOp_le_one {d : ℕ} (hd : 2 ≤ d) (t₀ : K) (a : K → ℝ)
    (ha_bound : ∀ t, |a t| ≤ 1) (ha_cont : ContinuousOn a {t : K | t ≠ t₀}) :
    numericalRadius (extremalOp hd t₀ a ha_bound ha_cont) ≤ 1 := by
  let T := extremalOp hd t₀ a ha_bound ha_cont
  refine numericalRadius_le_of_norm_id_add_smul_le zero_le_one (by norm_num : (0 : ℝ) ≤ 4)
    (fun s hs => ?_) (fun s hs => ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mpr fun t => ?_
    have hinner : |inner ℝ (x t) (T x t)| ≤ ‖x‖ ^ 2 := by
      change |inner ℝ (x t) (a t • quarterTurn hd (x t - x t₀))| ≤ ‖x‖ ^ 2
      rw [map_sub, smul_sub, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        inner_self_eq_zero_of_isSkewAdjoint (isSkewAdjoint_quarterTurn hd), mul_zero, zero_sub,
        abs_neg, abs_mul]
      calc |a t| * |inner ℝ (x t) (quarterTurn hd (x t₀))|
          ≤ 1 * (‖x t‖ * ‖quarterTurn hd (x t₀)‖) :=
            mul_le_mul (ha_bound t) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
        _ ≤ 1 * (‖x‖ * ‖x t₀‖) := by
            rw [one_mul, one_mul]
            exact mul_le_mul (ContinuousMap.norm_coe_le_norm x t)
              (norm_quarterTurn_apply_le hd (x t₀)) (norm_nonneg _) (norm_nonneg _)
        _ ≤ ‖x‖ * ‖x‖ := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t₀) (norm_nonneg _)
        _ = ‖x‖ ^ 2 := (sq ‖x‖).symm
    have hTnorm : ‖T x t‖ ≤ 2 * ‖x‖ :=
      (ContinuousMap.norm_coe_le_norm (T x) t).trans
        ((T.le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (norm_extremalOp_le hd t₀ a ha_bound ha_cont) (norm_nonneg x)))
    have hsq : ‖x t + s • T x t‖ ^ 2 ≤
        (Real.sqrt (1 + 2 * 1 * s + 4 * s ^ 2) * ‖x‖) ^ 2 := by
      have hrad : 0 ≤ 1 + 2 * 1 * s + 4 * s ^ 2 := by positivity
      rw [mul_pow, Real.sq_sqrt hrad, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos hs, mul_pow]
      have hxt : ‖x t‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x t) 2
      have hTn2 : ‖T x t‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hTnorm 2
        linarith
      have hi := (abs_le.mp hinner).2
      nlinarith [sq_nonneg s]
    have hnn : 0 ≤ Real.sqrt (1 + 2 * 1 * s + 4 * s ^ 2) * ‖x‖ := by positivity
    change ‖x t + s • T x t‖ ≤ _
    nlinarith [norm_nonneg (x t + s • T x t)]
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mpr fun t => ?_
    have hinner : |inner ℝ (x t) (T x t)| ≤ ‖x‖ ^ 2 := by
      change |inner ℝ (x t) (a t • quarterTurn hd (x t - x t₀))| ≤ ‖x‖ ^ 2
      rw [map_sub, smul_sub, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        inner_self_eq_zero_of_isSkewAdjoint (isSkewAdjoint_quarterTurn hd), mul_zero, zero_sub,
        abs_neg, abs_mul]
      calc |a t| * |inner ℝ (x t) (quarterTurn hd (x t₀))|
          ≤ 1 * (‖x t‖ * ‖quarterTurn hd (x t₀)‖) :=
            mul_le_mul (ha_bound t) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
        _ ≤ 1 * (‖x‖ * ‖x t₀‖) := by
            rw [one_mul, one_mul]
            exact mul_le_mul (ContinuousMap.norm_coe_le_norm x t)
              (norm_quarterTurn_apply_le hd (x t₀)) (norm_nonneg _) (norm_nonneg _)
        _ ≤ ‖x‖ * ‖x‖ := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t₀) (norm_nonneg _)
        _ = ‖x‖ ^ 2 := (sq ‖x‖).symm
    have hTnorm : ‖T x t‖ ≤ 2 * ‖x‖ :=
      (ContinuousMap.norm_coe_le_norm (T x) t).trans
        ((T.le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (norm_extremalOp_le hd t₀ a ha_bound ha_cont) (norm_nonneg x)))
    have hsq : ‖x t - s • T x t‖ ^ 2 ≤
        (Real.sqrt (1 + 2 * 1 * s + 4 * s ^ 2) * ‖x‖) ^ 2 := by
      have hrad : 0 ≤ 1 + 2 * 1 * s + 4 * s ^ 2 := by positivity
      rw [mul_pow, Real.sq_sqrt hrad, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos hs, mul_pow]
      have hxt : ‖x t‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x t) 2
      have hTn2 : ‖T x t‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hTnorm 2
        linarith
      have hi := (abs_le.mp hinner).1
      nlinarith [sq_nonneg s]
    have hnn : 0 ≤ Real.sqrt (1 + 2 * 1 * s + 4 * s ^ 2) * ‖x‖ := by positivity
    change ‖x t - s • T x t‖ ≤ _
    nlinarith [norm_nonneg (x t - s • T x t)]

theorem quotientNorm_extremalOp_eq_two {d : ℕ} (hd : 2 ≤ d) {t₀ : K}
    {seq : ℕ → K} {a : K → ℝ}
    (hseq_tend : Filter.Tendsto seq Filter.atTop (nhds t₀))
    (hseq_ne : ∀ n, seq n ≠ t₀)
    (ha_bound : ∀ t, |a t| ≤ 1)
    (ha_alt : ∀ n, a (seq n) = (-1 : ℝ) ^ n)
    (ha_cont : ContinuousOn a {t : K | t ≠ t₀}) :
    quotientNorm (extremalOp hd t₀ a ha_bound ha_cont) = 2 := by
  have : Nonempty K := ⟨t₀⟩
  let T := extremalOp hd t₀ a ha_bound ha_cont
  refine le_antisymm ((quotientNorm_le_norm T).trans (norm_extremalOp_le hd t₀ a ha_bound ha_cont)) ?_
  refine le_quotientNorm fun S hS => ?_
  obtain ⟨L, _hLskew, hSeq⟩ := ((continuousMap_skew_projection (K := K) hd).2 S).mp hS
  -- Along `seq n`, evaluate `(T - S)` on Urysohn bump `x_n(t) = (2 ρ_n(t) - 1) e₀`.
  let α : ℕ → ℝ := fun n => inner ℝ (stdE1 hd) (L (seq n) (stdE0 hd))
  let α₀ : ℝ := inner ℝ (stdE1 hd) (L t₀ (stdE0 hd))
  have hbound_n : ∀ n : ℕ, |2 * (-1 : ℝ) ^ n - α n| ≤ ‖T - S‖ := by
    intro n
    have hdisj : Disjoint ({t₀} : Set K) ({seq n} : Set K) := by
      rw [Set.disjoint_singleton]
      exact (hseq_ne n).symm
    obtain ⟨ρ, hρ0, hρ1, hρIcc⟩ :=
      exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hdisj
    let xₙ : C(K, EuclideanSpace ℝ (Fin d)) :=
      ⟨fun t => (2 * ρ t - 1) • stdE0 hd,
        ((continuous_const.mul ρ.continuous).sub continuous_const).smul continuous_const⟩
    have hxₙ_norm : ‖xₙ‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t => ?_
      change ‖(2 * ρ t - 1) • stdE0 hd‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, norm_stdE0, mul_one]
      exact abs_le.mpr ⟨by linarith [(hρIcc t).1], by linarith [(hρIcc t).2]⟩
    have hxt : xₙ (seq n) = stdE0 hd := by
      change (2 * ρ (seq n) - 1) • stdE0 hd = stdE0 hd
      rw [hρ1 (Set.mem_singleton _)]; norm_num
    have hxt₀ : xₙ t₀ = -stdE0 hd := by
      change (2 * ρ t₀ - 1) • stdE0 hd = -stdE0 hd
      rw [hρ0 (Set.mem_singleton _)]; norm_num
    have heval : ((T - S) xₙ) (seq n) = (2 * (-1 : ℝ) ^ n) • stdE1 hd - L (seq n) (stdE0 hd) := by
      change T xₙ (seq n) - S xₙ (seq n) = _
      rw [hSeq xₙ (seq n), hxt]
      change a (seq n) • quarterTurn hd (xₙ (seq n) - xₙ t₀) - L (seq n) (stdE0 hd) = _
      rw [ha_alt n, hxt, hxt₀, sub_neg_eq_add, map_add, quarterTurn_stdE0, ← two_smul ℝ (stdE1 hd),
        smul_smul, mul_comm]
    have hinner : inner ℝ (stdE1 hd) (((T - S) xₙ) (seq n)) = 2 * (-1 : ℝ) ^ n - α n := by
      rw [heval, inner_sub_right, real_inner_smul_right, inner_stdE1_stdE1, mul_one]
    calc |2 * (-1 : ℝ) ^ n - α n|
        = |inner ℝ (stdE1 hd) (((T - S) xₙ) (seq n))| := by rw [hinner]
      _ ≤ ‖stdE1 hd‖ * ‖((T - S) xₙ) (seq n)‖ := abs_real_inner_le_norm _ _
      _ = ‖((T - S) xₙ) (seq n)‖ := by rw [norm_stdE1, one_mul]
      _ ≤ ‖(T - S) xₙ‖ := ContinuousMap.norm_coe_le_norm _ _
      _ ≤ ‖T - S‖ * ‖xₙ‖ := (T - S).le_opNorm xₙ
      _ ≤ ‖T - S‖ * 1 := mul_le_mul_of_nonneg_left hxₙ_norm (norm_nonneg (T - S))
      _ = ‖T - S‖ := mul_one _
  have hα_tend : Filter.Tendsto α Filter.atTop (nhds α₀) := by
    have hcont : Continuous (fun t : K => inner ℝ (stdE1 hd) (L t (stdE0 hd))) :=
      continuous_const.inner (L.continuous.clm_apply continuous_const)
    exact (hcont.tendsto t₀).comp hseq_tend
  have heven : |2 - α₀| ≤ ‖T - S‖ := by
    have hsub : Filter.Tendsto (fun k : ℕ => |2 - α (2 * k)|) Filter.atTop (nhds |2 - α₀|) :=
      (continuous_const.sub continuous_id).abs.tendsto α₀ |>.comp
        (hα_tend.comp (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
          fun b => ⟨b, by omega⟩))
    refine le_of_tendsto hsub (Filter.Eventually.of_forall fun k => ?_)
    have hb := hbound_n (2 * k)
    simpa [pow_mul] using hb
  have hodd : |-2 - α₀| ≤ ‖T - S‖ := by
    have hsub : Filter.Tendsto (fun k : ℕ => |-2 - α (2 * k + 1)|) Filter.atTop (nhds |-2 - α₀|) :=
      (continuous_const.sub continuous_id).abs.tendsto α₀ |>.comp
        (hα_tend.comp (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
          fun b => ⟨b, by omega⟩))
    refine le_of_tendsto hsub (Filter.Eventually.of_forall fun k => ?_)
    have hb := hbound_n (2 * k + 1)
    simpa [pow_succ, pow_mul] using hb
  have h1 := abs_le.mp heven
  have h2 := abs_le.mp hodd
  linarith

end SharpConstruction

/-- Headline Theorem 1(2) (Problem 9.6): equality `1/2` at a non-isolated `G_delta` point. -/
theorem secondNumericalIndex_continuousMap_eq_half
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {t₀ : K} (hni : ¬ IsOpen ({t₀} : Set K)) (hg : IsGδ ({t₀} : Set K))
    {d : ℕ} (hd : 2 ≤ d) :
    secondNumericalIndex C(K, EuclideanSpace ℝ (Fin d)) = 1 / 2 ∧
      secondNumericalIndex C(K, ℂ) = 1 / 2 := by
  have : Nonempty K := ⟨t₀⟩
  have hmain : ∀ {m : ℕ} (hm : 2 ≤ m),
      secondNumericalIndex C(K, EuclideanSpace ℝ (Fin m)) = 1 / 2 := by
    intro m hm
    refine le_antisymm ?_ (secondNumericalIndex_continuousMap_ge_half hm)
    obtain ⟨seq, a, hseq_tend, hseq_ne, ha_bound, ha_alt, ha_cont⟩ :=
      exists_alternating_coeff hni hg
    let T := extremalOp hm t₀ a ha_bound ha_cont
    have hq : quotientNorm T = 2 :=
      quotientNorm_extremalOp_eq_two hm hseq_tend hseq_ne ha_bound ha_alt ha_cont
    have hv : numericalRadius T ≤ 1 :=
      numericalRadius_extremalOp_le_one hm t₀ a ha_bound ha_cont
    have hle := secondNumericalIndex_le_div (T := T) (by linarith)
    rw [hq] at hle
    linarith
  refine ⟨hmain hd, ?_⟩
  rw [← secondNumericalIndex_congr (continuousMapEuc2EquivComplex K)]
  exact hmain le_rfl

/-- Every infinite compact space has a non-isolated point. -/
theorem exists_nonisolated_of_compact_infinite
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [Infinite K] :
    ∃ t₀ : K, ¬ IsOpen ({t₀} : Set K) := by
  by_contra hall
  push Not at hall
  have : DiscreteTopology K := discreteTopology_iff_isOpen_singleton.mpr hall
  have hfin : (Set.univ : Set K).Finite := isCompact_univ.finite_of_discrete
  exact Infinite.not_finite (Set.finite_univ_iff.mp hfin)

/-- Headline Theorem 1(2) corollary for infinite compact metrizable spaces. -/
theorem secondNumericalIndex_continuousMap_metrizable_eq_half
    {K : Type*} [MetricSpace K] [CompactSpace K] [Infinite K]
    {d : ℕ} (hd : 2 ≤ d) :
    secondNumericalIndex C(K, EuclideanSpace ℝ (Fin d)) = 1 / 2 ∧
      secondNumericalIndex C(K, ℂ) = 1 / 2 := by
  obtain ⟨t₀, hni⟩ := exists_nonisolated_of_compact_infinite (K := K)
  have hg : IsGδ ({t₀} : Set K) := by
    have hset : ({t₀} : Set K) = ⋂ n : ℕ, Metric.ball t₀ (1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Metric.mem_ball]
      constructor
      · rintro rfl n; rw [dist_self]; positivity
      · intro h
        refine eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        linarith [h n]
    rw [hset]
    exact IsGδ.iInter_of_isOpen fun _ => Metric.isOpen_ball
  exact secondNumericalIndex_continuousMap_eq_half hni hg hd

/-- Headline Theorem 1(2) corollary for countably infinite compact Hausdorff spaces. -/
theorem secondNumericalIndex_continuousMap_countable_eq_half
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Countable K] [Infinite K]
    {d : ℕ} (hd : 2 ≤ d) :
    secondNumericalIndex C(K, EuclideanSpace ℝ (Fin d)) = 1 / 2 ∧
      secondNumericalIndex C(K, ℂ) = 1 / 2 := by
  obtain ⟨t₀, hni⟩ := exists_nonisolated_of_compact_infinite (K := K)
  have hset : ({t₀} : Set K) = ⋂ s : {x : K // x ≠ t₀}, ({s.1} : Set K)ᶜ := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · rintro rfl s h
      exact s.2 h.symm
    · intro h
      by_contra hne
      exact h ⟨x, hne⟩ rfl
  have hg : IsGδ ({t₀} : Set K) := by
    rw [hset]
    exact IsGδ.iInter_of_isOpen fun s => isClosed_singleton.isOpen_compl
  exact secondNumericalIndex_continuousMap_eq_half hni hg hd

end SecondNumericalIndexCKL2AndItsDual
