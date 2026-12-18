/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexCKL2AndItsDual.Defs
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Remark R1: Noncomplementation of `c₀`, `c(H)`, and `c₀(H)` in their `ℓ∞` Biduals

Self-contained proof of Phillips's theorem (1940) via Whitley's (1966) almost-disjoint-sets
counting argument, using finite prefixes of binary sequences `ℕ → Bool` encoded into `ℕ`
(avoiding any rational/real-limit boilerplate), followed by the immediate coordinate-projection
corollaries for `c(ℓ₂ᵈ)` and `c₀(ℓ₂ᵈ)`.
-/

@[expose] public section

namespace SecondNumericalIndexCKL2AndItsDual

section PhillipsWhitley

/-- Prefix of length `k` of a binary sequence `α : ℕ → Bool`, encoded as a natural number. -/
private def prefixCode (α : ℕ → Bool) (k : ℕ) : ℕ :=
  Encodable.encode (List.ofFn (fun i : Fin k => α i))

private theorem prefixCode_injective (α : ℕ → Bool) : Function.Injective (prefixCode α) := by
  intro k₁ k₂ h
  have hlist := Encodable.encode_injective h
  have hlen := congrArg List.length hlist
  simpa using hlen

/-- Almost-disjoint infinite subset of `ℕ` associated to `α : ℕ → Bool`. -/
private def adSet (α : ℕ → Bool) : Set ℕ :=
  Set.range (prefixCode α)

private theorem adSet_infinite (α : ℕ → Bool) : (adSet α).Infinite :=
  Set.infinite_range_of_injective (prefixCode_injective α)

private theorem adSet_inter_finite {α β : ℕ → Bool} (hne : α ≠ β) :
    (adSet α ∩ adSet β).Finite := by
  have hex : ∃ m : ℕ, α m ≠ β m := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨m, hm⟩ := hex
  refine ((Finset.range (m + 1)).image (prefixCode α)).finite_toSet.subset ?_
  rintro n ⟨⟨k₁, rfl⟩, ⟨k₂, hk₂⟩⟩
  have hlist : List.ofFn (fun i : Fin k₁ => α i) = List.ofFn (fun i : Fin k₂ => β i) :=
    Encodable.encode_injective hk₂.symm
  have hlen : k₁ = k₂ := by
    have := congrArg List.length hlist
    simpa using this
  subst hlen
  have hlt : k₁ < m + 1 := by
    by_contra hge
    push Not at hge
    have hget := congrArg (fun l => l[m]?) hlist
    have hm' : m < k₁ := Nat.lt_of_succ_le hge
    simp [hm'] at hget
    exact hm hget
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k₁, Finset.mem_range.mpr hlt, rfl⟩)

/-- Bounded indicator sequence `1_S ∈ ℓ∞(ℕ)` for any set `S : Set ℕ`. -/
private noncomputable def indicatorEllInf (S : Set ℕ) : lp (fun _ : ℕ => ℝ) ⊤ :=
  ⟨fun n => by classical exact if n ∈ S then (1 : ℝ) else 0,
    memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      classical
      by_cases hn : n ∈ S <;> simp [hn]⟩⟩

private theorem indicatorEllInf_apply (S : Set ℕ) (n : ℕ) [DecidablePred (· ∈ S)] :
    indicatorEllInf S n = if n ∈ S then (1 : ℝ) else 0 := by
  unfold indicatorEllInf
  dsimp only
  by_cases hn : n ∈ S <;> simp [hn]

private theorem norm_indicatorEllInf_le (S : Set ℕ) : ‖indicatorEllInf S‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun n => ?_
  classical
  rw [indicatorEllInf_apply]
  by_cases hn : n ∈ S <;> simp [hn]

private theorem isVanishing_of_finite_support {x : lp (fun _ : ℕ => ℝ) ⊤}
    (hfin : {n : ℕ | x n ≠ 0}.Finite) : IsVanishingSeq x := by
  rw [IsVanishingSeq, Metric.tendsto_atTop]
  intro ε hε
  let F := hfin.toFinset
  refine ⟨F.sup id + 1, fun n hn => ?_⟩
  have hnot : n ∉ F := by
    intro hmem
    have hle : n ≤ F.sup id := Finset.le_sup (f := id) hmem
    omega
  have hx0 : x n = 0 := by
    by_contra hne
    exact hnot (hfin.mem_toFinset.mpr hne)
  simpa [hx0] using hε

private theorem not_isVanishing_indicator_of_infinite {S : Set ℕ} (hinf : S.Infinite) :
    ¬ IsVanishingSeq (indicatorEllInf S) := by
  intro hvan
  rw [IsVanishingSeq, Metric.tendsto_atTop] at hvan
  obtain ⟨N, hN⟩ := hvan (1 / 2) (by norm_num)
  have hsub : (S \ Set.Iio N).Nonempty := (hinf.sdiff (Set.finite_Iio N)).nonempty
  obtain ⟨n, hnS, hnN⟩ := hsub
  have hge : N ≤ n := le_of_not_gt hnN
  have hlt := hN n hge
  classical
  simp only [indicatorEllInf_apply, hnS, ↓reduceIte, dist_zero_right, Real.norm_eq_abs, abs_one] at hlt
  linarith

private theorem not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  have := h
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  let d : ℕ → Bool := fun n => !(g n n)
  obtain ⟨n, hn⟩ := hg d
  have hnn := congrFun hn n
  dsimp [d] at hnn
  cases hval : g n n <;> simp [hval] at hnn

/-- Whitley's counting lemma: if `f ∈ ℓ∞(ℕ)*` vanishes on `c₀`, then
`{α | f (1_{adSet α}) ≠ 0}` is countable. -/
private theorem countable_support_on_adSet (f : StrongDual ℝ (lp (fun _ : ℕ => ℝ) ⊤))
    (hvan : ∀ x, IsVanishingSeq x → f x = 0) :
    {α : ℕ → Bool | f (indicatorEllInf (adSet α)) ≠ 0}.Countable := by
  have hunion : {α : ℕ → Bool | f (indicatorEllInf (adSet α)) ≠ 0} ⊆
      ⋃ m : ℕ, {α : ℕ → Bool | (1 : ℝ) / (m + 1 : ℝ) ≤ |f (indicatorEllInf (adSet α))|} := by
    intro α hα
    have hpos : 0 < |f (indicatorEllInf (adSet α))| := abs_pos.mpr hα
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.mpr ⟨m, hm.le⟩
  refine (Set.countable_iUnion fun m => ?_).mono hunion
  -- Every finite subset F has |F| ≤ (m + 1) * ‖f‖, hence the set is finite.
  suffices hfin : {α : ℕ → Bool | (1 : ℝ) / (m + 1 : ℝ) ≤ |f (indicatorEllInf (adSet α))|}.Finite
    from hfin.countable
  by_contra hinf
  have hinf' : {α : ℕ → Bool | (1 : ℝ) / (m + 1 : ℝ) ≤ |f (indicatorEllInf (adSet α))|}.Infinite :=
    hinf
  obtain ⟨N, hN⟩ := exists_nat_gt ((m + 1 : ℝ) * ‖f‖)
  obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq N
  classical
  -- Collect all pairwise intersections of `adSet α` for distinct `α, β ∈ F` into a finite set `E`.
  let pairFinset (α β : ℕ → Bool) : Finset ℕ :=
    if h : α ≠ β then (adSet_inter_finite h).toFinset else ∅
  let E : Finset ℕ := F.biUnion fun α => F.biUnion fun β => pairFinset α β
  let B (α : ℕ → Bool) : Set ℕ := adSet α \ (E : Set ℕ)
  -- On `F`, `f (1_{B α}) = f (1_{adSet α})` because their difference has finite support `⊆ E`.
  have hfeq : ∀ α ∈ F, f (indicatorEllInf (B α)) = f (indicatorEllInf (adSet α)) := by
    intro α _
    have hsub0 : f (indicatorEllInf (adSet α) - indicatorEllInf (B α)) = 0 := by
      refine hvan _ (isVanishing_of_finite_support ?_)
      refine E.finite_toSet.subset ?_
      intro n hn
      by_contra hnE
      apply hn
      change indicatorEllInf (adSet α) n - indicatorEllInf (B α) n = 0
      rw [indicatorEllInf_apply, indicatorEllInf_apply]
      have hiff : n ∈ B α ↔ n ∈ adSet α := by
        simp [B, hnE]
      by_cases h1 : n ∈ adSet α
      · simp [h1, hiff.mpr h1]
      · simp [h1, mt hiff.mp h1]
    rw [map_sub] at hsub0
    linarith
  -- Pairwise disjointness of `B α` on `F`.
  have hdisj : ∀ α ∈ F, ∀ β ∈ F, α ≠ β → Disjoint (B α) (B β) := by
    intro α hα β hβ hne
    rw [Set.disjoint_left]
    intro n hnα hnβ
    have hnE : n ∈ E := by
      rw [Finset.mem_biUnion]
      refine ⟨α, hα, Finset.mem_biUnion.mpr ⟨β, hβ, ?_⟩⟩
      simp [pairFinset, hne, hnα.1, hnβ.1]
    exact hnα.2 hnE
  -- Signed sum `y = ∑ α ∈ F, σ α • 1_{B α}` has `‖y‖ ≤ 1`.
  let σ (α : ℕ → Bool) : ℝ := if 0 ≤ f (indicatorEllInf (B α)) then 1 else -1
  let y : lp (fun _ : ℕ => ℝ) ⊤ := ∑ α ∈ F, σ α • indicatorEllInf (B α)
  have hy_norm : ‖y‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun n => ?_
    have hy_eval : y n = ∑ α ∈ F, σ α * indicatorEllInf (B α) n := by
      dsimp only [y]
      rw [lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp
    rw [hy_eval]
    by_cases hex : ∃ α ∈ F, n ∈ B α
    · obtain ⟨α₀, hα₀F, hnα₀⟩ := hex
      have hsingle : ∑ α ∈ F, σ α * indicatorEllInf (B α) n =
          σ α₀ * indicatorEllInf (B α₀) n := by
        refine Finset.sum_eq_single α₀ ?_ (fun h => (h hα₀F).elim)
        intro α hαF hne
        have hnot : n ∉ B α := fun hnα =>
          Set.disjoint_left.mp (hdisj α hαF α₀ hα₀F hne) hnα hnα₀
        simp [indicatorEllInf_apply, hnot]
      rw [hsingle, indicatorEllInf_apply]
      simp only [hnα₀, ↓reduceIte, mul_one, Real.norm_eq_abs]
      dsimp only [σ]
      split_ifs <;> norm_num
    · push Not at hex
      have hzero : ∑ α ∈ F, σ α * indicatorEllInf (B α) n = 0 := by
        refine Finset.sum_eq_zero fun α hαF => ?_
        simp [indicatorEllInf_apply, hex α hαF]
      rw [hzero, norm_zero]
      exact zero_le_one
  have hfy : f y = ∑ α ∈ F, |f (indicatorEllInf (adSet α))| := by
    dsimp only [y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α hαF => ?_
    rw [map_smul, smul_eq_mul, ← hfeq α hαF]
    dsimp only [σ]
    split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · push Not at h0
      rw [neg_one_mul, abs_of_neg h0]
  have hsum_le : ∑ α ∈ F, |f (indicatorEllInf (adSet α))| ≤ ‖f‖ := by
    calc ∑ α ∈ F, |f (indicatorEllInf (adSet α))| = f y := hfy.symm
      _ ≤ ‖f y‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
      _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg f)
      _ = ‖f‖ := mul_one _
  have hsum_ge : (N : ℝ) * ((1 : ℝ) / (m + 1 : ℝ)) ≤ ∑ α ∈ F, |f (indicatorEllInf (adSet α))| := by
    calc (N : ℝ) * ((1 : ℝ) / (m + 1 : ℝ))
        = (F.card : ℝ) * ((1 : ℝ) / (m + 1 : ℝ)) := by rw [hFcard]
      _ = ∑ _α ∈ F, ((1 : ℝ) / (m + 1 : ℝ)) := by simp
      _ ≤ ∑ α ∈ F, |f (indicatorEllInf (adSet α))| :=
          Finset.sum_le_sum fun α hαF => hFsub hαF
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hNle : (N : ℝ) ≤ (m + 1 : ℝ) * ‖f‖ := by
    have h1 : (N : ℝ) / (m + 1 : ℝ) ≤ ‖f‖ := by
      rw [div_eq_mul_one_div]
      exact hsum_ge.trans hsum_le
    linarith [(div_le_iff₀ hm1).mp h1]
  linarith

/-- Phillips (1940) / Whitley (1966): no bounded linear projection `ℓ∞(ℕ) → c₀(ℕ)`. -/
theorem no_bounded_projection_ellInf_real_to_c0 :
    ¬ ∃ Q : lp (fun _ : ℕ => ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤,
      (∀ x, IsVanishingSeq (Q x)) ∧ (∀ x, IsVanishingSeq x → Q x = x) := by
  rintro ⟨Q, hQran, hQfix⟩
  let evalN (n : ℕ) : StrongDual ℝ (lp (fun _ : ℕ => ℝ) ⊤) :=
    LinearMap.mkContinuous
      { toFun := fun x => Q x n - x n
        map_add' := fun x y => by simp; ring
        map_smul' := fun c x => by simp; ring }
      (‖Q‖ + 1)
      (fun x => by
        change ‖Q x n - x n‖ ≤ (‖Q‖ + 1) * ‖x‖
        calc ‖Q x n - x n‖ ≤ ‖Q x n‖ + ‖x n‖ := norm_sub_le _ _
          _ ≤ ‖Q x‖ + ‖x‖ := add_le_add (lp.norm_apply_le_norm ENNReal.top_ne_zero (Q x) n)
              (lp.norm_apply_le_norm ENNReal.top_ne_zero x n)
          _ ≤ ‖Q‖ * ‖x‖ + ‖x‖ := by linarith [Q.le_opNorm x]
          _ = (‖Q‖ + 1) * ‖x‖ := by ring)
  have hevalN_van : ∀ n x, IsVanishingSeq x → evalN n x = 0 := by
    intro n x hx
    change Q x n - x n = 0
    rw [hQfix x hx, sub_self]
  let S : Set (ℕ → Bool) := ⋃ n : ℕ, {α : ℕ → Bool | evalN n (indicatorEllInf (adSet α)) ≠ 0}
  have hScount : S.Countable :=
    Set.countable_iUnion fun n => countable_support_on_adSet (evalN n) (hevalN_van n)
  have hex : ∃ α : ℕ → Bool, α ∉ S := by
    by_contra hall
    push Not at hall
    have huniv : S = Set.univ := Set.eq_univ_of_forall hall
    rw [huniv] at hScount
    exact not_countable_nat_to_bool (Set.countable_univ_iff.mp hScount)
  obtain ⟨α, hα⟩ := hex
  have hQeq : Q (indicatorEllInf (adSet α)) = indicatorEllInf (adSet α) := by
    ext n
    have h0 : evalN n (indicatorEllInf (adSet α)) = 0 := by
      by_contra hne
      exact hα (Set.mem_iUnion.mpr ⟨n, hne⟩)
    change Q (indicatorEllInf (adSet α)) n - indicatorEllInf (adSet α) n = 0 at h0
    linarith
  have hvan : IsVanishingSeq (indicatorEllInf (adSet α)) := by
    rw [← hQeq]
    exact hQran _
  exact not_isVanishing_indicator_of_infinite (adSet_infinite α) hvan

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
      (∀ x, IsVanishingSeq (P₀ x)) ∧ (∀ x, IsVanishingSeq x → P₀ x = x)) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  have he₀_inner : inner ℝ e₀ e₀ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  refine ⟨no_bounded_projection_ellInf_real_to_c0, ?_, ?_⟩
  · -- Noncomplementation of `c(H)` in `ℓ∞(ω + 1, H)`
    rintro ⟨P, hPran, hPfix⟩
    apply no_bounded_projection_ellInf_real_to_c0
    let ι : lp (fun _ : ℕ => ℝ) ⊤ →L[ℝ] lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin d)) ⊤ :=
      LinearMap.mkContinuous
        { toFun := fun y =>
            ⟨fun t => OnePoint.elim t 0 (fun n => y n • e₀),
              memℓp_infty ⟨‖y‖, by
                rintro _ ⟨t, rfl⟩
                induction t using OnePoint.rec with
                | infty => simp
                | coe n =>
                  simp only [OnePoint.elim_some, norm_smul, he₀_norm, mul_one]
                  exact lp.norm_apply_le_norm ENNReal.top_ne_zero y n⟩⟩
          map_add' := fun x y => lp.ext (funext fun t => by
            change OnePoint.elim t 0 (fun n => (x + y) n • e₀) =
              OnePoint.elim t 0 (fun n => x n • e₀) + OnePoint.elim t 0 (fun n => y n • e₀)
            induction t using OnePoint.rec with
            | infty => simp
            | coe n => simp [add_smul])
          map_smul' := fun c x => lp.ext (funext fun t => by
            change OnePoint.elim t 0 (fun n => (c • x) n • e₀) =
              c • OnePoint.elim t 0 (fun n => x n • e₀)
            induction t using OnePoint.rec with
            | infty => simp
            | coe n => simp [lp.coeFn_smul, smul_smul]) }
        1
        (fun y => by
          rw [one_mul]
          refine lp.norm_le_of_forall_le (norm_nonneg y) fun t => ?_
          induction t using OnePoint.rec with
          | infty => simp
          | coe n =>
            change ‖y n • e₀‖ ≤ ‖y‖
            rw [norm_smul, he₀_norm, mul_one]
            exact lp.norm_apply_le_norm ENNReal.top_ne_zero y n)
    let π : lp (fun _ : OnePoint ℕ => EuclideanSpace ℝ (Fin d)) ⊤ →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤ :=
      LinearMap.mkContinuous
        { toFun := fun z =>
            ⟨fun n => inner ℝ e₀ (z (n : OnePoint ℕ) - z OnePoint.infty),
              memℓp_infty ⟨2 * ‖z‖, by
                rintro _ ⟨n, rfl⟩
                dsimp only
                rw [Real.norm_eq_abs]
                calc |inner ℝ e₀ (z (n : OnePoint ℕ) - z OnePoint.infty)|
                    ≤ ‖e₀‖ * ‖z (n : OnePoint ℕ) - z OnePoint.infty‖ := abs_real_inner_le_norm _ _
                  _ = ‖z (n : OnePoint ℕ) - z OnePoint.infty‖ := by rw [he₀_norm, one_mul]
                  _ ≤ ‖z (n : OnePoint ℕ)‖ + ‖z OnePoint.infty‖ := norm_sub_le _ _
                  _ ≤ ‖z‖ + ‖z‖ := add_le_add
                      (lp.norm_apply_le_norm ENNReal.top_ne_zero z _)
                      (lp.norm_apply_le_norm ENNReal.top_ne_zero z _)
                  _ = 2 * ‖z‖ := by ring⟩⟩
          map_add' := fun z₁ z₂ => lp.ext (funext fun n => by
            change inner ℝ e₀ ((z₁ (n : OnePoint ℕ) + z₂ (n : OnePoint ℕ)) -
                (z₁ OnePoint.infty + z₂ OnePoint.infty)) =
              inner ℝ e₀ (z₁ (n : OnePoint ℕ) - z₁ OnePoint.infty) +
              inner ℝ e₀ (z₂ (n : OnePoint ℕ) - z₂ OnePoint.infty)
            rw [show (z₁ (n : OnePoint ℕ) + z₂ (n : OnePoint ℕ)) -
                (z₁ OnePoint.infty + z₂ OnePoint.infty) =
                (z₁ (n : OnePoint ℕ) - z₁ OnePoint.infty) +
                (z₂ (n : OnePoint ℕ) - z₂ OnePoint.infty) by abel, inner_add_right])
          map_smul' := fun c z => lp.ext (funext fun n => by
            change inner ℝ e₀ (c • z (n : OnePoint ℕ) - c • z OnePoint.infty) =
              c * inner ℝ e₀ (z (n : OnePoint ℕ) - z OnePoint.infty)
            rw [← smul_sub, real_inner_smul_right]) }
        2
        (fun z => by
          refine lp.norm_le_of_forall_le (mul_nonneg (by norm_num) (norm_nonneg z)) fun n => ?_
          change ‖inner ℝ e₀ (z (n : OnePoint ℕ) - z OnePoint.infty)‖ ≤ 2 * ‖z‖
          rw [Real.norm_eq_abs]
          calc |inner ℝ e₀ (z (n : OnePoint ℕ) - z OnePoint.infty)|
              ≤ ‖e₀‖ * ‖z (n : OnePoint ℕ) - z OnePoint.infty‖ := abs_real_inner_le_norm _ _
            _ = ‖z (n : OnePoint ℕ) - z OnePoint.infty‖ := by rw [he₀_norm, one_mul]
            _ ≤ ‖z (n : OnePoint ℕ)‖ + ‖z OnePoint.infty‖ := norm_sub_le _ _
            _ ≤ ‖z‖ + ‖z‖ := add_le_add
                (lp.norm_apply_le_norm ENNReal.top_ne_zero z _)
                (lp.norm_apply_le_norm ENNReal.top_ne_zero z _)
            _ = 2 * ‖z‖ := by ring)
    refine ⟨π.comp (P.comp ι), ?_, ?_⟩
    · intro y
      have hconv : IsConvergentSeq (P (ι y)) := hPran (ι y)
      have hsub : Filter.Tendsto (fun n : ℕ => P (ι y) (n : OnePoint ℕ) - P (ι y) OnePoint.infty)
          Filter.atTop (nhds 0) := by
        simpa [sub_self] using hconv.sub (tendsto_const_nhds (x := P (ι y) OnePoint.infty))
      have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) => inner ℝ e₀ v) :=
        continuous_const.inner continuous_id
      have h0 : Filter.Tendsto
          (fun n : ℕ => inner ℝ e₀ (P (ι y) (n : OnePoint ℕ) - P (ι y) OnePoint.infty))
          Filter.atTop (nhds (inner ℝ e₀ (0 : EuclideanSpace ℝ (Fin d)))) :=
        (hcont.tendsto 0).comp hsub
      rw [inner_zero_right] at h0
      exact h0
    · intro y hy
      have hconv : IsConvergentSeq (ι y) := by
        change Filter.Tendsto (fun n : ℕ => y n • e₀) Filter.atTop (nhds (0 : EuclideanSpace ℝ (Fin d)))
        simpa using hy.smul_const e₀
      have hfix := hPfix (ι y) hconv
      ext n
      change inner ℝ e₀ (P (ι y) (n : OnePoint ℕ) - P (ι y) OnePoint.infty) = y n
      rw [hfix]
      change inner ℝ e₀ (y n • e₀ - 0) = y n
      rw [sub_zero, real_inner_smul_right, he₀_inner, mul_one]
  · -- Noncomplementation of `c₀(H)` in `ℓ∞(ℕ, H)`
    rintro ⟨P₀, hP₀ran, hP₀fix⟩
    apply no_bounded_projection_ellInf_real_to_c0
    let ι₀ : lp (fun _ : ℕ => ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) ⊤ :=
      LinearMap.mkContinuous
        { toFun := fun y =>
            ⟨fun n => y n • e₀,
              memℓp_infty ⟨‖y‖, by
                rintro _ ⟨n, rfl⟩
                dsimp only
                rw [norm_smul, he₀_norm, mul_one]
                exact lp.norm_apply_le_norm ENNReal.top_ne_zero y n⟩⟩
          map_add' := fun x y => lp.ext (funext fun n => by
            change (x + y) n • e₀ = x n • e₀ + y n • e₀
            rw [lp.coeFn_add, Pi.add_apply, add_smul])
          map_smul' := fun c x => lp.ext (funext fun n => by
            change (c • x) n • e₀ = c • (x n • e₀)
            rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_smul]) }
        1
        (fun y => by
          rw [one_mul]
          refine lp.norm_le_of_forall_le (norm_nonneg y) fun n => ?_
          change ‖y n • e₀‖ ≤ ‖y‖
          rw [norm_smul, he₀_norm, mul_one]
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero y n)
    let π₀ : lp (fun _ : ℕ => EuclideanSpace ℝ (Fin d)) ⊤ →L[ℝ] lp (fun _ : ℕ => ℝ) ⊤ :=
      LinearMap.mkContinuous
        { toFun := fun z =>
            ⟨fun n => inner ℝ e₀ (z n),
              memℓp_infty ⟨‖z‖, by
                rintro _ ⟨n, rfl⟩
                dsimp only
                rw [Real.norm_eq_abs]
                calc |inner ℝ e₀ (z n)| ≤ ‖e₀‖ * ‖z n‖ := abs_real_inner_le_norm _ _
                  _ = ‖z n‖ := by rw [he₀_norm, one_mul]
                  _ ≤ ‖z‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero z n⟩⟩
          map_add' := fun z₁ z₂ => lp.ext (funext fun n => inner_add_right _ _ _)
          map_smul' := fun c z => lp.ext (funext fun n => real_inner_smul_right _ _ _) }
        1
        (fun z => by
          rw [one_mul]
          refine lp.norm_le_of_forall_le (norm_nonneg z) fun n => ?_
          change ‖inner ℝ e₀ (z n)‖ ≤ ‖z‖
          rw [Real.norm_eq_abs]
          calc |inner ℝ e₀ (z n)| ≤ ‖e₀‖ * ‖z n‖ := abs_real_inner_le_norm _ _
            _ = ‖z n‖ := by rw [he₀_norm, one_mul]
            _ ≤ ‖z‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero z n)
    refine ⟨π₀.comp (P₀.comp ι₀), ?_, ?_⟩
    · intro y
      have hvan : IsVanishingSeq (P₀ (ι₀ y)) := hP₀ran (ι₀ y)
      have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) => inner ℝ e₀ v) :=
        continuous_const.inner continuous_id
      have h0 : Filter.Tendsto (fun n : ℕ => inner ℝ e₀ (P₀ (ι₀ y) n))
          Filter.atTop (nhds (inner ℝ e₀ (0 : EuclideanSpace ℝ (Fin d)))) :=
        (hcont.tendsto 0).comp hvan
      rw [inner_zero_right] at h0
      exact h0
    · intro y hy
      have hvan : IsVanishingSeq (ι₀ y) := by
        change Filter.Tendsto (fun n : ℕ => y n • e₀) Filter.atTop (nhds (0 : EuclideanSpace ℝ (Fin d)))
        simpa using hy.smul_const e₀
      have hfix := hP₀fix (ι₀ y) hvan
      ext n
      change inner ℝ e₀ (P₀ (ι₀ y) n) = y n
      rw [hfix]
      change inner ℝ e₀ (y n • e₀) = y n
      rw [real_inner_smul_right, he₀_inner, mul_one]

end PhillipsWhitley

end SecondNumericalIndexCKL2AndItsDual
