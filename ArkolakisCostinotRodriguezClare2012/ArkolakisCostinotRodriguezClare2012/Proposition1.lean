/-
Copyright (c) 2026 Antonio Mele. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Mele
-/
import ArkolakisCostinotRodriguezClare2012.Model
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Domestic expenditure and the gains from trade

Arkolakis, Costinot and Rodríguez-Clare (2012), Appendix A1 of the MIT manuscript.
The macro proof starts from the price envelope and relative import demand. Differentiating
the adding-up and numeraire restrictions in `Model` lets us eliminate foreign cost changes.
The resulting welfare identity holds all along the path, including its endpoints.
-/

namespace ArkolakisCostinotRodriguezClare2012

open Set

namespace MacroPath

variable (m : MacroPath) {s : ℝ}

/-- Step 4. Weight relative demand by expenditure shares and sum over exporters. -/
theorem weighted_ces (hs : s ∈ Icc (0 : ℝ) 1) :
    -(m.lam' m.j s / m.lam m.j s) =
      m.ε * ∑ i, m.lam i s * (m.c' i s / m.c i s) := by
  calc
    _ = (∑ i, m.lam' i s) - (∑ i, m.lam i s) * (m.lam' m.j s / m.lam m.j s) := by
      rw [m.sum_lam' hs, m.sum_lam hs, one_mul, zero_sub]
    _ = _ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h := m.ces i hs
      rw [m.c'_domestic hs, zero_div, sub_zero] at h
      rw [← mul_div_cancel₀ (m.lam' i s) (m.lam_pos i hs).ne', ← mul_sub, h, mul_left_comm]

/-- Step 4. The price envelope turns the weighted cost change into price inflation. -/
theorem price_ratio (hs : s ∈ Icc (0 : ℝ) 1) :
    m.P' s / m.P s = -(1 / m.ε) * (m.lam' m.j s / m.lam m.j s) := by
  have h := m.weighted_ces hs
  rw [← m.envelope hs] at h
  rw [neg_mul, ← mul_neg, h, one_div, inv_mul_cancel_left₀ m.hε.ne]

/-- The domestic share's logarithmic derivative, with one-sided derivatives at the ends. -/
theorem hasDeriv_log_lam (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (Real.log ∘ m.lam m.j) (m.lam' m.j s / m.lam m.j s) (Icc 0 1) s :=
  (m.hasDeriv_lam m.j hs).log (m.lam_pos m.j hs).ne'

/-- Logarithmic price response in terms of the domestic share's growth rate. -/
theorem hasDeriv_log_P (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (Real.log ∘ m.P) (-(1 / m.ε) * (m.lam' m.j s / m.lam m.j s))
      (Icc 0 1) s := by
  rw [← m.price_ratio hs]
  exact (m.hasDeriv_P hs).log (m.P_pos hs).ne'

/-- Fixed nominal income reverses the price response in real income. -/
theorem hasDeriv_log_W (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (Real.log ∘ m.W) ((1 / m.ε) * (m.lam' m.j s / m.lam m.j s))
      (Icc 0 1) s := by
  have h := (m.hasDeriv_log_P hs).const_sub (Real.log (m.Y 0))
  rw [neg_mul, neg_neg] at h
  refine h.congr_of_mem (fun t ht ↦ ?_) hs
  change Real.log (m.Y t / m.P t) = Real.log (m.Y 0) - Real.log (m.P t)
  rw [Real.log_div (m.Y_pos ht).ne' (m.P_pos ht).ne', m.Y_const ht]

/-- Step 5. The log welfare difference adjusted for the domestic share is constant. -/
theorem log_W_invariant (hs : s ∈ Icc (0 : ℝ) 1) :
    Real.log (m.W s) - (1 / m.ε) * Real.log (m.lam m.j s) =
      Real.log (m.W 0) - (1 / m.ε) * Real.log (m.lam m.j 0) := by
  let f := fun t ↦ Real.log (m.W t) - (1 / m.ε) * Real.log (m.lam m.j t)
  have hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Icc 0 1) t := by
    intro t ht
    exact ((m.hasDeriv_log_W ht).sub
      ((m.hasDeriv_log_lam ht).const_mul (1 / m.ε))).congr_deriv (sub_self _)
  apply constant_of_derivWithin_zero (f := f)
    (fun t ht ↦ (hf t ht).differentiableWithinAt) _ s hs
  intro t ht
  have ht' := Ico_subset_Icc_self ht
  exact (hf t ht').derivWithin (uniqueDiffOn_Icc_zero_one t ht')

/-- **Proposition 1**, log form of manuscript (9). -/
theorem proposition1_log :
    Real.log (m.W 1 / m.W 0) = (1 / m.ε) * Real.log (m.lam m.j 1 / m.lam m.j 0) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  rw [Real.log_div (m.W_pos h₁).ne' (m.W_pos h₀).ne',
    Real.log_div (m.lam_pos m.j h₁).ne' (m.lam_pos m.j h₀).ne', mul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp (m.log_W_invariant h₁)

/-- **Proposition 1** (9). The share ratio and the trade elasticity determine welfare changes. -/
theorem proposition1 :
    m.W 1 / m.W 0 = (m.lam m.j 1 / m.lam m.j 0) ^ (1 / m.ε) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hshare := div_pos (m.lam_pos m.j h₁) (m.lam_pos m.j h₀)
  apply Real.log_injOn_pos (div_pos (m.W_pos h₁) (m.W_pos h₀)) (Real.rpow_pos_of_pos hshare _)
  rw [Real.log_rpow hshare, m.proposition1_log]

/-- **Corollary 1** (10), conditional on a unit terminal domestic share. -/
theorem corollary1 (h : m.lam m.j 1 = 1) :
    m.W 1 / m.W 0 = m.lam m.j 0 ^ (-(1 / m.ε)) := by
  rw [m.proposition1, h, one_div (m.lam m.j 0), Real.rpow_neg_eq_inv_rpow]

open Filter Topology

/-- **Corollary 1** as a limit. With multiple exporters and positive bilateral shares,
autarky lies on the boundary. Keep the initial share and elasticity fixed across paths. -/
theorem tendsto_autarky (paths : ℕ → MacroPath) {lam ε : ℝ}
    (h₀ : ∀ k, (paths k).lam (paths k).j 0 = lam) (hε : ∀ k, (paths k).ε = ε)
    (h₁ : Tendsto (fun k ↦ (paths k).lam (paths k).j 1) atTop (𝓝 1)) :
    Tendsto (fun k ↦ (paths k).W 1 / (paths k).W 0) atTop (𝓝 (lam ^ (-(1 / ε)))) := by
  have hlam : 0 < lam := by
    rw [← h₀ 0]
    exact (paths 0).lam_pos _ (left_mem_Icc.mpr zero_le_one)
  have h := (h₁.div_const lam).rpow_const (p := 1 / ε) (.inl (one_div_ne_zero hlam.ne'))
  rw [one_div lam, ← Real.rpow_neg_eq_inv_rpow] at h
  refine h.congr fun k ↦ ?_
  rw [(paths k).proposition1, h₀ k, hε k]

end MacroPath

/-- The fraction of real income lost when moving to autarky, from manuscript (10). -/
noncomputable def GFT (lam ε : ℝ) : ℝ := 1 - lam ^ (-(1 / ε))

/-- Gains are strictly between zero and one whenever domestic and foreign goods are consumed. -/
theorem GFT_mem_Ioo {lam ε : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hε : ε < 0) :
    GFT lam ε ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr (Real.rpow_lt_one hlam.1.le hlam.2 (neg_pos.mpr (one_div_neg.mpr hε))),
    sub_lt_self _ (Real.rpow_pos_of_pos hlam.1 _)⟩

/-- There is no loss from autarky when the domestic share is already one. -/
theorem GFT_one (ε : ℝ) : GFT 1 ε = 0 := by
  rw [GFT, Real.one_rpow, sub_self]

/-- Gains decrease strictly with the domestic share at fixed trade elasticity. -/
theorem GFT_strictAntiOn_share {ε : ℝ} (hε : ε < 0) :
    StrictAntiOn (fun lam ↦ GFT lam ε) (Ioc (0 : ℝ) 1) := by
  intro x hx y _ hxy
  exact sub_lt_sub_left (Real.rpow_lt_rpow hx.1.le hxy (neg_pos.mpr (one_div_neg.mpr hε))) _

/-- Gains increase strictly with the reciprocal of the absolute trade elasticity. -/
theorem GFT_lt_of_inv_abs_lt {lam ε δ : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hε : ε < 0) (hδ : δ < 0) (h : 1 / |ε| < 1 / |δ|) : GFT lam ε < GFT lam δ := by
  rw [abs_of_neg hε, abs_of_neg hδ, one_div_neg_eq_neg_one_div, one_div_neg_eq_neg_one_div] at h
  exact sub_lt_sub_left (Real.rpow_lt_rpow_of_exponent_gt hlam.1 hlam.2 h) _

/-- Equivalently, gains rise with the signed elasticity on the negative half-line. -/
theorem GFT_strictMonoOn_elasticity {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (GFT lam) (Iio 0) := by
  intro ε hε δ hδ h
  apply GFT_lt_of_inv_abs_lt hlam hε hδ
  rw [abs_of_neg hε, abs_of_neg hδ]
  exact one_div_lt_one_div_of_lt (neg_pos.mpr hδ) (neg_lt_neg h)

end ArkolakisCostinotRodriguezClare2012
