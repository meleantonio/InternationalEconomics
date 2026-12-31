/-
Copyright (c) 2026 Antonio Mele. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Mele
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option autoImplicit false

/-
Copyright (c) 2026 Antonio Mele. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Mele
-/

/-!
# Paths of expenditure shares and the structural CES economy

Arkolakis, Costinot and Rodríguez-Clare (2012), Appendix A1 and restriction R3′ in the
MIT manuscript. The path fixes an importer and tracks its purchases from all exporters.
The structural economy describes every importer in a single state.
-/

namespace ArkolakisCostinotRodriguezClare2012

open Set

/-- A C¹ path for importer `j`. The last two fields are the price envelope (A10) and
the R3 simplification of relative CES import demand (A13). Derivatives are taken within the closed interval. -/
structure MacroPath where
  n : ℕ
  j : Fin n
  ε : ℝ
  hε : ε < 0
  c : Fin n → ℝ → ℝ
  lam : Fin n → ℝ → ℝ
  P : ℝ → ℝ
  Y : ℝ → ℝ
  c_pos : ∀ i, ∀ {s}, s ∈ Icc (0 : ℝ) 1 → 0 < c i s
  lam_pos : ∀ i, ∀ {s}, s ∈ Icc (0 : ℝ) 1 → 0 < lam i s
  P_pos : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → 0 < P s
  Y_pos : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → 0 < Y s
  c_domestic : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → c j s = c j 0
  Y_const : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → Y s = Y 0
  sum_lam : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → ∑ i, lam i s = 1
  c' : Fin n → ℝ → ℝ
  lam' : Fin n → ℝ → ℝ
  P' : ℝ → ℝ
  hasDeriv_c : ∀ i, ∀ {s}, s ∈ Icc (0 : ℝ) 1 → HasDerivWithinAt (c i) (c' i s) (Icc 0 1) s
  hasDeriv_lam : ∀ i, ∀ {s}, s ∈ Icc (0 : ℝ) 1 →
    HasDerivWithinAt (lam i) (lam' i s) (Icc 0 1) s
  hasDeriv_P : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → HasDerivWithinAt P (P' s) (Icc 0 1) s
  continuous_c' : ∀ i, ContinuousOn (c' i) (Icc 0 1)
  continuous_lam' : ∀ i, ContinuousOn (lam' i) (Icc 0 1)
  continuous_P' : ContinuousOn P' (Icc 0 1)
  envelope : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → P' s / P s = ∑ i, lam i s * (c' i s / c i s)
  ces : ∀ i, ∀ {s}, s ∈ Icc (0 : ℝ) 1 →
    lam' i s / lam i s - lam' j s / lam j s = ε * (c' i s / c i s - c' j s / c j s)

namespace MacroPath

variable (m : MacroPath) {s : ℝ}

/-- Real income at the destination. -/
noncomputable def W (s : ℝ) : ℝ := m.Y s / m.P s

theorem W_pos (hs : s ∈ Icc (0 : ℝ) 1) : 0 < m.W s :=
  div_pos (m.Y_pos hs) (m.P_pos hs)

/-- With another positive supplier, the home share cannot reach one on this path. -/
theorem domestic_lt_one {i : Fin m.n} (hi : i ≠ m.j) (hs : s ∈ Icc (0 : ℝ) 1) :
    m.lam m.j s < 1 := by
  rw [← m.sum_lam hs]
  exact Finset.single_lt_sum hi (Finset.mem_univ _) (Finset.mem_univ _) (m.lam_pos i hs)
    fun k _ _ ↦ (m.lam_pos k hs).le

/-- Constant nominal income has zero derivative, including at the endpoints. -/
theorem hasDeriv_Y (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt m.Y 0 (Icc 0 1) s :=
  (hasDerivWithinAt_const s (Icc 0 1) (m.Y 0)).congr_of_mem (fun _ ht ↦ m.Y_const ht) hs

/-- Fixing the domestic numeraire eliminates the home cost change. -/
theorem c'_domestic (hs : s ∈ Icc (0 : ℝ) 1) : m.c' m.j s = 0 :=
  (uniqueDiffOn_Icc_zero_one s hs).eq_deriv _ (m.hasDeriv_c m.j hs)
    ((hasDerivWithinAt_const s (Icc 0 1) (m.c m.j 0)).congr_of_mem (fun _ ht ↦ m.c_domestic ht) hs)

/-- Differentiating the adding-up constraint gives zero aggregate change in shares. -/
theorem sum_lam' (hs : s ∈ Icc (0 : ℝ) 1) : ∑ i, m.lam' i s = 0 := by
  have h : HasDerivWithinAt (fun t ↦ ∑ i, m.lam i t) (∑ i, m.lam' i s) (Icc 0 1) s :=
    HasDerivWithinAt.fun_sum fun i _ ↦ m.hasDeriv_lam i hs
  exact (uniqueDiffOn_Icc_zero_one s hs).eq_deriv _ h
    ((hasDerivWithinAt_const s (Icc 0 1) (1 : ℝ)).congr_of_mem (fun _ ht ↦ m.sum_lam ht) hs)

end MacroPath

/-- CES gravity primitives for `n` countries. The first index is the exporter. -/
structure StructuralEconomy (n : ℕ) where
  ε : ℝ
  hε : ε < 0
  χ : Fin n → Fin n → ℝ
  N : Fin n → ℝ
  w : Fin n → ℝ
  τ : Fin n → Fin n → ℝ
  L : Fin n → ℝ
  χ_pos : ∀ i j, 0 < χ i j
  N_pos : ∀ i, 0 < N i
  w_pos : ∀ i, 0 < w i
  τ_pos : ∀ i j, 0 < τ i j
  L_pos : ∀ j, 0 < L j

namespace StructuralEconomy

variable {n : ℕ} (e : StructuralEconomy n)

/-- Nominal income is the wage bill. -/
noncomputable def Y (j : Fin n) : ℝ := e.w j * e.L j

/-- Bilateral contribution to the CES sum under restriction R3′. -/
noncomputable def A (i j : Fin n) : ℝ := e.N i * e.χ i j * (e.w i * e.τ i j) ^ e.ε

/-- Sum of bilateral terms for importer `j`. -/
noncomputable def Φ (j : Fin n) : ℝ := ∑ i, e.A i j

/-- Share of expenditure in `j` on goods from `i`. -/
noncomputable def lam (i j : Fin n) : ℝ := e.A i j / e.Φ j

/-- CES price index. -/
noncomputable def P (j : Fin n) : ℝ := e.Φ j ^ (1 / e.ε)

/-- Real income. -/
noncomputable def W (j : Fin n) : ℝ := e.Y j / e.P j

/-- Real income per unit of labour. -/
noncomputable def realWage (j : Fin n) : ℝ := e.w j / e.P j

end StructuralEconomy

end ArkolakisCostinotRodriguezClare2012

/-
Copyright (c) 2026 Antonio Mele. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Mele
-/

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

/-
Copyright (c) 2026 Antonio Mele. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Mele
-/

/-!
# Structural CES gravity and counterfactuals

Arkolakis, Costinot and Rodríguez-Clare (2012), restriction R3′ and Propositions 1–2.
We derive both differential identities from wage and trade-cost paths. For finite shocks
we compare two economies directly, allowing the domestic wage to change.
-/

namespace ArkolakisCostinotRodriguezClare2012

open Set

namespace StructuralEconomy

variable {n : ℕ} (e : StructuralEconomy n)

theorem Y_pos (j : Fin n) : 0 < e.Y j := mul_pos (e.w_pos j) (e.L_pos j)

theorem A_pos (i j : Fin n) : 0 < e.A i j :=
  mul_pos (mul_pos (e.N_pos i) (e.χ_pos i j))
    (Real.rpow_pos_of_pos (mul_pos (e.w_pos i) (e.τ_pos i j)) _)

/-- The importer itself witnesses nonemptiness of the set of suppliers. -/
theorem Φ_pos (j : Fin n) : 0 < e.Φ j :=
  Finset.sum_pos (fun i _ ↦ e.A_pos i j) ⟨j, Finset.mem_univ j⟩

theorem lam_pos (i j : Fin n) : 0 < e.lam i j := div_pos (e.A_pos i j) (e.Φ_pos j)

theorem sum_lam (j : Fin n) : ∑ i, e.lam i j = 1 := by
  unfold lam
  rw [← Finset.sum_div]
  exact div_self (e.Φ_pos j).ne'

/-- Positive foreign supply rules out a unit domestic share in an interior state. -/
theorem domestic_lt_one {i j : Fin n} (hi : i ≠ j) : e.lam j j < 1 := by
  rw [← e.sum_lam j]
  exact Finset.single_lt_sum hi (Finset.mem_univ _) (Finset.mem_univ _) (e.lam_pos i j)
    fun k _ _ ↦ (e.lam_pos k j).le

theorem P_pos (j : Fin n) : 0 < e.P j := Real.rpow_pos_of_pos (e.Φ_pos j) _

theorem W_pos (j : Fin n) : 0 < e.W j := div_pos (e.Y_pos j) (e.P_pos j)

theorem realWage_pos (j : Fin n) : 0 < e.realWage j := div_pos (e.w_pos j) (e.P_pos j)

/-- At autarky, the only term remaining in the CES price index is domestic. -/
noncomputable def autarkyWelfare (j : Fin n) : ℝ := e.Y j / e.A j j ^ (1 / e.ε)

/-- **Corollary 1** (10) for a domestic-only consumption set, even with many countries. -/
theorem autarky_ratio (j : Fin n) :
    e.autarkyWelfare j / e.W j = e.lam j j ^ (-(1 / e.ε)) := by
  rw [autarkyWelfare, W, div_div_div_comm, div_self (e.Y_pos j).ne', P, lam,
    Real.rpow_neg (div_pos (e.A_pos j j) (e.Φ_pos j)).le,
    Real.div_rpow (e.A_pos j j).le (e.Φ_pos j).le, one_div]

/-- The scalar gains function equals the fraction of real income lost in autarky. -/
theorem gains_from_trade (j : Fin n) :
    1 - e.autarkyWelfare j / e.W j = GFT (e.lam j j) e.ε := by
  rw [e.autarky_ratio, GFT]

end StructuralEconomy

/-! ## Deriving the macro hypotheses from structural primitives -/

/-- Wage and bilateral trade-cost paths, with fixed fundamentals and domestic numeraire.
Only wages and trade costs require derivative data. All share and price responses are derived. -/
structure StructuralPath (n : ℕ) where
  j : Fin n
  ε : ℝ
  hε : ε < 0
  χ : Fin n → Fin n → ℝ
  N : Fin n → ℝ
  L : Fin n → ℝ
  χ_pos : ∀ i k, 0 < χ i k
  N_pos : ∀ i, 0 < N i
  L_pos : ∀ k, 0 < L k
  w : Fin n → ℝ → ℝ
  τ : Fin n → Fin n → ℝ → ℝ
  w_pos : ∀ i, ∀ {s}, s ∈ Icc (0 : ℝ) 1 → 0 < w i s
  τ_pos : ∀ i k, ∀ {s}, s ∈ Icc (0 : ℝ) 1 → 0 < τ i k s
  w_domestic : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → w j s = w j 0
  τ_domestic : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → τ j j s = τ j j 0
  w' : Fin n → ℝ → ℝ
  τ' : Fin n → Fin n → ℝ → ℝ
  hasDeriv_w : ∀ i, ∀ {s}, s ∈ Icc (0 : ℝ) 1 → HasDerivWithinAt (w i) (w' i s) (Icc 0 1) s
  hasDeriv_τ : ∀ i k, ∀ {s}, s ∈ Icc (0 : ℝ) 1 →
    HasDerivWithinAt (τ i k) (τ' i k s) (Icc 0 1) s
  continuous_w' : ∀ i, ContinuousOn (w' i) (Icc 0 1)
  continuous_τ' : ∀ i k, ContinuousOn (τ' i k) (Icc 0 1)

namespace StructuralPath

variable {n : ℕ} (p : StructuralPath n) {s : ℝ}

/-- The induced economy. Projection extends the endpoint states outside the interval,
so no positivity or smoothness assumptions are needed there. -/
noncomputable def state (s : ℝ) : StructuralEconomy n where
  ε := p.ε
  hε := p.hε
  χ := p.χ
  N := p.N
  L := p.L
  χ_pos := p.χ_pos
  N_pos := p.N_pos
  L_pos := p.L_pos
  w i := p.w i (projIcc 0 1 zero_le_one s)
  τ i k := p.τ i k (projIcc 0 1 zero_le_one s)
  w_pos i := p.w_pos i (projIcc 0 1 zero_le_one s).property
  τ_pos i k := p.τ_pos i k (projIcc 0 1 zero_le_one s).property

/-- Delivered cost for exporter `i` in the chosen destination. -/
noncomputable def c (i : Fin n) (s : ℝ) : ℝ := p.w i s * p.τ i p.j s

/-- Product rule for the delivered cost. -/
noncomputable def c' (i : Fin n) (s : ℝ) : ℝ :=
  p.w' i s * p.τ i p.j s + p.w i s * p.τ' i p.j s

theorem c_pos (i : Fin n) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < p.c i s :=
  mul_pos (p.w_pos i hs) (p.τ_pos i p.j hs)

theorem hasDeriv_c (i : Fin n) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (p.c i) (p.c' i s) (Icc 0 1) s :=
  (p.hasDeriv_w i hs).mul (p.hasDeriv_τ i p.j hs)

theorem continuous_c' (i : Fin n) : ContinuousOn (p.c' i) (Icc 0 1) := by
  have hw : ContinuousOn (p.w i) (Icc 0 1) :=
    fun _ hs ↦ (p.hasDeriv_w i hs).continuousWithinAt
  have ht : ContinuousOn (p.τ i p.j) (Icc 0 1) :=
    fun _ hs ↦ (p.hasDeriv_τ i p.j hs).continuousWithinAt
  exact ((p.continuous_w' i).mul ht).add (hw.mul (p.continuous_τ' i p.j))

/-- On the interval the structural bilateral term uses the original paths. -/
theorem A_eq (i : Fin n) (hs : s ∈ Icc (0 : ℝ) 1) :
    (p.state s).A i p.j = p.N i * p.χ i p.j * p.c i s ^ p.ε := by
  simp only [StructuralEconomy.A, state, projIcc_of_mem _ hs, c]

/-- Logarithmic delivered cost change. -/
noncomputable def costGrowth (i : Fin n) (s : ℝ) : ℝ := p.c' i s / p.c i s

theorem continuous_costGrowth (i : Fin n) : ContinuousOn (p.costGrowth i) (Icc 0 1) :=
  (p.continuous_c' i).div (fun _ hs ↦ (p.hasDeriv_c i hs).continuousWithinAt)
    (fun _ hs ↦ (p.c_pos i hs).ne')

/-- The bilateral term grows at `ε` times the rate of change of delivered cost. -/
theorem hasDeriv_A (i : Fin n) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ (p.state t).A i p.j)
      ((p.state s).A i p.j * (p.ε * p.costGrowth i s)) (Icc 0 1) s := by
  have h := ((p.hasDeriv_c i hs).rpow_const (p := p.ε)
    (.inl (p.c_pos i hs).ne')).const_mul (p.N i * p.χ i p.j)
  refine (h.congr_of_mem (fun _ ht ↦ p.A_eq i ht) hs).congr_deriv ?_
  rw [Real.rpow_sub_one (p.c_pos i hs).ne', p.A_eq i hs, costGrowth]
  ring

/-- Derivative of the CES sum. -/
noncomputable def Φ' (s : ℝ) : ℝ :=
  ∑ i, (p.state s).A i p.j * (p.ε * p.costGrowth i s)

theorem hasDeriv_Φ (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ (p.state t).Φ p.j) (p.Φ' s) (Icc 0 1) s := by
  unfold StructuralEconomy.Φ Φ'
  exact HasDerivWithinAt.fun_sum fun i _ ↦ p.hasDeriv_A i hs

/-- Logarithmic change in the common denominator of the expenditure shares. -/
noncomputable def ΦGrowth (s : ℝ) : ℝ := p.Φ' s / (p.state s).Φ p.j

theorem continuous_ΦGrowth : ContinuousOn p.ΦGrowth (Icc 0 1) := by
  have hd : ContinuousOn p.Φ' (Icc 0 1) := by
    unfold Φ'
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    have hA : ContinuousOn (fun t ↦ (p.state t).A i p.j) (Icc 0 1) :=
      fun _ hs ↦ (p.hasDeriv_A i hs).continuousWithinAt
    exact hA.mul (continuousOn_const.mul (p.continuous_costGrowth i))
  exact hd.div (fun _ hs ↦ (p.hasDeriv_Φ hs).continuousWithinAt)
    (fun t _ ↦ ((p.state t).Φ_pos p.j).ne')

/-- Differentiating a bilateral share subtracts the common denominator's growth rate. -/
noncomputable def lam' (i : Fin n) (s : ℝ) : ℝ :=
  (p.state s).lam i p.j * (p.ε * p.costGrowth i s - p.ΦGrowth s)

theorem hasDeriv_lam (i : Fin n) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ (p.state t).lam i p.j) (p.lam' i s) (Icc 0 1) s := by
  have hΦ := ((p.state s).Φ_pos p.j).ne'
  refine ((p.hasDeriv_A i hs).fun_div (p.hasDeriv_Φ hs) hΦ).congr_deriv ?_
  rw [lam', StructuralEconomy.lam, ΦGrowth]
  field_simp

theorem continuous_lam' (i : Fin n) : ContinuousOn (p.lam' i) (Icc 0 1) := by
  have hl : ContinuousOn (fun t ↦ (p.state t).lam i p.j) (Icc 0 1) :=
    fun _ hs ↦ (p.hasDeriv_lam i hs).continuousWithinAt
  exact hl.mul ((continuousOn_const.mul (p.continuous_costGrowth i)).sub p.continuous_ΦGrowth)

/-- Derivative of the structural price index. -/
noncomputable def P' (s : ℝ) : ℝ := (p.state s).P p.j * (1 / p.ε * p.ΦGrowth s)

theorem hasDeriv_P (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ (p.state t).P p.j) (p.P' s) (Icc 0 1) s := by
  have hΦ := ((p.state s).Φ_pos p.j).ne'
  refine ((p.hasDeriv_Φ hs).rpow_const (p := 1 / p.ε) (.inl hΦ)).congr_deriv ?_
  have hε : (p.state s).ε = p.ε := rfl
  rw [Real.rpow_sub_one hΦ, P', StructuralEconomy.P, hε, ΦGrowth]
  ring

theorem continuous_P' : ContinuousOn p.P' (Icc 0 1) := by
  have hP : ContinuousOn (fun t ↦ (p.state t).P p.j) (Icc 0 1) :=
    fun _ hs ↦ (p.hasDeriv_P hs).continuousWithinAt
  exact hP.mul (continuousOn_const.mul p.continuous_ΦGrowth)

/-- Hypothesis (i), the price envelope (A10), follows by distributing over the CES sum. -/
theorem envelope (s : ℝ) :
    p.P' s / (p.state s).P p.j = ∑ i, (p.state s).lam i p.j * (p.c' i s / p.c i s) := by
  rw [P', mul_div_cancel_left₀ _ ((p.state s).P_pos p.j).ne', ΦGrowth, Φ',
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [StructuralEconomy.lam, one_div, ← mul_div_assoc, mul_left_comm,
    inv_mul_cancel_left₀ p.hε.ne, div_mul_eq_mul_div, costGrowth]

/-- Hypothesis (ii), R3 simplification of CES relative demand (A13). The common growth term cancels. -/
theorem ces (i : Fin n) (s : ℝ) :
    p.lam' i s / (p.state s).lam i p.j - p.lam' p.j s / (p.state s).lam p.j p.j =
      p.ε * (p.c' i s / p.c i s - p.c' p.j s / p.c p.j s) := by
  rw [lam', lam', mul_div_cancel_left₀ _ ((p.state s).lam_pos i p.j).ne',
    mul_div_cancel_left₀ _ ((p.state s).lam_pos p.j p.j).ne', sub_sub_sub_cancel_right,
    mul_sub, costGrowth, costGrowth]

/-- From the wage and trade-cost data alone, build the path used in Appendix A1. -/
noncomputable def toMacroPath : MacroPath where
  n := n
  j := p.j
  ε := p.ε
  hε := p.hε
  c := p.c
  lam i s := (p.state s).lam i p.j
  P s := (p.state s).P p.j
  Y s := (p.state s).Y p.j
  c_pos i {_} hs := p.c_pos i hs
  lam_pos i {s} _ := (p.state s).lam_pos i p.j
  P_pos {s} _ := (p.state s).P_pos p.j
  Y_pos {s} _ := (p.state s).Y_pos p.j
  c_domestic {s} hs := by rw [c, c, p.w_domestic hs, p.τ_domestic hs]
  Y_const {s} hs := by
    simp only [StructuralEconomy.Y, state, projIcc_of_mem _ hs, projIcc_left, p.w_domestic hs]
  sum_lam {s} _ := (p.state s).sum_lam p.j
  c' := p.c'
  lam' := p.lam'
  P' := p.P'
  hasDeriv_c i {_} hs := p.hasDeriv_c i hs
  hasDeriv_lam i {_} hs := p.hasDeriv_lam i hs
  hasDeriv_P := p.hasDeriv_P
  continuous_c' := p.continuous_c'
  continuous_lam' := p.continuous_lam'
  continuous_P' := p.continuous_P'
  envelope {s} _ := p.envelope s
  ces i {s} _ := p.ces i s

/-- Proposition 1 applied via the two derived differential identities. -/
theorem proposition1 :
    (p.state 1).W p.j / (p.state 0).W p.j =
      ((p.state 1).lam p.j p.j / (p.state 0).lam p.j p.j) ^ (1 / p.ε) :=
  p.toMacroPath.proposition1

end StructuralPath

/-! ## Finite shocks and exact hat algebra

The states may have different wages and trade costs. Fixing domestic trade costs is needed
only for the welfare formula in terms of the domestic share. Market clearing enters only in
the wage equations.
-/

namespace StructuralEconomy

variable {n : ℕ} (e e' : StructuralEconomy n)

/-- Structural parameters held fixed in the counterfactual. -/
structure SameFundamentals : Prop where
  ε_eq : e'.ε = e.ε
  χ_eq : e'.χ = e.χ
  N_eq : e'.N = e.N
  L_eq : e'.L = e.L

/-- Each country's income equals worldwide expenditure on its goods. -/
def BalancedTrade : Prop := ∀ i, e.Y i = ∑ j, e.lam i j * e.Y j

/-- Wage change in country `i`. -/
noncomputable def wHat (i : Fin n) : ℝ := e'.w i / e.w i

/-- Trade-cost change from exporter `i` to importer `j`. -/
noncomputable def tauHat (i j : Fin n) : ℝ := e'.τ i j / e.τ i j

/-- Change in the share of `j`'s expenditure on goods from `i`. -/
noncomputable def lamHat (i j : Fin n) : ℝ := e'.lam i j / e.lam i j

/-- Price-index change in country `j`. -/
noncomputable def PHat (j : Fin n) : ℝ := e'.P j / e.P j

/-- Welfare change in country `j`. -/
noncomputable def WHat (j : Fin n) : ℝ := e'.W j / e.W j

namespace SameFundamentals

variable {e e'}

/-- With fixed labour, the nominal income change is the wage change. -/
theorem Y_eq (h : e.SameFundamentals e') (j : Fin n) :
    e'.Y j = e.wHat e' j * e.Y j := by
  rw [Y, Y, h.L_eq, wHat, ← mul_assoc, div_mul_cancel₀ _ (e.w_pos j).ne']

/-- Only changes in delivered costs affect the bilateral CES term. -/
theorem A_ratio (h : e.SameFundamentals e') (i j : Fin n) :
    e'.A i j / e.A i j = (e.wHat e' i * e.tauHat e' i j) ^ e.ε := by
  rw [A, A, h.N_eq, h.χ_eq, h.ε_eq, mul_div_mul_left _ _ (mul_pos (e.N_pos i) (e.χ_pos i j)).ne',
    wHat, tauHat, div_mul_div_comm, Real.div_rpow (mul_pos (e'.w_pos i) (e'.τ_pos i j)).le
      (mul_pos (e.w_pos i) (e.τ_pos i j)).le]

/-- The common denominator in (11) is the change in the CES sum. -/
theorem Φ_ratio (h : e.SameFundamentals e') (j : Fin n) :
    e'.Φ j / e.Φ j = ∑ k, e.lam k j * (e.wHat e' k * e.tauHat e' k j) ^ e.ε := by
  rw [Φ, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← h.A_ratio, lam, div_mul_eq_mul_div, mul_div_cancel₀ _ (e.A_pos i j).ne']

/-- **Proposition 2** / Appendix B, (B3) for any bilateral share (specialises to (11) for the domestic share in `domestic_lamHat_of_fixed`). -/
theorem lamHat_eq (h : e.SameFundamentals e') (i j : Fin n) :
    e.lamHat e' i j = (e.wHat e' i * e.tauHat e' i j) ^ e.ε /
      (∑ k, e.lam k j * (e.wHat e' k * e.tauHat e' k j) ^ e.ε) := by
  rw [lamHat, lam, lam, div_div_div_comm, h.A_ratio, h.Φ_ratio]

/-- The counterfactual share in levels, using baseline shares as weights. -/
theorem lam_eq (h : e.SameFundamentals e') (i j : Fin n) :
    e'.lam i j = e.lam i j * (e.wHat e' i * e.tauHat e' i j) ^ e.ε /
      (∑ k, e.lam k j * (e.wHat e' k * e.tauHat e' k j) ^ e.ε) := by
  rw [mul_div_assoc, ← h.lamHat_eq, lamHat, mul_div_cancel₀ _ (e.lam_pos i j).ne']

/-- Domestic share change allowing for a change in the cost of home goods. -/
theorem domestic_lamHat (h : e.SameFundamentals e') (j : Fin n) :
    e.lamHat e' j j = (e.wHat e' j * e.tauHat e' j j) ^ e.ε /
      (∑ k, e.lam k j * (e.wHat e' k * e.tauHat e' k j) ^ e.ε) :=
  h.lamHat_eq j j

/-- The normalised domestic formula in (11). -/
theorem domestic_lamHat_of_fixed (h : e.SameFundamentals e') (j : Fin n)
    (hw : e.wHat e' j = 1) (hτ : e.tauHat e' j j = 1) :
    e.lamHat e' j j = (∑ k, e.lam k j * (e.wHat e' k * e.tauHat e' k j) ^ e.ε)⁻¹ := by
  rw [h.domestic_lamHat, hw, hτ, one_mul, Real.one_rpow, one_div]

/-- The price index is the CES sum raised to the reciprocal elasticity. -/
theorem PHat_eq (h : e.SameFundamentals e') (j : Fin n) :
    e.PHat e' j = (∑ k, e.lam k j * (e.wHat e' k * e.tauHat e' k j) ^ e.ε) ^ (1 / e.ε) := by
  rw [PHat, P, P, h.ε_eq, ← Real.div_rpow (e'.Φ_pos j).le (e.Φ_pos j).le, h.Φ_ratio]

/-- With fixed labour, welfare changes in proportion to the real wage. -/
theorem WHat_eq (h : e.SameFundamentals e') (j : Fin n) :
    e.WHat e' j = e.wHat e' j / e.PHat e' j := by
  rw [WHat, W, W, div_div_div_comm, h.Y_eq, mul_div_cancel_right₀ _ (e.Y_pos j).ne', PHat]

/-- **Proposition 1**, (9) for a finite shock with unchanged domestic trade costs.
The domestic wage can move, as its effect on nominal income cancels in the formula. -/
theorem proposition1 (h : e.SameFundamentals e') (j : Fin n) (hτ : e'.τ j j = e.τ j j) :
    e'.W j / e.W j = (e'.lam j j / e.lam j j) ^ (1 / e.ε) := by
  change e.WHat e' j = (e.lamHat e' j j) ^ (1 / e.ε)
  have ht : e.tauHat e' j j = 1 := by rw [tauHat, hτ, div_self (e.τ_pos j j).ne']
  have hw : 0 < e.wHat e' j := div_pos (e'.w_pos j) (e.w_pos j)
  rw [h.WHat_eq, h.PHat_eq, h.domestic_lamHat, ht, mul_one, ← h.Φ_ratio,
    Real.div_rpow (Real.rpow_nonneg hw.le _) (div_pos (e'.Φ_pos j) (e.Φ_pos j)).le,
    one_div, Real.rpow_rpow_inv hw.le e.hε.ne]

/-- **Corollary 1**, (10) conditional on a unit counterfactual domestic share. -/
theorem corollary1 (h : e.SameFundamentals e') (j : Fin n) (hτ : e'.τ j j = e.τ j j)
    (ha : e'.lam j j = 1) : e'.W j / e.W j = e.lam j j ^ (-(1 / e.ε)) := by
  rw [h.proposition1 j hτ, ha, one_div, ← Real.rpow_neg_eq_inv_rpow]

/-- Trade balance rewritten in terms of wage changes and counterfactual shares. -/
theorem wage_eq (h : e.SameFundamentals e') (hb : e'.BalancedTrade) (i : Fin n) :
    e.wHat e' i * e.Y i = ∑ j, e'.lam i j * e.wHat e' j * e.Y j := by
  rw [← h.Y_eq, hb i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, h.Y_eq]

/-- **Proposition 2**, (12) using only baseline shares and incomes and the hats. -/
theorem wage_eq_hats (h : e.SameFundamentals e') (hb : e'.BalancedTrade) (i : Fin n) :
    e.wHat e' i * e.Y i = ∑ j, (e.lam i j * (e.wHat e' i * e.tauHat e' i j) ^ e.ε /
      (∑ k, e.lam k j * (e.wHat e' k * e.tauHat e' k j) ^ e.ε)) * (e.wHat e' j * e.Y j) := by
  rw [h.wage_eq hb]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, h.lam_eq]

end SameFundamentals

end StructuralEconomy

end ArkolakisCostinotRodriguezClare2012

set_option linter.style.longLine false
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.mk
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.n
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.j
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.ε
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.hε
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.c
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.lam
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.P
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.Y
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.c_pos
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.lam_pos
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.P_pos
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.Y_pos
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.c_domestic
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.Y_const
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.sum_lam
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.c'
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.lam'
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.P'
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.hasDeriv_c
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.hasDeriv_lam
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.hasDeriv_P
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.continuous_c'
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.continuous_lam'
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.continuous_P'
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.envelope
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.ces
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.W
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.W_pos
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.domestic_lt_one
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.hasDeriv_Y
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.c'_domestic
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.sum_lam'
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.mk
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.ε
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.hε
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.χ
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.N
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.w
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.τ
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.L
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.χ_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.N_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.w_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.τ_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.L_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.Y
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.A
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.Φ
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.lam
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.P
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.W
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.realWage
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.weighted_ces
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.price_ratio
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.hasDeriv_log_lam
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.hasDeriv_log_P
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.hasDeriv_log_W
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.log_W_invariant
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.proposition1_log
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.proposition1
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.corollary1
#print axioms ArkolakisCostinotRodriguezClare2012.MacroPath.tendsto_autarky
#print axioms ArkolakisCostinotRodriguezClare2012.GFT
#print axioms ArkolakisCostinotRodriguezClare2012.GFT_mem_Ioo
#print axioms ArkolakisCostinotRodriguezClare2012.GFT_one
#print axioms ArkolakisCostinotRodriguezClare2012.GFT_strictAntiOn_share
#print axioms ArkolakisCostinotRodriguezClare2012.GFT_lt_of_inv_abs_lt
#print axioms ArkolakisCostinotRodriguezClare2012.GFT_strictMonoOn_elasticity
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.Y_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.A_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.Φ_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.lam_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.sum_lam
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.domestic_lt_one
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.P_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.W_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.realWage_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.autarkyWelfare
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.autarky_ratio
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.gains_from_trade
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.mk
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.j
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.ε
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.hε
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.χ
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.N
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.L
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.χ_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.N_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.L_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.w
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.τ
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.w_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.τ_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.w_domestic
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.τ_domestic
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.w'
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.τ'
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.hasDeriv_w
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.hasDeriv_τ
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.continuous_w'
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.continuous_τ'
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.state
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.c
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.c'
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.c_pos
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.hasDeriv_c
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.continuous_c'
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.A_eq
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.costGrowth
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.continuous_costGrowth
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.hasDeriv_A
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.Φ'
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.hasDeriv_Φ
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.ΦGrowth
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.continuous_ΦGrowth
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.lam'
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.hasDeriv_lam
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.continuous_lam'
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.P'
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.hasDeriv_P
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.continuous_P'
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.envelope
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.ces
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.toMacroPath
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralPath.proposition1
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.mk
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.ε_eq
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.χ_eq
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.N_eq
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.L_eq
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.BalancedTrade
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.wHat
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.tauHat
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.lamHat
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.PHat
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.WHat
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.Y_eq
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.A_ratio
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.Φ_ratio
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.lamHat_eq
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.lam_eq
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.domestic_lamHat
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.domestic_lamHat_of_fixed
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.PHat_eq
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.WHat_eq
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.proposition1
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.corollary1
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.wage_eq
#print axioms ArkolakisCostinotRodriguezClare2012.StructuralEconomy.SameFundamentals.wage_eq_hats
