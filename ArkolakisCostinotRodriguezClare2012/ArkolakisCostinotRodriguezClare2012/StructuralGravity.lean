/-
Copyright (c) 2026 Antonio Mele. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Mele
-/
import ArkolakisCostinotRodriguezClare2012.Proposition1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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
