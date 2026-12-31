/-
Copyright (c) 2026 Antonio Mele. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Mele
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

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
