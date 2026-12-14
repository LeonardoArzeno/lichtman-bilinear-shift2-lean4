/-
# Ferramentas assintóticas em L = ln x   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Montagem assintótica a partir de `h96_final`:
  as comparações entre potências de L, ln L e exp(b·L^γ), na forma "para L grande".

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (para L suficientemente grande, isto é, ∀ᶠ L em atTop)
  * `ev_pot_le_exp` : c·L^a ≤ exp(b·L^γ)            (b, γ > 0).
  * `ev_pot_le_pot` : c·L^a ≤ L^b                    (a < b).
  * `ev_log_le_pot` : c·ln L ≤ L^γ                   (γ > 0).
  * `ev_const_le_pot` : c ≤ L^γ                      (γ > 0).
  * `ev_pot_exp_neg` : L^a·exp(−b·L^γ) ≤ L^{−A}      (b, γ > 0).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * Mathlib: `isLittleO_rpow_exp_pos_mul_atTop`, `isLittleO_log_rpow_atTop`, `tendsto_rpow_atTop`.
-/
import H13CblocoY
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter Topology

namespace H1Lichtman

/-! ## Ferramentas assintóticas em L → ∞ -/

/-- `c·L^a ≤ exp(b·L^γ)` para L grande (b, γ > 0). -/
theorem ev_pot_le_exp (a c : ℝ) {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, c * L ^ a ≤ Real.exp (b * L ^ γ) := by
  have h1 := (isLittleO_rpow_exp_pos_mul_atTop (a / γ) hb)
  have ht : Tendsto (fun L : ℝ => L ^ γ) atTop atTop := tendsto_rpow_atTop hγ
  have h5 := (h1.comp_tendsto ht).def (c := 1 / (|c| + 1)) (by positivity)
  filter_upwards [h5, eventually_gt_atTop (0 : ℝ)] with L hL hL0
  simp only [Function.comp, Real.norm_eq_abs] at hL
  have hp : (L ^ γ) ^ (a / γ) = L ^ a := by
    rw [← Real.rpow_mul hL0.le]; congr 1; field_simp
  rw [hp, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hL0 _)] at hL
  have hc1 : 0 < |c| + 1 := by positivity
  have hLa : 0 < L ^ a := Real.rpow_pos_of_pos hL0 _
  calc c * L ^ a ≤ |c| * L ^ a := mul_le_mul_of_nonneg_right (le_abs_self c) hLa.le
    _ ≤ (|c| + 1) * L ^ a := mul_le_mul_of_nonneg_right (by linarith) hLa.le
    _ ≤ (|c| + 1) * (1 / (|c| + 1) * Real.exp (b * L ^ γ)) :=
        mul_le_mul_of_nonneg_left hL hc1.le
    _ = Real.exp (b * L ^ γ) := by field_simp

/-- `c·L^a ≤ L^b` para L grande (a < b). -/
theorem ev_pot_le_pot (c : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ L : ℝ in atTop, c * L ^ a ≤ L ^ b := by
  have ht : Tendsto (fun L : ℝ => L ^ (b - a)) atTop atTop := tendsto_rpow_atTop (by linarith)
  filter_upwards [ht.eventually_ge_atTop (|c|), eventually_gt_atTop (0 : ℝ)] with L hL hL0
  have hLa : 0 < L ^ a := Real.rpow_pos_of_pos hL0 _
  have e : L ^ b = L ^ (b - a) * L ^ a := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  rw [e]
  calc c * L ^ a ≤ |c| * L ^ a := mul_le_mul_of_nonneg_right (le_abs_self c) hLa.le
    _ ≤ L ^ (b - a) * L ^ a := mul_le_mul_of_nonneg_right hL hLa.le

/-- `c·ln L ≤ L^γ` para L grande (γ > 0). -/
theorem ev_log_le_pot (c : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, c * Real.log L ≤ L ^ γ := by
  have h1 := (isLittleO_log_rpow_atTop hγ).def (c := 1 / (|c| + 1)) (by positivity)
  filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with L hL hL1
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog,
    abs_of_pos (Real.rpow_pos_of_pos hL0 _)] at hL
  have hc1 : 0 < |c| + 1 := by positivity
  calc c * Real.log L ≤ |c| * Real.log L := mul_le_mul_of_nonneg_right (le_abs_self c) hlog
    _ ≤ (|c| + 1) * Real.log L := mul_le_mul_of_nonneg_right (by linarith) hlog
    _ ≤ (|c| + 1) * (1 / (|c| + 1) * L ^ γ) := mul_le_mul_of_nonneg_left hL hc1.le
    _ = L ^ γ := by field_simp

/-- `c ≤ L^γ` para L grande (γ > 0). -/
theorem ev_const_le_pot (c : ℝ) {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ L : ℝ in atTop, c ≤ L ^ γ :=
  (tendsto_rpow_atTop hγ).eventually_ge_atTop c

/-- `L^a·exp(−b·L^γ) ≤ L^{−A}` para L grande (b, γ > 0). -/
theorem ev_pot_exp_neg (a A : ℝ) {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, L ^ a * Real.exp (-(b * L ^ γ)) ≤ L ^ (-A) := by
  filter_upwards [ev_pot_le_exp (a + A) 1 hb hγ, eventually_gt_atTop (0 : ℝ)] with L hL hL0
  rw [one_mul] at hL
  have hE : 0 < Real.exp (b * L ^ γ) := Real.exp_pos _
  have hmA : 0 < L ^ (-A) := Real.rpow_pos_of_pos hL0 _
  have e : L ^ a = L ^ (-A) * L ^ (a + A) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hE, e]
  exact mul_le_mul_of_nonneg_left hL hmA.le

end H1Lichtman

#print axioms H1Lichtman.ev_pot_le_exp
#print axioms H1Lichtman.ev_pot_le_pot
#print axioms H1Lichtman.ev_log_le_pot
#print axioms H1Lichtman.ev_pot_exp_neg
