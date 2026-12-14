/-
# As massas V_i dos intervalos de primos   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Primeiro passo da montagem assintótica a partir de `h96_final`:
  as massas V_i = Σ_{p ∈ P_i} 1/p, por Mertens explícito (já provado na cota do vazamento).

DEFINIÇÕES
  * (nenhuma nova) Vi, V de H13Estados; lam, Pint de VazamentoRamare.

O QUE ESTÁ PROVADO (com λ_i ≥ 100 para os índices usados)
  * `Vi_ge` : 1/3 ≤ V_i.     * `Vi_le` : V_i ≤ 1.     * `Vi_pos'` : 0 < V_i.
  * `prod_fator_le` : para a ≥ 0, ∏_{i ∈ J} (1 + a/V_i) ≤ (1 + 3a)^{|J|}.
  * `V_cotas` : (1/3)^{|J|} ≤ V ≤ 1.     * `V_pos'` : 0 < V.

HIPÓTESES (não provadas aqui)
  * nenhuma além de λ_i ≥ 100.

DE ONDE VÊM AS HIPÓTESES
  * `soma_inv_Pint` (VazamentoExcepcional) e `soma_inv_Pint_le` (VazamentoBloco): Mertens explícito
    da PaperLib (Turán–Kubilius), Σ_{p∈P_j} 1/p = ln 2 ± 30/λ_j.
-/
import H13H96Final
import VazamentoExcepcional
import VazamentoBloco
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-- **`V_i ≥ 1/3`** quando `λ_i ≥ 100` (Mertens explícito `soma_inv_Pint`). -/
theorem Vi_ge {i : ℕ} (hl : 100 ≤ lam O.α O.x i) : (1 : ℝ) / 3 ≤ O.Vi i := by
  have h2 : Real.log 2 ≤ lam O.α O.x i := by
    have := Real.log_two_lt_d9; linarith
  have h := soma_inv_Pint (α := O.α) (x := O.x) (j := i) h2
  have hl0 : 0 < lam O.α O.x i := by linarith
  have h30 : 30 / lam O.α O.x i ≤ 3 / 10 := by
    rw [div_le_iff₀ hl0]; linarith
  have := Real.log_two_gt_d9
  unfold Vi
  linarith

/-- **`V_i ≤ 1`** quando `λ_i ≥ 100`. -/
theorem Vi_le {i : ℕ} (hl : 100 ≤ lam O.α O.x i) : O.Vi i ≤ 1 := by
  have h2 : Real.log 2 ≤ lam O.α O.x i := by
    have := Real.log_two_lt_d9; linarith
  have h := soma_inv_Pint_le (α := O.α) (x := O.x) (j := i) h2
  have hl0 : 0 < lam O.α O.x i := by linarith
  have h30 : 30 / lam O.α O.x i ≤ 3 / 10 := by
    rw [div_le_iff₀ hl0]; linarith
  have := Real.log_two_lt_d9
  unfold Vi
  linarith

theorem Vi_pos' {i : ℕ} (hl : 100 ≤ lam O.α O.x i) : 0 < O.Vi i :=
  lt_of_lt_of_le (by norm_num) (Vi_ge hl)

/-- **O fator dos estados de memória**: `∏_i (1 + a/V_i) ≤ (1 + 3a)^{|J|}`. -/
theorem prod_fator_le (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) {a : ℝ} (ha : 0 ≤ a) :
    ∏ i : O.J, (1 + a / O.Vi i) ≤ (1 + 3 * a) ^ O.J.card := by
  have hc : (Finset.univ : Finset O.J).card = O.J.card := by simp
  rw [← hc, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · have := Vi_pos' (hl i i.2); positivity
  · have hv := Vi_ge (hl i i.2)
    have hv0 : 0 < O.Vi i := lt_of_lt_of_le (by norm_num) hv
    have : a / O.Vi i ≤ 3 * a := by
      rw [div_le_iff₀ hv0]; nlinarith
    linarith

/-- **`(1/3)^{|J|} ≤ V ≤ 1`**. -/
theorem V_cotas (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) :
    ((1 : ℝ) / 3) ^ O.J.card ≤ O.V ∧ O.V ≤ 1 := by
  have hc : (Finset.univ : Finset O.J).card = O.J.card := by simp
  constructor
  · rw [← hc, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => by norm_num) (fun i _ => Vi_ge (hl i i.2))
  · unfold V
    exact Finset.prod_le_one₀ (fun i _ => (Vi_pos' (hl i i.2)).le) (fun i _ => Vi_le (hl i i.2))

theorem V_pos' (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) : 0 < O.V :=
  lt_of_lt_of_le (by positivity) (V_cotas hl).1

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.prod_fator_le
#print axioms H1Lichtman.DadosOp.V_cotas
