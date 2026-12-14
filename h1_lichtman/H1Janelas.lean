/-
# Os arcos maiores: as cotas de janela na forma de `arco_total`   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo traduz `janela_Ddc`, `janela_Cdc_triv` e
  `janela_Cdc_ref` nas hipóteses hVD, hVC', hVC de `arco_total` (janelas de comprimento 2πa,
  a = w_c·MN ≥ MN), com constantes que não dependem da célula.

DEFINIÇÕES
  VDf  = (#Gs)²·(1 + 4K(1 + log K)/(2πMN))·Lc²·K(1 + log K)³.
  VCf' = q⁶·VDf.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `razao_janela` : X ≤ a ⟹ 2πa + B ≤ 2πa(1 + B/(2πX)).
  * `hVD_ok`   : ∫ de |Ddc|² em cada janela ≤ 2πa·VDf.
  * `hVC'_ok`  : ∫ de |Cdc c|² em cada janela ≤ 2πa·VCf'.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1CotaB
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

open CotaDoVazamento

theorem janela_reescrita {a j ω : ℝ} :
    -(2 * Real.pi * a) * (j + ω) = -(2 * Real.pi * a) * (j + 1 + ω) + 2 * Real.pi * a := by ring

theorem razao_janela {a X B : ℝ} (hX : 0 < X) (haX : X ≤ a) (hB : 0 ≤ B) :
    2 * Real.pi * a + B ≤ 2 * Real.pi * a * (1 + B / (2 * Real.pi * X)) := by
  have hpi := Real.pi_pos
  have ha : 0 < a := lt_of_lt_of_le hX haX
  rw [mul_add, mul_one]
  have : B ≤ 2 * Real.pi * a * (B / (2 * Real.pi * X)) := by
    rw [mul_div_assoc']
    rw [le_div_iff₀ (by positivity)]
    have : 2 * Real.pi * X ≤ 2 * Real.pi * a := by nlinarith
    nlinarith
  linarith

/-- **hVD na forma de `arco_total`.** -/
theorem hVD_ok (D : Dados) {Lc : ℝ} (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hb : ∀ n, |D.b n| ≤ Lc) (θ β : ℝ) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Icc 1 K) {X a : ℝ} (hX : 0 < X) (haX : X ≤ a) (j ω : ℝ) :
    ∫ t in (-(2 * Real.pi * a) * (j + 1 + ω))..(-(2 * Real.pi * a) * (j + ω)), ‖D.Ddc θ β t‖ ^ 2
      ≤ 2 * Real.pi * a * ((D.Gs.card : ℝ) ^ 2 * (1 + 4 * (K : ℝ) * (1 + Real.log K) / (2 * Real.pi * X)) *
          (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))) := by
  have hpi := Real.pi_pos
  have ha : 0 < a := lt_of_lt_of_le hX haX
  rw [janela_reescrita (a := a) (j := j) (ω := ω)]
  have h := janela_Ddc D hη0 hη1 hb θ β hK1 hK (-(2 * Real.pi * a) * (j + 1 + ω)) (2 * Real.pi * a)
    (by positivity)
  refine h.trans ?_
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
  have hB : 0 ≤ 4 * (K : ℝ) * (1 + Real.log K) := by positivity
  have hr := razao_janela hX haX hB
  have hc : 0 ≤ Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3) := by positivity
  calc (D.Gs.card : ℝ) ^ 2 * ((2 * Real.pi * a + 4 * (K : ℝ) * (1 + Real.log K)) *
        (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3)))
      ≤ (D.Gs.card : ℝ) ^ 2 * ((2 * Real.pi * a * (1 + 4 * (K : ℝ) * (1 + Real.log K) / (2 * Real.pi * X))) *
        (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))) := by gcongr
    _ = _ := by ring

/-- **hVC' na forma de `arco_total`.** -/
theorem hVC'_ok (D : Dados) {Lc : ℝ} (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hb : ∀ n, |D.b n| ≤ Lc) {ε β M N : ℝ} {j₀ : ℤ} {q : ℕ} [NeZero q] (c : ℕ × ℕ × ℕ)
    {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Icc 1 K) {X a : ℝ} (hX : 0 < X)
    (haX : X ≤ a) (j ω : ℝ) :
    ∫ t in (-(2 * Real.pi * a) * (j + 1 + ω))..(-(2 * Real.pi * a) * (j + ω)),
        ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
      ≤ 2 * Real.pi * a * ((q : ℝ) ^ 6 * ((D.Gs.card : ℝ) ^ 2 *
          (1 + 4 * (K : ℝ) * (1 + Real.log K) / (2 * Real.pi * X)) *
          (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3)))) := by
  have hpi := Real.pi_pos
  have ha : 0 < a := lt_of_lt_of_le hX haX
  rw [janela_reescrita (a := a) (j := j) (ω := ω)]
  have h := janela_Cdc_triv D hη0 hη1 hb (ε := ε) (β := β) (M := M) (N := N) (j₀ := j₀) (q := q) c
    hK1 hK (-(2 * Real.pi * a) * (j + 1 + ω)) (2 * Real.pi * a) (by positivity)
  refine h.trans ?_
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
  have hB : 0 ≤ 4 * (K : ℝ) * (1 + Real.log K) := by positivity
  have hr := razao_janela hX haX hB
  have hc : 0 ≤ Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3) := by positivity
  have hGc : ((D.Gc ε c).card : ℝ) ≤ D.Gs.card := by
    exact_mod_cast card_le_card (filter_subset _ _)
  calc (q : ℝ) ^ 3 * ((q : ℝ) ^ 3 * (((D.Gc ε c).card : ℝ) ^ 2 *
        ((2 * Real.pi * a + 4 * (K : ℝ) * (1 + Real.log K)) * (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3)))))
      ≤ (q : ℝ) ^ 3 * ((q : ℝ) ^ 3 * ((D.Gs.card : ℝ) ^ 2 *
        ((2 * Real.pi * a * (1 + 4 * (K : ℝ) * (1 + Real.log K) / (2 * Real.pi * X))) *
          (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))))) := by gcongr
    _ = _ := by ring

end H1Lichtman

#print axioms H1Lichtman.hVD_ok
#print axioms H1Lichtman.hVC'_ok
