/-
# Contagem ponderada dos r ruins: de uma cota por intervalo para maj1 e maj2   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3". Peça do §10 de Lichtman (arXiv 2611.28392): se uma soma
  ponderada sobre pontos com posição r obedece a uma cota por intervalo (comprimento vezes K, mais
  E), então a mesma soma com o peso maj1 + maj2 de H13BomEstado obedece à cota K·(len1 + len2) +
  E·(número ponderado de intervalos). É a linearidade que leva a Corolário 10.1 (uma caixa por vez)
  à soma sobre os estados ruins.

DEFINIÇÕES
  cntF P q ρ g        = Σ_{p ∈ P} q(p)·g(ρ(p))  (contagem ponderada, posição ρ).
  CotaIntervalo P q ρ K E : para todo a ≤ b, cntF P q ρ [a ≤ · ≤ b] ≤ K·(b − a) + E.
  num1 t, numPar, num2 t  : o número ponderado de intervalos de maj1, de somaPar e de maj2.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cntF_sum`, `cntF_smul`, `cntF_ite`, `cntF_mono` : linearidade e monotonia.
  * `cntF_cob` : CotaIntervalo ⟹ cntF(cob n δ) ≤ K·lenCob n δ + E·(n+1)  (δ ≥ 0).
  * `cntF_maj1` : CotaIntervalo ⟹ cntF(maj1 t) ≤ K·len1 t + E·num1 t  (Y > 0).
  * `cntF_maj2` : CotaIntervalo ⟹ cntF(maj2 t) ≤ K·len2 t + E·num2 t  (V_i > 0).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * CotaIntervalo vem da Corolário 10.1 (H13Cor101) no arquivo seguinte.
-/
import H13Cor101
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-- `Σ_{p ∈ P} q(p)·g(ρ(p))`. -/
noncomputable def cntF {ι : Type*} (P : Finset ι) (q ρ : ι → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ p ∈ P, q p * g (ρ p)

/-- A cota por intervalo. -/
def CotaIntervalo {ι : Type*} (P : Finset ι) (q ρ : ι → ℝ) (K E : ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → cntF P q ρ (indI a b) ≤ K * (b - a) + E

section Linear

variable {ι : Type*} {P : Finset ι} {q ρ : ι → ℝ}

theorem cntF_sum {κ : Type*} (s : Finset κ) (G : κ → ℝ → ℝ) :
    cntF P q ρ (fun r => ∑ i ∈ s, G i r) = ∑ i ∈ s, cntF P q ρ (G i) := by
  unfold cntF
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem cntF_smul (c : ℝ) (G : ℝ → ℝ) :
    cntF P q ρ (fun r => c * G r) = c * cntF P q ρ G := by
  unfold cntF
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem cntF_ite (c : Prop) [Decidable c] (G : ℝ → ℝ) :
    cntF P q ρ (fun r => if c then G r else 0) = if c then cntF P q ρ G else 0 := by
  split_ifs <;> simp [cntF]

theorem cntF_mono (hq : ∀ p ∈ P, 0 ≤ q p) {g h : ℝ → ℝ} (hgh : ∀ p ∈ P, g (ρ p) ≤ h (ρ p)) :
    cntF P q ρ g ≤ cntF P q ρ h :=
  Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hgh p hp) (hq p hp)

theorem cntF_cob {K E : ℝ} (hI : CotaIntervalo P q ρ K E) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    cntF P q ρ (cob n δ) ≤ K * lenCob n δ + E * (n + 1) := by
  have e : cob n δ = fun r => ∑ j ∈ Finset.Icc (0 : ℤ) n,
      indI (((j : ℝ) - δ) / n) (((j : ℝ) + δ) / n) r := rfl
  rw [e, cntF_sum]
  have hab : ∀ j : ℤ, ((j : ℝ) - δ) / n ≤ ((j : ℝ) + δ) / n := by
    intro j
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc ∑ j ∈ Finset.Icc (0 : ℤ) n, cntF P q ρ (indI (((j : ℝ) - δ) / n) (((j : ℝ) + δ) / n))
      ≤ ∑ j ∈ Finset.Icc (0 : ℤ) n, (K * ((((j : ℝ) + δ) / n) - (((j : ℝ) - δ) / n)) + E) :=
        Finset.sum_le_sum fun j _ => hI _ _ (hab j)
    _ = K * lenCob n δ + E * (n + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Int.card_Icc,
          nsmul_eq_mul]
        unfold lenCob
        congr 1
        have h' : ((n : ℤ) + 1 - 0).toNat = n + 1 := by omega
        rw [h']; push_cast; ring

end Linear

namespace DadosOp

variable (O : DadosOp)

/-- O número ponderado de intervalos de `maj1`. -/
noncomputable def num1 (t : O.J → Fin (O.nA + 1) → ℕ) : ℝ :=
  ∑ l : O.J → Fin (O.nA + 1), ∑ m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊,
    (((m * prodTup (dPos t l) : ℕ) : ℝ) + 1)

open Classical in
/-- O número de intervalos de `somaPar`. -/
noncomputable def numPar (I : Finset ℕ) (t : O.J → Fin (O.nA + 1) → ℕ)
    (tf : (O.J \ I : Finset ℕ) → ℕ) : ℝ :=
  ∑ l : O.J → Fin (O.nA + 1), ∑ l' : O.J → Fin (O.nA + 1),
    ∑ Z ∈ O.prodsZ I (I.sup id), ∑ Z' ∈ O.prodsZ I (I.sup id),
      (if prodTup (dPos t l) * Z ≠ prodTup (dPos t l') * Z' then
        ((O.nPar t l l' Z Z' (∏ i : (O.J \ I : Finset ℕ), tf i) : ℕ) : ℝ) + 1
      else 0)

/-- O número ponderado de intervalos de `maj2`. -/
noncomputable def num2 (t : O.J → Fin (O.nA + 1) → ℕ) : ℝ :=
  ∑ I ∈ O.J.powerset.filter (fun I => I.Nonempty),
    Real.exp (lam O.α O.x (I.sup id) / 4) * ∑ tf ∈ O.escT I, O.pesoTf I tf * O.numPar I t tf

variable {O}

variable {ι : Type*} {P : Finset ι} {q ρ : ι → ℝ}

theorem cntF_maj1 {K E : ℝ} (hI : CotaIntervalo P q ρ K E) (hY : 0 < O.Y)
    (t : O.J → Fin (O.nA + 1) → ℕ) :
    cntF P q ρ (fun r => O.maj1 t r) ≤ K * O.len1 t + E * O.num1 t := by
  have hδ : 0 ≤ O.Y ^ (-(7 / 10 : ℝ)) := Real.rpow_nonneg hY.le _
  have e : (fun r => O.maj1 t r) = fun r => ∑ l : O.J → Fin (O.nA + 1),
      ∑ m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊,
        cob (m * prodTup (dPos t l)) (O.Y ^ (-(7 / 10 : ℝ))) r := rfl
  rw [e, cntF_sum]
  have e2 : ∀ l : O.J → Fin (O.nA + 1),
      cntF P q ρ (fun r => ∑ m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊,
        cob (m * prodTup (dPos t l)) (O.Y ^ (-(7 / 10 : ℝ))) r)
      = ∑ m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊,
          cntF P q ρ (cob (m * prodTup (dPos t l)) (O.Y ^ (-(7 / 10 : ℝ)))) :=
    fun l => cntF_sum _ _
  simp_rw [e2]
  unfold len1 num1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have := cntF_cob hI (m * prodTup (dPos t l)) hδ
  push_cast at this ⊢
  linarith

theorem cntF_somaPar {K E : ℝ} (hI : CotaIntervalo P q ρ K E) (I : Finset ℕ)
    (t : O.J → Fin (O.nA + 1) → ℕ) (tf : (O.J \ I : Finset ℕ) → ℕ) :
    cntF P q ρ (fun r => O.somaPar I t tf r) ≤ K * O.lenPar I t tf + E * O.numPar I t tf := by
  classical
  have hδ : 0 ≤ 100 * Real.exp (-lam O.α O.x (I.sup id)) := by positivity
  unfold somaPar lenPar numPar
  rw [cntF_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [cntF_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l' _ => ?_
  rw [cntF_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Z _ => ?_
  rw [cntF_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Z' _ => ?_
  rw [cntF_ite]
  split_ifs with h
  · exact cntF_cob hI _ hδ
  · simp

theorem cntF_maj2 {K E : ℝ} (hI : CotaIntervalo P q ρ K E) (hV : ∀ i ∈ O.J, 0 < O.Vi i)
    (t : O.J → Fin (O.nA + 1) → ℕ) :
    cntF P q ρ (fun r => O.maj2 t r) ≤ K * O.len2 t + E * O.num2 t := by
  unfold maj2 len2 num2
  rw [cntF_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [cntF_smul, cntF_sum]
  have hpos := (Real.exp_pos (lam O.α O.x (I.sup id) / 4)).le
  calc Real.exp (lam O.α O.x (I.sup id) / 4) *
        ∑ tf ∈ O.escT I, cntF P q ρ (fun r => O.pesoTf I tf * O.somaPar I t tf r)
      ≤ Real.exp (lam O.α O.x (I.sup id) / 4) *
        ∑ tf ∈ O.escT I, O.pesoTf I tf * (K * O.lenPar I t tf + E * O.numPar I t tf) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tf _ => ?_) hpos
        rw [cntF_smul]
        exact mul_le_mul_of_nonneg_left (cntF_somaPar hI I t tf) (pesoTf_nonneg hV I tf)
    _ = K * (Real.exp (lam O.α O.x (I.sup id) / 4) *
          ∑ tf ∈ O.escT I, O.pesoTf I tf * O.lenPar I t tf) +
        E * (Real.exp (lam O.α O.x (I.sup id) / 4) *
          ∑ tf ∈ O.escT I, O.pesoTf I tf * O.numPar I t tf) := by
        have hs : ∑ tf ∈ O.escT I, O.pesoTf I tf * (K * O.lenPar I t tf + E * O.numPar I t tf)
            = K * ∑ tf ∈ O.escT I, O.pesoTf I tf * O.lenPar I t tf
              + E * ∑ tf ∈ O.escT I, O.pesoTf I tf * O.numPar I t tf := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun tf _ => by ring
        rw [hs]; ring

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.cntF_cob
#print axioms H1Lichtman.DadosOp.cntF_maj1
#print axioms H1Lichtman.DadosOp.cntF_maj2
