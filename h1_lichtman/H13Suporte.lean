/-
# A faixa das escalas Y em que a parte menor não se anula   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Montagem assintótica a partir de `h96_final`: o peso η(a_f/Y)
  limita as escalas Y = 2^j que precisam de cota em `MenoresReduzida`.

DEFINIÇÕES
  * (nenhuma nova) SminPrim (H1Decomposicao); aProd, Afam, Pint, lam (VazamentoRamare).

O QUE ESTÁ PROVADO
  * `SminPrim_eq_zero_of_eta` : se η(a_f/Y) = 0 para toda família f, então SminPrim = 0.
  * `fator_le_aProd` : f(j) ≤ a_f.
  * `escala_de_Smin` : (x ≥ e, J ⊆ [1, nB(α,β,x)] não vazio, Y > 0, η suportada em [1,4])
        SminPrim ≠ 0 ⟹ e^{(ln x)^α}/4 < Y ≤ e^{2(ln x)^β}.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas no enunciado.

DE ONDE VÊM AS HIPÓTESES
  * suporte de η: `ParticaoUnidade` (VazamentoBilinear); `aProd_le_exp` (H1Reducao).
-/
import H13Vi
import H1Reducao
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace Dados

/-- **Fora do suporte de η, a parte menor é zero.** -/
theorem SminPrim_eq_zero_of_eta (D : Dados)
    (h : ∀ f ∈ Afam D.α D.x D.J, D.η ((aProd f : ℝ) / D.Y) = 0) : D.SminPrim = 0 := by
  unfold SminPrim
  refine Finset.sum_eq_zero fun f hf => Finset.sum_eq_zero fun g _ => ?_
  by_cases hc : Nat.Coprime (aProd f) (aProd g)
  · rw [if_pos hc]
    refine Finset.sum_eq_zero fun P _ => Finset.sum_eq_zero fun P' _ => ?_
    by_cases hc2 : Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2
    · rw [if_pos hc2]
      unfold pp peso
      rw [h f hf]
      simp
    · rw [if_neg hc2]
  · rw [if_neg hc]

/-- Um fator divide o produto: `f j ≤ aProd f`. -/
theorem fator_le_aProd {α x : ℝ} {J : Finset ℕ} {f : J → ℕ} (hf : f ∈ Afam α x J) (j : J) :
    f j ≤ aProd f := by
  unfold aProd
  apply Nat.le_of_dvd
  · exact Finset.prod_pos fun i _ => (prime_of_mem_Pint (mem_Afam.mp hf i)).pos
  · exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

/-- **A faixa das escalas**: se `SminPrim ≠ 0` então `e^{L^α}/4 < Y ≤ e^{2L^β}` (L = ln x). -/
theorem escala_de_Smin (D : Dados) {β : ℝ} (hx : Real.exp 1 ≤ D.x)
    (hJ : D.J ⊆ Finset.Icc 1 (nB D.α β D.x)) (hJne : D.J.Nonempty) (hY : 0 < D.Y)
    (hηs : ∀ t, D.η t ≠ 0 → 1 ≤ t ∧ t ≤ 4) (h : D.SminPrim ≠ 0) :
    Real.exp ((Real.log D.x) ^ D.α) / 4 < D.Y ∧ D.Y ≤ Real.exp (2 * (Real.log D.x) ^ β) := by
  by_contra hc
  apply h
  apply D.SminPrim_eq_zero_of_eta
  intro f hf
  by_contra hne
  obtain ⟨h1, h4⟩ := hηs _ hne
  rw [le_div_iff₀ hY, one_mul] at h1
  rw [div_le_iff₀ hY] at h4
  apply hc
  have hL1 : 1 ≤ Real.log D.x := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    exact Real.log_le_log (Real.exp_pos 1) hx
  obtain ⟨j₀, hj₀⟩ := hJne
  have hj1 : 1 ≤ j₀ := (Finset.mem_Icc.mp (hJ hj₀)).1
  have hlam : (Real.log D.x) ^ D.α ≤ lam D.α D.x j₀ := by
    unfold lam
    have : (1 : ℝ) ≤ 2 ^ (j₀ - 1) := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ (Real.log D.x) ^ D.α := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hp := (mem_Pint.mp (mem_Afam.mp hf ⟨j₀, hj₀⟩)).2.1
  have hfa : ((f ⟨j₀, hj₀⟩ : ℕ) : ℝ) ≤ aProd f := by exact_mod_cast fator_le_aProd hf _
  have hlow : Real.exp ((Real.log D.x) ^ D.α) < aProd f :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr hlam) (lt_of_lt_of_le hp hfa)
  have hup := aProd_le_exp hx hJ hf
  constructor
  · linarith
  · linarith

end Dados

end H1Lichtman

#print axioms H1Lichtman.Dados.SminPrim_eq_zero_of_eta
#print axioms H1Lichtman.Dados.escala_de_Smin
