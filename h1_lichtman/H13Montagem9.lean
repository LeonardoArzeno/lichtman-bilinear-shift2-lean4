/-
# A seção 9 de Lichtman montada: Prop. 9.1 explícita a partir do Lema 9.4 e da Prop. 9.6   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3" e "pode continuar". Este arquivo fecha a conta final da
  seção 9 de Lichtman (arXiv 2611.28392, de (9.20) a (9.25)) em forma explícita: a cota de SminPrim
  (a forma (9.4)) a partir do Lema 9.3 (provado, `lema93`), do Lema 9.5 com (9.21) (provados,
  `cota_fAf`) e de duas hipóteses próprias, uma por escala diádica D = 2^e:
    Lema 9.4 em D : κ·|⟨f, Tf⟩ − ⟨f, Af⟩| ≤ ε(e),
    Prop. 9.6 em D: κ·T_R ≤ δ(e),
  com κ = V^{−(nA+1)}, A = GTG e G o indicador de um predicado `bom` qualquer.

DEFINIÇÕES
  nenhuma nova (Pair, PairA, Amat, TRsoma, somaDiadica nos arquivos anteriores).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cota_somaDiadica` : se V_i > 0, |b| ≤ Bb, R ≥ 1, `HipCaixa`, `HipSup`, e para cada e < E
        κ·‖Pair(2^e) − PairA(2^e)‖ ≤ ε(e)  e  κ·T_R(2^e) ≤ δ(e), então
        ‖Σ_{e<E} (V²κ/2^e)·Pair(2^e)‖
          ≤ Σ_{e<E} (V²/2^e)·(ε(e) + (16Bb²·2^e·Y·M(N+1))^{1−1/(2R)}·(Bb²·17(2K_e+1)·δ(e))^{1/(2R)}),
        K_e = ⌈512·R·18·2^e·Y⌉.
  * `prop91_de_94_96` : com as hipóteses do `lema93` e as duas acima,
        ‖SminPrim‖ ≤ (erro explícito do Lema 9.3) + (a soma acima).

HIPÓTESES (não provadas aqui)
  * as duas famílias de desigualdades acima (hipóteses próprias): a forma explícita do Lema 9.4
    (Lichtman §10) e da Proposição 9.6 (Lichtman §11), em cada escala D = 2^e.
  * as condições de tamanho `Dados.Hip`, `HipCaixa`, `HipSup` e os parâmetros m, Ω, E do `lema93`.

DE ONDE VÊM AS HIPÓTESES
  * Lema 9.4: Lichtman §10 (Cor. 10.1 e Prop. 10.2, a partir do Lema A.1 de Lü–Wang–Wu).
  * Proposição 9.6: Lichtman §11 (vidas dos primos, posto de colisão).
  * condições de tamanho: Lichtman (3.1), (6.1)–(6.2), (6.9), (9.5)–(9.7).
-/
import H13Norma
import Mathlib.Tactic

open Finset Matrix

open scoped InnerProductSpace

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-- **A soma diádica dos pareamentos**, a partir das formas explícitas do Lema 9.4 e da Prop. 9.6. -/
theorem cota_somaDiadica (HC : O.HipCaixa) (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i)
    {Bb : ℝ} (hBb : 0 ≤ Bb) (hb : ∀ n, |O.b n| ≤ Bb) (bom : O.Est → Prop) {R : ℕ} (hR : 1 ≤ R)
    (E : ℕ) (ε δ : ℕ → ℝ)
    (h94 : ∀ e < E, (O.V ^ (O.nA + 1))⁻¹ *
      ‖O.Pair ((2 : ℝ) ^ e) - O.PairA bom ((2 : ℝ) ^ e)‖ ≤ ε e)
    (h96 : ∀ e < E, (O.V ^ (O.nA + 1))⁻¹ *
      TRsoma (O.piV ((2 : ℝ) ^ e)) (O.Amat bom ((2 : ℝ) ^ e)) R ≤ δ e) :
    ‖O.somaDiadica E‖ ≤ ∑ e ∈ Finset.range E, O.V ^ 2 / 2 ^ e * (ε e +
      (16 * Bb ^ 2 * ((2 : ℝ) ^ e * O.Y * O.M) * (O.N + 1)) ^ (1 - 1 / (2 * (R : ℝ))) *
      (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) * δ e) ^
        (1 / (2 * (R : ℝ)))) := by
  have hV0 : 0 < O.V := Finset.prod_pos fun i _ => hV i i.2
  have hκ : 0 < (O.V ^ (O.nA + 1))⁻¹ := inv_pos.mpr (pow_pos hV0 _)
  unfold somaDiadica
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
  have heE : e < E := Finset.mem_range.mp he
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hX : 0 < (2 : ℝ) ^ e * O.Y * O.M := by
    have := HC.hY; have := HC.hM; positivity
  have hfA := cota_fAf HS bom HC.hY hX HC.hN.le hV hBb hb hR
  rw [inner_fE_A] at hfA
  have hT0 : 0 ≤ TRsoma (O.piV ((2 : ℝ) ^ e)) (O.Amat bom ((2 : ℝ) ^ e)) R :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC0 : (0 : ℝ) ≤
      (((2 * ⌈512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hmono : (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
        ((O.V ^ (O.nA + 1))⁻¹ * TRsoma (O.piV ((2 : ℝ) ^ e)) (O.Amat bom ((2 : ℝ) ^ e)) R)) ^
          (1 / (2 * (R : ℝ)))
      ≤ (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
          δ e) ^ (1 / (2 * (R : ℝ))) := by
    refine Real.rpow_le_rpow ?_ ?_ (by positivity)
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) hC0) (mul_nonneg hκ.le hT0)
    · exact mul_le_mul_of_nonneg_left (h96 e heE) (mul_nonneg (sq_nonneg _) hC0)
  have htri := norm_sub_norm_le (O.Pair ((2 : ℝ) ^ e)) (O.PairA bom ((2 : ℝ) ^ e))
  have hX0 : 0 ≤ (16 * Bb ^ 2 * ((2 : ℝ) ^ e * O.Y * O.M) * (O.N + 1)) ^
      (1 - 1 / (2 * (R : ℝ))) := Real.rpow_nonneg (by have := HC.hN; positivity) _
  have hκP : (O.V ^ (O.nA + 1))⁻¹ * ‖O.Pair ((2 : ℝ) ^ e)‖
      ≤ ε e + (16 * Bb ^ 2 * ((2 : ℝ) ^ e * O.Y * O.M) * (O.N + 1)) ^ (1 - 1 / (2 * (R : ℝ))) *
        (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
          δ e) ^ (1 / (2 * (R : ℝ))) := by
    have h1 : (O.V ^ (O.nA + 1))⁻¹ * ‖O.Pair ((2 : ℝ) ^ e)‖
        ≤ (O.V ^ (O.nA + 1))⁻¹ * ‖O.Pair ((2 : ℝ) ^ e) - O.PairA bom ((2 : ℝ) ^ e)‖
          + (O.V ^ (O.nA + 1))⁻¹ * ‖O.PairA bom ((2 : ℝ) ^ e)‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hκ.le
    have h2 := mul_le_mul_of_nonneg_left hmono hX0
    linarith [h94 e heE]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc O.V ^ 2 / O.V ^ (O.nA + 1) / 2 ^ e * ‖O.Pair ((2 : ℝ) ^ e)‖
      = O.V ^ 2 / 2 ^ e * ((O.V ^ (O.nA + 1))⁻¹ * ‖O.Pair ((2 : ℝ) ^ e)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hκP (by positivity)

/-- **Prop. 9.1 de Lichtman (forma explícita)** a partir do Lema 9.3 (provado) e das formas
explícitas do Lema 9.4 e da Proposição 9.6 (hipóteses próprias `h94`, `h96`). -/
theorem prop91_de_94_96 {Bb : ℝ} {K Pp : ℕ} (H : O.toDados.Hip Bb K Pp) (HC : O.HipCaixa)
    (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.wP i p ≤ m) {Ω : ℝ} (hΩ0 : 0 ≤ Ω)
    (hΩ : ∀ f ∈ Afam O.α O.x O.J, ∀ g ∈ Afam O.α O.x O.J, ∀ P ∈ O.caixa, ∀ P' ∈ O.caixa,
      ((aProd f * aProd g * P.2 * P'.2).primeFactors.card : ℝ) ≤ Ω)
    {E : ℕ} (hE : ∀ dt ∈ O.Tup O.nA, prodTup dt < 2 ^ E) (Q₀ : ℕ) (hQ₀ : K ^ 3 ≤ Q₀ ^ 4)
    (bom : O.Est → Prop) {R : ℕ} (hR : 1 ≤ R) (ε δ : ℕ → ℝ)
    (h94 : ∀ e < E, (O.V ^ (O.nA + 1))⁻¹ *
      ‖O.Pair ((2 : ℝ) ^ e) - O.PairA bom ((2 : ℝ) ^ e)‖ ≤ ε e)
    (h96 : ∀ e < E, (O.V ^ (O.nA + 1))⁻¹ *
      TRsoma (O.piV ((2 : ℝ) ^ e)) (O.Amat bom ((2 : ℝ) ^ e)) R ≤ δ e) :
    ‖O.SminPrim‖
      ≤ O.J.card * (O.nA * Ω * m + (O.nA : ℝ) ^ 2 * m) * ((⌊4 * O.Y⌋₊ : ℝ) ^ 2 *
          (Bb ^ 2 * (4 * (((K : ℝ) + 2) / O.Y * (1 + Real.log Q₀) ^ 3 +
            2 * Q₀ * (1 + Real.log Q₀) ^ 2))
          + Bb ^ 2 * (16 * O.L ^ (3 * O.A₀) / O.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3))))
        + ∑ e ∈ Finset.range E, O.V ^ 2 / 2 ^ e * (ε e +
          (16 * Bb ^ 2 * ((2 : ℝ) ^ e * O.Y * O.M) * (O.N + 1)) ^ (1 - 1 / (2 * (R : ℝ))) *
          (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
            δ e) ^ (1 / (2 * (R : ℝ)))) := by
  have h1 := lema93 H HC HS hV hm0 hm hΩ0 hΩ hE Q₀ hQ₀
  have h2 := cota_somaDiadica HC HS hV H.hBb H.hb bom hR E ε δ h94 h96
  have h3 := norm_sub_norm_le O.SminPrim (O.somaDiadica E)
  linarith

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.cota_somaDiadica
#print axioms H1Lichtman.DadosOp.prop91_de_94_96
