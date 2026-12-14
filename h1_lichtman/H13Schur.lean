/-
# O teste de Schur ponderado   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1.3 em lean". Sub-etapa 1.3.1 (ferramentas): o teste de Schur com
  peso de Lü–Wang–Wu (arXiv 2610.20242), (4.39): ‖A‖ ≤ √(R(A)·C(A)), para um operador dado por
  núcleo a(s, t) entre espaços finitos com medidas m_S, m_T.

DEFINIÇÕES
  (A f)(s) = Σ_t a(s, t) f(t) m_T(t).

O QUE ESTÁ PROVADO
  * `cs_ponderado`: (Σ_t c_t |x_t|)² ≤ (Σ_t c_t w_t)(Σ_t c_t |x_t|²/w_t)  (c ≥ 0, w > 0).
  * `schur_ponderado`: se R ≥ 0, Σ_t |a(s,t)| w_T(t) m_T(t) ≤ R·w_S(s) para todo s e
    Σ_s |a(s,t)| w_S(s) m_S(s) ≤ C·w_T(t) para todo t (pesos w > 0, medidas m ≥ 0), então
    Σ_s m_S(s)|(A f)(s)|² ≤ R·C·Σ_t m_T(t)|f(t)|².

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-- Cauchy–Schwarz com peso. -/
theorem cs_ponderado {ι : Type*} (s : Finset ι) (c w x : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, c i * |x i|) ^ 2 ≤ (∑ i ∈ s, c i * w i) * (∑ i ∈ s, c i * x i ^ 2 / w i) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (c i * w i))
    (fun i => Real.sqrt (c i / w i) * |x i|)
  have e1 : ∀ i ∈ s, Real.sqrt (c i * w i) * (Real.sqrt (c i / w i) * |x i|) = c i * |x i| := by
    intro i hi
    have hw0 := hw i hi
    have hc0 := hc i hi
    rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg hc0 hw0.le),
      show c i * w i * (c i / w i) = c i * c i by field_simp, Real.sqrt_mul_self hc0]
  have e2 : ∀ i ∈ s, Real.sqrt (c i * w i) ^ 2 = c i * w i := fun i hi =>
    Real.sq_sqrt (mul_nonneg (hc i hi) (hw i hi).le)
  have e3 : ∀ i ∈ s, (Real.sqrt (c i / w i) * |x i|) ^ 2 = c i * x i ^ 2 / w i := by
    intro i hi
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hc i hi) (hw i hi).le), sq_abs]
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
  have hL : 0 ≤ ∑ i ∈ s, c i * |x i| :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (abs_nonneg _)
  have hA : 0 ≤ ∑ i ∈ s, c i * w i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (hw i hi).le
  have hB : 0 ≤ ∑ i ∈ s, c i * x i ^ 2 / w i :=
    Finset.sum_nonneg fun i hi => div_nonneg (mul_nonneg (hc i hi) (sq_nonneg _)) (hw i hi).le
  calc (∑ i ∈ s, c i * |x i|) ^ 2
      ≤ (Real.sqrt (∑ i ∈ s, c i * w i) * Real.sqrt (∑ i ∈ s, c i * x i ^ 2 / w i)) ^ 2 :=
        pow_le_pow_left₀ hL h 2
    _ = (∑ i ∈ s, c i * w i) * (∑ i ∈ s, c i * x i ^ 2 / w i) := by
        rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]

/-- **O teste de Schur com peso** ((4.39) de LWW). -/
theorem schur_ponderado {σ τ : Type*} (S : Finset σ) (T : Finset τ) (a : σ → τ → ℂ)
    (mS : σ → ℝ) (mT : τ → ℝ) (wS : σ → ℝ) (wT : τ → ℝ) {R C : ℝ}
    (hmS : ∀ s ∈ S, 0 ≤ mS s) (hmT : ∀ t ∈ T, 0 ≤ mT t)
    (hwS : ∀ s ∈ S, 0 < wS s) (hwT : ∀ t ∈ T, 0 < wT t) (hR0 : 0 ≤ R)
    (hR : ∀ s ∈ S, ∑ t ∈ T, ‖a s t‖ * wT t * mT t ≤ R * wS s)
    (hC : ∀ t ∈ T, ∑ s ∈ S, ‖a s t‖ * wS s * mS s ≤ C * wT t) (f : τ → ℂ) :
    ∑ s ∈ S, mS s * ‖∑ t ∈ T, a s t * f t * mT t‖ ^ 2 ≤
      R * C * ∑ t ∈ T, mT t * ‖f t‖ ^ 2 := by
  -- passo 1: cada linha
  have hlinha : ∀ s ∈ S, ‖∑ t ∈ T, a s t * f t * mT t‖ ^ 2 ≤
      R * wS s * ∑ t ∈ T, ‖a s t‖ * mT t * ‖f t‖ ^ 2 / wT t := by
    intro s hs
    have h1 : ‖∑ t ∈ T, a s t * f t * mT t‖ ≤ ∑ t ∈ T, (‖a s t‖ * mT t) * |‖f t‖| := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun t ht => ?_))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmT t ht),
        abs_of_nonneg (norm_nonneg _)]
      ring
    have h2 := cs_ponderado T (fun t => ‖a s t‖ * mT t) wT (fun t => ‖f t‖)
      (fun t ht => mul_nonneg (norm_nonneg _) (hmT t ht)) hwT
    have h3 : ∑ t ∈ T, ‖a s t‖ * mT t * wT t ≤ R * wS s := by
      have := hR s hs
      calc ∑ t ∈ T, ‖a s t‖ * mT t * wT t = ∑ t ∈ T, ‖a s t‖ * wT t * mT t :=
            Finset.sum_congr rfl fun t _ => by ring
        _ ≤ R * wS s := this
    have hB : 0 ≤ ∑ t ∈ T, ‖a s t‖ * mT t * ‖f t‖ ^ 2 / wT t :=
      Finset.sum_nonneg fun t ht => div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
        (hmT t ht)) (sq_nonneg _)) (hwT t ht).le
    have hL : 0 ≤ ‖∑ t ∈ T, a s t * f t * mT t‖ := norm_nonneg _
    calc ‖∑ t ∈ T, a s t * f t * mT t‖ ^ 2
        ≤ (∑ t ∈ T, (‖a s t‖ * mT t) * |‖f t‖|) ^ 2 := pow_le_pow_left₀ hL h1 2
      _ ≤ (∑ t ∈ T, ‖a s t‖ * mT t * wT t) *
            (∑ t ∈ T, ‖a s t‖ * mT t * ‖f t‖ ^ 2 / wT t) := h2
      _ ≤ R * wS s * ∑ t ∈ T, ‖a s t‖ * mT t * ‖f t‖ ^ 2 / wT t :=
          mul_le_mul_of_nonneg_right h3 hB
  -- passo 2: soma nas linhas e troca
  calc ∑ s ∈ S, mS s * ‖∑ t ∈ T, a s t * f t * mT t‖ ^ 2
      ≤ ∑ s ∈ S, mS s * (R * wS s * ∑ t ∈ T, ‖a s t‖ * mT t * ‖f t‖ ^ 2 / wT t) :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hlinha s hs) (hmS s hs)
    _ = R * ∑ t ∈ T, (mT t * ‖f t‖ ^ 2 / wT t) * ∑ s ∈ S, ‖a s t‖ * wS s * mS s := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
        ring
    _ ≤ R * ∑ t ∈ T, (mT t * ‖f t‖ ^ 2 / wT t) * (C * wT t) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) hR0
        exact mul_le_mul_of_nonneg_left (hC t ht)
          (div_nonneg (mul_nonneg (hmT t ht) (sq_nonneg _)) (hwT t ht).le)
    _ = R * C * ∑ t ∈ T, mT t * ‖f t‖ ^ 2 := by
        conv_rhs => rw [mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have := (hwT t ht).ne'
        field_simp

end H1Lichtman

#print axioms H1Lichtman.cs_ponderado
#print axioms H1Lichtman.schur_ponderado
