/-
# Dualidade para polinômios de Dirichlet em pontos dados   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo é o passo de Gram/Schur de
  Lü–Wang–Wu (arXiv 2610.20242), prova do Lema 5.2, (5.9)–(5.11): a soma de |N(t)|² sobre um
  conjunto finito de pontos é controlada pelas somas Σ_n n^{−i(t₁ − t₂)}.

DEFINIÇÕES
  en n t      = n^{−it} = exp(−i·t·log n).
  dpol a S t  = Σ_{n ∈ S} a(n)·n^{−it}   (o mesmo polinômio que `dirichletPoly` do PaperLib, Harman).
  gram B u    = Σ_{n ∈ B} n^{−iu}.

O QUE ESTÁ PROVADO (sem hipótese além das escritas)
  * `norm_en`         : |n^{−it}| = 1.
  * `en_mul_conj`     : n^{−it₁}·conj(n^{−it₂}) = n^{−i(t₁ − t₂)}.
  * `norm_gram_neg`   : |gram B (−u)| = |gram B u|.
  * `dualidade`       : se A ⊆ B, K ≥ 0 e Σ_{t₂ ∈ S} |gram B (t₁ − t₂)| ≤ K para todo t₁ ∈ S, então
                        Σ_{t ∈ S} |dpol a A t|² ≤ K·Σ_{n ∈ A} |a(n)|².

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas no enunciado.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

open Finset ComplexConjugate

namespace H1Lichtman

/-- `n^{−it}`. -/
noncomputable def en (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))

/-- `Σ_{n ∈ S} a(n) n^{−it}`. -/
noncomputable def dpol (a : ℕ → ℂ) (S : Finset ℕ) (t : ℝ) : ℂ := ∑ n ∈ S, a n * en n t

/-- `Σ_{n ∈ B} n^{−iu}`. -/
noncomputable def gram (B : Finset ℕ) (u : ℝ) : ℂ := ∑ n ∈ B, en n u

theorem en_eq (n : ℕ) (t : ℝ) :
    en n t = Complex.exp (((-t * Real.log n : ℝ) : ℂ) * Complex.I) := by
  unfold en; congr 1; push_cast; ring

theorem norm_en (n : ℕ) (t : ℝ) : ‖en n t‖ = 1 := by
  rw [en_eq, Complex.norm_exp_ofReal_mul_I]

theorem conj_en (n : ℕ) (t : ℝ) : conj (en n t) = en n (-t) := by
  rw [en_eq, en_eq, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem en_mul_conj (n : ℕ) (t₁ t₂ : ℝ) : en n t₁ * conj (en n t₂) = en n (t₁ - t₂) := by
  rw [conj_en]
  unfold en
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_gram_neg (B : Finset ℕ) (u : ℝ) : ‖gram B (-u)‖ = ‖gram B u‖ := by
  have h : gram B (-u) = conj (gram B u) := by
    unfold gram
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [conj_en]
  rw [h, Complex.norm_conj]

/-- Passo de Schur: `Σ_{t₁,t₂} x_{t₁} x_{t₂} g(t₁,t₂) ≤ K Σ x²` para `g` simétrico com somas de
linha `≤ K`. -/
theorem schur_sim (S : Finset ℝ) (x : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (hg0 : ∀ t₁ t₂, 0 ≤ g t₁ t₂)
    (hsim : ∀ t₁ t₂, g t₁ t₂ = g t₂ t₁) {K : ℝ} (hK : ∀ t₁ ∈ S, ∑ t₂ ∈ S, g t₁ t₂ ≤ K) :
    ∑ t₁ ∈ S, ∑ t₂ ∈ S, x t₁ * x t₂ * g t₁ t₂ ≤ K * ∑ t ∈ S, x t ^ 2 := by
  have h1 : ∀ t₁ t₂, x t₁ * x t₂ * g t₁ t₂ ≤ (x t₁ ^ 2 / 2) * g t₁ t₂ + (x t₂ ^ 2 / 2) * g t₁ t₂ := by
    intro t₁ t₂
    have := two_mul_le_add_sq (x t₁) (x t₂)
    nlinarith [hg0 t₁ t₂]
  calc ∑ t₁ ∈ S, ∑ t₂ ∈ S, x t₁ * x t₂ * g t₁ t₂
      ≤ ∑ t₁ ∈ S, ∑ t₂ ∈ S, ((x t₁ ^ 2 / 2) * g t₁ t₂ + (x t₂ ^ 2 / 2) * g t₁ t₂) :=
        Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ _ => h1 t₁ t₂
    _ = (∑ t₁ ∈ S, ∑ t₂ ∈ S, (x t₁ ^ 2 / 2) * g t₁ t₂)
          + ∑ t₁ ∈ S, ∑ t₂ ∈ S, (x t₂ ^ 2 / 2) * g t₁ t₂ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [← Finset.sum_add_distrib]
    _ = ∑ t₁ ∈ S, (x t₁ ^ 2 / 2) * ∑ t₂ ∈ S, g t₁ t₂
          + ∑ t₂ ∈ S, (x t₂ ^ 2 / 2) * ∑ t₁ ∈ S, g t₂ t₁ := by
        congr 1
        · refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          rw [hsim]
    _ ≤ ∑ t₁ ∈ S, (x t₁ ^ 2 / 2) * K + ∑ t₂ ∈ S, (x t₂ ^ 2 / 2) * K := by
        gcongr with t₁ ht₁ t₂ ht₂
        · exact hK t₁ ht₁
        · exact hK t₂ ht₂
    _ = K * ∑ t ∈ S, x t ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring

/-- **Dualidade** (passo de Gram/Schur de LWW, prova do Lema 5.2). -/
theorem dualidade (S : Finset ℝ) {A B : Finset ℕ} (hAB : A ⊆ B) (a : ℕ → ℂ) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ t₁ ∈ S, ∑ t₂ ∈ S, ‖gram B (t₁ - t₂)‖ ≤ K) :
    ∑ t ∈ S, ‖dpol a A t‖ ^ 2 ≤ K * ∑ n ∈ A, ‖a n‖ ^ 2 := by
  set P : ℝ → ℂ := fun t => dpol a A t with hP
  set V : ℝ := ∑ t ∈ S, ‖P t‖ ^ 2 with hV
  set Q : ℕ → ℂ := fun n => ∑ t ∈ S, conj (P t) * en n t with hQ
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- V = Σ_n a_n Q_n
  have hVQ : (V : ℂ) = ∑ n ∈ A, a n * Q n := by
    have e1 : (V : ℂ) = ∑ t ∈ S, conj (P t) * P t := by
      rw [hV]; push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [e1]
    simp only [hP, dpol, hQ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have hV_le : V ≤ ∑ n ∈ A, ‖a n‖ * ‖Q n‖ := by
    have : V = ‖(V : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hV0]
    rw [this, hVQ]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun n _ => norm_mul _ _
  -- Σ_{n ∈ B} |Q_n|² ≤ K V
  have hQB : ∑ n ∈ B, ‖Q n‖ ^ 2 ≤ K * V := by
    have e2 : ((∑ n ∈ B, ‖Q n‖ ^ 2 : ℝ) : ℂ)
        = ∑ t₁ ∈ S, ∑ t₂ ∈ S, conj (P t₁) * P t₂ * gram B (t₁ - t₂) := by
      push_cast
      have e3 : ∀ n, ((‖Q n‖ : ℂ)) ^ 2 = Q n * conj (Q n) := by
        intro n; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      simp_rw [e3]
      simp only [hQ, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      unfold gram
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← en_mul_conj]
      ring
    have hle : ∑ n ∈ B, ‖Q n‖ ^ 2
        ≤ ∑ t₁ ∈ S, ∑ t₂ ∈ S, ‖P t₁‖ * ‖P t₂‖ * ‖gram B (t₁ - t₂)‖ := by
      have h0 : 0 ≤ ∑ n ∈ B, ‖Q n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have : ∑ n ∈ B, ‖Q n‖ ^ 2 = ‖((∑ n ∈ B, ‖Q n‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      rw [this, e2]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₁ _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₂ _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
    refine hle.trans ?_
    have := schur_sim S (fun t => ‖P t‖) (fun t₁ t₂ => ‖gram B (t₁ - t₂)‖)
      (fun _ _ => norm_nonneg _)
      (fun t₁ t₂ => by rw [← norm_gram_neg, neg_sub]) hK
    simpa [hV] using this
  have hQA : ∑ n ∈ A, ‖Q n‖ ^ 2 ≤ K * V :=
    (Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ => sq_nonneg _).trans hQB
  -- Cauchy–Schwarz
  have hCS : (∑ n ∈ A, ‖a n‖ * ‖Q n‖) ^ 2 ≤ (∑ n ∈ A, ‖a n‖ ^ 2) * ∑ n ∈ A, ‖Q n‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq A _ _
  have hV2 : V ^ 2 ≤ (∑ n ∈ A, ‖a n‖ ^ 2) * (K * V) := by
    have h1 : V ^ 2 ≤ (∑ n ∈ A, ‖a n‖ * ‖Q n‖) ^ 2 := pow_le_pow_left₀ hV0 hV_le 2
    have h2 : 0 ≤ ∑ n ∈ A, ‖a n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact h1.trans (hCS.trans (mul_le_mul_of_nonneg_left hQA h2))
  rcases eq_or_lt_of_le hV0 with h | h
  · rw [← h]
    exact mul_nonneg hK0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have : V ≤ (∑ n ∈ A, ‖a n‖ ^ 2) * K := by
      have h3 : V * V ≤ ((∑ n ∈ A, ‖a n‖ ^ 2) * K) * V := by nlinarith
      exact le_of_mul_le_mul_right h3 h
    linarith

end H1Lichtman

#print axioms H1Lichtman.en_mul_conj
#print axioms H1Lichtman.norm_gram_neg
#print axioms H1Lichtman.dualidade
