/-
# Valor médio de polinômios de Dirichlet e o produto M·N   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo é a estimativa (5.2) de Lü–Wang–Wu
  (arXiv 2610.20242): valor médio de |M(t)N(t)|² num intervalo de comprimento qualquer, em qualquer
  posição.

DEFINIÇÕES
  prodSet Am An      = {mn : m ∈ Am, n ∈ An}.
  conv α β Am An k   = Σ_{m ∈ Am, n ∈ An, mn = k} α(m)β(n)   (os coeficientes de M·N).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `valor_medio`      : S ⊆ [1, N] ⟹ ∫_{−T}^{T} |Σ_{n∈S} a(n) n^{−it}|² ≤ (2T + 4N(1 + log N))·Σ|a(n)|²
                         (o teorema do valor médio de Harman no PaperLib, `dirichletPoly_mean_value_bound`).
  * `valor_medio_janela`: o mesmo para qualquer intervalo [s, s + 2T].
  * `dpol_mul`         : M(t)·N(t) = Σ_{k ∈ prodSet} conv(k) k^{−it}.
  * `conv_quad`        : |α| ≤ A em Am, |β| ≤ B em An, prodSet ⊆ [1, K] ⟹ Σ_k |conv(k)|² ≤ (AB)²·K(1 + log K)³.
  * `valor_medio_MN`   : ∫ de |M N|² num intervalo [s, s + 2T] ≤ (2T + 4K(1 + log K))·(AB)²·K(1 + log K)³.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas; o valor médio é teorema do PaperLib.
-/
import H1Energia
import H1Divisores
import PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

/-! ## 1. O valor médio -/

theorem dpol_eq_harman (a : ℕ → ℂ) (S : Finset ℕ) (t : ℝ) :
    dpol a S t = PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues.dirichletPoly a S t := by
  rw [PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues.dirichletPoly_eq_sum]
  rfl

theorem valor_medio (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (-T)..T, ‖dpol a S t‖ ^ 2 ≤ (2 * T + 4 * (N : ℝ) * (1 + Real.log N)) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  simp_rw [dpol_eq_harman]
  exact PaperLib.NumberTheory.Sieve.Harman.ShortIntervalMeanValues.dirichletPoly_mean_value_bound
    a hN hS hT

theorem en_add (n : ℕ) (s t : ℝ) : en n (s + t) = en n s * en n t := by
  unfold en; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem dpol_desloca (a : ℕ → ℂ) (S : Finset ℕ) (t t₀ : ℝ) :
    dpol a S (t + t₀) = dpol (fun n => a n * en n t₀) S t := by
  unfold dpol
  refine sum_congr rfl fun n _ => ?_
  rw [en_add]; ring

theorem continuous_en (n : ℕ) : Continuous (en n) := by
  unfold en; fun_prop

theorem continuous_dpol (a : ℕ → ℂ) (S : Finset ℕ) : Continuous (dpol a S) := by
  unfold dpol
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_en n)

/-- **Valor médio numa janela** `[t₀ − T, t₀ + T]`. -/
theorem valor_medio_janela (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    {T : ℝ} (hT : 0 ≤ T) (t₀ : ℝ) :
    ∫ t in (t₀ - T)..(t₀ + T), ‖dpol a S t‖ ^ 2
      ≤ (2 * T + 4 * (N : ℝ) * (1 + Real.log N)) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have e : ∫ t in (t₀ - T)..(t₀ + T), ‖dpol a S t‖ ^ 2
      = ∫ t in (-T)..T, ‖dpol (fun n => a n * en n t₀) S t‖ ^ 2 := by
    rw [show t₀ - T = -T + t₀ by ring, show t₀ + T = T + t₀ by ring,
      ← intervalIntegral.integral_comp_add_right (fun t => ‖dpol a S t‖ ^ 2) t₀]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [dpol_desloca]
  rw [e]
  refine (valor_medio _ hN hS hT).trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [norm_mul, norm_en, mul_one]

/-! ## 2. O produto M·N -/

theorem en_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) : en m t * en n t = en (m * n) t := by
  unfold en
  rw [← Complex.exp_add]
  congr 1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  rw [Real.log_mul hm0.ne' hn0.ne']
  push_cast
  ring

/-- `{mn}`. -/
def prodSet (Am An : Finset ℕ) : Finset ℕ := (Am ×ˢ An).image (fun p => p.1 * p.2)

/-- Coeficientes de `M·N`. -/
noncomputable def conv (α β : ℕ → ℂ) (Am An : Finset ℕ) (k : ℕ) : ℂ :=
  ∑ p ∈ (Am ×ˢ An).filter (fun p => p.1 * p.2 = k), α p.1 * β p.2

theorem dpol_mul (α β : ℕ → ℂ) {Am An : Finset ℕ} (hAm : ∀ m ∈ Am, 1 ≤ m)
    (hAn : ∀ n ∈ An, 1 ≤ n) (t : ℝ) :
    dpol α Am t * dpol β An t = dpol (conv α β Am An) (prodSet Am An) t := by
  unfold dpol conv prodSet
  rw [sum_mul_sum, ← sum_product']
  have h1 : ∀ p ∈ Am ×ˢ An, α p.1 * en p.1 t * (β p.2 * en p.2 t)
      = α p.1 * β p.2 * en (p.1 * p.2) t := by
    intro p hp
    rw [mem_product] at hp
    rw [← en_mul (hAm _ hp.1) (hAn _ hp.2)]
    ring
  rw [sum_congr rfl h1]
  rw [← sum_fiberwise_of_maps_to (s := Am ×ˢ An) (t := (Am ×ˢ An).image (fun p => p.1 * p.2))
    (g := fun p => p.1 * p.2) (fun p hp => mem_image_of_mem _ hp)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_filter] at hp
  rw [hp.2]

theorem card_fibra_div {Am An : Finset ℕ} (k : ℕ) (hk : 1 ≤ k) :
    ((Am ×ˢ An).filter (fun p => p.1 * p.2 = k)).card ≤ k.divisors.card := by
  apply card_le_card_of_injOn (fun p => p.1)
  · intro p hp
    rw [mem_coe, mem_filter] at hp
    rw [mem_coe, Nat.mem_divisors]
    exact ⟨⟨p.2, hp.2.symm⟩, by omega⟩
  · intro p hp q hq h
    rw [mem_coe, mem_filter] at hp hq
    simp only at h
    have h0 : p.1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hp; omega
    have h2 : p.2 = q.2 := by
      have : p.1 * p.2 = p.1 * q.2 := by rw [hp.2, h, hq.2]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) this
    exact Prod.ext h h2

theorem conv_quad (α β : ℕ → ℂ) (Am An : Finset ℕ) {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ m ∈ Am, ‖α m‖ ≤ A) (hB : ∀ n ∈ An, ‖β n‖ ≤ B) {K : ℕ}
    (hK : prodSet Am An ⊆ Icc 1 K) :
    ∑ k ∈ prodSet Am An, ‖conv α β Am An k‖ ^ 2 ≤ (A * B) ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3) := by
  have hcada : ∀ k ∈ prodSet Am An, ‖conv α β Am An k‖ ^ 2 ≤ (A * B) ^ 2 * ((k.divisors.card : ℕ) : ℝ) ^ 2 := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp (hK hk)).1
    have h1 : ‖conv α β Am An k‖ ≤ A * B * ((k.divisors.card : ℕ) : ℝ) := by
      unfold conv
      refine (norm_sum_le _ _).trans ?_
      have h2 : ∀ p ∈ (Am ×ˢ An).filter (fun p => p.1 * p.2 = k), ‖α p.1 * β p.2‖ ≤ A * B := by
        intro p hp
        rw [mem_filter, mem_product] at hp
        rw [norm_mul]
        exact mul_le_mul (hA _ hp.1.1) (hB _ hp.1.2) (norm_nonneg _) hA0
      refine (sum_le_sum h2).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_comm]
      gcongr
      exact_mod_cast card_fibra_div k hk1
    have h0 : 0 ≤ ‖conv α β Am An k‖ := norm_nonneg _
    calc ‖conv α β Am An k‖ ^ 2 ≤ (A * B * ((k.divisors.card : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ h0 h1 2
      _ = (A * B) ^ 2 * ((k.divisors.card : ℕ) : ℝ) ^ 2 := by ring
  refine (sum_le_sum hcada).trans ?_
  rw [← mul_sum]
  gcongr
  calc ∑ k ∈ prodSet Am An, ((k.divisors.card : ℕ) : ℝ) ^ 2
      ≤ ∑ k ∈ Icc 1 K, ((k.divisors.card : ℕ) : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hK fun _ _ _ => sq_nonneg _
    _ ≤ _ := soma_tau_sq_le K

/-- **Valor médio de |M·N|² numa janela.** -/
theorem valor_medio_MN (α β : ℕ → ℂ) {Am An : Finset ℕ} (hAm : ∀ m ∈ Am, 1 ≤ m)
    (hAn : ∀ n ∈ An, 1 ≤ n) {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ m ∈ Am, ‖α m‖ ≤ A) (hB : ∀ n ∈ An, ‖β n‖ ≤ B) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : prodSet Am An ⊆ Icc 1 K) {T : ℝ} (hT : 0 ≤ T) (t₀ : ℝ) :
    ∫ t in (t₀ - T)..(t₀ + T), ‖dpol α Am t * dpol β An t‖ ^ 2
      ≤ (2 * T + 4 * (K : ℝ) * (1 + Real.log K)) * ((A * B) ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3)) := by
  have e : ∀ t, ‖dpol α Am t * dpol β An t‖ ^ 2 = ‖dpol (conv α β Am An) (prodSet Am An) t‖ ^ 2 := by
    intro t; rw [dpol_mul α β hAm hAn]
  simp_rw [e]
  refine (valor_medio_janela _ hK1 hK hT t₀).trans ?_
  have hpos : 0 ≤ 2 * T + 4 * (K : ℝ) * (1 + Real.log K) := by
    have : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
    positivity
  exact mul_le_mul_of_nonneg_left (conv_quad α β Am An hA0 hB0 hA hB hK) hpos

end H1Lichtman

#print axioms H1Lichtman.valor_medio
#print axioms H1Lichtman.valor_medio_janela
#print axioms H1Lichtman.dpol_mul
#print axioms H1Lichtman.conv_quad
#print axioms H1Lichtman.valor_medio_MN
