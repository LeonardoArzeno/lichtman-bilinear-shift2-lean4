/-
# A integral de |B·M·N|² numa janela   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo junta grandes valores de B, energia de N e
  a divisão da integral: é a estimativa (5.14)/(5.16) de Lü–Wang–Wu (arXiv 2610.20242) numa janela
  [k₀, k₀ + n], com |M| ≤ Mm na janela (onde entra a Proposição 8.1).

DEFINIÇÕES
  nenhuma nova (B = bpol G, M = dpol α Am, N = dpol β An).

O QUE ESTÁ PROVADO (com as hipóteses escritas no enunciado)
  * `janela_BMN` : existe s ≤ cotaB (número de intervalos onde |B| ≥ θY) com
      ∫_{k₀}^{k₀+n} |B M N|² ≤ (θY)²·∫_{k₀}^{k₀+n} |M N|² + (#G)²·Mm²·3·cotaE K N₀ (T + 1) s·Σ_{n∈An} |β(n)|².

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas no enunciado.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1PotenciaB
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

open CotaDoVazamento

variable {α x : ℝ}

theorem norm_bpol_le {J : Finset ℕ} (G : Finset (J → ℕ)) (t : ℝ) : ‖bpol G t‖ ≤ G.card := by
  unfold bpol
  refine (norm_sum_le _ _).trans ?_
  simp [norm_en]

theorem continuous_bpol {J : Finset ℕ} (G : Finset (J → ℕ)) : Continuous (bpol G) := by
  unfold bpol
  exact continuous_finsetSum _ fun g _ => continuous_en _

/-- **A integral de |B M N|² numa janela.** -/
theorem janela_BMN (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j)
    {G : Finset (J → ℕ)} (hG : ∀ g ∈ G, g ∈ Afam α x J) {M₀ : ℕ} (hM0 : 1 ≤ M₀)
    (hMG : ∀ g ∈ G, aProd g ≤ M₀) {r : ℕ} (hr : 1 ≤ r) {θ Y : ℝ} (hθY : 0 < θ * Y)
    (αm : ℕ → ℂ) (Am : Finset ℕ) (βn : ℕ → ℂ) {N₀ : ℕ} {An : Finset ℕ}
    (hAn : An ⊆ Ioc N₀ (2 * N₀)) {K : ℕ} (hK : 2 ≤ K) (hN₀ : 64 ≤ N₀)
    {T : ℝ} (hT : 1 ≤ T) (hTK : 2 * (T + 1) ≤ supK K N₀)
    (k₀ : ℤ) (n : ℕ) (hk₀ : |(k₀ : ℝ)| ≤ T) (hk₁ : |((k₀ : ℝ) + n)| ≤ T)
    {Mm : ℝ} (hMm : ∀ t ∈ Set.Icc (k₀ : ℝ) (k₀ + n), ‖dpol αm Am t‖ ≤ Mm) :
    ∃ s : ℕ, (s : ℝ) ≤ cotaB r θ Y T M₀ G.card J.card ∧
      ∫ t in (k₀ : ℝ)..(k₀ + n), ‖bpol G t * dpol αm Am t * dpol βn An t‖ ^ 2
        ≤ (θ * Y) ^ 2 * (∫ t in (k₀ : ℝ)..(k₀ + n), ‖dpol αm Am t * dpol βn An t‖ ^ 2)
          + (G.card : ℝ) ^ 2 * Mm ^ 2 *
            (3 * cotaE K N₀ (T + 1) s * ∑ m ∈ An, ‖βn m‖ ^ 2) := by
  classical
  have hθY0 : 0 ≤ θ * Y := hθY.le
  obtain ⟨c, hc, hint⟩ := integral_dividido (P := bpol G) (M := dpol αm Am) (N := dpol βn An)
    (continuous_bpol G) (continuous_dpol _ _) (continuous_dpol _ _) k₀ n hθY0
    (Pm := G.card) (Mm := Mm) (fun t _ => norm_bpol_le G t) hMm
  set 𝓘 := grandes (bpol G) (θ * Y) k₀ n with h𝓘
  refine ⟨𝓘.card, ?_, ?_⟩
  · -- contagem
    have hmem : ∀ k ∈ 𝓘, ∃ t ∈ Set.Icc (k : ℝ) (k + 1), θ * Y ≤ ‖bpol G t‖ := by
      intro k hk
      rw [h𝓘] at hk
      unfold grandes at hk
      exact (mem_filter.mp hk).2
    choose! c' hc'I hc'gr using hmem
    have hkT : ∀ k ∈ 𝓘, |(k : ℝ)| ≤ T := by
      intro k hk
      rw [h𝓘] at hk
      unfold grandes at hk
      rw [mem_filter, mem_Ico] at hk
      have h1 : (k₀ : ℝ) ≤ k := by exact_mod_cast hk.1.1
      have h2 : (k : ℝ) < k₀ + n := by exact_mod_cast hk.1.2
      rw [abs_le] at hk₀ hk₁ ⊢
      constructor <;> linarith
    exact conta_grandesB hx hJ1 hG hM0 hMG hr hθY hT 𝓘 hkT c'
      (fun k hk => ⟨(hc'I k hk).1, (hc'I k hk).2⟩) hc'gr
  · -- a integral
    have hkT : ∀ k ∈ 𝓘, |(k : ℝ)| ≤ T := by
      intro k hk
      rw [h𝓘] at hk
      unfold grandes at hk
      rw [mem_filter, mem_Ico] at hk
      have h1 : (k₀ : ℝ) ≤ k := by exact_mod_cast hk.1.1
      have h2 : (k : ℝ) < k₀ + n := by exact_mod_cast hk.1.2
      rw [abs_le] at hk₀ hk₁ ⊢
      constructor <;> linarith
    have hen := energia_intervalos hK hN₀ hT hTK 𝓘 hkT c (fun k _ => hc k) hAn βn
    have e1 : ∀ t, ‖bpol G t * dpol αm Am t * dpol βn An t‖ ^ 2
        = ‖bpol G t‖ ^ 2 * ‖dpol αm Am t * dpol βn An t‖ ^ 2 := by
      intro t; rw [mul_assoc, norm_mul, mul_pow]
    simp_rw [e1]
    refine hint.trans ?_
    have hG0 : 0 ≤ (G.card : ℝ) ^ 2 * Mm ^ 2 := by positivity
    gcongr

end H1Lichtman

#print axioms H1Lichtman.janela_BMN
