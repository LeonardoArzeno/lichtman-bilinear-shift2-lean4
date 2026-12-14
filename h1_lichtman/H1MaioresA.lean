/-
# Os arcos maiores: fatos sobre os dados usados na montagem   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Fatos sobre a família dos produtos a_g e sobre as
  células que a montagem final usa.

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `card_Gs_le`       : #Gs ≤ 4Y.
  * `aProd_gt_exp`     : J ⊆ [1, ∞) não vazio, log x ≥ 0 ⟹ a_g > exp((log x)^α) para g ∈ Afam.
  * `chave_props`      : para c = chave de um ponto de Gs × caixa: (1 + ε)^{c₁+c₂+c₃} ≤ 16,
                         (1 + ε)^{c₂} ≤ 2 e (1 + ε)^{c₃} ≤ 2.
  * `dpol_coefRes_eq`  : dpol (coefRes q ν ρ) S t = Σ_{d ∈ S} [d ≡ ρ]·ν(d)·d^{−it}.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1Janelas2
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

theorem card_Gs_le (D : Dados) (hx : 1 ≤ D.x) (hJ1 : ∀ j ∈ D.J, 1 ≤ j) (hY : 0 < D.Y) :
    (D.Gs.card : ℝ) ≤ 4 * D.Y := by
  have hsub : D.Gs ⊆ (Afam D.α D.x D.J).filter (fun f => aProd f ≤ ⌊4 * D.Y⌋₊) := by
    intro g hg
    rw [mem_filter]
    have h := (mem_Gs D).mp hg
    exact ⟨h.1, Nat.le_floor h.2.2⟩
  have h1 := card_le_card hsub
  have h2 := card_Afam_le (α := D.α) hx hJ1 ⌊4 * D.Y⌋₊
  have h3 : ((⌊4 * D.Y⌋₊ : ℕ) : ℝ) ≤ 4 * D.Y := Nat.floor_le (by positivity)
  calc (D.Gs.card : ℝ) ≤ (⌊4 * D.Y⌋₊ : ℕ) := by exact_mod_cast h1.trans h2
    _ ≤ 4 * D.Y := h3

theorem aProd_gt_exp {α x : ℝ} {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) (hJne : J.Nonempty)
    (hL : 0 ≤ Real.log x) {g : J → ℕ} (hg : g ∈ Afam α x J) :
    Real.exp ((Real.log x) ^ α) < aProd g := by
  obtain ⟨j₁, hj₁⟩ := hJne
  have hp := mem_Afam.mp hg ⟨j₁, hj₁⟩
  have h1 := (mem_Pint.mp hp).2.1
  have hlam : (Real.log x) ^ α ≤ lam α x j₁ := by
    unfold lam
    have : (1 : ℝ) ≤ 2 ^ (j₁ - 1) := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ (Real.log x) ^ α := Real.rpow_nonneg hL _
    nlinarith
  have h2 : g ⟨j₁, hj₁⟩ ≤ aProd g := by
    unfold aProd
    exact Finset.single_le_prod' (fun j _ => (prime_of_mem_Pint (mem_Afam.mp hg j)).one_lt.le)
      (mem_univ _)
  have h3 : Real.exp ((Real.log x) ^ α) ≤ Real.exp (lam α x j₁) := Real.exp_le_exp.mpr hlam
  have h4 : ((g ⟨j₁, hj₁⟩ : ℕ) : ℝ) ≤ aProd g := by exact_mod_cast h2
  linarith

theorem chave_props (D : Dados) {ε M N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hY : 0 < D.Y)
    (hM : 0 < M) (hN : 0 < N) (hbm : ∀ m ∈ Ioc D.u₁ D.v₁, M < m ∧ (m : ℝ) ≤ 2 * M)
    (hbn : ∀ n ∈ Ioc D.u₂ D.v₂, N < n ∧ (n : ℝ) ≤ 2 * N) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N)) :
    (1 + ε) ^ (c.1 + c.2.1 + c.2.2) ≤ 16 ∧ (1 + ε) ^ c.2.1 ≤ 2 ∧ (1 + ε) ^ c.2.2 ≤ 2 := by
  rw [mem_image] at hc
  obtain ⟨⟨g, m, n⟩, hx, rfl⟩ := hc
  rw [mem_product] at hx
  have hg := ((mem_Gs D).mp hx.1).2
  unfold Dados.caixa at hx
  rw [mem_product] at hx
  obtain ⟨hm1, hm2⟩ := hbm m hx.2.1
  obtain ⟨hn1, hn2⟩ := hbn n hx.2.2
  obtain ⟨wc1, -, -, w16, -, -⟩ := celula_props hε hε1 hY hM hN hg.1 hg.2 hm1 hm2 hn1 hn2
  have hm1' : 1 ≤ (m : ℝ) / M := by rw [le_div_iff₀ hM]; linarith
  have hm2' : (m : ℝ) / M ≤ 2 := by rw [div_le_iff₀ hM]; linarith
  have hn1' : 1 ≤ (n : ℝ) / N := by rw [le_div_iff₀ hN]; linarith
  have hn2' : (n : ℝ) / N ≤ 2 := by rw [div_le_iff₀ hN]; linarith
  refine ⟨le_trans wc1 w16, ?_, ?_⟩
  · exact le_trans (cel_spec hε hm1').1 hm2'
  · exact le_trans (cel_spec hε hn1').1 hn2'

theorem dpol_coefRes_eq (q : ℕ) (ν : ℕ → ℂ) (ρ : ZMod q) (S : Finset ℕ) (t : ℝ) :
    dpol (coefRes q ν ρ) S t
      = ∑ d ∈ S, (if ((d : ℕ) : ZMod q) = ρ then (1 : ℂ) else 0) * ν d * en d t := by
  unfold dpol coefRes
  refine sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

end H1Lichtman

#print axioms H1Lichtman.card_Gs_le
#print axioms H1Lichtman.aProd_gt_exp
#print axioms H1Lichtman.chave_props
