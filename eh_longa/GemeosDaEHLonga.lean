/-
# EH longa na classe −2: mostradores, vazamento e primos gêmeos   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "tudo que for necessário formalizar e que nós já conseguimos chegar, pode fazer;
  depois vamos publicar". Este arquivo fecha em Lean a seção 4 de vazamento/prova_vazamento.md
  (25/11/2026): a estimativa dos mostradores sob a EH longa e a passagem para os primos gêmeos.

DEFINIÇÕES
  EHLonga c : existem C e X₀ tais que, para todo x ≥ X₀,
        Σ_{q ímpar ≤ x·exp(−(ln x)^c/2)} sup_{2 ≤ t ≤ x} |ψ(t; q, −2) − t/φ(q)| ≤ C·x/ln²x.
  escala c N     = (ln(N+2))^c                                (ℓ; a escala do corte é y = e^ℓ)
  pesoTenda ℓ k  = 2·ln₊(k/e^{ℓ/2}) − ln₊(k/e^ℓ)              (os mostradores)
  corteTenda ℓ k = ln k − pesoTenda ℓ k                        (o corte do vazamento, em tenda:
                   vale ln k para k ≤ e^{ℓ/2}, ℓ − ln k entre e^{ℓ/2} e e^ℓ, e 0 para k ≥ e^ℓ)
  somaG h N      = Σ_{n ≤ N} Λ(n)·gV h (n+2)
  somaGemeos N   = Σ_{n ≤ N} Λ(n)·Λ(n+2)
  VazamentoPequeno c  : para todo η > 0, |somaG (corteTenda (escala c N)) N| ≤ η·N para N grande.
  VazamentoPorBaixo c : para todo η > 0, somaG (corteTenda (escala c N)) N ≥ −η·N para N grande.
  GemeosHL            : para todo η > 0, |somaGemeos N − 𝔖·N| ≤ η·N para N grande.

O QUE ESTÁ PROVADO (sem hipótese)
  * `gemeos_exato`   : somaGemeos N = somaG (ln − h) N + somaG h N, para todo corte h.
  * `corteTenda_acima`, `corteTenda_abaixo` : os valores do corte em tenda fora da rampa.
  * `mostradores_BV` : existe B > 0 tal que, para todo η > 0 e N grande, para toda escala Y com
        √(N+2)·ln(N+2)^B ≤ Y ≤ (N+2)/ln(N+2):  |somaG (rampa Y) N − 𝔖·N| ≤ η·N.
        (Bombieri–Vinogradov formal do PaperLib no lugar da hipótese de nível.)
  * `soma_gemeos_le` : somaGemeos N ≤ (parte dos pares de primos) + 4·√(N+2)·ln²(N+2).
  * `infinitos_de_cota_inferior` : se somaGemeos N ≥ δ·N para N grande, com δ > 0, então para todo
        M existe p ≥ M com p e p + 2 primos.

O QUE ESTÁ PROVADO COM A HIPÓTESE `EHLonga c`, 0 < c < 1
  * `mostradores_EH_longa` : para todo η > 0 e N grande, para toda escala Y com
        exp(ℓ/2) ≤ Y ≤ exp(ℓ), ℓ = (ln(N+2))^c:  |somaG (rampa Y) N − 𝔖·N| ≤ η·N.
  * `gemeos_menos_vazamento` : |somaGemeos N − somaG (corteTenda ℓ) N − 𝔖·N| ≤ η·N para N grande.
  * `vazamento_sse_gemeos`  : VazamentoPequeno c ↔ GemeosHL.

O QUE ESTÁ PROVADO COM AS HIPÓTESES `EHLonga c` E `VazamentoPorBaixo c`, 0 < c < 1
  * `gemeos_por_baixo`  : para todo η > 0 e N grande, somaGemeos N ≥ (𝔖 − η)·N.
  * `infinitos_gemeos`  : para todo M existe p ≥ M com p e p + 2 primos.

HIPÓTESES (não provadas aqui)
  * `EHLonga c` : conjectura. É o enunciado do Bombieri–Vinogradov formal
    (`Chebyshev.exists_bombieri_vinogradov_psiIntMod`) com o nível √x/ln^B x trocado por
    x·exp(−(ln x)^c/2), só na classe −2 e com expoente 2 no logaritmo.
  * `VazamentoPorBaixo c`, `VazamentoPequeno c` : hipótese de um lema nosso, a cota do vazamento.
    O enunciado com corte suave está em vazamento/prova_vazamento.md, seção 3, onde aparece com o
    nome "Proposição A". Não é o Lema A do Paper 15 (10.5281/zenodo.24960068), que está provado.

DE ONDE VÊM AS HIPÓTESES
  * EH longa: nota de 25/11/2026, seção 4 (lá com o nome "Corolário B"; não é o Lema B do
    Paper 15). O nível x·exp(−(ln x)^c/2) é o da Conjectura 1 de
    Preobrazhenskii–Preobrazhenskaya (arXiv 1405.0682), que é enunciada para convoluções; aqui o
    enunciado é para os primos, só na classe −2. Murty–Vatwani (J. Number Theory 180, 2017,
    Teorema 1.1) têm a mesma ponte com nível x^θ, θ < 1 fixo.
  * Cota do vazamento: dedução em papel a partir da prova de Lichtman, arXiv 2611.28392.

RELAÇÃO COM OS ARTIGOS JÁ PUBLICADOS DO AUTOR
  * Paper 15 v2.0 (10.5281/zenodo.24960068): Lema A provado em Lean (`lema_A_telegrafo`); Lema B
    parcial até θ < 1/2 (`lema_B_meio`), com o mesmo Bombieri–Vinogradov formal usado aqui em
    `mostradores_BV`. O Lema B inteiro é a existência de gêmeos em (z, z²).
  * Paper 11 (10.5281/zenodo.24781316): paridade nos pares com os dois braços R-ásperos via
    Lichtman, até R = exp((log X)^γ), γ < 1/2 (`ParidadeAsperaLichtman.lean`).
-/
import MostradoresNucleo
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter

namespace MostradoresEHLonga

local notation "μ" => ArithmeticFunction.moebius
local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ## 1. A EH longa como hipótese de nível -/

/-- **EH longa na classe −2**, com expoente `c`. -/
def EHLonga (c : ℝ) : Prop :=
  ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
    ∑ q ∈ (Finset.Icc 1 ⌊x * Real.exp (-((Real.log x) ^ c) / 2)⌋₊).filter (fun q => Odd q),
        erroClasse x q
      ≤ C * x / (Real.log x) ^ 2

theorem nivel_da_EH_longa {c : ℝ} (h : EHLonga c) :
    NivelClasse (fun N : ℕ => Real.exp ((Real.log ((N : ℝ) + 2)) ^ c / 2)) := by
  obtain ⟨C, X₀, hC⟩ := h
  refine ⟨C, ⌈X₀⌉₊, fun N hN => ?_⟩
  have hx : X₀ ≤ (N : ℝ) + 2 := by
    have h1 : X₀ ≤ (N : ℝ) := (Nat.le_ceil X₀).trans (by exact_mod_cast hN)
    linarith
  have h1 := hC ((N : ℝ) + 2) hx
  have e : ((N : ℝ) + 2) / Real.exp ((Real.log ((N : ℝ) + 2)) ^ c / 2)
      = ((N : ℝ) + 2) * Real.exp (-((Real.log ((N : ℝ) + 2)) ^ c) / 2) := by
    rw [neg_div, Real.exp_neg, div_eq_mul_inv]
  show ∑ d ∈ (Finset.Icc 1
      ⌊((N : ℝ) + 2) / Real.exp ((Real.log ((N : ℝ) + 2)) ^ c / 2)⌋₊).filter (fun d => Odd d),
      erroClasse ((N : ℝ) + 2) d ≤ C * ((N : ℝ) + 2) / (Real.log ((N : ℝ) + 2)) ^ 2
  rw [e]
  exact h1

/-! ## 2. Crescimento -/

theorem tendsto_logN : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 2)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)

theorem cresce_exp {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop, L ^ 3 ≤ Real.exp (L ^ c / 2) := by
  have hc0 : c ≠ 0 := hc.ne'
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / c) (1 / 2) (by norm_num)).comp
    (tendsto_rpow_atTop hc)
  have h2 := h1.eventually (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [h2, eventually_ge_atTop (1 : ℝ)] with L hL hL1
  simp only [Function.comp] at hL
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have e0 : c * (3 / c) = 3 := by
    field_simp
  have e1 : (L ^ c) ^ (3 / c) = L ^ 3 := by
    rw [← Real.rpow_mul hL0, e0]
    exact_mod_cast Real.rpow_natCast L 3
  rw [e1] at hL
  have hpos := Real.exp_pos (L ^ c / 2)
  have h3 := mul_le_mul_of_nonneg_right hL hpos.le
  rw [mul_assoc, ← Real.exp_add, one_mul] at h3
  have e2 : -(1 / 2) * L ^ c + L ^ c / 2 = 0 := by ring
  rw [e2, Real.exp_zero, mul_one] at h3
  exact h3

theorem cresce_meio {c : ℝ} (hc1 : c < 1) : ∀ᶠ L : ℝ in atTop, L ^ c ≤ L / 2 := by
  have h1 := (tendsto_rpow_neg_atTop (show 0 < 1 - c by linarith)).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with L hL hL0
  have e : L ^ c = L ^ (1 : ℝ) * L ^ (-(1 - c)) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  rw [e, Real.rpow_one]
  nlinarith

theorem nivel_grande {c : ℝ} (hc : 0 < c) :
    ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N →
      (Real.log ((N : ℝ) + 2)) ^ 3 ≤ Real.exp ((Real.log ((N : ℝ) + 2)) ^ c / 2) :=
  Filter.eventually_atTop.mp (tendsto_logN.eventually (cresce_exp hc))

theorem exp_meio_cota {L : ℝ} (hL : 0 < L) : L ≤ Real.exp (L / 2) := by
  have hq := Real.add_one_le_exp (L / 4)
  have ha : 0 ≤ L / 4 + 1 := by linarith
  have hsq : (L / 4 + 1) * (L / 4 + 1) ≤ Real.exp (L / 4) * Real.exp (L / 4) :=
    mul_le_mul hq hq ha (Real.exp_pos _).le
  have e : Real.exp (L / 2) = Real.exp (L / 4) * Real.exp (L / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  nlinarith [sq_nonneg (L / 4 - 1)]

theorem topo_real {L a : ℝ} (hL : 0 < L) (ha : a ≤ L / 2) : Real.exp a ≤ Real.exp L / L := by
  rw [le_div_iff₀ hL]
  have e : Real.exp L = Real.exp (L / 2) * Real.exp (L / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  exact mul_le_mul (Real.exp_le_exp.mpr ha) (exp_meio_cota hL) hL.le (Real.exp_pos _).le

theorem topo_da_faixa {c : ℝ} (hc1 : c < 1) :
    ∃ N₃ : ℕ, ∀ N : ℕ, N₃ ≤ N →
      Real.exp ((Real.log ((N : ℝ) + 2)) ^ c)
        ≤ ((N : ℝ) + 2) / Real.log ((N : ℝ) + 2) := by
  have h := tendsto_logN.eventually ((cresce_meio hc1).and (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp h
  refine ⟨N₃, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₃ N hN
  have hx : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have h3 := topo_real h2 h1
  rw [Real.exp_log hx] at h3
  exact h3

/-! ## 3. Mostradores em rampa sob a EH longa -/

/-- **Mostradores em rampa sob a EH longa.** -/
theorem mostradores_EH_longa {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hEH : EHLonga c)
    (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Y : ℝ,
      Real.exp ((Real.log ((N : ℝ) + 2)) ^ c / 2) ≤ Y →
      Y ≤ Real.exp ((Real.log ((N : ℝ) + 2)) ^ c) →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * gV (rampa Y) (n + 2) - SS * N| ≤ η * N := by
  obtain ⟨N₀, hN₀⟩ :=
    mostradores_assintotico _ (nivel_da_EH_longa hEH) (nivel_grande hc0) η hη
  obtain ⟨N₃, hN₃⟩ := topo_da_faixa hc1
  exact ⟨max N₀ N₃, fun N hN Y hY1 hY2 =>
    hN₀ N ((le_max_left _ _).trans hN) Y hY1
      (hY2.trans (hN₃ N ((le_max_right _ _).trans hN)))⟩

/-! ## 4. O caso incondicional: Bombieri–Vinogradov -/

theorem erroClasse_le_max {x : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 1 ≤ q) (hodd : Odd q) :
    erroClasse x q ≤ Chebyshev.maxPsiModErrorInterval x q := by
  have hcop : IsCoprime (-2 : ℤ) (q : ℤ) := by
    have h1 : IsCoprime ((2 : ℕ) : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hodd)
    have h2 : IsCoprime (2 : ℤ) (q : ℤ) := by exact_mod_cast h1
    exact h2.neg_left
  unfold erroClasse
  apply csSup_le
  · exact ⟨_, ⟨2, ⟨le_rfl, hx⟩, rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact Chebyshev.abs_psiIntMod_sub_le_maxPsiModErrorInterval ht.1 ht.2 hq hcop

/-- **Mostradores em rampa, incondicional** (Bombieri–Vinogradov formal do PaperLib). -/
theorem mostradores_BV : ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Y : ℝ, Real.sqrt ((N : ℝ) + 2) * (Real.log ((N : ℝ) + 2)) ^ B ≤ Y →
      Y ≤ ((N : ℝ) + 2) / Real.log ((N : ℝ) + 2) →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * gV (rampa Y) (n + 2) - SS * N| ≤ η * N := by
  obtain ⟨B, hB, C, _, hBV⟩ := Chebyshev.exists_bombieri_vinogradov_psiIntMod 2 (by norm_num)
  refine ⟨B, hB, fun η hη => ?_⟩
  have hlvl : NivelClasse
      (fun N : ℕ => Real.sqrt ((N : ℝ) + 2) * (Real.log ((N : ℝ) + 2)) ^ B) := by
    refine ⟨C, 1, fun N _ => ?_⟩
    have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hx2 : (2 : ℝ) ≤ (N : ℝ) + 2 := by linarith
    have hQ : ((N : ℝ) + 2) / (Real.sqrt ((N : ℝ) + 2) * (Real.log ((N : ℝ) + 2)) ^ B)
        = Real.sqrt ((N : ℝ) + 2) / (Real.log ((N : ℝ) + 2)) ^ B := by
      rw [← div_div, Real.div_sqrt]
    have h1 := hBV ((N : ℝ) + 2) hx2 _
      (le_refl (Real.sqrt ((N : ℝ) + 2) / (Real.log ((N : ℝ) + 2)) ^ B))
    rw [Real.rpow_two] at h1
    show ∑ d ∈ (Finset.Icc 1 ⌊((N : ℝ) + 2)
        / (Real.sqrt ((N : ℝ) + 2) * (Real.log ((N : ℝ) + 2)) ^ B)⌋₊).filter (fun d => Odd d),
        erroClasse ((N : ℝ) + 2) d ≤ C * ((N : ℝ) + 2) / (Real.log ((N : ℝ) + 2)) ^ 2
    rw [hQ]
    refine (Finset.sum_le_sum fun d hd => ?_).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun d _ _ => Chebyshev.maxPsiModErrorInterval_nonneg _ _)).trans h1)
    obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
    exact erroClasse_le_max hx2 (Finset.mem_Icc.mp hd1).1 hd2
  have hgr : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → (Real.log ((N : ℝ) + 2)) ^ 3
      ≤ Real.sqrt ((N : ℝ) + 2) * (Real.log ((N : ℝ) + 2)) ^ B := by
    have h := tendsto_logN.eventually
      ((cresce_exp (c := 1) one_pos).and (eventually_ge_atTop (1 : ℝ)))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h
    refine ⟨N₂, fun N hN => ?_⟩
    obtain ⟨h1, h2⟩ := hN₂ N hN
    rw [Real.rpow_one] at h1
    have hx : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hsqrt : Real.exp (Real.log ((N : ℝ) + 2) / 2) = Real.sqrt ((N : ℝ) + 2) := by
      rw [Real.exp_half, Real.exp_log hx]
    rw [hsqrt] at h1
    have hB1 : 1 ≤ (Real.log ((N : ℝ) + 2)) ^ B := Real.one_le_rpow h2 hB.le
    calc (Real.log ((N : ℝ) + 2)) ^ 3 ≤ Real.sqrt ((N : ℝ) + 2) := h1
      _ = Real.sqrt ((N : ℝ) + 2) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt ((N : ℝ) + 2) * (Real.log ((N : ℝ) + 2)) ^ B :=
          mul_le_mul_of_nonneg_left hB1 (Real.sqrt_nonneg _)
  exact mostradores_assintotico _ hlvl hgr η hη

/-! ## 5. O corte em tenda, os mostradores e o vazamento -/

/-- A escala do corte: `ℓ = (ln(N+2))^c`. -/
noncomputable def escala (c : ℝ) (N : ℕ) : ℝ := (Real.log ((N : ℝ) + 2)) ^ c

theorem escala_nonneg (c : ℝ) (N : ℕ) : 0 ≤ escala c N := by
  unfold escala
  apply Real.rpow_nonneg
  apply Real.log_nonneg
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-- Os mostradores do corte em tenda. -/
noncomputable def pesoTenda (ℓ : ℝ) (k : ℕ) : ℝ :=
  2 * rampa (Real.exp (ℓ / 2)) k - rampa (Real.exp ℓ) k

/-- O corte em tenda. -/
noncomputable def corteTenda (ℓ : ℝ) (k : ℕ) : ℝ := Real.log k - pesoTenda ℓ k

theorem rampa_exp (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    rampa (Real.exp a) k = max 0 (Real.log k - a) := by
  unfold rampa lp
  have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [Real.log_div hkne (Real.exp_pos a).ne', Real.log_exp]

/-- O corte em tenda vale 0 nas linhas `k ≥ e^ℓ`. -/
theorem corteTenda_acima {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {k : ℕ} (hk1 : 1 ≤ k) (hk : ℓ ≤ Real.log k) :
    corteTenda ℓ k = 0 := by
  unfold corteTenda pesoTenda
  rw [rampa_exp _ hk1, rampa_exp _ hk1, max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- O corte em tenda vale `ln k` nas linhas `k ≤ e^{ℓ/2}`. -/
theorem corteTenda_abaixo {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : Real.log k ≤ ℓ / 2) : corteTenda ℓ k = Real.log k := by
  unfold corteTenda pesoTenda
  rw [rampa_exp _ hk1, rampa_exp _ hk1, max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- `Σ_{n ≤ N} Λ(n)·g_h(n+2)`. -/
noncomputable def somaG (h : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * gV h (n + 2)

/-- A soma dos gêmeos com pesos de von Mangoldt. -/
noncomputable def somaGemeos (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * Λ (n + 2)

/-- **Identidade exata**: gêmeos = mostradores + vazamento, para todo corte `h`. -/
theorem gemeos_exato (h : ℕ → ℝ) (N : ℕ) :
    somaGemeos N = somaG (fun k => Real.log k - h k) N + somaG h N := by
  unfold somaGemeos somaG
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by rw [corte_exato h (n + 2)]; ring

theorem somaG_tenda (ℓ : ℝ) (N : ℕ) :
    somaG (pesoTenda ℓ) N
      = 2 * somaG (rampa (Real.exp (ℓ / 2))) N - somaG (rampa (Real.exp ℓ)) N := by
  unfold somaG
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : pesoTenda ℓ
      = fun k : ℕ => 2 * rampa (Real.exp (ℓ / 2)) k + (-1) * rampa (Real.exp ℓ) k := by
    funext k
    unfold pesoTenda
    ring
  rw [e, gV_linear]
  ring

/-- **Mostradores do corte em tenda sob a EH longa.** -/
theorem mostradores_tenda {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hEH : EHLonga c)
    (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |somaG (pesoTenda (escala c N)) N - SS * N| ≤ η * N := by
  obtain ⟨N₀, hN₀⟩ := mostradores_EH_longa hc0 hc1 hEH (η / 3) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have hℓ := escala_nonneg c N
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : |somaG (rampa (Real.exp (escala c N / 2))) N - SS * N| ≤ η / 3 * N :=
    hN₀ N hN (Real.exp (escala c N / 2)) le_rfl
      (Real.exp_le_exp.mpr (show escala c N / 2 ≤ escala c N by linarith))
  have h2 : |somaG (rampa (Real.exp (escala c N))) N - SS * N| ≤ η / 3 * N :=
    hN₀ N hN (Real.exp (escala c N))
      (Real.exp_le_exp.mpr (show escala c N / 2 ≤ escala c N by linarith)) le_rfl
  rw [somaG_tenda]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **Sob a EH longa**: `gêmeos − vazamento = 𝔖·N + o(N)`. -/
theorem gemeos_menos_vazamento {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hEH : EHLonga c)
    (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |somaGemeos N - somaG (corteTenda (escala c N)) N - SS * N| ≤ η * N := by
  obtain ⟨N₀, hN₀⟩ := mostradores_tenda hc0 hc1 hEH η hη
  refine ⟨N₀, fun N hN => ?_⟩
  have h := hN₀ N hN
  have e := gemeos_exato (corteTenda (escala c N)) N
  have e2 : (fun k : ℕ => Real.log k - corteTenda (escala c N) k) = pesoTenda (escala c N) := by
    funext k
    unfold corteTenda
    ring
  rw [e2] at e
  have e3 : somaGemeos N - somaG (corteTenda (escala c N)) N - SS * N
      = somaG (pesoTenda (escala c N)) N - SS * N := by
    rw [e]
    ring
  rw [e3]
  exact h

/-- O vazamento é `o(N)`. -/
def VazamentoPequeno (c : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    |somaG (corteTenda (escala c N)) N| ≤ η * N

/-- O vazamento é `≥ −o(N)`. -/
def VazamentoPorBaixo (c : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    -(η * N) ≤ somaG (corteTenda (escala c N)) N

/-- A soma dos gêmeos tem a assintótica de Hardy–Littlewood. -/
def GemeosHL : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |somaGemeos N - SS * N| ≤ η * N

/-- **Sob a EH longa, o vazamento ser `o(N)` é o mesmo enunciado que a assintótica dos gêmeos.** -/
theorem vazamento_sse_gemeos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hEH : EHLonga c) :
    VazamentoPequeno c ↔ GemeosHL := by
  constructor
  · intro hV η hη
    obtain ⟨N₁, hN₁⟩ := hV (η / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := gemeos_menos_vazamento hc0 hc1 hEH (η / 2) (by positivity)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have a1 := abs_le.mp (hN₁ N ((le_max_left _ _).trans hN))
    have a2 := abs_le.mp (hN₂ N ((le_max_right _ _).trans hN))
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · intro hG η hη
    obtain ⟨N₁, hN₁⟩ := hG (η / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := gemeos_menos_vazamento hc0 hc1 hEH (η / 2) (by positivity)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have a1 := abs_le.mp (hN₁ N ((le_max_left _ _).trans hN))
    have a2 := abs_le.mp (hN₂ N ((le_max_right _ _).trans hN))
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **EH longa + vazamento por baixo ⟹ cota inferior com a constante de Hardy–Littlewood.** -/
theorem gemeos_por_baixo {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hEH : EHLonga c)
    (hV : VazamentoPorBaixo c) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (SS - η) * N ≤ somaGemeos N := by
  obtain ⟨N₁, hN₁⟩ := hV (η / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := gemeos_menos_vazamento hc0 hc1 hEH (η / 2) (by positivity)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have a1 := hN₁ N ((le_max_left _ _).trans hN)
  have a2 := abs_le.mp (hN₂ N ((le_max_right _ _).trans hN))
  linarith [a2.1]

/-! ## 6. Da soma com pesos aos primos gêmeos -/

/-- `np m = Λ(m)` se `m` não é primo, 0 se é. -/
noncomputable def np (m : ℕ) : ℝ := if m.Prime then 0 else Λ m

theorem np_nonneg (m : ℕ) : 0 ≤ np m := by
  unfold np
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem soma_np_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, np m ≤ 2 * Real.sqrt M * Real.log M := by
  have h1 := Chebyshev.psi_sub_theta_le (x := (M : ℝ)) (by exact_mod_cast hM)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter] at h1
  rw [Icc_um]
  refine le_trans (le_of_eq ?_) h1
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold np
  by_cases h : m.Prime <;> simp [h]

/-- A parte dos pares de primos na soma dos gêmeos. -/
noncomputable def somaGemeosPrimos (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    (if n.Prime ∧ (n + 2).Prime then Real.log n * Real.log ((n + 2 : ℕ) : ℝ) else 0)

theorem termo_gemeo {N n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    (Λ n : ℝ) * Λ (n + 2)
      ≤ (if n.Prime ∧ (n + 2).Prime then Real.log n * Real.log ((n + 2 : ℕ) : ℝ) else 0)
        + Real.log ((N : ℝ) + 2) * (np n + np (n + 2)) := by
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL1 : Real.log (n : ℝ) ≤ Real.log ((N : ℝ) + 2) := Real.log_le_log hn0 (by linarith)
  have hL2 : Real.log ((n + 2 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) + 2) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have hL0 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hΛ1 : (Λ n : ℝ) ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have hΛ2 : (Λ (n + 2) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have h01 : (0 : ℝ) ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have h02 : (0 : ℝ) ≤ Λ (n + 2) := ArithmeticFunction.vonMangoldt_nonneg
  unfold np
  by_cases hp : n.Prime
  · by_cases hq : (n + 2).Prime
    · rw [ite_eq_left (⟨hp, hq⟩ : n.Prime ∧ (n + 2).Prime), ite_eq_left hp, ite_eq_left hq,
        ArithmeticFunction.vonMangoldt_apply_prime hp,
        ArithmeticFunction.vonMangoldt_apply_prime hq]
      simp
    · rw [ite_eq_right (fun h : n.Prime ∧ (n + 2).Prime => hq h.2), ite_eq_left hp,
        ite_eq_right hq]
      have h3 := mul_le_mul_of_nonneg_right (hΛ1.trans hL1) h02
      linarith
  · rw [ite_eq_right (fun h : n.Prime ∧ (n + 2).Prime => hp h.1), ite_eq_right hp]
    have h3 : (0 : ℝ) ≤ (if (n + 2).Prime then (0 : ℝ) else Λ (n + 2)) := by
      split_ifs
      · exact le_rfl
      · exact h02
    have h4 := mul_le_mul_of_nonneg_left (hΛ2.trans hL2) h01
    have h5 := mul_nonneg hL0 h3
    linarith

/-- A soma dos gêmeos é a parte dos pares de primos mais um resto `O(√N·ln²N)`. -/
theorem soma_gemeos_le (N : ℕ) :
    somaGemeos N
      ≤ somaGemeosPrimos N + 4 * Real.sqrt ((N : ℝ) + 2) * (Real.log ((N : ℝ) + 2)) ^ 2 := by
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL0 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
  have h1 : somaGemeos N ≤ somaGemeosPrimos N
      + Real.log ((N : ℝ) + 2)
        * (∑ n ∈ Finset.Icc 1 N, np n + ∑ n ∈ Finset.Icc 1 N, np (n + 2)) := by
    unfold somaGemeos somaGemeosPrimos
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n hn => termo_gemeo hn
  have hA : ∑ n ∈ Finset.Icc 1 N, np n ≤ ∑ m ∈ Finset.Icc 1 (N + 2), np m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      (fun m _ _ => np_nonneg m)
  have hB : ∑ n ∈ Finset.Icc 1 N, np (n + 2) ≤ ∑ m ∈ Finset.Icc 1 (N + 2), np m := by
    have e : ∑ m ∈ (Finset.Icc 1 N).map (addRightEmbedding 2), np m
        = ∑ n ∈ Finset.Icc 1 N, np (n + 2) := by
      rw [Finset.sum_map]
      rfl
    rw [← e]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [Finset.mem_map] at hm
      obtain ⟨n, hn, rfl⟩ := hm
      have hn' := Finset.mem_Icc.mp hn
      rw [addRightEmbedding_apply]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m _ _
      exact np_nonneg m
  have hNP := soma_np_le (N + 2) (by omega)
  have ecast : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by
    push_cast
    ring
  rw [ecast] at hNP
  have h2 : Real.log ((N : ℝ) + 2)
        * (∑ n ∈ Finset.Icc 1 N, np n + ∑ n ∈ Finset.Icc 1 N, np (n + 2))
      ≤ Real.log ((N : ℝ) + 2)
        * (2 * (2 * Real.sqrt ((N : ℝ) + 2) * Real.log ((N : ℝ) + 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) hL0
  have e3 : Real.log ((N : ℝ) + 2)
        * (2 * (2 * Real.sqrt ((N : ℝ) + 2) * Real.log ((N : ℝ) + 2)))
      = 4 * Real.sqrt ((N : ℝ) + 2) * (Real.log ((N : ℝ) + 2)) ^ 2 := by ring
  linarith

theorem resto_pequeno (δ K : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      K + 4 * Real.sqrt ((N : ℝ) + 2) * (Real.log ((N : ℝ) + 2)) ^ 2 < δ * N := by
  have h4 := (Real.isLittleO_pow_log_id_atTop (n := 4)).def
    (show 0 < (δ / 32) ^ 2 by positivity)
  have hN : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually h4, eventually_ge_atTop 2,
    eventually_gt_atTop ⌈4 * K / δ⌉₊] with N h hN2 hNK
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hx : (0 : ℝ) < (N : ℝ) + 2 := by linarith
  have hsqrt0 : 0 ≤ Real.sqrt ((N : ℝ) + 2) := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hx,
    abs_of_nonneg (by positivity)] at h
  have hsq : (Real.log ((N : ℝ) + 2)) ^ 2 ≤ δ / 32 * Real.sqrt ((N : ℝ) + 2) := by
    have h1 : ((Real.log ((N : ℝ) + 2)) ^ 2) ^ 2
        ≤ (δ / 32 * Real.sqrt ((N : ℝ) + 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx.le]
      calc ((Real.log ((N : ℝ) + 2)) ^ 2) ^ 2 = (Real.log ((N : ℝ) + 2)) ^ 4 := by ring
        _ ≤ (δ / 32) ^ 2 * ((N : ℝ) + 2) := h
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have hmul : Real.sqrt ((N : ℝ) + 2) * Real.sqrt ((N : ℝ) + 2) = (N : ℝ) + 2 :=
    Real.mul_self_sqrt hx.le
  have h5 : 4 * Real.sqrt ((N : ℝ) + 2) * (Real.log ((N : ℝ) + 2)) ^ 2
      ≤ δ / 8 * ((N : ℝ) + 2) := by
    have h6 := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hsqrt0)
    have e : 4 * Real.sqrt ((N : ℝ) + 2) * (δ / 32 * Real.sqrt ((N : ℝ) + 2))
        = δ / 8 * (Real.sqrt ((N : ℝ) + 2) * Real.sqrt ((N : ℝ) + 2)) := by ring
    rw [e, hmul] at h6
    exact h6
  have hK : 4 * K < δ * N := by
    have h7 : 4 * K / δ < (N : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hNK)
    rw [div_lt_iff₀ hδ] at h7
    linarith
  nlinarith

/-- **Cota inferior linear ⟹ infinitos primos gêmeos.** -/
theorem infinitos_de_cota_inferior (δ : ℝ) (hδ : 0 < δ)
    (h : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → δ * N ≤ somaGemeos N) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime := by
  obtain ⟨N₀, hN₀⟩ := h
  intro M
  by_contra hcon
  have hcon' : ∀ p : ℕ, M ≤ p → p.Prime → (p + 2).Prime → False :=
    fun p h1 h2 h3 => hcon ⟨p, h1, h2, h3⟩
  have hTW : ∀ N : ℕ, somaGemeosPrimos N ≤ somaGemeosPrimos M := by
    intro N
    unfold somaGemeosPrimos
    have hz : ∀ n ∈ Finset.Icc 1 N, n ∉ Finset.Icc 1 N ∩ Finset.Icc 1 M →
        (if n.Prime ∧ (n + 2).Prime then Real.log n * Real.log ((n + 2 : ℕ) : ℝ) else 0)
          = 0 := by
      intro n hn hni
      have hgt : M < n := by
        by_contra hle
        exact hni (Finset.mem_inter.mpr
          ⟨hn, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, not_lt.mp hle⟩⟩)
      rw [ite_eq_right (fun hpq : n.Prime ∧ (n + 2).Prime => hcon' n hgt.le hpq.1 hpq.2)]
    rw [← Finset.sum_subset Finset.inter_subset_left hz]
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    intro n _ _
    split_ifs
    · exact mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    · exact le_rfl
  obtain ⟨N, hlt, hN⟩ :=
    ((resto_pequeno δ (somaGemeosPrimos M) hδ).and (eventually_ge_atTop N₀)).exists
  have h1 := hN₀ N hN
  have h2 := soma_gemeos_le N
  have h3 := hTW N
  linarith

/-- **EH longa + vazamento por baixo ⟹ infinitos primos gêmeos.** -/
theorem infinitos_gemeos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hEH : EHLonga c)
    (hV : VazamentoPorBaixo c) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime := by
  have hS := um_le_SS
  obtain ⟨N₀, hN₀⟩ := gemeos_por_baixo hc0 hc1 hEH hV (1 / 2) (by norm_num)
  refine infinitos_de_cota_inferior (1 / 2) (by norm_num) ⟨N₀, fun N hN => ?_⟩
  have h := hN₀ N hN
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

end MostradoresEHLonga

#print axioms MostradoresEHLonga.mostradores_EH_longa
#print axioms MostradoresEHLonga.mostradores_BV
#print axioms MostradoresEHLonga.gemeos_exato
#print axioms MostradoresEHLonga.gemeos_menos_vazamento
#print axioms MostradoresEHLonga.vazamento_sse_gemeos
#print axioms MostradoresEHLonga.gemeos_por_baixo
#print axioms MostradoresEHLonga.infinitos_de_cota_inferior
#print axioms MostradoresEHLonga.infinitos_gemeos
