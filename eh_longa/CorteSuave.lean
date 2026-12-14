/-
# O corte suave: perfis, o corte t·χ(t/ln y) e a contagem dos gêmeos   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "tudo que for necessário formalizar e que nós já conseguimos chegar, pode fazer;
  depois vamos publicar". O texto de 25/11 (vazamento/prova_vazamento.md) usa o corte suave
  h₂(t) = t·χ(t/ln y). Este arquivo leva os teoremas de GemeosDaEHLonga.lean do corte em tenda
  para esse corte.

DEFINIÇÕES
  pesoPerfil ρ ℓ k  = ∫_{1/2}^{1} ρ(s)·ln₊(k/e^{sℓ}) ds        (mostradores de perfil ρ)
  cortePerfil ρ ℓ k = ln k − pesoPerfil ρ ℓ k                   (corte do vazamento)
  corteSuave χ ℓ k  = ln k · χ(ln k / ℓ)                        (o corte do texto de 25/11)
  MostradoresHL corte : para todo η > 0, |somaG (ln − corte N) N − 𝔖·N| ≤ η·N para N grande.
  VazPequeno corte    : para todo η > 0, |somaG (corte N) N| ≤ η·N para N grande.
  VazPorBaixo corte   : para todo η > 0, somaG (corte N) N ≥ −η·N para N grande.
  contaGemeos N       = número de n ≤ N com n e n + 2 primos.

O QUE ESTÁ PROVADO (sem hipótese)
  * `somaG_perfil` : somaG (pesoPerfil ρ ℓ) N = ∫_{1/2}^{1} ρ(s)·somaG (rampa e^{sℓ}) N ds.
  * `peso_de_chi`  : para χ duas vezes derivável com χ'' contínua, χ = 1 em (−∞, 1/2], χ = 0 em
        [1, ∞), χ'(1/2) = χ'(1) = 0, e ρ = −2χ' − s·χ'':
        pesoPerfil ρ ℓ k = ln k·(1 − χ(ln k/ℓ))  (ℓ > 0, k ≥ 1), e ∫_{1/2}^{1} ρ = 1 (`int_rho_chi`).
  * `vaz_sse_gemeos`     : MostradoresHL corte → (VazPequeno corte ↔ GemeosHL).
  * `gemeos_de_vaz`      : MostradoresHL corte → VazPorBaixo corte → somaGemeos N ≥ (𝔖 − η)·N.
  * `infinitos_de_vaz`   : MostradoresHL corte → VazPorBaixo corte → infinitos primos gêmeos.
  * `contagem_de_vaz`    : MostradoresHL corte → VazPorBaixo corte →
        contaGemeos N · ln²(N+2) ≥ (𝔖 − η)·N para N grande.

O QUE ESTÁ PROVADO COM A HIPÓTESE `EHLonga c`, 0 < c < 1
  * `mostradoresHL_tenda`  : MostradoresHL do corte em tenda.
  * `mostradoresHL_perfil` : MostradoresHL do corte de perfil ρ (ρ contínua, ∫_{1/2}^{1} ρ = 1).
  * `mostradoresHL_suave`  : MostradoresHL do corte suave corteSuave χ.
  * `gemeos_suave_sse`     : VazPequeno (corte suave) ↔ GemeosHL.
  * `infinitos_gemeos_suave`, `contagem_gemeos_suave` : com `VazPorBaixo` do corte suave.

HIPÓTESES (não provadas aqui)
  * `EHLonga c` : conjectura (ver GemeosDaEHLonga.lean).
  * `VazPorBaixo`, `VazPequeno` do corte suave : é a cota do vazamento, hipótese de um lema nosso
    (vazamento/prova_vazamento.md, seção 3, onde aparece com o nome "Proposição A"), com N + 2 no
    lugar de x na escala do corte. Não é o Lema A do Paper 15 (10.5281/zenodo.24960068), que
    está provado.

DE ONDE VÊM AS HIPÓTESES
  * EH longa: nota de 25/11, seção 4; mesmo nível da Conjectura 1 de Preobrazhenskii–Preobrazhenskaya
    (arXiv 1405.0682), que é enunciada para convoluções; aqui é para os primos, só na classe −2.
  * Cota do vazamento: dedução em papel a partir da prova de Lichtman, arXiv 2611.28392.
-/
import GemeosDaEHLonga
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open Filter

namespace MostradoresEHLonga

local notation "μ" => ArithmeticFunction.moebius
local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ## 1. Enunciados para um corte qualquer -/

/-- Os mostradores do corte têm a assintótica `𝔖·N`. -/
def MostradoresHL (corte : ℕ → ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    |somaG (fun k => Real.log k - corte N k) N - SS * N| ≤ η * N

/-- O vazamento do corte é `o(N)`. -/
def VazPequeno (corte : ℕ → ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |somaG (corte N) N| ≤ η * N

/-- O vazamento do corte é `≥ −o(N)`. -/
def VazPorBaixo (corte : ℕ → ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → -(η * N) ≤ somaG (corte N) N

/-- **Dados os mostradores, o vazamento ser `o(N)` é o enunciado dos gêmeos.** -/
theorem vaz_sse_gemeos {corte : ℕ → ℕ → ℝ} (hM : MostradoresHL corte) :
    VazPequeno corte ↔ GemeosHL := by
  constructor
  · intro hV η hη
    obtain ⟨N₁, hN₁⟩ := hV (η / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hM (η / 2) (by positivity)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have a1 := abs_le.mp (hN₁ N ((le_max_left _ _).trans hN))
    have a2 := abs_le.mp (hN₂ N ((le_max_right _ _).trans hN))
    have e := gemeos_exato (corte N) N
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · intro hG η hη
    obtain ⟨N₁, hN₁⟩ := hG (η / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hM (η / 2) (by positivity)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have a1 := abs_le.mp (hN₁ N ((le_max_left _ _).trans hN))
    have a2 := abs_le.mp (hN₂ N ((le_max_right _ _).trans hN))
    have e := gemeos_exato (corte N) N
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **Mostradores + vazamento por baixo ⟹ cota inferior de Hardy–Littlewood.** -/
theorem gemeos_de_vaz {corte : ℕ → ℕ → ℝ} (hM : MostradoresHL corte) (hV : VazPorBaixo corte)
    (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (SS - η) * N ≤ somaGemeos N := by
  obtain ⟨N₁, hN₁⟩ := hV (η / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hM (η / 2) (by positivity)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have a1 := hN₁ N ((le_max_left _ _).trans hN)
  have a2 := abs_le.mp (hN₂ N ((le_max_right _ _).trans hN))
  have e := gemeos_exato (corte N) N
  linarith [a2.1]

/-- **Mostradores + vazamento por baixo ⟹ infinitos primos gêmeos.** -/
theorem infinitos_de_vaz {corte : ℕ → ℕ → ℝ} (hM : MostradoresHL corte)
    (hV : VazPorBaixo corte) : ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime := by
  have hS := um_le_SS
  obtain ⟨N₀, hN₀⟩ := gemeos_de_vaz hM hV (1 / 2) (by norm_num)
  refine infinitos_de_cota_inferior (1 / 2) (by norm_num) ⟨N₀, fun N hN => ?_⟩
  have h := hN₀ N hN
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-! ## 2. A contagem -/

/-- O número de `n ≤ N` com `n` e `n + 2` primos. -/
def contaGemeos (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => n.Prime ∧ (n + 2).Prime)).card

theorem somaGemeosPrimos_le (N : ℕ) :
    somaGemeosPrimos N ≤ (contaGemeos N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 := by
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL0 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
  unfold somaGemeosPrimos contaGemeos
  rw [← Finset.sum_filter]
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ (n + 2).Prime),
        Real.log (n : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)
      ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ (n + 2).Prime),
        (Real.log ((N : ℝ) + 2)) ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        have h1 : Real.log (n : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
          Real.log_le_log hn0 (by linarith)
        have h2 : Real.log ((n + 2 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) + 2) := by
          apply Real.log_le_log (by positivity)
          push_cast
          linarith
        have h3 : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
        rw [pow_two]
        exact mul_le_mul h1 h2 h3 hL0
    _ = (((Finset.Icc 1 N).filter (fun n => n.Prime ∧ (n + 2).Prime)).card : ℝ)
          * (Real.log ((N : ℝ) + 2)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Da cota inferior com pesos à contagem.** -/
theorem contagem_de_cota
    (h : ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (SS - η) * N ≤ somaGemeos N)
    (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (SS - η) * N ≤ (contaGemeos N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 := by
  obtain ⟨N₁, hN₁⟩ := h (η / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (resto_pequeno (η / 2) 0 (by positivity))
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have a1 := hN₁ N ((le_max_left _ _).trans hN)
  have a2 := hN₂ N ((le_max_right _ _).trans hN)
  have a3 := soma_gemeos_le N
  have a4 := somaGemeosPrimos_le N
  linarith

/-- **Mostradores + vazamento por baixo ⟹ contagem dos gêmeos com a constante de
Hardy–Littlewood.** -/
theorem contagem_de_vaz {corte : ℕ → ℕ → ℝ} (hM : MostradoresHL corte)
    (hV : VazPorBaixo corte) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (SS - η) * N ≤ (contaGemeos N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 :=
  contagem_de_cota (gemeos_de_vaz hM hV) η hη

/-! ## 3. O corte em tenda como caso -/

theorem mostradoresHL_tenda {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hEH : EHLonga c) :
    MostradoresHL (fun N => corteTenda (escala c N)) := by
  intro η hη
  obtain ⟨N₀, hN₀⟩ := mostradores_tenda hc0 hc1 hEH η hη
  refine ⟨N₀, fun N hN => ?_⟩
  have e : (fun k : ℕ => Real.log k - corteTenda (escala c N) k) = pesoTenda (escala c N) := by
    funext k
    unfold corteTenda
    ring
  rw [e]
  exact hN₀ N hN

/-! ## 4. Perfis: misturas contínuas de rampas -/

/-- Mostradores do corte de perfil `ρ`: `k ↦ ∫_{1/2}^{1} ρ(s)·ln₊(k/e^{sℓ}) ds`. -/
noncomputable def pesoPerfil (ρ : ℝ → ℝ) (ℓ : ℝ) (k : ℕ) : ℝ :=
  ∫ s in (1 / 2 : ℝ)..1, ρ s * rampa (Real.exp (s * ℓ)) k

/-- O corte de perfil `ρ`. -/
noncomputable def cortePerfil (ρ : ℝ → ℝ) (ℓ : ℝ) (k : ℕ) : ℝ :=
  Real.log k - pesoPerfil ρ ℓ k

theorem continuous_rampa (ℓ : ℝ) (k : ℕ) :
    Continuous (fun s : ℝ => rampa (Real.exp (s * ℓ)) k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have e : (fun s : ℝ => rampa (Real.exp (s * ℓ)) 0) = fun _ => (0 : ℝ) := by
      funext s
      simp [rampa, lp]
    rw [e]
    exact continuous_const
  · have e : (fun s : ℝ => rampa (Real.exp (s * ℓ)) k)
        = fun s : ℝ => max 0 (Real.log k - s * ℓ) := by
      funext s
      exact rampa_exp _ hk
    rw [e]
    exact continuous_const.max (continuous_const.sub (continuous_id.mul continuous_const))

theorem continuous_gV_rampa (ℓ : ℝ) (m : ℕ) :
    Continuous (fun s : ℝ => gV (rampa (Real.exp (s * ℓ))) m) := by
  unfold gV
  exact continuous_finsetSum _ fun x _ => (continuous_rampa ℓ x.1).mul continuous_const

theorem continuous_somaG_rampa (ℓ : ℝ) (N : ℕ) :
    Continuous (fun s : ℝ => somaG (rampa (Real.exp (s * ℓ))) N) := by
  unfold somaG
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_gV_rampa ℓ (n + 2))

theorem gV_perfil {ρ : ℝ → ℝ} (hρ : Continuous ρ) (ℓ : ℝ) (m : ℕ) :
    gV (pesoPerfil ρ ℓ) m
      = ∫ s in (1 / 2 : ℝ)..1, ρ s * gV (rampa (Real.exp (s * ℓ))) m := by
  unfold gV pesoPerfil
  have h1 : ∀ x ∈ m.divisorsAntidiagonal,
      (∫ s in (1 / 2 : ℝ)..1, ρ s * rampa (Real.exp (s * ℓ)) x.1) * ((μ x.2 : ℤ) : ℝ)
        = ∫ s in (1 / 2 : ℝ)..1, ρ s * rampa (Real.exp (s * ℓ)) x.1 * ((μ x.2 : ℤ) : ℝ) := by
    intro x _
    rw [intervalIntegral.integral_mul_const]
  rw [Finset.sum_congr rfl h1, ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    show ∑ x ∈ m.divisorsAntidiagonal, ρ s * rampa (Real.exp (s * ℓ)) x.1 * ((μ x.2 : ℤ) : ℝ)
      = ρ s * ∑ x ∈ m.divisorsAntidiagonal, rampa (Real.exp (s * ℓ)) x.1 * ((μ x.2 : ℤ) : ℝ)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  · intro x _
    exact ((hρ.mul (continuous_rampa ℓ x.1)).mul continuous_const).intervalIntegrable _ _

/-- **Os mostradores de perfil `ρ` são a mistura dos mostradores em rampa.** -/
theorem somaG_perfil {ρ : ℝ → ℝ} (hρ : Continuous ρ) (ℓ : ℝ) (N : ℕ) :
    somaG (pesoPerfil ρ ℓ) N
      = ∫ s in (1 / 2 : ℝ)..1, ρ s * somaG (rampa (Real.exp (s * ℓ))) N := by
  unfold somaG
  have h1 : ∀ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * gV (pesoPerfil ρ ℓ) (n + 2)
      = ∫ s in (1 / 2 : ℝ)..1, (Λ n : ℝ) * (ρ s * gV (rampa (Real.exp (s * ℓ))) (n + 2)) := by
    intro n _
    rw [gV_perfil hρ, intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl h1, ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    show ∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * (ρ s * gV (rampa (Real.exp (s * ℓ))) (n + 2))
      = ρ s * ∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * gV (rampa (Real.exp (s * ℓ))) (n + 2)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  · intro n _
    exact (continuous_const.mul
      (hρ.mul (continuous_gV_rampa ℓ (n + 2)))).intervalIntegrable _ _

/-- **Mostradores de perfil `ρ` sob a EH longa.** -/
theorem mostradores_perfil {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hEH : EHLonga c)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hρ1 : ∫ s in (1 / 2 : ℝ)..1, ρ s = 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |somaG (pesoPerfil ρ (escala c N)) N - SS * N| ≤ η * N := by
  obtain ⟨Mρ, hMρ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hρ.continuousOn (s := Set.Icc (1 / 2 : ℝ) 1))
  have hM0 : 0 ≤ Mρ := (norm_nonneg _).trans (hMρ (1 / 2) ⟨le_rfl, by norm_num⟩)
  have hM1 : 0 < Mρ + 1 := by linarith
  obtain ⟨N₀, hN₀⟩ := mostradores_EH_longa hc0 hc1 hEH (η / (Mρ + 1)) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have hℓ := escala_nonneg c N
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hs : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
      |somaG (rampa (Real.exp (s * escala c N))) N - SS * N| ≤ η / (Mρ + 1) * N := by
    intro s hs
    apply hN₀ N hN (Real.exp (s * escala c N))
    · exact Real.exp_le_exp.mpr (show escala c N / 2 ≤ s * escala c N by nlinarith [hs.1])
    · exact Real.exp_le_exp.mpr (show s * escala c N ≤ escala c N by nlinarith [hs.2])
  have hint1 : IntervalIntegrable
      (fun s : ℝ => ρ s * somaG (rampa (Real.exp (s * escala c N))) N)
      MeasureTheory.volume (1 / 2) 1 :=
    (hρ.mul (continuous_somaG_rampa _ N)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s : ℝ => ρ s * (SS * N))
      MeasureTheory.volume (1 / 2) 1 :=
    (hρ.mul continuous_const).intervalIntegrable _ _
  have e : somaG (pesoPerfil ρ (escala c N)) N - SS * N
      = ∫ s in (1 / 2 : ℝ)..1,
          (ρ s * somaG (rampa (Real.exp (s * escala c N))) N - ρ s * (SS * N)) := by
    rw [intervalIntegral.integral_sub hint1 hint2, somaG_perfil hρ,
      intervalIntegral.integral_mul_const, hρ1, one_mul]
  rw [e]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := 1)
    (C := Mρ * (η / (Mρ + 1) * N))
    (f := fun s : ℝ => ρ s * somaG (rampa (Real.exp (s * escala c N))) N - ρ s * (SS * N))
    (fun s hs' => by
      rw [Set.uIoc_of_le (by norm_num)] at hs'
      have hsI : s ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hs'.1.le, hs'.2⟩
      have h1 := hMρ s hsI
      have h2 := hs s hsI
      rw [Real.norm_eq_abs] at h1
      show ‖ρ s * somaG (rampa (Real.exp (s * escala c N))) N - ρ s * (SS * N)‖
        ≤ Mρ * (η / (Mρ + 1) * N)
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul h1 h2 (abs_nonneg _) hM0)
  rw [Real.norm_eq_abs] at hb
  refine hb.trans ?_
  have habs : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
  rw [habs]
  have hfrac : Mρ / (Mρ + 1) ≤ 1 := by
    rw [div_le_one hM1]
    linarith
  have e2 : Mρ * (η / (Mρ + 1) * N) * (1 / 2) = (Mρ / (Mρ + 1)) * (η * N) / 2 := by ring
  rw [e2]
  have hηN : 0 ≤ η * N := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hfrac hηN]

theorem mostradoresHL_perfil {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hEH : EHLonga c)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hρ1 : ∫ s in (1 / 2 : ℝ)..1, ρ s = 1) :
    MostradoresHL (fun N => cortePerfil ρ (escala c N)) := by
  intro η hη
  obtain ⟨N₀, hN₀⟩ := mostradores_perfil hc0 hc1 hEH hρ hρ1 η hη
  refine ⟨N₀, fun N hN => ?_⟩
  have e : (fun k : ℕ => Real.log k - cortePerfil ρ (escala c N) k)
      = pesoPerfil ρ (escala c N) := by
    funext k
    unfold cortePerfil
    ring
  rw [e]
  exact hN₀ N hN

/-! ## 5. O corte suave `ln k · χ(ln k / ℓ)` -/

section Suave

variable {χ χ' χ'' : ℝ → ℝ}

theorem deriv_Psi (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s)
    (u s : ℝ) :
    HasDerivAt (fun s => (-(s * χ' s) - χ s) * (u - s) - s * χ s)
      ((-2 * χ' s - s * χ'' s) * (u - s)) s := by
  have hid := hasDerivAt_id' s
  have hA : HasDerivAt (fun s => s * χ' s) (1 * χ' s + s * χ'' s) s := hid.mul (h2 s)
  have hG : HasDerivAt (fun s => -(s * χ' s) - χ s) (-(1 * χ' s + s * χ'' s) - χ' s) s :=
    hA.neg.sub (h1 s)
  have hU : HasDerivAt (fun s => u - s) (-1) s := hid.const_sub u
  have hP : HasDerivAt (fun s => (-(s * χ' s) - χ s) * (u - s))
      ((-(1 * χ' s + s * χ'' s) - χ' s) * (u - s) + (-(s * χ' s) - χ s) * (-1)) s :=
    hG.mul hU
  have hB : HasDerivAt (fun s => s * χ s) (1 * χ s + s * χ' s) s := hid.mul (h1 s)
  have h := hP.sub hB
  convert h using 1
  ring

theorem continuous_rho_chi (h2 : ∀ s, HasDerivAt χ' (χ'' s) s) (hc : Continuous χ'') :
    Continuous (fun s => -2 * χ' s - s * χ'' s) := by
  have hχ'c : Continuous χ' := continuous_iff_continuousAt.mpr fun s => (h2 s).continuousAt
  exact (continuous_const.mul hχ'c).sub (continuous_id.mul hc)

theorem int_Psi (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s)
    (hc : Continuous χ'') (u a b : ℝ) :
    ∫ s in a..b, (-2 * χ' s - s * χ'' s) * (u - s)
      = ((-(b * χ' b) - χ b) * (u - b) - b * χ b)
        - ((-(a * χ' a) - χ a) * (u - a) - a * χ a) := by
  have hint : IntervalIntegrable (fun s => (-2 * χ' s - s * χ'' s) * (u - s))
      MeasureTheory.volume a b :=
    ((continuous_rho_chi h2 hc).mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => deriv_Psi h1 h2 u s) hint

/-- `∫_{1/2}^{1} ρ = 1` para `ρ = −2χ' − s·χ''`. -/
theorem int_rho_chi (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s)
    (hc : Continuous χ'') (hχ12 : χ (1 / 2) = 1) (hχ1 : χ 1 = 0) (hd12 : χ' (1 / 2) = 0)
    (hd1 : χ' 1 = 0) :
    ∫ s in (1 / 2 : ℝ)..1, (-2 * χ' s - s * χ'' s) = 1 := by
  have hder : ∀ s, HasDerivAt (fun s => -(s * χ' s) - χ s) (-2 * χ' s - s * χ'' s) s := by
    intro s
    have hid := hasDerivAt_id' s
    have hA : HasDerivAt (fun s => s * χ' s) (1 * χ' s + s * χ'' s) s := hid.mul (h2 s)
    have h := hA.neg.sub (h1 s)
    convert h using 1
    ring
  have hint : IntervalIntegrable (fun s => -2 * χ' s - s * χ'' s)
      MeasureTheory.volume (1 / 2) 1 :=
    (continuous_rho_chi h2 hc).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s) hint, hχ12, hχ1,
    hd12, hd1]
  norm_num

/-- A integral do perfil contra a rampa, em variáveis reais. -/
theorem int_perfil_chi (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s)
    (hc : Continuous χ'') (hesq : ∀ s, s ≤ 1 / 2 → χ s = 1) (hdir : ∀ s, 1 ≤ s → χ s = 0)
    (hd12 : χ' (1 / 2) = 0) (hd1 : χ' 1 = 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (u : ℝ) :
    ∫ s in (1 / 2 : ℝ)..1, (-2 * χ' s - s * χ'' s) * max 0 (u * ℓ - s * ℓ)
      = u * ℓ * (1 - χ u) := by
  have hρc := continuous_rho_chi h2 hc
  have hcont : Continuous (fun s => (-2 * χ' s - s * χ'' s) * max 0 (u * ℓ - s * ℓ)) :=
    hρc.mul (continuous_const.max (continuous_const.sub (continuous_id.mul continuous_const)))
  rcases le_total u (1 / 2) with hu | hu
  · -- a rampa é nula em todo o intervalo
    have e : Set.EqOn (fun s => (-2 * χ' s - s * χ'' s) * max 0 (u * ℓ - s * ℓ))
        (fun _ => (0 : ℝ)) (Set.uIcc (1 / 2 : ℝ) 1) := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      have hneg : u * ℓ - s * ℓ ≤ 0 := by nlinarith [hs.1]
      show (-2 * χ' s - s * χ'' s) * max 0 (u * ℓ - s * ℓ) = 0
      rw [max_eq_left hneg, mul_zero]
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_zero, hesq u hu]
    ring
  · rcases le_total u 1 with hu1 | hu1
    · -- o intervalo se parte em u
      have e1 : ∫ s in (1 / 2 : ℝ)..u, (-2 * χ' s - s * χ'' s) * max 0 (u * ℓ - s * ℓ)
          = ∫ s in (1 / 2 : ℝ)..u, ℓ * ((-2 * χ' s - s * χ'' s) * (u - s)) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hu] at hs
        have hpos : 0 ≤ u * ℓ - s * ℓ := by nlinarith [hs.2]
        show (-2 * χ' s - s * χ'' s) * max 0 (u * ℓ - s * ℓ)
          = ℓ * ((-2 * χ' s - s * χ'' s) * (u - s))
        rw [max_eq_right hpos]
        ring
      have e2 : ∫ s in u..1, (-2 * χ' s - s * χ'' s) * max 0 (u * ℓ - s * ℓ) = 0 := by
        have e : Set.EqOn (fun s => (-2 * χ' s - s * χ'' s) * max 0 (u * ℓ - s * ℓ))
            (fun _ => (0 : ℝ)) (Set.uIcc u 1) := by
          intro s hs
          rw [Set.uIcc_of_le hu1] at hs
          have hneg : u * ℓ - s * ℓ ≤ 0 := by nlinarith [hs.1]
          show (-2 * χ' s - s * χ'' s) * max 0 (u * ℓ - s * ℓ) = 0
          rw [max_eq_left hneg, mul_zero]
        rw [intervalIntegral.integral_congr e, intervalIntegral.integral_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (1 / 2) u) (hcont.intervalIntegrable u 1), e1, e2,
        intervalIntegral.integral_const_mul, int_Psi h1 h2 hc u (1 / 2) u, hd12,
        hesq (1 / 2) le_rfl]
      ring
    · -- a rampa é ℓ·(u − s) em todo o intervalo
      have e1 : ∫ s in (1 / 2 : ℝ)..1, (-2 * χ' s - s * χ'' s) * max 0 (u * ℓ - s * ℓ)
          = ∫ s in (1 / 2 : ℝ)..1, ℓ * ((-2 * χ' s - s * χ'' s) * (u - s)) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (by norm_num)] at hs
        have hpos : 0 ≤ u * ℓ - s * ℓ := by nlinarith [hs.2]
        show (-2 * χ' s - s * χ'' s) * max 0 (u * ℓ - s * ℓ)
          = ℓ * ((-2 * χ' s - s * χ'' s) * (u - s))
        rw [max_eq_right hpos]
        ring
      rw [e1, intervalIntegral.integral_const_mul, int_Psi h1 h2 hc u (1 / 2) 1, hd12, hd1,
        hesq (1 / 2) le_rfl, hdir 1 le_rfl, hdir u hu1]
      ring

/-- **O peso de perfil `ρ = −2χ' − s·χ''` é `ln k·(1 − χ(ln k/ℓ))`.** -/
theorem peso_de_chi (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s)
    (hc : Continuous χ'') (hesq : ∀ s, s ≤ 1 / 2 → χ s = 1) (hdir : ∀ s, 1 ≤ s → χ s = 0)
    (hd12 : χ' (1 / 2) = 0) (hd1 : χ' 1 = 0) {ℓ : ℝ} (hℓ : 0 < ℓ) {k : ℕ} (hk : 1 ≤ k) :
    pesoPerfil (fun s => -2 * χ' s - s * χ'' s) ℓ k
      = Real.log k * (1 - χ (Real.log k / ℓ)) := by
  have hu : Real.log (k : ℝ) = Real.log k / ℓ * ℓ := by
    field_simp
  unfold pesoPerfil
  have e : ∫ s in (1 / 2 : ℝ)..1, (-2 * χ' s - s * χ'' s) * rampa (Real.exp (s * ℓ)) k
      = ∫ s in (1 / 2 : ℝ)..1,
          (-2 * χ' s - s * χ'' s) * max 0 (Real.log k / ℓ * ℓ - s * ℓ) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    show (-2 * χ' s - s * χ'' s) * rampa (Real.exp (s * ℓ)) k
      = (-2 * χ' s - s * χ'' s) * max 0 (Real.log k / ℓ * ℓ - s * ℓ)
    rw [rampa_exp _ hk, ← hu]
  rw [e, int_perfil_chi h1 h2 hc hesq hdir hd12 hd1 hℓ, ← hu]

end Suave

/-- O corte suave do texto de 25/11: `k ↦ ln k · χ(ln k / ℓ)`. -/
noncomputable def corteSuave (χ : ℝ → ℝ) (ℓ : ℝ) (k : ℕ) : ℝ :=
  Real.log k * χ (Real.log k / ℓ)

theorem gV_congr {h h' : ℕ → ℝ} (m : ℕ) (H : ∀ k, 1 ≤ k → h k = h' k) : gV h m = gV h' m := by
  unfold gV
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have hx1 : 1 ≤ x.1 := by
    rcases Nat.eq_zero_or_pos x.1 with h0 | h0
    · rw [h0, zero_mul] at hx'
      exact absurd hx'.1.symm hx'.2
    · exact h0
  rw [H x.1 hx1]

theorem escala_pos {c : ℝ} (N : ℕ) : 0 < escala c N := by
  unfold escala
  apply Real.rpow_pos_of_pos
  apply Real.log_pos
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-- **Mostradores do corte suave sob a EH longa.** -/
theorem mostradoresHL_suave {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hEH : EHLonga c)
    {χ χ' χ'' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s)
    (hc : Continuous χ'') (hesq : ∀ s, s ≤ 1 / 2 → χ s = 1) (hdir : ∀ s, 1 ≤ s → χ s = 0)
    (hd12 : χ' (1 / 2) = 0) (hd1 : χ' 1 = 0) :
    MostradoresHL (fun N => corteSuave χ (escala c N)) := by
  intro η hη
  obtain ⟨N₀, hN₀⟩ := mostradores_perfil hc0 hc1 hEH (continuous_rho_chi h2 hc)
    (int_rho_chi h1 h2 hc (hesq (1 / 2) le_rfl) (hdir 1 le_rfl) hd12 hd1) η hη
  refine ⟨N₀, fun N hN => ?_⟩
  have e : somaG (fun k : ℕ => Real.log k - corteSuave χ (escala c N) k) N
      = somaG (pesoPerfil (fun s => -2 * χ' s - s * χ'' s) (escala c N)) N := by
    unfold somaG
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    apply gV_congr
    intro k hk
    rw [peso_de_chi h1 h2 hc hesq hdir hd12 hd1 (escala_pos N) hk]
    unfold corteSuave
    ring
  rw [e]
  exact hN₀ N hN

/-- **Sob a EH longa, com o corte suave: vazamento `o(N)` ⟺ assintótica dos gêmeos.** -/
theorem gemeos_suave_sse {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hEH : EHLonga c)
    {χ χ' χ'' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s)
    (hc : Continuous χ'') (hesq : ∀ s, s ≤ 1 / 2 → χ s = 1) (hdir : ∀ s, 1 ≤ s → χ s = 0)
    (hd12 : χ' (1 / 2) = 0) (hd1 : χ' 1 = 0) :
    VazPequeno (fun N => corteSuave χ (escala c N)) ↔ GemeosHL :=
  vaz_sse_gemeos (mostradoresHL_suave hc0 hc1 hEH h1 h2 hc hesq hdir hd12 hd1)

/-- **EH longa + vazamento por baixo com o corte suave ⟹ infinitos primos gêmeos.** -/
theorem infinitos_gemeos_suave {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hEH : EHLonga c)
    {χ χ' χ'' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s)
    (hc : Continuous χ'') (hesq : ∀ s, s ≤ 1 / 2 → χ s = 1) (hdir : ∀ s, 1 ≤ s → χ s = 0)
    (hd12 : χ' (1 / 2) = 0) (hd1 : χ' 1 = 0)
    (hV : VazPorBaixo (fun N => corteSuave χ (escala c N))) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime :=
  infinitos_de_vaz (mostradoresHL_suave hc0 hc1 hEH h1 h2 hc hesq hdir hd12 hd1) hV

/-- **EH longa + vazamento por baixo com o corte suave ⟹ contagem dos gêmeos com a constante de
Hardy–Littlewood**: `#{n ≤ N : n, n+2 primos}·ln²(N+2) ≥ (𝔖 − η)·N` para `N` grande. -/
theorem contagem_gemeos_suave {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hEH : EHLonga c)
    {χ χ' χ'' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s)
    (hc : Continuous χ'') (hesq : ∀ s, s ≤ 1 / 2 → χ s = 1) (hdir : ∀ s, 1 ≤ s → χ s = 0)
    (hd12 : χ' (1 / 2) = 0) (hd1 : χ' 1 = 0)
    (hV : VazPorBaixo (fun N => corteSuave χ (escala c N))) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (SS - η) * N ≤ (contaGemeos N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 :=
  contagem_de_vaz (mostradoresHL_suave hc0 hc1 hEH h1 h2 hc hesq hdir hd12 hd1) hV η hη

end MostradoresEHLonga

#print axioms MostradoresEHLonga.vaz_sse_gemeos
#print axioms MostradoresEHLonga.infinitos_de_vaz
#print axioms MostradoresEHLonga.contagem_de_vaz
#print axioms MostradoresEHLonga.somaG_perfil
#print axioms MostradoresEHLonga.mostradoresHL_perfil
#print axioms MostradoresEHLonga.peso_de_chi
#print axioms MostradoresEHLonga.mostradoresHL_suave
#print axioms MostradoresEHLonga.gemeos_suave_sse
#print axioms MostradoresEHLonga.infinitos_gemeos_suave
#print axioms MostradoresEHLonga.contagem_gemeos_suave
