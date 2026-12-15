/-
# Etapa 2: as alturas grandes do retângulo, pela região de Vinogradov–Korobov   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2" (rota de Vinogradov–Korobov). Nas alturas
  |Im s| ≥ exp(c₁ (log x)^ζ) do retângulo do contorno, a faixa Re s ≥ 1 − (log x)^{−ζ} cabe na região
  de Vinogradov–Korobov quando ζ > 2/3.

DEFINIÇÕES
  RegiaoVKAlta : para cada B > 0 há c > 0, A ≥ 0 e H₀ ≥ 16 tais que, para todo caráter primitivo χ
                 de módulo q ≤ (log |Im s|)^B, com |Im s| ≥ H₀ e
                 1 − c/((log |Im s|)^{2/3}(log log |Im s|)^{1/3}) ≤ Re s ≤ 2:
                 L(s, χ) ≠ 0 e |1/L(s, χ)| ≤ (log |Im s|)^A.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `largura_vk` : se ζ > 2/3, 2 ≤ u ≤ (C + 1)L e L é grande, então
                   L^{−ζ} ≤ c/(u^{2/3}(log u)^{1/3}) (usa log u ≤ u^δ/δ com δ = ζ − 2/3).
  * `pot_u_le`, `modulo_le` : contas auxiliares (u^A ≤ L^{A+1}; L^B ≤ u^{2B/ζ}).
  * `alturas_grandes` : sob `RegiaoVKAlta`, para B > 0, C ≥ 0, 2/3 < ζ < 1 e c₁ > 0 há A' ≥ 0 tal
                   que, para x grande, todo caráter primitivo ψ de módulo q ≤ (log x)^B e todo s com
                   1 − (log x)^{−ζ} ≤ Re s ≤ 2 e exp(c₁ (log x)^ζ) ≤ |Im s| ≤ 2x^C:
                   L(s, ψ) ≠ 0 e |Zf ψ(s)| ≤ (log x)^{A'}.

HIPÓTESES (não provadas aqui)
  * `RegiaoVKAlta` (definida acima), hipótese própria da etapa 2.

DE ONDE VÊM AS HIPÓTESES
  * `RegiaoVKAlta` é a região livre de zeros de Vinogradov–Korobov para L(s, χ) com a cota de 1/L
    nela, para módulo pequeno diante da altura (Vinogradov e Korobov, 1958; para L(s, χ), ver por
    exemplo T. Khale, região de Vinogradov–Korobov explícita para L de Dirichlet, citado no preprint
    da OpenAI sobre a lei de Poisson–Dirichlet). A PaperLib prova a região para ζ e para módulos
    potência de primo, e as somas de caracteres de Vinogradov–Korobov para módulo geral; deduzir
    `RegiaoVKAlta` delas é a sub-etapa 2.3.
-/
import H2PequenasL
import Mathlib.Tactic

open Complex Filter
open scoped Real

namespace H1Lichtman

/-- **Região de Vinogradov–Korobov em alturas grandes, com a cota de 1/L** (enunciado clássico;
hipótese desta etapa). Para cada B > 0 há c > 0, A ≥ 0 e H₀ ≥ 16 tais que, para todo caráter
primitivo χ de módulo q ≤ (log |Im s|)^B, com |Im s| ≥ H₀ e
1 − c/((log |Im s|)^{2/3}(log log |Im s|)^{1/3}) ≤ Re s ≤ 2: L(s, χ) ≠ 0 e
|1/L(s, χ)| ≤ (log |Im s|)^A. -/
def RegiaoVKAlta : Prop :=
  ∀ B : ℝ, 0 < B → ∃ c A H₀ : ℝ, 0 < c ∧ 0 ≤ A ∧ 16 ≤ H₀ ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
      H₀ ≤ |s.im| → (q : ℝ) ≤ (Real.log |s.im|) ^ B →
      1 - c / ((Real.log |s.im|) ^ (2 / 3 : ℝ) * (Real.log (Real.log |s.im|)) ^ (1 / 3 : ℝ)) ≤ s.re →
      s.re ≤ 2 →
        χ.LFunction s ≠ 0 ∧ ‖(χ.LFunction s)⁻¹‖ ≤ (Real.log |s.im|) ^ A

/-- A largura de Vinogradov–Korobov contém a faixa de largura L^{−ζ} quando ζ > 2/3. -/
theorem largura_vk {c C ζ L u : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hζ : 2 / 3 < ζ) (hL1 : 1 ≤ L)
    (hu2 : 2 ≤ u) (hu : u ≤ (C + 1) * L)
    (hbig : (C + 1) ^ (2 / 3 + (ζ - 2 / 3) / 3) / (ζ - 2 / 3) ^ (1 / 3 : ℝ) / c ≤
      L ^ (2 * (ζ - 2 / 3) / 3)) :
    L ^ (-ζ) ≤ c / (u ^ (2 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ)) := by
  set δ := ζ - 2 / 3 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < u := by linarith
  have hC1 : 0 < C + 1 := by linarith
  have hlogu : 0 < Real.log u := Real.log_pos (by linarith)
  -- log u ≤ u^δ/δ
  have h1 : Real.log u ≤ u ^ δ / δ := Real.log_le_rpow_div hu0.le hδ0
  have h2 : (Real.log u) ^ (1 / 3 : ℝ) ≤ (u ^ δ / δ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hlogu.le h1 (by norm_num)
  have h3 : (u ^ δ / δ) ^ (1 / 3 : ℝ) = u ^ (δ / 3) / δ ^ (1 / 3 : ℝ) := by
    rw [Real.div_rpow (Real.rpow_nonneg hu0.le _) hδ0.le, ← Real.rpow_mul hu0.le]
    congr 2
    ring
  have hD0 : 0 < u ^ (2 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hu0 _) (Real.rpow_pos_of_pos hlogu _)
  have hD : u ^ (2 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ) ≤
      (C + 1) ^ (2 / 3 + δ / 3) * L ^ (2 / 3 + δ / 3) / δ ^ (1 / 3 : ℝ) := by
    have hδr : 0 < δ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hδ0 _
    calc u ^ (2 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ)
        ≤ u ^ (2 / 3 : ℝ) * (u ^ (δ / 3) / δ ^ (1 / 3 : ℝ)) := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hu0.le _)
      _ = u ^ (2 / 3 + δ / 3) / δ ^ (1 / 3 : ℝ) := by
          rw [Real.rpow_add hu0]; ring
      _ ≤ ((C + 1) * L) ^ (2 / 3 + δ / 3) / δ ^ (1 / 3 : ℝ) := by
          apply div_le_div_of_nonneg_right _ hδr.le
          exact Real.rpow_le_rpow hu0.le hu (by positivity)
      _ = (C + 1) ^ (2 / 3 + δ / 3) * L ^ (2 / 3 + δ / 3) / δ ^ (1 / 3 : ℝ) := by
          rw [Real.mul_rpow hC1.le hL0.le]
  rw [le_div_iff₀ hD0]
  -- L^{−ζ}·D ≤ L^{−ζ}·K L^{e} = K L^{e − ζ} ≤ c
  have hK0 : 0 ≤ (C + 1) ^ (2 / 3 + δ / 3) / δ ^ (1 / 3 : ℝ) := by positivity
  have he : L ^ (-ζ) * L ^ (2 / 3 + δ / 3) = (L ^ (2 * δ / 3))⁻¹ := by
    rw [← Real.rpow_add hL0, ← Real.rpow_neg hL0.le]
    congr 1
    rw [hδ]; ring
  have hpow0 : 0 < L ^ (2 * δ / 3) := Real.rpow_pos_of_pos hL0 _
  calc L ^ (-ζ) * (u ^ (2 / 3 : ℝ) * (Real.log u) ^ (1 / 3 : ℝ))
      ≤ L ^ (-ζ) * ((C + 1) ^ (2 / 3 + δ / 3) * L ^ (2 / 3 + δ / 3) / δ ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg hL0.le _)
    _ = (C + 1) ^ (2 / 3 + δ / 3) / δ ^ (1 / 3 : ℝ) * (L ^ (-ζ) * L ^ (2 / 3 + δ / 3)) := by ring
    _ = (C + 1) ^ (2 / 3 + δ / 3) / δ ^ (1 / 3 : ℝ) / L ^ (2 * δ / 3) := by
        rw [he]; ring
    _ ≤ c := by
        rw [div_le_iff₀ hpow0]
        have := (div_le_iff₀ hc).mp hbig
        linarith [mul_comm c (L ^ (2 * δ / 3))]

/-- `u^A ≤ L^{A+1}` quando `u ≤ (C+1)L` e `(C+1)^A ≤ L`. -/
theorem pot_u_le {A C L u : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hL1 : 1 ≤ L) (hu0 : 0 ≤ u)
    (hu : u ≤ (C + 1) * L) (hCA : (C + 1) ^ A ≤ L) : u ^ A ≤ L ^ (A + 1) := by
  have hL0 : 0 < L := by linarith
  calc u ^ A ≤ ((C + 1) * L) ^ A := Real.rpow_le_rpow hu0 hu hA
    _ = (C + 1) ^ A * L ^ A := Real.mul_rpow (by linarith) hL0.le
    _ ≤ L * L ^ A := mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg hL0.le _)
    _ = L ^ (A + 1) := by rw [Real.rpow_add hL0, Real.rpow_one]; ring

/-- `L^B ≤ u^{2B/ζ}` quando `u ≥ c₁ L^ζ` e `L^B ≥ c₁^{−2B/ζ}`. -/
theorem modulo_le {B ζ c₁ L u : ℝ} (hB : 0 < B) (hζ : 0 < ζ) (hc₁ : 0 < c₁) (hL1 : 1 ≤ L)
    (hu : c₁ * L ^ ζ ≤ u) (hbig : c₁ ^ (-(2 * B / ζ)) ≤ L ^ B) :
    L ^ B ≤ u ^ (2 * B / ζ) := by
  have hL0 : 0 < L := by linarith
  have hb0 : 0 ≤ c₁ * L ^ ζ := by positivity
  have h1 : (c₁ * L ^ ζ) ^ (2 * B / ζ) ≤ u ^ (2 * B / ζ) :=
    Real.rpow_le_rpow hb0 hu (by positivity)
  have h2 : (c₁ * L ^ ζ) ^ (2 * B / ζ) = c₁ ^ (2 * B / ζ) * L ^ (2 * B) := by
    rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hL0.le _), ← Real.rpow_mul hL0.le]
    congr 2
    field_simp
  have hc0 : 0 < c₁ ^ (2 * B / ζ) := Real.rpow_pos_of_pos hc₁ _
  have h3 : 1 ≤ c₁ ^ (2 * B / ζ) * L ^ B := by
    have e : c₁ ^ (2 * B / ζ) * c₁ ^ (-(2 * B / ζ)) = 1 := by
      rw [← Real.rpow_add hc₁]; simp
    calc (1 : ℝ) = c₁ ^ (2 * B / ζ) * c₁ ^ (-(2 * B / ζ)) := e.symm
      _ ≤ c₁ ^ (2 * B / ζ) * L ^ B := mul_le_mul_of_nonneg_left hbig hc0.le
  have h4 : L ^ (2 * B) = L ^ B * L ^ B := by rw [← Real.rpow_add hL0]; ring_nf
  have hLB : 0 ≤ L ^ B := Real.rpow_nonneg hL0.le _
  calc L ^ B = 1 * L ^ B := (one_mul _).symm
    _ ≤ (c₁ ^ (2 * B / ζ) * L ^ B) * L ^ B := mul_le_mul_of_nonneg_right h3 hLB
    _ = c₁ ^ (2 * B / ζ) * L ^ (2 * B) := by rw [h4]; ring
    _ = (c₁ * L ^ ζ) ^ (2 * B / ζ) := h2.symm
    _ ≤ u ^ (2 * B / ζ) := h1


/-- **Alturas grandes.** Sob `RegiaoVKAlta`, para B > 0, C ≥ 0, 2/3 < ζ < 1 e c₁ > 0 há A' ≥ 0 tal
que, para x grande, todo caráter primitivo ψ de módulo q ≤ (log x)^B e todo s com
1 − (log x)^{−ζ} ≤ Re s ≤ 2 e exp(c₁ (log x)^ζ) ≤ |Im s| ≤ 2x^C: L(s, ψ) ≠ 0 e
|Zf ψ(s)| ≤ (log x)^{A'}. -/
theorem alturas_grandes {B C ζ c₁ : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hζ : 2 / 3 < ζ) (hζ1 : ζ < 1)
    (hc₁ : 0 < c₁) (hV : RegiaoVKAlta) :
    ∃ A' : ℝ, 0 ≤ A' ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
        (q : ℝ) ≤ (Real.log x) ^ B → ∀ s : ℂ, 1 - (Real.log x) ^ (-ζ) ≤ s.re → s.re ≤ 2 →
          Real.exp (c₁ * (Real.log x) ^ ζ) ≤ |s.im| → |s.im| ≤ 2 * x ^ C →
          ψ.LFunction s ≠ 0 ∧ ‖Zf ψ s‖ ≤ (Real.log x) ^ A' := by
  have hζ0 : 0 < ζ := by linarith
  obtain ⟨c, A, H₀, hc, hA, hH₀, hv⟩ := hV (2 * B / ζ) (by positivity)
  refine ⟨A + 1, by linarith, ?_⟩
  have hδ : 0 < 2 * (ζ - 2 / 3) / 3 := by
    have : 0 < ζ - 2 / 3 := by linarith
    positivity
  have e1 : ∀ᶠ L : ℝ in atTop, 2 ≤ L := eventually_ge_atTop 2
  have e2 : ∀ᶠ L : ℝ in atTop, max (Real.log H₀) 2 ≤ c₁ * L ^ ζ :=
    (Tendsto.const_mul_atTop hc₁ (tendsto_rpow_atTop hζ0)).eventually_ge_atTop _
  have e3 : ∀ᶠ L : ℝ in atTop, c₁ ^ (-(2 * B / ζ)) ≤ L ^ B :=
    (tendsto_rpow_atTop hB).eventually_ge_atTop _
  have e4 : ∀ᶠ L : ℝ in atTop,
      (C + 1) ^ (2 / 3 + (ζ - 2 / 3) / 3) / (ζ - 2 / 3) ^ (1 / 3 : ℝ) / c ≤
        L ^ (2 * (ζ - 2 / 3) / 3) :=
    (tendsto_rpow_atTop hδ).eventually_ge_atTop _
  have e5 : ∀ᶠ L : ℝ in atTop, (C + 1) ^ A ≤ L := eventually_ge_atTop _
  filter_upwards [Real.tendsto_log_atTop.eventually (e1.and (e2.and (e3.and (e4.and e5)))),
    eventually_gt_atTop 0] with x hx hx0
  obtain ⟨hL2, hLe2, hLe3, hLe4, hLe5⟩ := hx
  intro q _ ψ hψ hqB s hs1 hs2 hsl hsu
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have him : 0 < |s.im| := lt_of_lt_of_le (Real.exp_pos _) hsl
  -- u = log |Im s|
  have hu_lo : c₁ * (Real.log x) ^ ζ ≤ Real.log |s.im| := by
    have := Real.log_le_log (Real.exp_pos _) hsl
    rwa [Real.log_exp] at this
  have hu2 : 2 ≤ Real.log |s.im| := le_trans (le_trans (le_max_right _ _) hLe2) hu_lo
  have hH₀le : H₀ ≤ |s.im| := by
    have h1 : Real.log H₀ ≤ c₁ * (Real.log x) ^ ζ := le_trans (le_max_left _ _) hLe2
    have h2 : H₀ ≤ Real.exp (c₁ * (Real.log x) ^ ζ) := by
      calc H₀ = Real.exp (Real.log H₀) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (c₁ * (Real.log x) ^ ζ) := Real.exp_le_exp.mpr h1
    linarith
  have hu_hi : Real.log |s.im| ≤ (C + 1) * Real.log x := by
    have h1 : Real.log |s.im| ≤ Real.log (2 * x ^ C) := Real.log_le_log him hsu
    have h2 : Real.log (2 * x ^ C) = Real.log 2 + C * Real.log x := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 C).ne', Real.log_rpow hx0]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    rw [h2] at h1
    nlinarith
  have hq' : (q : ℝ) ≤ (Real.log |s.im|) ^ (2 * B / ζ) :=
    le_trans hqB (modulo_le hB hζ0 hc₁ hL1 hu_lo hLe3)
  have hreg : 1 - c / ((Real.log |s.im|) ^ (2 / 3 : ℝ) * (Real.log (Real.log |s.im|)) ^ (1 / 3 : ℝ))
      ≤ s.re := by
    have := largura_vk hc hC hζ hL1 hu2 hu_hi hLe4
    linarith
  obtain ⟨hne, hbd⟩ := hv q ψ hψ s hH₀le hq' hreg hs2
  refine ⟨hne, ?_⟩
  have hs1' : s ≠ 1 := by
    intro h
    rw [h, Complex.one_im, abs_zero] at him
    exact lt_irrefl 0 him
  have hre : 0 < s.re := by
    have h1 : (Real.log x) ^ (-ζ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    linarith
  rw [Zf_eq_inv ψ (Or.inr ⟨hs1', hre⟩)]
  calc ‖(ψ.LFunction s)⁻¹‖ ≤ (Real.log |s.im|) ^ A := hbd
    _ ≤ (Real.log x) ^ (A + 1) := pot_u_le hA hC hL1 (by linarith) hu_hi hLe5

end H1Lichtman

#print axioms H1Lichtman.alturas_grandes
#print axioms H1Lichtman.largura_vk
#print axioms H1Lichtman.pot_u_le
#print axioms H1Lichtman.modulo_le
