/-
# Etapa 2: as alturas pequenas do retângulo, para x grande   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2". Traduz `zeta_regiao` e `siegel_regiao` (H2Pequenas)
  para a escala do contorno: Re s ≥ 1 − (log x)^{−ζ}, módulo q ≤ (log x)^B, altura
  |Im s| ≤ exp(c₁ (log x)^ζ).

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `log_seis_lt_dois`, `log_abs_add_le`, `expo_aux`, `expo_aux'`, `ar_regiao_um`, `ar_regiao_q`,
    `ar_cota_um`, `ar_cota_q` : contas auxiliares.
  * `pequenas` : para B > 0 e 0 < ζ < 1 há c₁ > 0 e C₁ ≥ 0 tais que, para x grande, todo caráter
                 primitivo ψ de módulo q ≤ (log x)^B e todo s com 1 − (log x)^{−ζ} ≤ Re s ≤ 2 e
                 |Im s| ≤ exp(c₁ (log x)^ζ): L(s, ψ) ≠ 0 (fora de s = 1 quando q = 1) e
                 |Zf ψ(s)| ≤ C₁·log x. (Escolhas: ε = ζ/(2B) no teorema de Siegel,
                 c₁ = min(cz, c₀)/2.)

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas; as regiões vêm da PaperLib (ver H2Pequenas).
-/
import H2Pequenas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Complex Filter
open scoped Real

namespace H1Lichtman

theorem log_seis_lt_dois : Real.log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

/-- `log(|y| + a) ≤ log H + 2` para `0 ≤ a ≤ 5`, `|y| ≤ H`, `H ≥ 1`. -/
theorem log_abs_add_le {y H a : ℝ} (hH : 1 ≤ H) (hy : |y| ≤ H) (ha : 0 ≤ a) (ha5 : a ≤ 5) :
    Real.log (|y| + a) ≤ Real.log H + 2 := by
  have hpos : 0 < |y| + a ∨ |y| + a = 0 := by
    rcases (add_nonneg (abs_nonneg y) ha).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  rcases hpos with hpos | hzero
  · have h1 : |y| + a ≤ 6 * H := by linarith
    have h2 : Real.log (|y| + a) ≤ Real.log (6 * H) := Real.log_le_log hpos h1
    rw [Real.log_mul (by norm_num) (by linarith)] at h2
    linarith [log_seis_lt_dois]
  · rw [hzero, Real.log_zero]
    linarith [Real.log_nonneg hH]

theorem expo_aux {B ζ : ℝ} (hB : 0 < B) : B * (ζ / (2 * B)) = ζ / 2 := by
  field_simp

theorem expo_aux' {B ζ : ℝ} (hB : 0 < B) : B * (-(ζ / (2 * B))) = -(ζ / 2) := by
  rw [mul_neg, expo_aux hB]

theorem ar_regiao_um {Lmz Lz ℓ c₁ cz : ℝ} (h0 : 0 ≤ Lmz) (hℓ : ℓ ≤ c₁ * Lz + 4)
    (hmul : Lmz * Lz = 1) (h4 : 4 * Lmz ≤ cz / 2) (hc : c₁ ≤ cz / 2) : Lmz * ℓ ≤ cz := by
  calc Lmz * ℓ ≤ Lmz * (c₁ * Lz + 4) := mul_le_mul_of_nonneg_left hℓ h0
    _ = c₁ * (Lmz * Lz) + 4 * Lmz := by ring
    _ = c₁ + 4 * Lmz := by rw [hmul, mul_one]
    _ ≤ cz := by linarith

theorem ar_regiao_q {Lmz Lz ℓ lg h c₁ c₀ B ζ κ : ℝ} (h0 : 0 ≤ Lmz) (hB : 0 ≤ B) (hζ : 0 < ζ)
    (hℓ : ℓ ≤ B * lg + c₁ * Lz + 4) (hlg : Lmz * lg ≤ (2 / ζ) * h) (hmul : Lmz * Lz = 1)
    (hLh : Lmz ≤ h) (hhκ : h ≤ κ) (hκ : κ * (4 * B / ζ + 8) ≤ c₀) (hc : c₁ ≤ c₀ / 2) :
    Lmz * ℓ ≤ c₀ := by
  have hζ0 : ζ ≠ 0 := hζ.ne'
  have hden : 0 ≤ 4 * B / ζ + 8 := by positivity
  have e : B * ((2 / ζ) * h) + c₁ * 1 + 4 * h = (4 * B / ζ + 8) * h / 2 + c₁ := by
    field_simp
    ring
  calc Lmz * ℓ ≤ Lmz * (B * lg + c₁ * Lz + 4) := mul_le_mul_of_nonneg_left hℓ h0
    _ = B * (Lmz * lg) + c₁ * (Lmz * Lz) + 4 * Lmz := by ring
    _ ≤ B * ((2 / ζ) * h) + c₁ * 1 + 4 * h := by
        rw [hmul]
        have := mul_le_mul_of_nonneg_left hlg hB
        linarith
    _ = (4 * B / ζ + 8) * h / 2 + c₁ := e
    _ ≤ (4 * B / ζ + 8) * κ / 2 + c₀ / 2 := by
        have := mul_le_mul_of_nonneg_left hhκ hden
        linarith
    _ ≤ c₀ := by linarith

theorem ar_cota_um {Cz c₁ Lz L C₀ B : ℝ} (hCz : 0 ≤ Cz) (hc₁ : 0 ≤ c₁) (hLz : Lz ≤ L)
    (hL1 : 1 ≤ L) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    Cz * (c₁ * Lz + 4) ≤ (Cz * (c₁ + 4) + C₀ * (B + c₁ + 5)) * L := by
  have h1 : c₁ * Lz + 4 ≤ (c₁ + 4) * L := by
    have := mul_le_mul_of_nonneg_left hLz hc₁
    nlinarith
  have h2 : Cz * (c₁ * Lz + 4) ≤ Cz * ((c₁ + 4) * L) := mul_le_mul_of_nonneg_left h1 hCz
  have h3 : 0 ≤ C₀ * (B + c₁ + 5) * L := by
    have : 0 ≤ B + c₁ + 5 := by linarith
    have := mul_nonneg (mul_nonneg hC₀ this) (by linarith : (0:ℝ) ≤ L)
    linarith
  have e : (Cz * (c₁ + 4) + C₀ * (B + c₁ + 5)) * L = Cz * ((c₁ + 4) * L) + C₀ * (B + c₁ + 5) * L := by
    ring
  rw [e]
  linarith

theorem ar_cota_q {Cz c₁ Lz L C₀ B ℓ lg qe : ℝ} (hCz : 0 ≤ Cz) (hc₁ : 0 ≤ c₁) (hLz : Lz ≤ L)
    (hL1 : 1 ≤ L) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hℓ : ℓ ≤ B * lg + c₁ * Lz + 4) (hlg : lg ≤ L)
    (hqe : qe ≤ L) :
    C₀ * max ℓ qe ≤ (Cz * (c₁ + 4) + C₀ * (B + c₁ + 5)) * L := by
  have hm : max ℓ qe ≤ (B + c₁ + 5) * L := by
    refine max_le ?_ ?_
    · have a1 := mul_le_mul_of_nonneg_left hlg hB
      have a2 := mul_le_mul_of_nonneg_left hLz hc₁
      nlinarith
    · nlinarith
  have h2 : C₀ * max ℓ qe ≤ C₀ * ((B + c₁ + 5) * L) := mul_le_mul_of_nonneg_left hm hC₀
  have h3 : 0 ≤ Cz * (c₁ + 4) * L := by
    have := mul_nonneg (mul_nonneg hCz (by linarith : (0:ℝ) ≤ c₁ + 4)) (by linarith : (0:ℝ) ≤ L)
    linarith
  have e : (Cz * (c₁ + 4) + C₀ * (B + c₁ + 5)) * L = Cz * (c₁ + 4) * L + C₀ * ((B + c₁ + 5) * L) := by
    ring
  rw [e]
  linarith

/-- **Alturas pequenas.** Para B > 0 e 0 < ζ < 1 há c₁ > 0 e C₁ ≥ 0 tais que, para x grande, todo
caráter primitivo ψ de módulo q ≤ (log x)^B e todo s com 1 − (log x)^{−ζ} ≤ Re s ≤ 2 e
|Im s| ≤ exp(c₁ (log x)^ζ): L(s, ψ) ≠ 0 (fora de s = 1 se q = 1) e |Zf ψ(s)| ≤ C₁·log x. -/
theorem pequenas {B ζ : ℝ} (hB : 0 < B) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
        (q : ℝ) ≤ (Real.log x) ^ B → ∀ s : ℂ, 1 - (Real.log x) ^ (-ζ) ≤ s.re → s.re ≤ 2 →
          |s.im| ≤ Real.exp (c₁ * (Real.log x) ^ ζ) →
          ((q ≠ 1 ∨ s ≠ 1) → ψ.LFunction s ≠ 0) ∧ ‖Zf ψ s‖ ≤ C₁ * Real.log x := by
  obtain ⟨cz, Cz, hcz, hcz4, hCz, hz⟩ := zeta_regiao
  have hε : 0 < ζ / (2 * B) := by positivity
  obtain ⟨c₀, C₀, hc₀, hC₀, hsg⟩ := siegel_regiao hε
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = min cz c₀ / 2 := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  have hc₁z : c₁ ≤ cz / 2 := by rw [hc₁]; linarith [min_le_left cz c₀]
  have hc₁o : c₁ ≤ c₀ / 2 := by rw [hc₁]; linarith [min_le_right cz c₀]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (cz / 8) (c₀ / (4 * B / ζ + 8)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκz : κ ≤ cz / 8 := by rw [hκ]; exact min_le_left _ _
  have hκo : κ ≤ c₀ / (4 * B / ζ + 8) := by rw [hκ]; exact min_le_right _ _
  have hden : 0 < 4 * B / ζ + 8 := by positivity
  have hκo' : κ * (4 * B / ζ + 8) ≤ c₀ := by
    have := mul_le_mul_of_nonneg_right hκo hden.le
    rwa [div_mul_cancel₀ _ hden.ne'] at this
  have hκc : κ ≤ c₀ := by
    have : κ * 1 ≤ κ * (4 * B / ζ + 8) :=
      mul_le_mul_of_nonneg_left (by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hB.le) hζ.le]) hκ0.le
    linarith
  refine ⟨c₁, Cz * (c₁ + 4) + C₀ * (B + c₁ + 5), hc₁0, by positivity, ?_⟩
  have eA : ∀ᶠ L : ℝ in atTop, 1 ≤ L := eventually_ge_atTop 1
  have eK : ∀ᶠ L : ℝ in atTop, L ^ (-(ζ / 2)) ≤ κ :=
    ((tendsto_rpow_neg_atTop (by positivity : 0 < ζ / 2)).eventually (ge_mem_nhds hκ0))
  filter_upwards [Real.tendsto_log_atTop.eventually (eA.and eK)] with x hx
  obtain ⟨hL1, hLK⟩ := hx
  intro q _ ψ hψ hqB s hs1 hs2 hsH
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log x := ⟨_, rfl⟩
  rw [← hL] at hL1 hLK hqB hs1 hsH ⊢
  have hL0 : 0 < L := by linarith
  -- potências de L
  have hζL : L ^ ζ ≤ L := by
    calc L ^ ζ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hζ1.le
      _ = L := Real.rpow_one L
  have hLz0 : 0 < L ^ ζ := Real.rpow_pos_of_pos hL0 ζ
  have hsplit : L ^ (-ζ) = L ^ (-(ζ / 2)) * L ^ (-(ζ / 2)) := by
    rw [← Real.rpow_add hL0]; ring_nf
  have hh0 : 0 < L ^ (-(ζ / 2)) := Real.rpow_pos_of_pos hL0 _
  have hh1 : L ^ (-(ζ / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hLmz : L ^ (-ζ) ≤ κ := by
    rw [hsplit]
    calc L ^ (-(ζ / 2)) * L ^ (-(ζ / 2)) ≤ L ^ (-(ζ / 2)) * 1 :=
          mul_le_mul_of_nonneg_left hh1 hh0.le
      _ ≤ κ := by linarith
  have hmz_mul : L ^ (-ζ) * L ^ ζ = 1 := by
    rw [← Real.rpow_add hL0]; simp
  -- log L ≤ (2/ζ) L^{ζ/2}
  have hlogL : Real.log L ≤ L ^ (ζ / 2) / (ζ / 2) := Real.log_le_rpow_div hL0.le (by positivity)
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hLmlog : L ^ (-ζ) * Real.log L ≤ (2 / ζ) * L ^ (-(ζ / 2)) := by
    have e1 : L ^ (-ζ) * L ^ (ζ / 2) = L ^ (-(ζ / 2)) := by
      rw [← Real.rpow_add hL0]; ring_nf
    have h2 : L ^ (-ζ) * Real.log L ≤ L ^ (-ζ) * (L ^ (ζ / 2) / (ζ / 2)) :=
      mul_le_mul_of_nonneg_left hlogL (Real.rpow_nonneg hL0.le _)
    have e2 : L ^ (-ζ) * (L ^ (ζ / 2) / (ζ / 2)) = (2 / ζ) * (L ^ (-ζ) * L ^ (ζ / 2)) := by
      have hζ0 : ζ ≠ 0 := hζ.ne'
      field_simp
    rw [e2, e1] at h2
    exact h2
  have hLmh : L ^ (-ζ) ≤ L ^ (-(ζ / 2)) := by
    rw [hsplit]
    calc L ^ (-(ζ / 2)) * L ^ (-(ζ / 2)) ≤ L ^ (-(ζ / 2)) * 1 :=
          mul_le_mul_of_nonneg_left hh1 hh0.le
      _ = L ^ (-(ζ / 2)) := mul_one _
  have hLm0 : 0 ≤ L ^ (-ζ) := Real.rpow_nonneg hL0.le _
  -- a altura
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = Real.exp (c₁ * L ^ ζ) := ⟨_, rfl⟩
  rw [← hH] at hsH
  have hH1 : 1 ≤ H := by rw [hH]; exact Real.one_le_exp (by positivity)
  have hlogH : Real.log H = c₁ * L ^ ζ := by rw [hH, Real.log_exp]
  have hre0 : 0 < s.re := by linarith
  by_cases hq : q = 1
  · -- o caso q = 1
    subst hq
    have hψ1 : ψ = 1 := DirichletCharacter.level_one ψ
    subst hψ1
    have hl3 : Real.log (|s.im| + 3) + 2 ≤ c₁ * L ^ ζ + 4 := by
      have := log_abs_add_le hH1 hsH (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
      linarith
    have hl3p : 0 < Real.log (|s.im| + 3) + 2 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ |s.im| + 3 by linarith [abs_nonneg s.im])
      linarith
    have hreg : 1 - cz / (Real.log (|s.im| + 3) + 2) ≤ s.re := by
      have h1 : L ^ (-ζ) * (Real.log (|s.im| + 3) + 2) ≤ cz :=
        ar_regiao_um hLm0 hl3 hmz_mul (by linarith) hc₁z
      have h2 : L ^ (-ζ) ≤ cz / (Real.log (|s.im| + 3) + 2) := by
        rw [le_div_iff₀ hl3p]; exact h1
      linarith
    obtain ⟨hne, hbd⟩ := hz s hreg hs2
    refine ⟨fun h => hne (h.resolve_left (fun h' => h' rfl)), ?_⟩
    calc ‖Zf (1 : DirichletCharacter ℂ 1) s‖ ≤ Cz * (Real.log (|s.im| + 3) + 2) := hbd
      _ ≤ Cz * (c₁ * L ^ ζ + 4) := mul_le_mul_of_nonneg_left hl3 hCz.le
      _ ≤ (Cz * (c₁ + 4) + C₀ * (B + c₁ + 5)) * L :=
          ar_cota_um hCz.le hc₁0.le hζL hL1 hC₀.le hB.le
  · -- o caso q ≥ 2
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hqpos : (0 : ℝ) < q := by linarith
    have hlogq : Real.log q ≤ B * Real.log L := by
      calc Real.log q ≤ Real.log (L ^ B) := Real.log_le_log hqpos hqB
        _ = B * Real.log L := Real.log_rpow hL0 B
    have hl4 : Real.log (|s.im| + 4) ≤ c₁ * L ^ ζ + 2 := by
      have := log_abs_add_le hH1 hsH (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
      linarith
    have hpos4 : 0 < |s.im| + 4 := by linarith [abs_nonneg s.im]
    have hℓ : Real.log ((q : ℝ) * (|s.im| + 4)) + 2 ≤ B * Real.log L + c₁ * L ^ ζ + 4 := by
      rw [Real.log_mul hqpos.ne' hpos4.ne']
      linarith
    have hℓp : 0 < Real.log ((q : ℝ) * (|s.im| + 4)) + 2 := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) * (|s.im| + 4) :=
        one_le_mul_of_one_le_of_one_le hq1 (by linarith [abs_nonneg s.im])
      have := Real.log_nonneg h1
      linarith
    have hqε : L ^ (-(ζ / 2)) ≤ (q : ℝ) ^ (-(ζ / (2 * B))) := by
      have h1 : (L ^ B) ^ (-(ζ / (2 * B))) ≤ (q : ℝ) ^ (-(ζ / (2 * B))) :=
        Real.rpow_le_rpow_of_nonpos hqpos hqB (by
          have : 0 ≤ ζ / (2 * B) := by positivity
          linarith)
      have h2 : (L ^ B) ^ (-(ζ / (2 * B))) = L ^ (-(ζ / 2)) := by
        rw [← Real.rpow_mul hL0.le, expo_aux' hB]
      linarith
    have hqε' : (q : ℝ) ^ (ζ / (2 * B)) ≤ L := by
      have h1 : (q : ℝ) ^ (ζ / (2 * B)) ≤ (L ^ B) ^ (ζ / (2 * B)) :=
        Real.rpow_le_rpow hqpos.le hqB (by positivity)
      have h2 : (L ^ B) ^ (ζ / (2 * B)) = L ^ (ζ / 2) := by
        rw [← Real.rpow_mul hL0.le, expo_aux hB]
      have h3 : L ^ (ζ / 2) ≤ L := by
        calc L ^ (ζ / 2) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          _ = L := Real.rpow_one L
      linarith
    have hreg : 1 - min (c₀ / (Real.log ((q : ℝ) * (|s.im| + 4)) + 2))
        (c₀ * (q : ℝ) ^ (-(ζ / (2 * B)))) ≤ s.re := by
      have ha : L ^ (-ζ) ≤ c₀ / (Real.log ((q : ℝ) * (|s.im| + 4)) + 2) := by
        rw [le_div_iff₀ hℓp]
        exact ar_regiao_q hLm0 hB.le hζ hℓ hLmlog hmz_mul hLmh hLK hκo' hc₁o
      have hb : L ^ (-ζ) ≤ c₀ * (q : ℝ) ^ (-(ζ / (2 * B))) := by
        rw [hsplit]
        calc L ^ (-(ζ / 2)) * L ^ (-(ζ / 2)) ≤ c₀ * L ^ (-(ζ / 2)) :=
              mul_le_mul_of_nonneg_right (by linarith) hh0.le
          _ ≤ c₀ * (q : ℝ) ^ (-(ζ / (2 * B))) := mul_le_mul_of_nonneg_left hqε hc₀.le
      have := le_min ha hb
      linarith
    obtain ⟨hne, hbd⟩ := hsg q ψ hψ hq s hreg hs2
    refine ⟨fun _ => hne, ?_⟩
    have hlL : Real.log L ≤ L := by
      have := Real.log_le_sub_one_of_pos hL0; linarith
    calc ‖Zf ψ s‖ ≤ C₀ * max (Real.log ((q : ℝ) * (|s.im| + 4)) + 2) ((q : ℝ) ^ (ζ / (2 * B))) := hbd
      _ ≤ (Cz * (c₁ + 4) + C₀ * (B + c₁ + 5)) * L :=
          ar_cota_q hCz.le hc₁0.le hζL hL1 hC₀.le hB.le hℓ hlL hqε'

end H1Lichtman

#print axioms H1Lichtman.pequenas
