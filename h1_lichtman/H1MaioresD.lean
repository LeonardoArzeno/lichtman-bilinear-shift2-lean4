/-
# Os arcos maiores: as condições para x grande   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo: as escolhas
  ε = L^{−Q}, λ = L^{4Q}, θ = L^{−4Q}, S = L^{−(A+3A₀)} (L = log x, Q = A + 9A₀ + 2C + 6),
  K = ⌈4/δ⌉ + 2, r = ⌊8L^{1−α}⌋ + 1, T = x³, e a prova de que as condições usadas em `cota_Iθ`
  valem para todo x grande.

DEFINIÇÕES
  Kexp δ = ⌈4/δ⌉₊ + 2   (a ordem da derivada no teste da k-ésima derivada).
  Cond α δ A A₀ C Q k x : a lista das condições numéricas sobre x.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `orcamentos`  : os orçamentos B1, B2, B3, B5 (comparação de expoentes de L, L ≥ 1).
  * `orcamento4`  : o orçamento B4, se L^{7Q+9A₀+2C+4+A} ≤ J + 1.
  * `Kexp_props`  : 2 ≤ Kexp δ e δ·(Kexp δ − 1) ≥ 4.
  * `supK_grande` : N₀ ≥ x^δ/2 e x ≥ 2^K·(K−1)! ⟹ 2(x³ + 1) ≤ supK K N₀.
  * `cotaB_ponto` : a mesma conta para x fixo, com L = log x e R dados por hipótese.
  * `cotaB_assint`: para x grande, a cota explícita de cotaB vezes 115·2^K fica ≤ (x^δ/2)^g.
  * `cond_ev`     : 0 < α < 1, δ, Q > 0 ⟹ Cond vale para todo x grande.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1MaioresC
import Mathlib.Tactic

open Filter Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Os orçamentos de expoentes -/

theorem orcamentos {L A A₀ C Q : ℝ} (hL : 1 ≤ L) (hA₀ : 0 < A₀)
    (hQ : Q = A + 9 * A₀ + 2 * C + 6) :
    L ^ (-Q) * ((L ^ C) ^ 2 * L ^ A₀ * L ^ 3) ≤ L ^ (-(A + 3 * A₀)) ∧
    (L ^ (-Q))⁻¹ ^ 3 * L ^ (4 * Q) * ((L ^ A₀) ^ 6 * (L ^ (-(4 * Q))) ^ 2 * (L ^ C) ^ 2 * L ^ 4)
      ≤ L ^ (-(A + 3 * A₀)) ∧
    (L ^ (-Q))⁻¹ ^ 3 * L ^ (4 * Q) * ((L ^ A₀) ^ 6 * (L ^ (-(4 * Q))) ^ 2 * (L ^ C) ^ 2 * L ^ 1)
      ≤ L ^ (-(A + 3 * A₀)) ∧
    (L ^ (-Q))⁻¹ ^ 3 * (L ^ (4 * Q))⁻¹ * ((L ^ C) ^ 2 * L ^ 4) ≤ L ^ (-(A + 3 * A₀)) := by
  have hL0 : 0 < L := by linarith
  subst hQ
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [← Real.rpow_natCast, ← Real.rpow_neg hL0.le, ← Real.rpow_mul hL0.le,
      ← Real.rpow_add hL0, Nat.cast_ofNat, Nat.cast_one]
    apply Real.rpow_le_rpow_of_exponent_le hL
    linarith

theorem orcamento4 {L A A₀ C Q J : ℝ} (hL : 1 ≤ L) (hJ0 : 0 ≤ J)
    (hJ : L ^ (7 * Q + 9 * A₀ + 2 * C + 4 + A) ≤ J + 1) :
    (L ^ (-Q))⁻¹ ^ 3 * L ^ (4 * Q) * ((L ^ A₀) ^ 6 * (L ^ C) ^ 2 * L ^ 4) / (J + 1)
      ≤ L ^ (-(A + 3 * A₀)) := by
  have hL0 : 0 < L := by linarith
  have e : (L ^ (-Q))⁻¹ ^ 3 * L ^ (4 * Q) * ((L ^ A₀) ^ 6 * (L ^ C) ^ 2 * L ^ 4)
      = L ^ (-(A + 3 * A₀)) * L ^ (7 * Q + 9 * A₀ + 2 * C + 4 + A) := by
    simp only [← Real.rpow_natCast, ← Real.rpow_neg hL0.le, ← Real.rpow_mul hL0.le,
      ← Real.rpow_add hL0, Nat.cast_ofNat]
    congr 1
    ring
  rw [e, div_le_iff₀ (by linarith)]
  exact mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hL0.le _)

/-! ## 2. A ordem K do teste da derivada -/

/-- A ordem da derivada. -/
noncomputable def Kexp (δ : ℝ) : ℕ := ⌈4 / δ⌉₊ + 2

theorem Kexp_props {δ : ℝ} (hδ : 0 < δ) : 2 ≤ Kexp δ ∧ 4 ≤ δ * ((Kexp δ : ℝ) - 1) := by
  unfold Kexp
  refine ⟨by omega, ?_⟩
  push_cast
  have h := Nat.le_ceil (4 / δ)
  have e : 4 / δ * δ = 4 := div_mul_cancel₀ 4 hδ.ne'
  nlinarith

theorem supK_grande {δ x : ℝ} {Ke : ℕ} (hKe2 : 2 ≤ Ke) (hKe : 4 ≤ δ * ((Ke : ℝ) - 1))
    (hx : 1 ≤ x) (hxK : (2 : ℝ) ^ Ke * ((Ke - 1).factorial : ℝ) ≤ x) (N₀ : ℕ)
    (hN₀1 : (1 : ℝ) ≤ N₀) (hN₀ : x ^ δ / 2 ≤ N₀) : 2 * (x ^ 3 + 1) ≤ supK Ke N₀ := by
  obtain ⟨m, rfl⟩ : ∃ m, Ke = m + 1 := ⟨Ke - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hxK
  unfold supK
  simp only [Nat.add_sub_cancel]
  have hn0 : (0 : ℝ) < N₀ := by linarith
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hKe' : 4 ≤ δ * (m : ℝ) := by push_cast at hKe; linarith
  rw [le_div_iff₀ hfac]
  have h1 : (N₀ : ℝ) ^ m ≤ (2 * (N₀ : ℝ)) ^ (m + 1) * (N₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have a1 : (N₀ : ℝ) ^ (-(1 : ℝ)) ≤ (N₀ : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN₀1 (by norm_num)
    have a2 : (N₀ : ℝ) ^ (m + 1) ≤ (2 * (N₀ : ℝ)) ^ (m + 1) :=
      pow_le_pow_left₀ hn0.le (by linarith) _
    have a3 : (N₀ : ℝ) ^ m = (N₀ : ℝ) ^ (m + 1) * (N₀ : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, pow_succ, mul_assoc, mul_inv_cancel₀ hn0.ne', mul_one]
    rw [a3]
    exact mul_le_mul a2 a1 (Real.rpow_nonneg hn0.le _) (by positivity)
  have h2 : (x ^ δ / 2) ^ m ≤ (N₀ : ℝ) ^ m :=
    pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg (by linarith) δ) (by norm_num)) hN₀ m
  have h3 : x ^ 4 / 2 ^ m ≤ (x ^ δ / 2) ^ m := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Real.rpow_natCast (x ^ δ), ← Real.rpow_mul (by linarith), ← Real.rpow_natCast x 4]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith
  have h4 : 2 * (x ^ 3 + 1) * (m.factorial : ℝ) ≤ 2 * Real.pi * (x ^ 4 / 2 ^ m) := by
    have hpm : (0 : ℝ) < 2 ^ m := by positivity
    rw [mul_div_assoc', le_div_iff₀ hpm]
    have e : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [e] at hxK
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hx3 : 0 ≤ x ^ 3 + 1 := by positivity
    have i1 := mul_le_mul_of_nonneg_left hxK hx3
    have i2 : (x ^ 3 + 1) * x ≤ 2 * x ^ 4 := by
      have : 1 ≤ x ^ 3 := one_le_pow₀ hx
      nlinarith
    have i3 : 2 * x ^ 4 ≤ 2 * Real.pi * x ^ 4 := by
      have := Real.pi_gt_three
      nlinarith [pow_nonneg hx0 4]
    calc 2 * (x ^ 3 + 1) * (m.factorial : ℝ) * 2 ^ m
        = (x ^ 3 + 1) * (2 * 2 ^ m * (m.factorial : ℝ)) := by ring
      _ ≤ (x ^ 3 + 1) * x := i1
      _ ≤ 2 * Real.pi * x ^ 4 := by linarith
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  calc 2 * (x ^ 3 + 1) * (m.factorial : ℝ) ≤ 2 * Real.pi * (x ^ 4 / 2 ^ m) := h4
    _ ≤ 2 * Real.pi * (x ^ δ / 2) ^ m := mul_le_mul_of_nonneg_left h3 hpi
    _ ≤ 2 * Real.pi * (N₀ : ℝ) ^ m := mul_le_mul_of_nonneg_left h2 hpi
    _ ≤ 2 * Real.pi * ((2 * (N₀ : ℝ)) ^ (m + 1) * (N₀ : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 hpi
    _ = 2 * Real.pi * (2 * (N₀ : ℝ)) ^ (m + 1) * (N₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

/-! ## 3. A condição sobre cotaB -/

/-- A conta para um x fixo, com L = log x e R inteiro dados por hipótese. -/
theorem cotaB_ponto {α δ Q η c x L : ℝ} {R k Ke : ℕ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 < δ)
    (hQ : 0 < Q) (hx0 : 0 < x) (hLx : Real.log x = L) (h16 : 16 ≤ L)
    (hc : c = 30 * 1297 * 37 * 115 * (2 : ℝ) ^ Ke) (hη0 : 0 < η)
    (hηid : η * (6 + 9 * (1 + 2 * (k : ℝ) + 8 * Q)) = ganhoK Ke * δ / 4)
    (hℓ : Real.log L ≤ η * L ^ α)
    (hbig : Real.log c + ganhoK Ke * Real.log 2 ≤ ganhoK Ke * δ / 2 * L)
    (hR9 : (R : ℝ) ≤ 9 * L ^ (1 - α)) :
    30 * (1 + (36 * L ^ 2) ^ 2) * (1 + 36 * L ^ 2) * (16 : ℝ) ^ R * (R : ℝ) ^ (R * k) /
        (L ^ (-(4 * Q))) ^ (2 * R) * 115 * 2 ^ Ke
      ≤ (x ^ δ / 2) ^ ganhoK Ke := by
  have hg0 : 0 < ganhoK Ke := by unfold ganhoK; positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc0 : 0 < c := by rw [hc]; positivity
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hℓ0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hLα : L ^ α ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 hα1
    rwa [Real.rpow_one] at this
  have hsL : L ^ (1 - α) ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 (show 1 - α ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have hsα : L ^ (1 - α) * L ^ α = L := by
    rw [← Real.rpow_add hL0]; simp
  have hRL2 : (R : ℝ) ≤ L ^ 2 := by nlinarith
  -- passo A
  have hP1 : 30 * (1 + (36 * L ^ 2) ^ 2) * (1 + 36 * L ^ 2) * 115 * 2 ^ Ke ≤ c * L ^ 6 := by
    have a1 : 1 + (36 * L ^ 2) ^ 2 ≤ 1297 * L ^ 4 := by nlinarith [one_le_pow₀ hL1 (n := 4)]
    have a2 : 1 + 36 * L ^ 2 ≤ 37 * L ^ 2 := by nlinarith [one_le_pow₀ hL1 (n := 2)]
    rw [hc]
    calc 30 * (1 + (36 * L ^ 2) ^ 2) * (1 + 36 * L ^ 2) * 115 * 2 ^ Ke
        ≤ 30 * (1297 * L ^ 4) * (37 * L ^ 2) * 115 * 2 ^ Ke := by gcongr
      _ = 30 * 1297 * 37 * 115 * (2 : ℝ) ^ Ke * L ^ 6 := by ring
  have h16R : (16 : ℝ) ^ R ≤ L ^ R := pow_le_pow_left₀ (by norm_num) h16 _
  have hRR : (R : ℝ) ^ (R * k) ≤ L ^ (2 * (R * k)) := by
    rw [pow_mul L 2 (R * k)]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hRL2 _
  have hinv : ((L ^ (-(4 * Q))) ^ (2 * R))⁻¹ = (L ^ (4 * Q)) ^ (2 * R) := by
    rw [← inv_pow, Real.rpow_neg hL0.le, inv_inv]
  have hT0 : 0 ≤ (L ^ (4 * Q)) ^ (2 * R) := pow_nonneg (Real.rpow_nonneg hL0.le _) _
  have hA : 30 * (1 + (36 * L ^ 2) ^ 2) * (1 + 36 * L ^ 2) * (16 : ℝ) ^ R * (R : ℝ) ^ (R * k) /
        (L ^ (-(4 * Q))) ^ (2 * R) * 115 * 2 ^ Ke
      ≤ c * L ^ (6 + R + 2 * (R * k)) * (L ^ (4 * Q)) ^ (2 * R) := by
    have e : 30 * (1 + (36 * L ^ 2) ^ 2) * (1 + 36 * L ^ 2) * (16 : ℝ) ^ R * (R : ℝ) ^ (R * k) /
          (L ^ (-(4 * Q))) ^ (2 * R) * 115 * 2 ^ Ke
        = (30 * (1 + (36 * L ^ 2) ^ 2) * (1 + 36 * L ^ 2) * 115 * 2 ^ Ke) * (16 : ℝ) ^ R *
          (R : ℝ) ^ (R * k) * ((L ^ (-(4 * Q))) ^ (2 * R))⁻¹ := by ring
    rw [e, hinv, pow_add, pow_add]
    have i1 := mul_le_mul hP1 h16R (by positivity) (mul_nonneg hc0.le (by positivity))
    have i2 := mul_le_mul i1 hRR (by positivity)
      (mul_nonneg (mul_nonneg hc0.le (by positivity)) (pow_nonneg hL0.le _))
    calc (30 * (1 + (36 * L ^ 2) ^ 2) * (1 + 36 * L ^ 2) * 115 * 2 ^ Ke) * (16 : ℝ) ^ R *
          (R : ℝ) ^ (R * k) * (L ^ (4 * Q)) ^ (2 * R)
        ≤ c * L ^ 6 * L ^ R * L ^ (2 * (R * k)) * (L ^ (4 * Q)) ^ (2 * R) :=
          mul_le_mul_of_nonneg_right i2 hT0
      _ = c * (L ^ 6 * L ^ R * L ^ (2 * (R * k))) * (L ^ (4 * Q)) ^ (2 * R) := by ring
  -- passo B
  have hApos : 0 < c * L ^ (6 + R + 2 * (R * k)) * (L ^ (4 * Q)) ^ (2 * R) :=
    mul_pos (mul_pos hc0 (pow_pos hL0 _)) (pow_pos (Real.rpow_pos_of_pos hL0 _) _)
  have hxδ : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
  have hRpos : 0 < (x ^ δ / 2) ^ ganhoK Ke := Real.rpow_pos_of_pos (by positivity) _
  have hlogA : Real.log (c * L ^ (6 + R + 2 * (R * k)) * (L ^ (4 * Q)) ^ (2 * R))
      = Real.log c + ((6 + R + 2 * (R * k) : ℕ) : ℝ) * Real.log L +
        ((2 * R : ℕ) : ℝ) * (4 * Q * Real.log L) := by
    rw [Real.log_mul (mul_pos hc0 (pow_pos hL0 _)).ne' (pow_pos (Real.rpow_pos_of_pos hL0 _) _).ne',
      Real.log_mul hc0.ne' (pow_pos hL0 _).ne', Real.log_pow, Real.log_pow, Real.log_rpow hL0]
  have hlogB : Real.log ((x ^ δ / 2) ^ ganhoK Ke) = ganhoK Ke * (δ * L - Real.log 2) := by
    rw [Real.log_rpow (by positivity), Real.log_div hxδ.ne' (by norm_num), Real.log_rpow hx0, hLx]
  have hB : Real.log c + ((6 + R + 2 * (R * k) : ℕ) : ℝ) * Real.log L +
        ((2 * R : ℕ) : ℝ) * (4 * Q * Real.log L) ≤ ganhoK Ke * (δ * L - Real.log 2) := by
    push_cast
    have i1 : (R : ℝ) * Real.log L ≤ 9 * η * L := by
      calc (R : ℝ) * Real.log L ≤ (9 * L ^ (1 - α)) * Real.log L :=
            mul_le_mul_of_nonneg_right hR9 hℓ0
        _ ≤ (9 * L ^ (1 - α)) * (η * L ^ α) :=
            mul_le_mul_of_nonneg_left hℓ (by positivity)
        _ = 9 * η * (L ^ (1 - α) * L ^ α) := by ring
        _ = 9 * η * L := by rw [hsα]
    have hq0 : 0 ≤ 1 + 2 * (k : ℝ) + 8 * Q := by linarith
    have i2 := mul_le_mul_of_nonneg_right i1 hq0
    have i3 : Real.log L ≤ η * L := hℓ.trans (mul_le_mul_of_nonneg_left hLα hη0.le)
    have i4 : η * L * (6 + 9 * (1 + 2 * (k : ℝ) + 8 * Q)) = ganhoK Ke * δ / 4 * L := by
      rw [show η * L * (6 + 9 * (1 + 2 * (k : ℝ) + 8 * Q))
          = (η * (6 + 9 * (1 + 2 * (k : ℝ) + 8 * Q))) * L by ring, hηid]
    have i5 : 0 ≤ ganhoK Ke * δ * L := mul_nonneg (mul_nonneg hg0.le hδ.le) hL0.le
    linarith
  have hfin : c * L ^ (6 + R + 2 * (R * k)) * (L ^ (4 * Q)) ^ (2 * R) ≤ (x ^ δ / 2) ^ ganhoK Ke := by
    rw [← Real.log_le_log_iff hApos hRpos, hlogA, hlogB]
    exact hB
  exact hA.trans hfin

theorem cotaB_assint {α δ Q : ℝ} (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (hQ : 0 < Q)
    (k Ke : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      30 * (1 + (36 * (Real.log x) ^ 2) ^ 2) * (1 + 36 * (Real.log x) ^ 2) * (16 : ℝ) ^ (Rr α x) *
          ((Rr α x : ℕ) : ℝ) ^ (Rr α x * k) / ((Real.log x) ^ (-(4 * Q))) ^ (2 * Rr α x) * 115 *
          2 ^ Ke
        ≤ (x ^ δ / 2) ^ ganhoK Ke := by
  have hg0 : 0 < ganhoK Ke := by unfold ganhoK; positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hden : 0 < 4 * (6 + 9 * (1 + 2 * (k : ℝ) + 8 * Q)) := by nlinarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ganhoK Ke * δ / (4 * (6 + 9 * (1 + 2 * (k : ℝ) + 8 * Q))) :=
    ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact div_pos (mul_pos hg0 hδ) hden
  have hηid : η * (6 + 9 * (1 + 2 * (k : ℝ) + 8 * Q)) = ganhoK Ke * δ / 4 := by
    rw [hη]; field_simp
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 30 * 1297 * 37 * 115 * (2 : ℝ) ^ Ke := ⟨_, rfl⟩
  have hgd : 0 < ganhoK Ke * δ / 2 := by positivity
  have e1 := tendsto_log_nat.eventually_ge_atTop (16 : ℝ)
  have e2 := tendsto_log_nat.eventually (pot_le_exp hα hη0 1 1)
  have e3 := tendsto_log_nat.eventually_ge_atTop
    ((Real.log c + ganhoK Ke * Real.log 2) / (ganhoK Ke * δ / 2))
  filter_upwards [e1, e2, e3, eventually_gt_atTop (0 : ℝ)] with x h16 hpe hbig hx0
  have hL0 : 0 < Real.log x := by linarith
  have hℓ : Real.log (Real.log x) ≤ η * (Real.log x) ^ α := by
    rw [Real.rpow_one, one_mul] at hpe
    rw [Real.log_le_iff_le_exp hL0]; exact hpe
  have hbig' : Real.log c + ganhoK Ke * Real.log 2 ≤ ganhoK Ke * δ / 2 * Real.log x := by
    have := (div_le_iff₀ hgd).mp hbig; linarith
  obtain ⟨-, -, hR2⟩ := Rr_props (α := α) (x := x)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hL0.le _))
  have hs1 : 1 ≤ (Real.log x) ^ (1 - α) := Real.one_le_rpow (by linarith) (by linarith)
  have hR9 : (Rr α x : ℝ) ≤ 9 * (Real.log x) ^ (1 - α) := by linarith
  exact cotaB_ponto hα.le hα1.le hδ hQ hx0 rfl h16 hc hη0 hηid hℓ hbig' hR9

/-! ## 4. As condições -/

/-- As condições numéricas sobre x usadas na montagem final. -/
structure Cond (α δ A A₀ C Q : ℝ) (k : ℕ) (x : ℝ) : Prop where
  x2000 : 2000 ≤ x
  L4 : 4 ≤ Real.log x
  Lα : 3 ≤ (Real.log x) ^ α
  xδ : 130 ≤ x ^ δ
  eps : (Real.log x) ^ (-Q) ≤ 1 / 10
  epsx : 4 / x ≤ (Real.log x) ^ (-Q)
  LAx : 2 * (Real.log x) ^ A₀ ≤ x
  supk : ∀ N₀ : ℕ, x ^ δ / 2 ≤ (N₀ : ℝ) → 2 * (x ^ 3 + 1) ≤ supK (Kexp δ) N₀
  cotab : 30 * (1 + (36 * (Real.log x) ^ 2) ^ 2) * (1 + 36 * (Real.log x) ^ 2) *
      (16 : ℝ) ^ (Rr α x) * ((Rr α x : ℕ) : ℝ) ^ (Rr α x * k) /
      ((Real.log x) ^ (-(4 * Q))) ^ (2 * Rr α x) * 115 * 2 ^ (Kexp δ)
    ≤ (x ^ δ / 2) ^ ganhoK (Kexp δ)
  B4 : (Real.log x) ^ (7 * Q + 9 * A₀ + 2 * C + 4 + A) ≤ x

theorem cond_ev {α δ A A₀ C Q : ℝ} (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (hQ : 0 < Q)
    (k : ℕ) : ∀ᶠ x : ℝ in atTop, Cond α δ A A₀ C Q k x := by
  obtain ⟨hK2, hK4⟩ := Kexp_props hδ
  have e1 := eventually_ge_atTop (max 2000 ((2 : ℝ) ^ (Kexp δ) * ((Kexp δ - 1).factorial : ℝ)))
  have e2 := tendsto_log_nat.eventually_ge_atTop (4 : ℝ)
  have e3 := tendsto_log_nat.eventually ((tendsto_rpow_atTop hα).eventually_ge_atTop (3 : ℝ))
  have e4 := (tendsto_rpow_atTop hδ).eventually_ge_atTop (130 : ℝ)
  have e5 := tendsto_log_nat.eventually ((tendsto_rpow_neg_atTop hQ).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  have e6 := tendsto_log_nat.eventually (pot_le_exp (α := 1) one_pos one_pos 4 Q)
  have e7 := tendsto_log_nat.eventually (pot_le_exp (α := 1) one_pos one_pos 2 A₀)
  have e8 := cotaB_assint hα hα1 hδ hQ k (Kexp δ)
  have e9 := tendsto_log_nat.eventually
    (pot_le_exp (α := 1) one_pos one_pos 1 (7 * Q + 9 * A₀ + 2 * C + 4 + A))
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, eventually_gt_atTop (0 : ℝ)]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 hx0
  have hx2000 : 2000 ≤ x := le_trans (le_max_left _ _) h1
  have hxK : (2 : ℝ) ^ (Kexp δ) * ((Kexp δ - 1).factorial : ℝ) ≤ x :=
    le_trans (le_max_right _ _) h1
  have hexp : Real.exp (Real.log x) = x := Real.exp_log hx0
  simp only [Real.rpow_one, one_mul, hexp] at h6 h7 h9
  refine ⟨hx2000, h2, h3, h4, h5, ?_, h7, ?_, h8, h9⟩
  · have hL0 : 0 < Real.log x := by linarith
    have hLQ : 0 < (Real.log x) ^ Q := Real.rpow_pos_of_pos hL0 Q
    rw [Real.rpow_neg hL0.le, div_le_iff₀ hx0, inv_mul_eq_div, le_div_iff₀ hLQ]
    linarith
  · intro N₀ hN₀
    exact supK_grande hK2 hK4 (by linarith) hxK N₀ (by linarith) hN₀

end H1Lichtman

#print axioms H1Lichtman.orcamentos
#print axioms H1Lichtman.orcamento4
#print axioms H1Lichtman.supK_grande
#print axioms H1Lichtman.cotaB_ponto
#print axioms H1Lichtman.cotaB_assint
#print axioms H1Lichtman.cond_ev
