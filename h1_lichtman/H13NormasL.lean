/-
# As normas de aresta em constantes explícitas   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Montagem assintótica a partir de `h96_final`: as peças de ρ2 e as
  constantes cruas, com V_i ∈ [1/3, 1] (H13Vi), em potências de L e de B.

DEFINIÇÕES
  * (nenhuma nova) rhoLimpa, rhoMaior (H13NormaAssinada), rhoBruto2 (H13CruaRefinada),
    Rcru, Ccru (H13Cruas), CntR (H13Maior), Cbloco (H13Bloco).

O QUE ESTÁ PROVADO (com λ_i ≥ 100 para i ∈ J, L ≥ 1, A₀ ≥ 0, Y ≥ 1; k = |J|)
  * `card_Icc9_le` : #[−⌈9Y⌉, ⌈9Y⌉] ≤ 18Y + 3.     * `Hs_le` : H_s ≤ 337·L^{3A₀}.   * `Hc_le`.
  * `prod_inv_le`, `prod_inv_le'` : ∏_i (1 + 1/V_i) ≤ 4^k.
  * `Rcru_le` : Rcru(B) ≤ 2^k·16·337L^{3A₀}·(1+3B)^k.
  * `Ccru_le` : Ccru(B) ≤ 2^k·16·337L^{3A₀}·(1+B)^k·4^k.
  * `rhoBruto2_le` : se E = 2B/(nA+1)^k + (1+B)^k·e^{−Λ/4} ≤ 1, então rhoBruto2 ≤ 1536·64^k·E.
  * `CntR_le` : CntR(Y, Pmin) ≤ 12577·Y/Pmin + 162·Y^{0,8}.
  * `rhoMaior_le` : rhoMaior ≤ 64·16^k·336L^{3A₀}·(1+3B)^{2k}·(16L^{3A₀}/Y)·k·CntR(Y, Pmin).
  * `rhoLimpa_le` : rhoLimpa(Nt, Ξ) ≤ 36^k·21·(Cbloco(2816, Y, ⌊L^{A₀}⌋, Nt, Ξ)/Y)².

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * λ_i ≥ 100: vale para x grande, pois λ_i ≥ (ln x)^α.
-/
import H13MomSimples
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-- `#[−⌈9Y⌉, ⌈9Y⌉] ≤ 18Y + 3`. -/
theorem card_Icc9_le {Y : ℝ} (hY : 0 ≤ Y) :
    ((Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉).card : ℝ) ≤ 18 * Y + 3 := by
  have hc0 : 0 ≤ ⌈9 * Y⌉ := Int.ceil_nonneg (by positivity)
  have hc1 : ((⌈9 * Y⌉ : ℤ) : ℝ) < 9 * Y + 1 := Int.ceil_lt_add_one _
  rw [Int.card_Icc]
  have e1 : ⌈9 * Y⌉ + 1 - -⌈9 * Y⌉ = 2 * ⌈9 * Y⌉ + 1 := by ring
  rw [e1]
  have e2 : (((2 * ⌈9 * Y⌉ + 1).toNat : ℕ) : ℝ) = ((2 * ⌈9 * Y⌉ + 1 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [e2]
  push_cast
  linarith

namespace DadosOp

variable {O : DadosOp}

/-- `H_s ≤ 337·L^{3A₀}`. -/
theorem Hs_le (hL : 1 ≤ O.L) (hA : 0 ≤ O.A₀) (hY : 1 ≤ O.Y) :
    1 + ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y)
      ≤ 337 * O.L ^ (3 * O.A₀) := by
  have hY0 : 0 < O.Y := by linarith
  have hc := card_Icc9_le hY0.le
  have hL1 : 1 ≤ O.L ^ (3 * O.A₀) := Real.one_le_rpow hL (by positivity)
  have hc' : ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) ≤ 21 * O.Y := by linarith
  have h1 : ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y)
      ≤ (21 * O.Y) * (16 * O.L ^ (3 * O.A₀) / O.Y) :=
    mul_le_mul_of_nonneg_right hc' (by positivity)
  have h2 : (21 * O.Y) * (16 * O.L ^ (3 * O.A₀) / O.Y) = 336 * O.L ^ (3 * O.A₀) := by
    field_simp; ring
  linarith

/-- `H_c = #[−⌈9Y⌉,⌈9Y⌉]·16L^{3A₀}/Y ≤ 336·L^{3A₀}`. -/
theorem Hc_le (hL : 1 ≤ O.L) (hA : 0 ≤ O.A₀) (hY : 1 ≤ O.Y) :
    ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y)
      ≤ 336 * O.L ^ (3 * O.A₀) := by
  have hY0 : 0 < O.Y := by linarith
  have hc := card_Icc9_le hY0.le
  have hc' : ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) ≤ 21 * O.Y := by linarith
  have h1 : ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y)
      ≤ (21 * O.Y) * (16 * O.L ^ (3 * O.A₀) / O.Y) :=
    mul_le_mul_of_nonneg_right hc' (by positivity)
  have h2 : (21 * O.Y) * (16 * O.L ^ (3 * O.A₀) / O.Y) = 336 * O.L ^ (3 * O.A₀) := by
    field_simp; ring
  linarith

theorem prod_inv_le (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) :
    ∏ i ∈ O.J, (1 + 1 / O.Vi i) ≤ 4 ^ O.J.card := by
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
  · have := Vi_pos' (hl i hi); positivity
  · have hv := Vi_ge (hl i hi)
    have hv0 : 0 < O.Vi i := lt_of_lt_of_le (by norm_num) hv
    have : 1 / O.Vi i ≤ 3 := by rw [div_le_iff₀ hv0]; linarith
    linarith

theorem prod_inv_le' (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) :
    ∏ i : O.J, (1 + 1 / O.Vi i) ≤ 4 ^ O.J.card := by
  rw [Finset.prod_coe_sort O.J (fun i => 1 + 1 / O.Vi i)]
  exact prod_inv_le hl

theorem prod_inv_nonneg (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) :
    0 ≤ ∏ i ∈ O.J, (1 + 1 / O.Vi i) :=
  Finset.prod_nonneg fun i hi => by have := Vi_pos' (hl i hi); positivity

theorem prod_inv_nonneg' (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) :
    0 ≤ ∏ i : O.J, (1 + 1 / O.Vi i) :=
  Finset.prod_nonneg fun i _ => by have := Vi_pos' (hl i i.2); positivity

theorem prodB_nonneg (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) (B : ℕ) :
    0 ≤ ∏ i : O.J, (1 + (B : ℝ) / O.Vi i) :=
  Finset.prod_nonneg fun i _ => by have := Vi_pos' (hl i i.2); positivity

/-- **`Rcru ≤ 2^k·16·337L^{3A₀}·(1+3B)^k`**. -/
theorem Rcru_le (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) (hL : 1 ≤ O.L) (hA : 0 ≤ O.A₀)
    (hY : 1 ≤ O.Y) (B : ℕ) :
    O.Rcru B ≤ 2 ^ O.J.card * (16 * (337 * O.L ^ (3 * O.A₀))) * (1 + 3 * (B : ℝ)) ^ O.J.card := by
  unfold Rcru
  have h1 := Hs_le hL hA hY
  have h2 := prod_fator_le hl (a := (B : ℝ)) (Nat.cast_nonneg B)
  have h3 := prodB_nonneg hl B
  have h0 : 0 ≤ 1 + ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y) := by
    have : 0 < O.Y := by linarith
    positivity
  gcongr

/-- **`Ccru ≤ 2^k·16·337L^{3A₀}·(1+B)^k·4^k`**. -/
theorem Ccru_le (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) (hL : 1 ≤ O.L) (hA : 0 ≤ O.A₀)
    (hY : 1 ≤ O.Y) (B : ℕ) :
    O.Ccru B ≤ 2 ^ O.J.card * (16 * (337 * O.L ^ (3 * O.A₀))) *
      ((1 + (B : ℝ)) ^ O.J.card * 4 ^ O.J.card) := by
  unfold Ccru
  have h1 := Hs_le hL hA hY
  have h2 := prod_inv_le' hl
  have h3 := prod_inv_nonneg' hl
  have h0 : 0 ≤ 1 + ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y) := by
    have : 0 < O.Y := by linarith
    positivity
  gcongr

/-- **A parte crua das ligadas**: com `E = 2B/(nA+1)^k + (1+B)^k·e^{−Λ/4} ≤ 1`,
`rhoBruto2 ≤ 1536·64^k·E`. -/
theorem rhoBruto2_le (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) (B : ℕ) (Λ : ℝ)
    (hE : 2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4) ≤ 1) :
    O.rhoBruto2 B Λ ≤ 1536 * 64 ^ O.J.card *
      (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4)) := by
  unfold rhoBruto2
  set E := 2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4) with hEd
  have hE0 : 0 ≤ E := by rw [hEd]; positivity
  have p1 := prod_inv_le hl
  have p1' := prod_inv_le' hl
  have q1 := prod_inv_nonneg hl
  have q1' := prod_inv_nonneg' hl
  set k := O.J.card
  have hstep : 2 * ((2 ^ k * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) * E) *
        (16 * 1 * ∏ i : O.J, (1 + 1 / O.Vi i)) +
      (2 ^ k * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) * E + 2 ^ k * (16 * 1)) *
        ((∏ i : O.J, (1 + 1 / O.Vi i)) * (2 ^ k * 16 * E)))
      ≤ 2 * ((2 ^ k * 16 * 4 ^ k * E) * (16 * 1 * 4 ^ k) +
      (2 ^ k * 16 * 4 ^ k * 1 + 2 ^ k * (16 * 1)) * (4 ^ k * (2 ^ k * 16 * E))) := by
    gcongr
  refine hstep.trans ?_
  have e1 : (2 : ℝ) ^ k * 4 ^ k = 8 ^ k := by rw [← mul_pow]; norm_num
  have e2 : (4 : ℝ) ^ k * 4 ^ k = 16 ^ k := by rw [← mul_pow]; norm_num
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h4 : (2 : ℝ) ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h32 : (2 : ℝ) ^ k * 16 ^ k ≤ 64 ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h64 : (8 : ℝ) ^ k * 8 ^ k = 64 ^ k := by rw [← mul_pow]; norm_num
  have h28 : (2 : ℝ) ^ k * 8 ^ k ≤ 64 ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hp2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  have hp4 : (0 : ℝ) ≤ 4 ^ k := by positivity
  have hp8 : (0 : ℝ) ≤ 8 ^ k := by positivity
  -- reescrevemos em termos de 2^k, 4^k
  have r1 : (2 ^ k * 16 * 4 ^ k * E) * (16 * 1 * 4 ^ k) = 256 * (2 ^ k * (4 ^ k * 4 ^ k)) * E := by ring
  have r2 : (2 ^ k * 16 * 4 ^ k * 1 + 2 ^ k * (16 * 1)) * (4 ^ k * (2 ^ k * 16 * E))
      = 256 * ((2 ^ k * 4 ^ k) * (2 ^ k * 4 ^ k) + (2 ^ k * 4 ^ k) * 2 ^ k) * E := by ring
  rw [r1, r2, e2, e1, h64]
  have a1 : (2 : ℝ) ^ k * 16 ^ k * E ≤ 64 ^ k * E := mul_le_mul_of_nonneg_right h32 hE0
  have a2 : ((8 : ℝ) ^ k * 2 ^ k) * E ≤ 64 ^ k * E := by
    rw [mul_comm ((8 : ℝ) ^ k)]; exact mul_le_mul_of_nonneg_right h28 hE0
  nlinarith

/-- `CntR(Y, Pmin) ≤ 12577·Y/Pmin + 162·Y^{0.8}` para `Y ≥ 1`. -/
theorem CntR_le {Y Pmin : ℝ} (hY : 1 ≤ Y) (hP : 0 < Pmin) :
    CntR Y Pmin ≤ 12577 * Y / Pmin + 162 * Y ^ (0.8 : ℝ) := by
  unfold CntR
  have hY0 : 0 < Y := by linarith
  have h12 : Y ^ (1 / 2 : ℝ) ≤ Y := by
    calc Y ^ (1 / 2 : ℝ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
      _ = Y := Real.rpow_one Y
  have h08 : Y ^ (0.8 : ℝ) ≤ Y := by
    calc Y ^ (0.8 : ℝ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
      _ = Y := Real.rpow_one Y
  have h12' : Y ^ (1 / 2 : ℝ) ≤ Y ^ (0.8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have h1 : (1 : ℝ) ≤ Y ^ (0.8 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hnum : 48 * 16 ^ 2 * Y + 8 * 16 * Y ^ (1 / 2 : ℝ) + 6 * 16 * Y ^ (0.8 : ℝ) + 1 ≤ 12577 * Y := by
    nlinarith
  have hd : (48 * 16 ^ 2 * Y + 8 * 16 * Y ^ (1 / 2 : ℝ) + 6 * 16 * Y ^ (0.8 : ℝ) + 1) / Pmin
      ≤ 12577 * Y / Pmin := div_le_div_of_nonneg_right hnum hP.le
  linarith

/-- **A parte maior das ligadas**:
`rhoMaior ≤ 64·16^k·(336L^{3A₀})·(1+3B)^{2k}·(16L^{3A₀}/Y)·k·CntR`. -/
theorem rhoMaior_le (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) (hL : 1 ≤ O.L) (hA : 0 ≤ O.A₀)
    (hY : 1 ≤ O.Y) (B : ℕ) {Pmin : ℝ} (hP : 0 < Pmin) :
    O.rhoMaior B Pmin ≤ 64 * 16 ^ O.J.card * (336 * O.L ^ (3 * O.A₀)) *
      (1 + 3 * (B : ℝ)) ^ (2 * O.J.card) *
      ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin)) := by
  unfold rhoMaior
  have hY0 : 0 < O.Y := by linarith
  have hc := Hc_le hL hA hY
  have pB := prod_fator_le hl (a := (B : ℝ)) (Nat.cast_nonneg B)
  have qB := prodB_nonneg hl B
  have p1' := prod_inv_le' hl
  have q1' := prod_inv_nonneg' hl
  have hCnt := CntR_nonneg hY0.le hP
  set k := O.J.card
  set W := (16 * O.L ^ (3 * O.A₀) / O.Y) * (k * CntR O.Y Pmin) with hW
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  set Hc := ((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) * (16 * O.L ^ (3 * O.A₀) / O.Y)
  have hHc0 : 0 ≤ Hc := by positivity
  have hB1 : (1 + (B : ℝ)) ^ k ≤ (1 + 3 * (B : ℝ)) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) B]) k
  have hstep : 2 * ((2 ^ k * (∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) * W) *
        (2 ^ k * (16 * Hc) * ((1 + (B : ℝ)) ^ k * ∏ i : O.J, (1 + 1 / O.Vi i))) +
      (2 ^ k * (16 * Hc) * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
        (2 ^ k * ((1 + (B : ℝ)) ^ k * ∏ i : O.J, (1 + 1 / O.Vi i)) * W))
      ≤ 2 * ((2 ^ k * (1 + 3 * (B : ℝ)) ^ k * W) *
        (2 ^ k * (16 * (336 * O.L ^ (3 * O.A₀))) * ((1 + 3 * (B : ℝ)) ^ k * 4 ^ k)) +
      (2 ^ k * (16 * (336 * O.L ^ (3 * O.A₀))) * (1 + 3 * (B : ℝ)) ^ k) *
        (2 ^ k * ((1 + 3 * (B : ℝ)) ^ k * 4 ^ k) * W)) := by
    gcongr
  refine hstep.trans (le_of_eq ?_)
  have e1 : (2 : ℝ) ^ k * 2 ^ k * 4 ^ k = 16 ^ k := by rw [← mul_pow, ← mul_pow]; norm_num
  have e2 : (1 + 3 * (B : ℝ)) ^ (2 * k) = (1 + 3 * (B : ℝ)) ^ k * (1 + 3 * (B : ℝ)) ^ k := by
    rw [two_mul, pow_add]
  rw [e2, ← e1]
  ring

/-- **A aresta limpa**: `rhoLimpa ≤ 36^k·21·(Cbloco/Y)²` (V ≥ 3^{−k}). -/
theorem rhoLimpa_le (hl : ∀ i ∈ O.J, 100 ≤ lam O.α O.x i) (hY : 1 ≤ O.Y) (Nt : ℕ) (Ξ : ℝ) :
    O.rhoLimpa Nt Ξ ≤ 36 ^ O.J.card *
      (21 * (Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ Nt Ξ / O.Y) ^ 2) := by
  unfold rhoLimpa
  have hY0 : 0 < O.Y := by linarith
  obtain ⟨hV1, -⟩ := V_cotas hl
  have hV0 : 0 < O.V := V_pos' hl
  set k := O.J.card
  have hinv : (1 / O.V) ^ 2 ≤ 9 ^ k := by
    have h3 : (1 : ℝ) / O.V ≤ 3 ^ k := by
      rw [div_le_iff₀ hV0]
      have : (3 : ℝ) ^ k * (1 / 3) ^ k = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (show (0 : ℝ) < 3 by norm_num) k]
    calc (1 / O.V) ^ 2 ≤ ((3 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = 9 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e : (1 / (O.V * O.Y)) ^ 2 * (21 * Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ Nt Ξ ^ 2)
      = (1 / O.V) ^ 2 * (21 * (Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ Nt Ξ / O.Y) ^ 2) := by
    field_simp
  rw [e]
  have h36 : (4 : ℝ) ^ k * 9 ^ k = 36 ^ k := by rw [← mul_pow]; norm_num
  have hC : 0 ≤ 21 * (Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ Nt Ξ / O.Y) ^ 2 := by positivity
  calc (4 : ℝ) ^ k * ((1 / O.V) ^ 2 * (21 * (Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ Nt Ξ / O.Y) ^ 2))
      ≤ 4 ^ k * (9 ^ k * (21 * (Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ Nt Ξ / O.Y) ^ 2)) := by gcongr
    _ = _ := by rw [← mul_assoc, h36]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.Rcru_le
#print axioms H1Lichtman.DadosOp.Ccru_le
#print axioms H1Lichtman.DadosOp.rhoBruto2_le
#print axioms H1Lichtman.DadosOp.rhoMaior_le
#print axioms H1Lichtman.DadosOp.rhoLimpa_le
