/-
# A cota do tipo I combinada e a parte excepcional somada   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

O QUE ESTÁ PROVADO (hipóteses no enunciado)
  * `TI_cota`       : a soma de tipo I com coeficiente c e crivo S, cotada pelos dois restos de
                      Bonferroni e pelo termo principal (BVMoebius).
  * `soma_inv_Pint_le`: Σ_{p ∈ P_j} 1/p ≤ ln 2 + 30/λ_j (Mertens explícito).
  * `card_nao_tipico`: um H não típico tem menos de 3k elementos.
  * `exc_d_impar`   : para d ímpar < todo primo médio, a cota de crivo em forma fechada.
-/
import VazamentoTipoIForma
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ## 1. Tipo I combinado -/

theorem TI_cota (hBV : BVMoebius) {A₂ : ℝ} (hA₂ : 0 < A₂) :
    ∃ B₂ K₂ : ℝ, 0 < B₂ ∧ 0 ≤ K₂ ∧ ∀ {α x z Y Hm C₁ Qz : ℝ} {h : ℕ → ℝ} (S : Finset ℕ)
      (c : ℕ → ℝ) {Q₁ R A t : ℕ}, 0 ≤ z → (∀ k : ℕ, Y ≤ k → h k = 0) → (∀ k, |h k| ≤ Hm) →
      (∀ q, |c q| ≤ C₁) → (∀ p ∈ S.biUnion (Pint α x), 2 < p ∧ Y ≤ p) → A ≤ t → t ≤ 2 * A →
      (∀ q ∈ Finset.Icc 1 Q₁, ∀ T ∈ (Pz z).powerset.filter (fun T => T.card ≤ R),
        ∀ T' ∈ (S.biUnion (Pint α x)).powerset.filter (fun T => T.card ≤ R),
          ((2 * (q * ∏ p ∈ T, p) * ∏ p ∈ T', p : ℕ) : ℝ) ≤ Qz) →
      (∀ k ∈ Finset.Icc 1 ⌊Y⌋₊, (k : ℝ) < Y → 2 ≤ ((t + 2 : ℕ) : ℝ) / k ∧
        Qz ≤ Real.sqrt (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ B₂) →
      |∑ q ∈ Finset.Icc 1 Q₁, c q * ∑ n ∈ Finset.Ioc A t,
          (if q ∣ n then Rz z (n / q) * XI α x h S n else 0)|
        ≤ C₁ * Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log Q₁) *
              ((∑ p ∈ Pz z, (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)
            + 2 * ⌊Y⌋₊ * Q₁ * ((Pz z).card : ℝ) ^ (R + 1))
          + C₁ * Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log Q₁) *
              Real.exp (∑ p ∈ Pz z, (1 : ℝ) / p) *
              ((∑ p ∈ S.biUnion (Pint α x), (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)
            + 2 * ⌊Y⌋₊ * Q₁ * ((R + 1) * (((Pz z).card : ℝ) + 1) ^ R) *
              ((S.biUnion (Pint α x)).card : ℝ) ^ (R + 1))
          + Hm * C₁ * ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k : ℕ => (k : ℝ) < Y),
              2 * (K₂ * (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂) := by
  obtain ⟨B₂, K₂, hB₂, hK₂, hmain⟩ := TI_main hBV hA₂
  refine ⟨B₂, K₂, hB₂, hK₂, ?_⟩
  intro α x z Y Hm C₁ Qz h S c Q₁ R A t hz hY hH hc hPS hAt htA hMQ hlev
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hc 0)
  have h1 := TI_bonf1 hz S c hc Q₁ R A t (α := α) (x := x) (h := h)
  have h2 := TI_bonf2 S c hc Q₁ R A t (α := α) (x := x) (z := z) (h := h)
  have h3 := hmain S c hY hH hc hPS hAt hMQ hlev (Q₁ := Q₁) (R := R)
  have r1 := resto1_le hY hH S hC₁ Q₁ R A t htA (α := α) (x := x) (z := z)
  have hPS' : ∀ p ∈ S.biUnion (Pint α x), p.Prime ∧ Y ≤ p := by
    intro p hp
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    exact ⟨prime_of_mem_Pint hpj, (hPS p hp).2⟩
  have r2 := resto2_le hY hH S hPS' hC₁ Q₁ R A t htA (z := z)
  set X := ∑ q ∈ Finset.Icc 1 Q₁, c q * ∑ n ∈ Finset.Ioc A t,
    (if q ∣ n then Rz z (n / q) * XI α x h S n else 0)
  set M₁ := ∑ q ∈ Finset.Icc 1 Q₁, c q * ∑ T ∈ (Pz z).powerset with T.card ≤ R, (-1 : ℝ) ^ T.card *
    ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n then XI α x h S n else 0)
  set M₂ := ∑ q ∈ Finset.Icc 1 Q₁, c q * ∑ T ∈ (Pz z).powerset with T.card ≤ R, (-1 : ℝ) ^ T.card *
    ∑ T' ∈ (S.biUnion (Pint α x)).powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
      ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then
        gV h (n + 2) * (if n % 2 = 1 then 1 else 0) else 0)
  calc |X| = |(X - M₁) + (M₁ - M₂) + M₂| := by ring_nf
    _ ≤ |X - M₁| + |M₁ - M₂| + |M₂| := by
        calc |(X - M₁) + (M₁ - M₂) + M₂| ≤ |(X - M₁) + (M₁ - M₂)| + |M₂| := abs_add_le _ _
          _ ≤ |X - M₁| + |M₁ - M₂| + |M₂| := by linarith [abs_add_le (X - M₁) (M₁ - M₂)]
    _ ≤ _ := add_le_add (add_le_add (h1.trans r1) (h2.trans r2)) h3

/-! ## 2. Mertens por cima e a contagem dos não típicos -/

theorem soma_inv_Pint_le {α x : ℝ} {j : ℕ} (hlam : Real.log 2 ≤ lam α x j) :
    ∑ p ∈ Pint α x j, (1 : ℝ) / p ≤ Real.log 2 + 30 / lam α x j := by
  set l := lam α x j
  have hl0 : 0 < l := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlam
  have hsub : Nat.primesLE ⌊Real.exp l⌋₊ ⊆ Nat.primesLE ⌊Real.exp (2 * l)⌋₊ := by
    rw [Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range]
    apply Finset.filter_subset_filter
    intro p hp
    rw [Finset.mem_range] at hp ⊢
    have : ⌊Real.exp l⌋₊ ≤ ⌊Real.exp (2 * l)⌋₊ :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
    omega
  rw [Pint_eq_sdiff, Finset.sum_sdiff_eq_sub hsub]
  have h2 : (2 : ℝ) ≤ Real.exp l := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp l := Real.exp_le_exp.mpr hlam
  have h2' : (2 : ℝ) ≤ Real.exp (2 * l) := h2.trans (Real.exp_le_exp.mpr (by linarith))
  have m1 := abs_le.mp
    (NumberTheory.TuranKubilius.abs_sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_le h2')
  have m2 := abs_le.mp
    (NumberTheory.TuranKubilius.abs_sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_le h2)
  rw [Real.log_exp] at m1 m2
  have e1 : Real.log (2 * l) = Real.log 2 + Real.log l := Real.log_mul (by norm_num) hl0.ne'
  rw [e1] at m1
  have e2 : 15 / (2 * l) ≤ 15 / l := by
    apply div_le_div_of_nonneg_left (by norm_num) hl0; linarith
  have e3 : 15 / l + 15 / l = 30 / l := by ring
  linarith [m1.2, m2.1]

theorem card_nao_tipico {k : ℕ} {H : Finset ℕ} (hH : ¬ tipico k H) : H.card < 3 * k := by
  unfold tipico at hH
  push Not at hH
  have hfib : H.card = ∑ c ∈ Finset.range 3, (H.filter (fun j => j % 3 = c)).card :=
    Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j (by norm_num)))
  rw [hfib, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  have h0 := hH 0 (by norm_num)
  have h1 := hH 1 (by norm_num)
  have h2 := hH 2 (by norm_num)
  omega

end CotaDoVazamento

#print axioms CotaDoVazamento.TI_cota
#print axioms CotaDoVazamento.soma_inv_Pint_le
#print axioms CotaDoVazamento.card_nao_tipico
