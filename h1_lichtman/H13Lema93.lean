/-
# O Lema 9.3 de Lichtman (média dos primos auxiliares), deslocamento 2   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1.3 em lean" e "continue a etapa 1.3". Este arquivo: o Lema 9.3
  de Lichtman (arXiv 2611.28392): SminPrim (a forma (9.4)) difere da soma diádica dos pareamentos
  Σ_D ⟨f_D, T_D f_D⟩/D por um erro explícito — a falta de massa auxiliar (9.14) vezes as somas
  absolutas (9.2)–(9.3).

DEFINIÇÕES
  W Dd  = 4·(((K+2)/Y)(1 + ln Dd)³ + 2·Dd·(1 + ln Dd)²)        (a cota de Σ_q cnt² de H1Cotas)
  Wmaj  = (16 L^{3A₀}/Y)·19·K(1 + ln K)³                        (a cota dos arcos maiores)
  epsAux m Ω = k·(nA·Ω·m + nA²·m)                               (a falta de massa (9.14))

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `soma_wP` : Σ_{p ∈ 𝒫_i} w_i(p) = 1  (V_i > 0).
  * `massa_Pfora_le` : 0 ≤ massa ≤ 1 e 1 − massa ≤ nA·ω(N)·m + nA²·m, se w_i ≤ m.
  * `Maux_le` : 0 ≤ Maux(N) ≤ 1 e 1 − Maux(N) ≤ k·(nA·ω(N)·m + nA²·m)  ((9.14)).
  * `norm_Hmin_le_bruto` : ‖H^min‖ ≤ [fase = 0] + ‖H^maj‖.
  * `soma_abs_bruto_le`, `soma_abs_maj_le`, `soma_abs_par_le` : para (a_f, a_g) = 1,
        Σ_{P,P'} ‖pp‖·‖H^min‖ ≤ [a_f, a_g ∈ [Y, 4Y]]·Bb²·(W + Wmaj)   ((9.2)–(9.3)).
  * `soma_abs_le` : Σ_{f,g,P,P' de (9.4)} ‖pp‖·‖H^min‖ ≤ ⌊4Y⌋²·Bb²·(W + Wmaj).
  * `lema93` : ‖SminPrim − somaDiadica E‖ ≤ k(nA·Ω·m + nA²·m)·⌊4Y⌋²·Bb²·(W + Wmaj),
        se d < 2^E para toda tupla auxiliar, w_i(p) ≤ m, ω(a_f a_g n s) ≤ Ω, V_i > 0.

HIPÓTESES (não provadas aqui)
  * `Dados.Hip` (H1Cotas), `HipCaixa`, `HipSup`: condições de tamanho; m, Ω, E são parâmetros.

DE ONDE VÊM AS HIPÓTESES
  * são as condições de Lichtman (3.1), (6.1)–(6.2), (6.9) e (9.5); a cota m ≪ e^{−L^α} de
    (9.14) vem de V_i ≍ 1 e p > e^{λ_i} ≥ e^{L^α}.
-/
import H13Massa
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. A massa auxiliar -/

theorem wP_nonneg {i : ℕ} (hV : 0 < O.Vi i) (p : ℕ) : 0 ≤ O.wP i p := by
  unfold wP; positivity

theorem soma_wP {i : ℕ} (hV : 0 < O.Vi i) : ∑ p ∈ Pint O.α O.x i, O.wP i p = 1 := by
  unfold wP
  have e : ∀ p ∈ Pint O.α O.x i, 1 / ((p : ℝ) * O.Vi i) = (1 / (p : ℝ)) * (1 / O.Vi i) := by
    intro p _; rw [one_div_mul_one_div]
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul]
  unfold Vi at hV ⊢
  field_simp

theorem card_dvd_le {i : ℕ} {Nn : ℕ} (hN : Nn ≠ 0) :
    ((Pint O.α O.x i).filter (fun p => p ∣ Nn)).card ≤ Nn.primeFactors.card := by
  refine Finset.card_le_card fun p hp => ?_
  rw [Finset.mem_filter] at hp
  exact Nat.mem_primeFactors.mpr ⟨prime_of_mem_Pint hp.1, hp.2, hN⟩

theorem massa_Pfora_le {i : ℕ} (hV : 0 < O.Vi i) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ p ∈ Pint O.α O.x i, O.wP i p ≤ m) {Nn : ℕ} (hN : Nn ≠ 0) :
    0 ≤ massa (O.Pfora i Nn) (O.wP i) O.nA ∧ massa (O.Pfora i Nn) (O.wP i) O.nA ≤ 1 ∧
      1 - massa (O.Pfora i Nn) (O.wP i) O.nA
        ≤ O.nA * Nn.primeFactors.card * m + (O.nA : ℝ) ^ 2 * m := by
  have hw : ∀ p ∈ O.Pfora i Nn, 0 ≤ O.wP i p := fun p _ => wP_nonneg hV p
  have hwm : ∀ p ∈ O.Pfora i Nn, O.wP i p ≤ m :=
    fun p hp => hm p (Finset.mem_filter.mp hp).1
  have hsplit := Finset.sum_filter_add_sum_filter_not (Pint O.α O.x i) (fun p => p ∣ Nn) (O.wP i)
  rw [soma_wP hV] at hsplit
  have hσ : ∑ p ∈ O.Pfora i Nn, O.wP i p ≤ 1 := by
    have h0 : 0 ≤ ∑ p ∈ (Pint O.α O.x i).filter (fun p => p ∣ Nn), O.wP i p :=
      Finset.sum_nonneg fun p _ => wP_nonneg hV p
    unfold Pfora; linarith
  have hdef : 1 - ∑ p ∈ O.Pfora i Nn, O.wP i p
      = ∑ p ∈ (Pint O.α O.x i).filter (fun p => p ∣ Nn), O.wP i p := by
    unfold Pfora; linarith
  have hdiv : ∑ p ∈ (Pint O.α O.x i).filter (fun p => p ∣ Nn), O.wP i p
      ≤ Nn.primeFactors.card * m := by
    calc ∑ p ∈ (Pint O.α O.x i).filter (fun p => p ∣ Nn), O.wP i p
        ≤ ∑ p ∈ (Pint O.α O.x i).filter (fun p => p ∣ Nn), m :=
          Finset.sum_le_sum fun p hp => hm p (Finset.mem_filter.mp hp).1
      _ = ((Pint O.α O.x i).filter (fun p => p ∣ Nn)).card * m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Nn.primeFactors.card * m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_dvd_le hN) hm0
  refine ⟨massa_nonneg hw _, (massa_le hw _).trans (pow_le_one₀ (Finset.sum_nonneg hw) hσ), ?_⟩
  have h1 := um_menos_massa_le hw hwm hm0 hσ O.nA
  rw [hdef] at h1
  have hnA : (0 : ℝ) ≤ O.nA := Nat.cast_nonneg _
  calc 1 - massa (O.Pfora i Nn) (O.wP i) O.nA
      ≤ O.nA * ∑ p ∈ (Pint O.α O.x i).filter (fun p => p ∣ Nn), O.wP i p
          + (O.nA : ℝ) ^ 2 * m := h1
    _ ≤ O.nA * (Nn.primeFactors.card * m) + (O.nA : ℝ) ^ 2 * m := by
        gcongr
    _ = O.nA * Nn.primeFactors.card * m + (O.nA : ℝ) ^ 2 * m := by ring

/-- **A falta de massa auxiliar (9.14).** -/
theorem Maux_le (hV : ∀ i ∈ O.J, 0 < O.Vi i) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.wP i p ≤ m) {Nn : ℕ} (hN : Nn ≠ 0) :
    0 ≤ O.Maux Nn ∧ O.Maux Nn ≤ 1 ∧
      1 - O.Maux Nn ≤ O.J.card * (O.nA * Nn.primeFactors.card * m + (O.nA : ℝ) ^ 2 * m) := by
  have hb : ∀ i : O.J, 0 ≤ massa (O.Pfora i Nn) (O.wP i) O.nA ∧
      massa (O.Pfora i Nn) (O.wP i) O.nA ≤ 1 ∧
      1 - massa (O.Pfora i Nn) (O.wP i) O.nA
        ≤ O.nA * Nn.primeFactors.card * m + (O.nA : ℝ) ^ 2 * m :=
    fun i => massa_Pfora_le (hV i i.2) hm0 (hm i i.2) hN
  unfold Maux
  refine ⟨Finset.prod_nonneg fun i _ => (hb i).1,
    Finset.prod_le_one₀ (fun i _ => (hb i).1) (fun i _ => (hb i).2.1), ?_⟩
  calc 1 - ∏ i : O.J, massa (O.Pfora i Nn) (O.wP i) O.nA
      ≤ ∑ i : O.J, (1 - massa (O.Pfora i Nn) (O.wP i) O.nA) :=
        um_menos_prod_le _ _ (fun i _ => (hb i).1) (fun i _ => (hb i).2.1)
    _ ≤ ∑ _i : O.J, (O.nA * Nn.primeFactors.card * m + (O.nA : ℝ) ^ 2 * m) :=
        Finset.sum_le_sum fun i _ => (hb i).2.2
    _ = O.J.card * (O.nA * Nn.primeFactors.card * m + (O.nA : ℝ) ^ 2 * m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-! ## 2. As somas absolutas (9.2)–(9.3) -/

theorem norm_Hmin_le_bruto (L A₀ Y : ℝ) (t a b : ℤ) :
    ‖Hmin L A₀ Y t a b‖ ≤ (if fase t a b = 0 then 1 else 0) + ‖Hmaj L A₀ Y t a b‖ := by
  have h := Hmaj_add_Hmin L A₀ Y t a b
  have e : Hmin L A₀ Y t a b
      = (psi1 (t / Y) : ℂ) * (if fase t a b = 0 then 1 else 0) - Hmaj L A₀ Y t a b := by
    rw [← h]; ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_mul]
  have h1 := norm_psi1_le (t / Y)
  have h2 : ‖(if fase t a b = 0 then (1 : ℂ) else 0)‖ = if fase t a b = 0 then 1 else 0 := by
    split_ifs <;> simp
  rw [h2]
  have h3 : (0 : ℝ) ≤ if fase t a b = 0 then 1 else 0 := by split_ifs <;> norm_num
  calc ‖(psi1 (t / Y) : ℂ)‖ * (if fase t a b = 0 then 1 else 0)
      ≤ 1 * (if fase t a b = 0 then 1 else 0) := mul_le_mul_of_nonneg_right h1 h3
    _ = _ := one_mul _

variable {Bb : ℝ} {K Pp : ℕ}

/-- A soma de Tq com |peso|. -/
noncomputable def TqA (O : DadosOp) (f : O.J → ℕ) (q : ℕ) : ℝ :=
  ∑ P ∈ O.caixa, if P.1 * P.2 + 2 = aProd f * q then |O.peso f P| else 0

theorem TqA_le (H : O.toDados.Hip Bb K Pp) (f : O.J → ℕ) (q : ℕ) :
    O.TqA f q ≤ Bb * indY O.Y (aProd f) * (O.cnt f q : ℝ) := by
  unfold TqA Dados.cnt
  calc ∑ P ∈ O.caixa, (if P.1 * P.2 + 2 = aProd f * q then |O.peso f P| else 0)
      ≤ ∑ P ∈ O.caixa, (if P.1 * P.2 + 2 = aProd f * q then Bb * indY O.Y (aProd f) else 0) := by
        refine Finset.sum_le_sum fun P _ => ?_
        split_ifs
        · exact abs_peso_le H f P
        · exact le_refl _
    _ = Bb * indY O.Y (aProd f) *
          ((O.caixa.filter (fun P => P.1 * P.2 + 2 = aProd f * q)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        ring

theorem TqA_nonneg (f : O.J → ℕ) (q : ℕ) : 0 ≤ O.TqA f q :=
  Finset.sum_nonneg fun P _ => by split_ifs <;> simp

theorem soma_TqA (H : O.toDados.Hip Bb K Pp) {f g : O.J → ℕ} (hf1 : 1 ≤ aProd f)
    (hC : Nat.Coprime (aProd f) (aProd g)) :
    ∑ q ∈ Finset.Icc 1 (K + 2), O.TqA f q * O.TqA g q
      = ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa, |O.peso f P| * |O.peso g P'| *
          (if aProd g * (P.1 * P.2 + 2) = aProd f * (P'.1 * P'.2 + 2) then 1 else 0) := by
  unfold TqA
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P' _ => ?_
  have e : ∀ q ∈ Finset.Icc 1 (K + 2),
      (if P.1 * P.2 + 2 = aProd f * q then |O.peso f P| else 0) *
        (if P'.1 * P'.2 + 2 = aProd g * q then |O.peso g P'| else 0)
      = |O.peso f P| * |O.peso g P'| * ((if P.1 * P.2 + 2 = aProd f * q then (1 : ℝ) else 0) *
          (if P'.1 * P'.2 + 2 = aProd g * q then 1 else 0)) :=
    fun q _ => prod_ite_ite _ _ _ _
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  congr 1
  have hk := (Finset.mem_Icc.mp (H.hcx P hP)).2
  exact soma_q_unico (aProd f) (aProd g) (P.1 * P.2 + 2) (P'.1 * P'.2 + 2) (K + 2) hf1 hC
    (by omega) (by omega)

/-- **A soma absoluta bruta ((9.2), por par).** -/
theorem soma_abs_bruto_le (H : O.toDados.Hip Bb K Pp) {f g : O.J → ℕ}
    (hf : f ∈ Afam O.α O.x O.J) (hg : g ∈ Afam O.α O.x O.J)
    (hC : Nat.Coprime (aProd f) (aProd g)) (Dd : ℕ) (hDd : K ^ 3 ≤ Dd ^ 4) :
    ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa, |O.peso f P| * |O.peso g P'| *
        (if aProd g * (P.1 * P.2 + 2) = aProd f * (P'.1 * P'.2 + 2) then 1 else 0)
      ≤ indY O.Y (aProd f) * indY O.Y (aProd g) *
          (Bb ^ 2 * (4 * (((K : ℝ) + 2) / O.Y * (1 + Real.log Dd) ^ 3 +
            2 * Dd * (1 + Real.log Dd) ^ 2))) := by
  set W := 4 * (((K : ℝ) + 2) / O.Y * (1 + Real.log Dd) ^ 3 + 2 * Dd * (1 + Real.log Dd) ^ 2)
  have hW0 : 0 ≤ W := by
    have := log_nonneg_nat Dd; have := H.hY.le
    have : (0 : ℝ) ≤ ((K : ℝ) + 2) / O.Y := by positivity
    positivity
  have hf1 : 1 ≤ aProd f := aProd_pos hf
  rw [← soma_TqA H hf1 hC]
  by_cases hfi : indY O.Y (aProd f) = 0
  · have : ∀ q, O.TqA f q = 0 := by
      intro q
      have h1 := TqA_le H f q
      rw [hfi, mul_zero, zero_mul] at h1
      exact le_antisymm h1 (TqA_nonneg f q)
    rw [Finset.sum_eq_zero (fun q _ => by rw [this q, zero_mul]), hfi, zero_mul, zero_mul]
  by_cases hgi : indY O.Y (aProd g) = 0
  · have : ∀ q, O.TqA g q = 0 := by
      intro q
      have h1 := TqA_le H g q
      rw [hgi, mul_zero, zero_mul] at h1
      exact le_antisymm h1 (TqA_nonneg g q)
    rw [Finset.sum_eq_zero (fun q _ => by rw [this q, mul_zero]), hgi, mul_zero, zero_mul]
  have hfi1 : indY O.Y (aProd f) = 1 := by
    unfold indY at hfi ⊢; split_ifs at hfi ⊢ <;> simp_all
  have hgi1 : indY O.Y (aProd g) = 1 := by
    unfold indY at hgi ⊢; split_ifs at hgi ⊢ <;> simp_all
  have hYf : O.Y ≤ (aProd f : ℝ) := by
    unfold indY at hfi; split_ifs at hfi with h; exact h.1; exact absurd rfl hfi
  have hYg : O.Y ≤ (aProd g : ℝ) := by
    unfold indY at hgi; split_ifs at hgi with h; exact h.1; exact absurd rfl hgi
  rw [hfi1, hgi1, one_mul, one_mul]
  have hf2 := soma_cnt_sq_le H hf hYf (K + 2) Dd hDd
  have hg2 := soma_cnt_sq_le H hg hYg (K + 2) Dd hDd
  calc ∑ q ∈ Finset.Icc 1 (K + 2), O.TqA f q * O.TqA g q
      ≤ ∑ q ∈ Finset.Icc 1 (K + 2), Bb ^ 2 * (((O.cnt f q : ℝ) ^ 2 + (O.cnt g q : ℝ) ^ 2) / 2) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have h1 := TqA_le H f q
        have h2 := TqA_le H g q
        rw [hfi1, mul_one] at h1
        rw [hgi1, mul_one] at h2
        have hc1 : (0 : ℝ) ≤ O.cnt f q := Nat.cast_nonneg _
        have hc2 : (0 : ℝ) ≤ O.cnt g q := Nat.cast_nonneg _
        have hB := H.hBb
        calc O.TqA f q * O.TqA g q ≤ (Bb * O.cnt f q) * (Bb * O.cnt g q) :=
              mul_le_mul h1 h2 (TqA_nonneg g q) (by positivity)
          _ ≤ Bb ^ 2 * (((O.cnt f q : ℝ) ^ 2 + (O.cnt g q : ℝ) ^ 2) / 2) := by
              nlinarith [sq_nonneg ((O.cnt f q : ℝ) - O.cnt g q), sq_nonneg Bb]
    _ = Bb ^ 2 / 2 * (∑ q ∈ Finset.Icc 1 (K + 2), (O.cnt f q : ℝ) ^ 2
          + ∑ q ∈ Finset.Icc 1 (K + 2), (O.cnt g q : ℝ) ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ ≤ Bb ^ 2 / 2 * (W + W) := by
        have hB2 : 0 ≤ Bb ^ 2 / 2 := by positivity
        exact mul_le_mul_of_nonneg_left (add_le_add hf2 hg2) hB2
    _ = Bb ^ 2 * W := by ring

/-- **A soma absoluta dos arcos maiores ((9.3), por par).** -/
theorem soma_abs_maj_le (H : O.toDados.Hip Bb K Pp) (f g : O.J → ℕ) :
    ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa, ‖O.pp f g P P'‖ * ‖O.hmaj f g P P'‖
      ≤ indY O.Y (aProd f) * indY O.Y (aProd g) *
          (Bb ^ 2 * (16 * O.L ^ (3 * O.A₀) / O.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3))) := by
  have hc : 0 ≤ 16 * O.L ^ (3 * O.A₀) / O.Y := by
    have := H.hY; have : 0 ≤ O.L ^ (3 * O.A₀) := Real.rpow_nonneg (by linarith [H.hL]) _
    positivity
  have hterm : ∀ P ∈ O.caixa, ∀ P' ∈ O.caixa, ‖O.pp f g P P'‖ * ‖O.hmaj f g P P'‖
      ≤ Bb ^ 2 * (indY O.Y (aProd f) * indY O.Y (aProd g)) * (16 * O.L ^ (3 * O.A₀) / O.Y) *
          janela (aProd f) (aProd g) O.Y (P.1 * P.2) (P'.1 * P'.2) := by
    intro P _ P' _
    rw [mul_assoc]
    exact mul_le_mul (norm_pp_le H f g P P') (norm_hmaj_le H f g P P') (norm_nonneg _)
      (mul_nonneg (sq_nonneg _) (mul_nonneg (indY_nonneg _ _) (indY_nonneg _ _)))
  calc ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa, ‖O.pp f g P P'‖ * ‖O.hmaj f g P P'‖
      ≤ ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa,
          Bb ^ 2 * (indY O.Y (aProd f) * indY O.Y (aProd g)) * (16 * O.L ^ (3 * O.A₀) / O.Y) *
            janela (aProd f) (aProd g) O.Y (P.1 * P.2) (P'.1 * P'.2) :=
        Finset.sum_le_sum fun P hP => Finset.sum_le_sum fun P' hP' => hterm P hP P' hP'
    _ = Bb ^ 2 * (indY O.Y (aProd f) * indY O.Y (aProd g)) * (16 * O.L ^ (3 * O.A₀) / O.Y) *
          ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa, janela (aProd f) (aProd g) O.Y (P.1 * P.2) (P'.1 * P'.2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum]
    _ ≤ indY O.Y (aProd f) * indY O.Y (aProd g) *
          (Bb ^ 2 * (16 * O.L ^ (3 * O.A₀) / O.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3))) := by
        by_cases hfi : indY O.Y (aProd f) = 0
        · rw [hfi]; simp
        by_cases hgi : indY O.Y (aProd g) = 0
        · rw [hgi]; simp
        have hYf : O.Y ≤ (aProd f : ℝ) := by
          unfold indY at hfi; split_ifs at hfi with h; exact h.1; exact absurd rfl hfi
        have hYg : O.Y ≤ (aProd g : ℝ) := by
          unfold indY at hgi; split_ifs at hgi with h; exact h.1; exact absurd rfl hgi
        have hJ := soma_janela_par H hYf hYg
        have hcoef : 0 ≤ Bb ^ 2 * (indY O.Y (aProd f) * indY O.Y (aProd g)) *
            (16 * O.L ^ (3 * O.A₀) / O.Y) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (indY_nonneg _ _) (indY_nonneg _ _))) hc
        calc Bb ^ 2 * (indY O.Y (aProd f) * indY O.Y (aProd g)) * (16 * O.L ^ (3 * O.A₀) / O.Y) *
              ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa, janela (aProd f) (aProd g) O.Y (P.1 * P.2) (P'.1 * P'.2)
            ≤ Bb ^ 2 * (indY O.Y (aProd f) * indY O.Y (aProd g)) * (16 * O.L ^ (3 * O.A₀) / O.Y) *
                (19 * ((K : ℝ) * (1 + Real.log K) ^ 3)) := mul_le_mul_of_nonneg_left hJ hcoef
          _ = _ := by ring

/-- **As somas absolutas (9.2)–(9.3) de um par coprimo.** -/
theorem soma_abs_par_le (H : O.toDados.Hip Bb K Pp) {f g : O.J → ℕ}
    (hf : f ∈ Afam O.α O.x O.J) (hg : g ∈ Afam O.α O.x O.J)
    (hC : Nat.Coprime (aProd f) (aProd g)) (Dd : ℕ) (hDd : K ^ 3 ≤ Dd ^ 4) :
    ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa, ‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖
      ≤ indY O.Y (aProd f) * indY O.Y (aProd g) *
          (Bb ^ 2 * (4 * (((K : ℝ) + 2) / O.Y * (1 + Real.log Dd) ^ 3 +
            2 * Dd * (1 + Real.log Dd) ^ 2))
          + Bb ^ 2 * (16 * O.L ^ (3 * O.A₀) / O.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3))) := by
  have hterm : ∀ P P' : ℕ × ℕ, ‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖
      ≤ |O.peso f P| * |O.peso g P'| *
          (if aProd g * (P.1 * P.2 + 2) = aProd f * (P'.1 * P'.2 + 2) then 1 else 0)
        + ‖O.pp f g P P'‖ * ‖O.hmaj f g P P'‖ := by
    intro P P'
    have hn := norm_Hmin_le_bruto O.L O.A₀ O.Y (O.tdet f g P P') (aProd f) (aProd g)
    have hpp : ‖O.pp f g P P'‖ = |O.peso f P| * |O.peso g P'| := by
      unfold Dados.pp; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hfase : (if fase (O.tdet f g P P') (aProd f) (aProd g) = 0 then (1 : ℝ) else 0)
        = if aProd g * (P.1 * P.2 + 2) = aProd f * (P'.1 * P'.2 + 2) then 1 else 0 := by
      by_cases h : aProd g * (P.1 * P.2 + 2) = aProd f * (P'.1 * P'.2 + 2)
      · rw [if_pos h, if_pos ((fase_tdet_zero_iff O.toDados f g P P').mpr h)]
      · rw [if_neg h, if_neg (fun h' => h ((fase_tdet_zero_iff O.toDados f g P P').mp h'))]
    rw [hfase] at hn
    have e1 : O.hmin f g P P' = Hmin O.L O.A₀ O.Y (O.tdet f g P P') (aProd f) (aProd g) := rfl
    have e2 : O.hmaj f g P P' = Hmaj O.L O.A₀ O.Y (O.tdet f g P P') (aProd f) (aProd g) := rfl
    rw [e1, e2, hpp]
    have h0 : 0 ≤ |O.peso f P| * |O.peso g P'| := by positivity
    calc |O.peso f P| * |O.peso g P'| * ‖Hmin O.L O.A₀ O.Y (O.tdet f g P P') (aProd f) (aProd g)‖
        ≤ |O.peso f P| * |O.peso g P'| *
            ((if aProd g * (P.1 * P.2 + 2) = aProd f * (P'.1 * P'.2 + 2) then 1 else 0)
              + ‖Hmaj O.L O.A₀ O.Y (O.tdet f g P P') (aProd f) (aProd g)‖) :=
          mul_le_mul_of_nonneg_left hn h0
      _ = _ := by ring
  calc ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa, ‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖
      ≤ ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa, (|O.peso f P| * |O.peso g P'| *
          (if aProd g * (P.1 * P.2 + 2) = aProd f * (P'.1 * P'.2 + 2) then 1 else 0)
        + ‖O.pp f g P P'‖ * ‖O.hmaj f g P P'‖) :=
        Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun P' _ => hterm P P'
    _ = (∑ P ∈ O.caixa, ∑ P' ∈ O.caixa, |O.peso f P| * |O.peso g P'| *
          (if aProd g * (P.1 * P.2 + 2) = aProd f * (P'.1 * P'.2 + 2) then 1 else 0))
        + ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa, ‖O.pp f g P P'‖ * ‖O.hmaj f g P P'‖ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [← Finset.sum_add_distrib]
    _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (soma_abs_bruto_le H hf hg hC Dd hDd) (soma_abs_maj_le H f g)

/-- **As somas absolutas da forma (9.4).** -/
theorem soma_abs_le (H : O.toDados.Hip Bb K Pp) (Dd : ℕ) (hDd : K ^ 3 ≤ Dd ^ 4) :
    ∑ f ∈ Afam O.α O.x O.J, ∑ g ∈ Afam O.α O.x O.J,
        (if Nat.Coprime (aProd f) (aProd g) then
          ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa,
            (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then
              ‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖ else 0)
        else 0)
      ≤ (⌊4 * O.Y⌋₊ : ℝ) ^ 2 *
          (Bb ^ 2 * (4 * (((K : ℝ) + 2) / O.Y * (1 + Real.log Dd) ^ 3 +
            2 * Dd * (1 + Real.log Dd) ^ 2))
          + Bb ^ 2 * (16 * O.L ^ (3 * O.A₀) / O.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3))) := by
  set W := Bb ^ 2 * (4 * (((K : ℝ) + 2) / O.Y * (1 + Real.log Dd) ^ 3 +
      2 * Dd * (1 + Real.log Dd) ^ 2))
    + Bb ^ 2 * (16 * O.L ^ (3 * O.A₀) / O.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3))
  have hW0 : 0 ≤ W := by
    have := log_nonneg_nat Dd; have := log_nonneg_nat K; have := H.hY.le
    have : (0 : ℝ) ≤ ((K : ℝ) + 2) / O.Y := by positivity
    have : 0 ≤ O.L ^ (3 * O.A₀) := Real.rpow_nonneg (by linarith [H.hL]) _
    positivity
  calc ∑ f ∈ Afam O.α O.x O.J, ∑ g ∈ Afam O.α O.x O.J,
        (if Nat.Coprime (aProd f) (aProd g) then
          ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa,
            (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then
              ‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖ else 0)
        else 0)
      ≤ ∑ f ∈ Afam O.α O.x O.J, ∑ g ∈ Afam O.α O.x O.J,
          indY O.Y (aProd f) * indY O.Y (aProd g) * W := by
        refine Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun g hg => ?_
        split_ifs with hC
        · calc ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa,
                (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then
                  ‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖ else 0)
              ≤ ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa, ‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖ := by
                refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun P' _ => ?_
                split_ifs
                · exact le_refl _
                · positivity
            _ ≤ _ := soma_abs_par_le H hf hg hC Dd hDd
        · exact mul_nonneg (mul_nonneg (indY_nonneg _ _) (indY_nonneg _ _)) hW0
    _ = (∑ f ∈ Afam O.α O.x O.J, indY O.Y (aProd f)) *
          (∑ g ∈ Afam O.α O.x O.J, indY O.Y (aProd g)) * W := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (⌊4 * O.Y⌋₊ : ℝ) * (⌊4 * O.Y⌋₊ : ℝ) * W := by
        have h1 := soma_ind_le H
        have h0 : 0 ≤ ∑ g ∈ Afam O.α O.x O.J, indY O.Y (aProd g) :=
          Finset.sum_nonneg fun g _ => indY_nonneg _ _
        gcongr
    _ = (⌊4 * O.Y⌋₊ : ℝ) ^ 2 * W := by ring

/-! ## 3. O Lema 9.3 -/

/-- **Lema 9.3 de Lichtman** (forma explícita): `SminPrim` menos a soma diádica dos pareamentos. -/
theorem lema93 (H : O.toDados.Hip Bb K Pp) (HC : O.HipCaixa) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.wP i p ≤ m) {Ω : ℝ} (hΩ0 : 0 ≤ Ω)
    (hΩ : ∀ f ∈ Afam O.α O.x O.J, ∀ g ∈ Afam O.α O.x O.J, ∀ P ∈ O.caixa, ∀ P' ∈ O.caixa,
      ((aProd f * aProd g * P.2 * P'.2).primeFactors.card : ℝ) ≤ Ω)
    {E : ℕ} (hE : ∀ dt ∈ O.Tup O.nA, prodTup dt < 2 ^ E) (Dd : ℕ) (hDd : K ^ 3 ≤ Dd ^ 4) :
    ‖O.SminPrim - O.somaDiadica E‖
      ≤ O.J.card * (O.nA * Ω * m + (O.nA : ℝ) ^ 2 * m) * ((⌊4 * O.Y⌋₊ : ℝ) ^ 2 *
          (Bb ^ 2 * (4 * (((K : ℝ) + 2) / O.Y * (1 + Real.log Dd) ^ 3 +
            2 * Dd * (1 + Real.log Dd) ^ 2))
          + Bb ^ 2 * (16 * O.L ^ (3 * O.A₀) / O.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3)))) := by
  set ε := O.J.card * (O.nA * Ω * m + (O.nA : ℝ) ^ 2 * m) with hε
  rw [ponte_912 HC HS hE]
  -- a diferença termo a termo
  have hN0 : ∀ f ∈ Afam O.α O.x O.J, ∀ g ∈ Afam O.α O.x O.J, ∀ P ∈ O.caixa, ∀ P' ∈ O.caixa,
      aProd f * aProd g * P.2 * P'.2 ≠ 0 := by
    intro f hf g hg P hP P' hP'
    have h1 := aProd_pos hf; have h2 := aProd_pos hg
    have h3 : 0 < P.2 := by
      have := (Finset.mem_Ioc.mp (mem_caixa.mp hP).2).1; omega
    have h4 : 0 < P'.2 := by
      have := (Finset.mem_Ioc.mp (mem_caixa.mp hP').2).1; omega
    positivity
  have hdif : O.SminPrim - O.SminAux
      = ∑ f ∈ Afam O.α O.x O.J, ∑ g ∈ Afam O.α O.x O.J,
          (if Nat.Coprime (aProd f) (aProd g) then
            ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa,
              (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then
                O.pp f g P P' * O.hmin f g P P' *
                  ((1 - O.Maux (aProd f * aProd g * P.2 * P'.2) : ℝ) : ℂ) else 0)
          else 0) := by
    unfold Dados.SminPrim SminAux
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with hC
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun P' _ => ?_
      split_ifs
      · push_cast; ring
      · simp
    · simp
  rw [hdif]
  -- cota termo a termo
  have hterm : ∀ f ∈ Afam O.α O.x O.J, ∀ g ∈ Afam O.α O.x O.J, ∀ P ∈ O.caixa, ∀ P' ∈ O.caixa,
      ‖O.pp f g P P' * O.hmin f g P P' *
          ((1 - O.Maux (aProd f * aProd g * P.2 * P'.2) : ℝ) : ℂ)‖
        ≤ ε * (‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖) := by
    intro f hf g hg P hP P' hP'
    obtain ⟨hM0, hM1, hM2⟩ := Maux_le hV hm0 hm (hN0 f hf g hg P hP P' hP')
    have hΩ' := hΩ f hf g hg P hP P' hP'
    have hle : 1 - O.Maux (aProd f * aProd g * P.2 * P'.2) ≤ ε := by
      refine hM2.trans ?_
      rw [hε]
      gcongr
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - O.Maux (aProd f * aProd g * P.2 * P'.2))]
    have h0 : 0 ≤ ‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖ := by positivity
    calc ‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖ * (1 - O.Maux (aProd f * aProd g * P.2 * P'.2))
        ≤ ‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖ * ε := mul_le_mul_of_nonneg_left hle h0
      _ = ε * (‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖) := by ring
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  calc ‖∑ f ∈ Afam O.α O.x O.J, ∑ g ∈ Afam O.α O.x O.J,
        (if Nat.Coprime (aProd f) (aProd g) then
          ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa,
            (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then
              O.pp f g P P' * O.hmin f g P P' *
                ((1 - O.Maux (aProd f * aProd g * P.2 * P'.2) : ℝ) : ℂ) else 0)
        else 0)‖
      ≤ ∑ f ∈ Afam O.α O.x O.J, ∑ g ∈ Afam O.α O.x O.J,
          (if Nat.Coprime (aProd f) (aProd g) then
            ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa,
              (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then
                ε * (‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖) else 0)
          else 0) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f hf => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
        split_ifs with hC
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P hP => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P' hP' => ?_)
          split_ifs
          · exact hterm f hf g hg P hP P' hP'
          · simp
        · simp
    _ = ε * ∑ f ∈ Afam O.α O.x O.J, ∑ g ∈ Afam O.α O.x O.J,
          (if Nat.Coprime (aProd f) (aProd g) then
            ∑ P ∈ O.caixa, ∑ P' ∈ O.caixa,
              (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then
                ‖O.pp f g P P'‖ * ‖O.hmin f g P P'‖ else 0)
          else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        split_ifs
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P' _ => ?_
          split_ifs <;> simp
        · simp
    _ ≤ ε * ((⌊4 * O.Y⌋₊ : ℝ) ^ 2 *
          (Bb ^ 2 * (4 * (((K : ℝ) + 2) / O.Y * (1 + Real.log Dd) ^ 3 +
            2 * Dd * (1 + Real.log Dd) ^ 2))
          + Bb ^ 2 * (16 * O.L ^ (3 * O.A₀) / O.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3)))) :=
        mul_le_mul_of_nonneg_left (soma_abs_le H Dd hDd) hε0

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.Maux_le
#print axioms H1Lichtman.DadosOp.soma_abs_le
#print axioms H1Lichtman.DadosOp.lema93
