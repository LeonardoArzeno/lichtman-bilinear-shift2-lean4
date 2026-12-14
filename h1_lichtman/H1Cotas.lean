/-
# As três cotas de erro da seção 6 de Lichtman, deslocamento 2   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean". Este arquivo: as cotas dos três termos de erro da
  decomposição (H1Decomposicao): o Lema 6.2 (pares com primo comum, termo bruto), (6.13) com (9.3)
  (pares com primo comum, arcos maiores) e o Lema 9.2(ii) (pares não primitivos, arcos maiores), de
  Lichtman (arXiv 2611.28392), no deslocamento 2.

DEFINIÇÕES
  indY Y a = [Y ≤ a ≤ 4Y];  cnt f q = #{P ∈ caixa : mn + 2 = a_f q}.
  `Dados.Hip D Bb K Pp`: x ≥ 1, J ≠ ∅, índices ≥ 1, λ_j ≥ ln 2, Y > 0, 0 ≤ η ≤ 1 com suporte em [1, 4],
  |b| ≤ Bb, 1 ≤ mn ≤ K na caixa, todo primo ativo > Pp ≥ 1, L ≥ 1, A₀ > 0.

O QUE ESTÁ PROVADO (sob `Dados.Hip D Bb K Pp`; Dd é qualquer natural com K³ ≤ Dd⁴)
  * `cota_Eraw` : |Eraw| ≤ (⌊4Y⌋²/Pp)·Bb²·4·(((K+2)/Y)(1 + ln Dd)³ + 2·Dd(1 + ln Dd)²).
  * `cota_Emaj` : ‖Emaj‖ ≤ (⌊4Y⌋²/Pp)·Bb²·(16L^{3A₀}/Y)·19·K(1 + ln K)³.
  * `cota_Enp`  : ‖Enp‖ ≤ ⌊4Y⌋²·Bb²·(16L^{3A₀}/Y)·(2|J|·(95/2)·K(1 + ln K)³/√Pp).

HIPÓTESES (não provadas aqui)
  * nenhuma além de `Dados.Hip`, que são condições de tamanho.

DE ONDE VÊM AS HIPÓTESES
  * são as condições de Lichtman (6.1)–(6.2), (3.4) e da partição η de (6.9).
-/
import H1Decomposicao
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-- `[Y ≤ a ≤ 4Y]`. -/
noncomputable def indY (Y : ℝ) (a : ℕ) : ℝ := if Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y then 1 else 0

theorem indY_nonneg (Y : ℝ) (a : ℕ) : 0 ≤ indY Y a := by unfold indY; split_ifs <;> norm_num

theorem indY_le_one (Y : ℝ) (a : ℕ) : indY Y a ≤ 1 := by unfold indY; split_ifs <;> norm_num

namespace Dados

variable (D : Dados)

/-- Condições de tamanho comuns às três cotas. -/
structure Hip (Bb : ℝ) (K Pp : ℕ) : Prop where
  hx : 1 ≤ D.x
  hJne : D.J.Nonempty
  hJ1 : ∀ j ∈ D.J, 1 ≤ j
  hlam : ∀ j ∈ D.J, Real.log 2 ≤ lam D.α D.x j
  hY : 0 < D.Y
  hη0 : ∀ t, 0 ≤ D.η t
  hη1 : ∀ t, D.η t ≤ 1
  hηs : ∀ t, D.η t ≠ 0 → 1 ≤ t ∧ t ≤ 4
  hBb : 0 ≤ Bb
  hb : ∀ n, |D.b n| ≤ Bb
  hcx : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Finset.Icc 1 K
  hPp : 1 ≤ Pp
  hprim : ∀ p ∈ primosAtivos D.α D.x D.J, Pp < p
  hL : 1 ≤ D.L
  hA₀ : 0 < D.A₀

/-- `#{P ∈ caixa : mn + 2 = a_f q}`. -/
def cnt (f : D.J → ℕ) (q : ℕ) : ℕ := (D.caixa.filter (fun P => P.1 * P.2 + 2 = aProd f * q)).card

end Dados

variable {D : Dados} {Bb : ℝ} {K Pp : ℕ}

/-! ## 1. Pesos e núcleos -/

theorem abs_peso_le (H : D.Hip Bb K Pp) (f : D.J → ℕ) (P : ℕ × ℕ) :
    |D.peso f P| ≤ Bb * indY D.Y (aProd f) := by
  unfold Dados.peso
  by_cases h0 : D.η ((aProd f : ℝ) / D.Y) = 0
  · rw [h0]; simp only [zero_mul, abs_zero]
    exact mul_nonneg H.hBb (indY_nonneg _ _)
  · obtain ⟨h1, h2⟩ := H.hηs _ h0
    have hY := H.hY
    have hind : indY D.Y (aProd f) = 1 := by
      unfold indY
      rw [if_pos]
      rw [le_div_iff₀ hY, one_mul] at h1
      rw [div_le_iff₀ hY] at h2
      exact ⟨h1, h2⟩
    rw [hind, mul_one, abs_mul, abs_mul]
    have hη := abs_of_nonneg (H.hη0 ((aProd f : ℝ) / D.Y))
    have hν := abs_nuZ_le (zz D.ζ D.x) P.1
    have hb := H.hb P.2
    calc |D.η ((aProd f : ℝ) / D.Y)| * |nuZ (zz D.ζ D.x) P.1| * |D.b P.2|
        ≤ 1 * 1 * Bb := by
          rw [hη]
          exact mul_le_mul (mul_le_mul (H.hη1 _) hν (abs_nonneg _) zero_le_one) hb
            (abs_nonneg _) (by norm_num)
      _ = Bb := by ring

theorem norm_pp_le (H : D.Hip Bb K Pp) (f g : D.J → ℕ) (P P' : ℕ × ℕ) :
    ‖D.pp f g P P'‖ ≤ Bb ^ 2 * (indY D.Y (aProd f) * indY D.Y (aProd g)) := by
  unfold Dados.pp
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h1 := abs_peso_le H f P
  have h2 := abs_peso_le H g P'
  calc |D.peso f P| * |D.peso g P'| ≤ (Bb * indY D.Y (aProd f)) * (Bb * indY D.Y (aProd g)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg H.hBb (indY_nonneg _ _))
    _ = Bb ^ 2 * (indY D.Y (aProd f) * indY D.Y (aProd g)) := by ring

theorem norm_hmaj_le (H : D.Hip Bb K Pp) (f g : D.J → ℕ) (P P' : ℕ × ℕ) :
    ‖D.hmaj f g P P'‖ ≤ 16 * D.L ^ (3 * D.A₀) / D.Y *
      janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2) := by
  unfold janela Dados.hmaj
  have hcast : ((D.tdet f g P P' : ℤ) : ℝ)
      = (aProd g : ℝ) * ((P.1 * P.2 : ℕ) : ℝ) - (aProd f : ℝ) * ((P'.1 * P'.2 : ℕ) : ℝ) := by
    unfold Dados.tdet; push_cast; ring
  by_cases hw : |(aProd g : ℝ) * ((P.1 * P.2 : ℕ) : ℝ) - (aProd f : ℝ) * ((P'.1 * P'.2 : ℕ) : ℝ)|
      < 9 * D.Y
  · rw [if_pos hw, mul_one]
    exact norm_Hmaj_le H.hL H.hA₀ H.hY _ _ _
  · rw [if_neg hw, mul_zero, Hmaj_fora H.hY (by rw [hcast]; push Not at hw; exact hw), norm_zero]

/-! ## 2. Contagem dos pares -/

theorem soma_ind_le (H : D.Hip Bb K Pp) :
    ∑ f ∈ Afam D.α D.x D.J, indY D.Y (aProd f) ≤ (⌊4 * D.Y⌋₊ : ℝ) := by
  have hsub : ∑ f ∈ Afam D.α D.x D.J, indY D.Y (aProd f)
      ≤ (((Afam D.α D.x D.J).filter (fun f => aProd f ≤ ⌊4 * D.Y⌋₊)).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun f _ => ?_
    unfold indY
    by_cases h : D.Y ≤ (aProd f : ℝ) ∧ (aProd f : ℝ) ≤ 4 * D.Y
    · rw [if_pos h, if_pos (Nat.le_floor h.2)]
    · rw [if_neg h]; split_ifs <;> norm_num
  have h := card_Afam_le H.hx H.hJ1 ⌊4 * D.Y⌋₊ (α := D.α)
  have h' : (((Afam D.α D.x D.J).filter (fun f => aProd f ≤ ⌊4 * D.Y⌋₊)).card : ℝ)
      ≤ (⌊4 * D.Y⌋₊ : ℝ) := by exact_mod_cast h
  linarith

theorem soma_pares_comuns_le (H : D.Hip Bb K Pp) :
    ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
        (if Nat.Coprime (aProd f) (aProd g) then 0 else indY D.Y (aProd f) * indY D.Y (aProd g))
      ≤ (⌊4 * D.Y⌋₊ : ℝ) ^ 2 / Pp := by
  set T := ⌊4 * D.Y⌋₊
  -- reescrever como soma sobre pares
  have e : ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
        (if Nat.Coprime (aProd f) (aProd g) then 0 else indY D.Y (aProd f) * indY D.Y (aProd g))
      = ∑ fg ∈ Afam D.α D.x D.J ×ˢ Afam D.α D.x D.J,
        (if Nat.Coprime (aProd fg.1) (aProd fg.2) then 0
          else indY D.Y (aProd fg.1) * indY D.Y (aProd fg.2)) := by
    rw [Finset.sum_product]
  rw [e]
  have hle : ∑ fg ∈ Afam D.α D.x D.J ×ˢ Afam D.α D.x D.J,
        (if Nat.Coprime (aProd fg.1) (aProd fg.2) then 0
          else indY D.Y (aProd fg.1) * indY D.Y (aProd fg.2))
      ≤ (((Afam D.α D.x D.J ×ˢ Afam D.α D.x D.J).filter (fun fg => ¬ Nat.Coprime (aProd fg.1)
          (aProd fg.2) ∧ aProd fg.1 ≤ T ∧ aProd fg.2 ≤ T)).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun fg _ => ?_
    by_cases hC : Nat.Coprime (aProd fg.1) (aProd fg.2)
    · rw [if_pos hC]; split_ifs <;> norm_num
    · rw [if_neg hC]
      unfold indY
      by_cases h1 : D.Y ≤ (aProd fg.1 : ℝ) ∧ (aProd fg.1 : ℝ) ≤ 4 * D.Y
      · by_cases h2 : D.Y ≤ (aProd fg.2 : ℝ) ∧ (aProd fg.2 : ℝ) ≤ 4 * D.Y
        · rw [if_pos h1, if_pos h2, if_pos ⟨hC, Nat.le_floor h1.2, Nat.le_floor h2.2⟩]; norm_num
        · rw [if_neg h2, mul_zero]; split_ifs <;> norm_num
      · rw [if_neg h1, zero_mul]; split_ifs <;> norm_num
  have hc := card_pares_comuns H.hx H.hJ1 T (α := D.α)
  have hsum : ∑ p ∈ primosAtivos D.α D.x D.J, ((T / p : ℕ) : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 / Pp := by
    have hp1 : ∀ p ∈ primosAtivos D.α D.x D.J, 0 < p := fun p hp =>
      lt_of_le_of_lt (Nat.zero_le _) (H.hprim p hp)
    calc ∑ p ∈ primosAtivos D.α D.x D.J, ((T / p : ℕ) : ℝ) ^ 2
        ≤ ∑ p ∈ primosAtivos D.α D.x D.J, (T : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1 p hp
          have h1 : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / p := Nat.cast_div_le
          have h0 : (0 : ℝ) ≤ ((T / p : ℕ) : ℝ) := Nat.cast_nonneg _
          calc ((T / p : ℕ) : ℝ) ^ 2 ≤ ((T : ℝ) / p) ^ 2 := pow_le_pow_left₀ h0 h1 2
            _ = (T : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by field_simp
      _ = (T : ℝ) ^ 2 * ∑ p ∈ primosAtivos D.α D.x D.J, (1 / (p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ (T : ℝ) ^ 2 * (1 / (Pp : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact soma_inv_quad_le _ H.hPp H.hprim
      _ = (T : ℝ) ^ 2 / Pp := by ring
  linarith

/-! ## 3. O termo bruto (Lema 6.2) -/

theorem abs_Tq_le (H : D.Hip Bb K Pp) (f : D.J → ℕ) (q : ℕ) :
    |D.Tq f q| ≤ Bb * indY D.Y (aProd f) * (D.cnt f q : ℝ) := by
  unfold Dados.Tq Dados.cnt
  calc |∑ P ∈ D.caixa, if P.1 * P.2 + 2 = aProd f * q then D.peso f P else 0|
      ≤ ∑ P ∈ D.caixa, |if P.1 * P.2 + 2 = aProd f * q then D.peso f P else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ P ∈ D.caixa, (if P.1 * P.2 + 2 = aProd f * q then Bb * indY D.Y (aProd f) else 0) := by
        refine Finset.sum_le_sum fun P _ => ?_
        split_ifs
        · exact abs_peso_le H f P
        · simp
    _ = Bb * indY D.Y (aProd f) *
          ((D.caixa.filter (fun P => P.1 * P.2 + 2 = aProd f * q)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        ring

theorem cnt_zero_de_grande (H : D.Hip Bb K Pp) {f : D.J → ℕ} (hf1 : 1 ≤ aProd f) {q : ℕ}
    (hq : (K + 2) / aProd f < q) : D.cnt f q = 0 := by
  unfold Dados.cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P hP heq
  have hk := (Finset.mem_Icc.mp (H.hcx P hP)).2
  have h1 : K + 2 < aProd f * q := by
    have := (Nat.div_lt_iff_lt_mul hf1).mp hq
    linarith [mul_comm q (aProd f)]
  omega

theorem cnt_le_tau (H : D.Hip Bb K Pp) {f : D.J → ℕ} {q : ℕ} (hq : 3 ≤ aProd f * q) :
    D.cnt f q ≤ (aProd f * q - 2).divisors.card := by
  unfold Dados.cnt
  have hk : aProd f * q - 2 ≠ 0 := by omega
  have e : D.caixa.filter (fun P => P.1 * P.2 + 2 = aProd f * q)
      = D.caixa.filter (fun P => P.1 * P.2 = aProd f * q - 2) := by
    refine Finset.filter_congr fun P _ => ?_
    constructor <;> intro h <;> omega
  rw [e]
  exact card_fibra_le D.caixa hk

theorem soma_cnt_sq_le (H : D.Hip Bb K Pp) {f : D.J → ℕ} (hf : f ∈ Afam D.α D.x D.J)
    (hYf : D.Y ≤ (aProd f : ℝ)) (Qm Dd : ℕ) (hDd : K ^ 3 ≤ Dd ^ 4) :
    ∑ q ∈ Finset.Icc 1 Qm, (D.cnt f q : ℝ) ^ 2
      ≤ 4 * (((K : ℝ) + 2) / D.Y * (1 + Real.log Dd) ^ 3 + 2 * Dd * (1 + Real.log Dd) ^ 2) := by
  have ha3 : 3 ≤ aProd f := aProd_ge_tres H.hJne H.hlam hf
  have hao : Odd (aProd f) := aProd_impar H.hlam hf
  have ha1 : 1 ≤ aProd f := by omega
  set Qf := (K + 2) / aProd f with hQf
  -- os q além de Qf não contam
  have hsub : ∑ q ∈ Finset.Icc 1 Qm, (D.cnt f q : ℝ) ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 Qf, ((aProd f * q - 2).divisors.card : ℝ) ^ 2 := by
    calc ∑ q ∈ Finset.Icc 1 Qm, (D.cnt f q : ℝ) ^ 2
        = ∑ q ∈ (Finset.Icc 1 Qm).filter (fun q => q ≤ Qf), (D.cnt f q : ℝ) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs with h
          · rfl
          · rw [cnt_zero_de_grande H ha1 (by omega)]; simp
      _ ≤ ∑ q ∈ Finset.Icc 1 Qf, (D.cnt f q : ℝ) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
          intro q hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq1).1, hq2⟩
      _ ≤ ∑ q ∈ Finset.Icc 1 Qf, ((aProd f * q - 2).divisors.card : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have h3 : 3 ≤ aProd f * q := by nlinarith
          have h := cnt_le_tau H h3 (D := D)
          have h' : (D.cnt f q : ℝ) ≤ ((aProd f * q - 2).divisors.card : ℝ) := by exact_mod_cast h
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) h' 2
  have hU : ∀ q ∈ Finset.Icc 1 Qf, (aProd f * q - 2) ^ 3 ≤ Dd ^ 4 := by
    intro q hq
    have hq2 : q ≤ Qf := (Finset.mem_Icc.mp hq).2
    have h1 : aProd f * q ≤ K + 2 := by
      have := Nat.mul_le_mul_left (aProd f) hq2
      exact this.trans (Nat.mul_div_le (K + 2) (aProd f))
    have h2 : aProd f * q - 2 ≤ K := by omega
    exact (Nat.pow_le_pow_left h2 3).trans hDd
  have hPA := soma_tau_sq_PA (aProd f) Qf Dd hao ha3 hU
  have hQf' : (Qf : ℝ) ≤ ((K : ℝ) + 2) / D.Y := by
    have h1 : (Qf : ℝ) ≤ ((K + 2 : ℕ) : ℝ) / (aProd f : ℝ) := Nat.cast_div_le
    have hY := H.hY
    have hpos : (0 : ℝ) < aProd f := by exact_mod_cast (by omega : 0 < aProd f)
    calc (Qf : ℝ) ≤ ((K + 2 : ℕ) : ℝ) / (aProd f : ℝ) := h1
      _ ≤ ((K : ℝ) + 2) / D.Y := by
          push_cast
          exact div_le_div_of_nonneg_left (by positivity) hY hYf
  have hL0 : 0 ≤ (1 + Real.log Dd) ^ 3 := by have := log_nonneg_nat Dd; positivity
  calc ∑ q ∈ Finset.Icc 1 Qm, (D.cnt f q : ℝ) ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 Qf, ((aProd f * q - 2).divisors.card : ℝ) ^ 2 := hsub
    _ ≤ 4 * ((Qf : ℝ) * (1 + Real.log Dd) ^ 3 + 2 * Dd * (1 + Real.log Dd) ^ 2) := hPA
    _ ≤ 4 * (((K : ℝ) + 2) / D.Y * (1 + Real.log Dd) ^ 3 + 2 * Dd * (1 + Real.log Dd) ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right hQf' hL0]

theorem cota_Eraw (H : D.Hip Bb K Pp) (Qm Dd : ℕ) (hDd : K ^ 3 ≤ Dd ^ 4) :
    |D.Eraw Qm| ≤ (⌊4 * D.Y⌋₊ : ℝ) ^ 2 / Pp * Bb ^ 2 *
      (4 * (((K : ℝ) + 2) / D.Y * (1 + Real.log Dd) ^ 3 + 2 * Dd * (1 + Real.log Dd) ^ 2)) := by
  set W := 4 * (((K : ℝ) + 2) / D.Y * (1 + Real.log Dd) ^ 3 + 2 * Dd * (1 + Real.log Dd) ^ 2)
  have hW0 : 0 ≤ W := by
    have := log_nonneg_nat Dd; have := H.hY.le
    have : (0 : ℝ) ≤ ((K : ℝ) + 2) / D.Y := by positivity
    positivity
  -- cota por par
  have hpar : ∀ f ∈ Afam D.α D.x D.J, ∀ g ∈ Afam D.α D.x D.J,
      |∑ q ∈ Finset.Icc 1 Qm, D.Tq f q * D.Tq g q|
        ≤ indY D.Y (aProd f) * indY D.Y (aProd g) * (Bb ^ 2 * W) := by
    intro f hf g hg
    by_cases hfi : indY D.Y (aProd f) = 0
    · have : ∀ q, D.Tq f q = 0 := by
        intro q
        have := abs_Tq_le H f q
        rw [hfi, mul_zero, zero_mul] at this
        exact abs_nonpos_iff.mp this
      rw [Finset.sum_eq_zero (fun q _ => by rw [this q, zero_mul]), abs_zero]
      exact mul_nonneg (mul_nonneg (indY_nonneg _ _) (indY_nonneg _ _)) (mul_nonneg (sq_nonneg _) hW0)
    by_cases hgi : indY D.Y (aProd g) = 0
    · have : ∀ q, D.Tq g q = 0 := by
        intro q
        have := abs_Tq_le H g q
        rw [hgi, mul_zero, zero_mul] at this
        exact abs_nonpos_iff.mp this
      rw [Finset.sum_eq_zero (fun q _ => by rw [this q, mul_zero]), abs_zero]
      exact mul_nonneg (mul_nonneg (indY_nonneg _ _) (indY_nonneg _ _)) (mul_nonneg (sq_nonneg _) hW0)
    have hfi1 : indY D.Y (aProd f) = 1 := by
      unfold indY at hfi ⊢; split_ifs at hfi ⊢ <;> simp_all
    have hgi1 : indY D.Y (aProd g) = 1 := by
      unfold indY at hgi ⊢; split_ifs at hgi ⊢ <;> simp_all
    have hYf : D.Y ≤ (aProd f : ℝ) := by
      unfold indY at hfi; split_ifs at hfi with h; exact h.1; exact absurd rfl hfi
    have hYg : D.Y ≤ (aProd g : ℝ) := by
      unfold indY at hgi; split_ifs at hgi with h; exact h.1; exact absurd rfl hgi
    rw [hfi1, hgi1, one_mul, one_mul]
    have hf2 := soma_cnt_sq_le H hf hYf Qm Dd hDd
    have hg2 := soma_cnt_sq_le H hg hYg Qm Dd hDd
    calc |∑ q ∈ Finset.Icc 1 Qm, D.Tq f q * D.Tq g q|
        ≤ ∑ q ∈ Finset.Icc 1 Qm, |D.Tq f q * D.Tq g q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Qm, Bb ^ 2 * (((D.cnt f q : ℝ) ^ 2 + (D.cnt g q : ℝ) ^ 2) / 2) := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [abs_mul]
          have h1 := abs_Tq_le H f q
          have h2 := abs_Tq_le H g q
          rw [hfi1, mul_one] at h1
          rw [hgi1, mul_one] at h2
          have hc1 : (0 : ℝ) ≤ D.cnt f q := Nat.cast_nonneg _
          have hc2 : (0 : ℝ) ≤ D.cnt g q := Nat.cast_nonneg _
          have hB := H.hBb
          calc |D.Tq f q| * |D.Tq g q| ≤ (Bb * D.cnt f q) * (Bb * D.cnt g q) :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ ≤ Bb ^ 2 * (((D.cnt f q : ℝ) ^ 2 + (D.cnt g q : ℝ) ^ 2) / 2) := by
                nlinarith [sq_nonneg ((D.cnt f q : ℝ) - D.cnt g q), sq_nonneg Bb]
      _ = Bb ^ 2 / 2 * (∑ q ∈ Finset.Icc 1 Qm, (D.cnt f q : ℝ) ^ 2
            + ∑ q ∈ Finset.Icc 1 Qm, (D.cnt g q : ℝ) ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
      _ ≤ Bb ^ 2 / 2 * (W + W) := by
          have hB2 : 0 ≤ Bb ^ 2 / 2 := by positivity
          exact mul_le_mul_of_nonneg_left (add_le_add hf2 hg2) hB2
      _ = Bb ^ 2 * W := by ring
  unfold Dados.Eraw
  calc |∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
        (if Nat.Coprime (aProd f) (aProd g) then 0 else
          ∑ q ∈ Finset.Icc 1 Qm, D.Tq f q * D.Tq g q)|
      ≤ ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
          |if Nat.Coprime (aProd f) (aProd g) then 0 else
            ∑ q ∈ Finset.Icc 1 Qm, D.Tq f q * D.Tq g q| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun f _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
          (if Nat.Coprime (aProd f) (aProd g) then 0 else
            indY D.Y (aProd f) * indY D.Y (aProd g)) * (Bb ^ 2 * W) := by
        refine Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun g hg => ?_
        split_ifs
        · simp
        · exact hpar f hf g hg
    _ = (∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
          (if Nat.Coprime (aProd f) (aProd g) then 0 else
            indY D.Y (aProd f) * indY D.Y (aProd g))) * (Bb ^ 2 * W) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_mul]
    _ ≤ (⌊4 * D.Y⌋₊ : ℝ) ^ 2 / Pp * (Bb ^ 2 * W) := by
        have hBW : 0 ≤ Bb ^ 2 * W := by positivity
        exact mul_le_mul_of_nonneg_right (soma_pares_comuns_le H) hBW
    _ = (⌊4 * D.Y⌋₊ : ℝ) ^ 2 / Pp * Bb ^ 2 * W := by ring

/-! ## 4. Arcos maiores com primo comum ((6.13) e (9.3)) -/

theorem soma_janela_par (H : D.Hip Bb K Pp) {f g : D.J → ℕ} (hYf : D.Y ≤ (aProd f : ℝ))
    (hYg : D.Y ≤ (aProd g : ℝ)) :
    ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2)
      ≤ 19 * ((K : ℝ) * (1 + Real.log K) ^ 3) :=
  conta_quadruplas D.caixa K H.hcx H.hY hYf hYg

theorem norm_par_maj_le (H : D.Hip Bb K Pp) (f g : D.J → ℕ) :
    ‖∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, D.pp f g P P' * D.hmaj f g P P'‖
      ≤ indY D.Y (aProd f) * indY D.Y (aProd g) *
          (Bb ^ 2 * (16 * D.L ^ (3 * D.A₀) / D.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3))) := by
  have hc : 0 ≤ 16 * D.L ^ (3 * D.A₀) / D.Y := by
    have := H.hY; have : 0 ≤ D.L ^ (3 * D.A₀) := Real.rpow_nonneg (by linarith [H.hL]) _
    positivity
  have hterm : ∀ P ∈ D.caixa, ∀ P' ∈ D.caixa, ‖D.pp f g P P' * D.hmaj f g P P'‖
      ≤ Bb ^ 2 * (indY D.Y (aProd f) * indY D.Y (aProd g)) * (16 * D.L ^ (3 * D.A₀) / D.Y) *
          janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2) := by
    intro P _ P' _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (norm_pp_le H f g P P') (norm_hmaj_le H f g P P') (norm_nonneg _)
      (mul_nonneg (sq_nonneg _) (mul_nonneg (indY_nonneg _ _) (indY_nonneg _ _)))
  calc ‖∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, D.pp f g P P' * D.hmaj f g P P'‖
      ≤ ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, ‖D.pp f g P P' * D.hmaj f g P P'‖ := by
        refine (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun P _ => norm_sum_le _ _
    _ ≤ ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
          Bb ^ 2 * (indY D.Y (aProd f) * indY D.Y (aProd g)) * (16 * D.L ^ (3 * D.A₀) / D.Y) *
            janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2) :=
        Finset.sum_le_sum fun P hP => Finset.sum_le_sum fun P' hP' => hterm P hP P' hP'
    _ = Bb ^ 2 * (indY D.Y (aProd f) * indY D.Y (aProd g)) * (16 * D.L ^ (3 * D.A₀) / D.Y) *
          ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum]
    _ ≤ indY D.Y (aProd f) * indY D.Y (aProd g) *
          (Bb ^ 2 * (16 * D.L ^ (3 * D.A₀) / D.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3))) := by
        by_cases hfi : indY D.Y (aProd f) = 0
        · rw [hfi]; simp
        by_cases hgi : indY D.Y (aProd g) = 0
        · rw [hgi]; simp
        have hYf : D.Y ≤ (aProd f : ℝ) := by
          unfold indY at hfi; split_ifs at hfi with h; exact h.1; exact absurd rfl hfi
        have hYg : D.Y ≤ (aProd g : ℝ) := by
          unfold indY at hgi; split_ifs at hgi with h; exact h.1; exact absurd rfl hgi
        have hJ := soma_janela_par H hYf hYg
        have hcoef : 0 ≤ Bb ^ 2 * (indY D.Y (aProd f) * indY D.Y (aProd g)) *
            (16 * D.L ^ (3 * D.A₀) / D.Y) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (indY_nonneg _ _) (indY_nonneg _ _))) hc
        calc Bb ^ 2 * (indY D.Y (aProd f) * indY D.Y (aProd g)) * (16 * D.L ^ (3 * D.A₀) / D.Y) *
              ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2)
            ≤ Bb ^ 2 * (indY D.Y (aProd f) * indY D.Y (aProd g)) * (16 * D.L ^ (3 * D.A₀) / D.Y) *
                (19 * ((K : ℝ) * (1 + Real.log K) ^ 3)) := mul_le_mul_of_nonneg_left hJ hcoef
          _ = _ := by ring

theorem cota_Emaj (H : D.Hip Bb K Pp) :
    ‖D.Emaj‖ ≤ (⌊4 * D.Y⌋₊ : ℝ) ^ 2 / Pp *
      (Bb ^ 2 * (16 * D.L ^ (3 * D.A₀) / D.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3))) := by
  set W := Bb ^ 2 * (16 * D.L ^ (3 * D.A₀) / D.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3))
  have hW0 : 0 ≤ W := by
    have := H.hY; have := log_nonneg_nat K
    have : 0 ≤ D.L ^ (3 * D.A₀) := Real.rpow_nonneg (by linarith [H.hL]) _
    positivity
  unfold Dados.Emaj
  calc ‖∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
        (if Nat.Coprime (aProd f) (aProd g) then 0 else
          ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, D.pp f g P P' * D.hmaj f g P P')‖
      ≤ ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
          ‖if Nat.Coprime (aProd f) (aProd g) then (0 : ℂ) else
            ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, D.pp f g P P' * D.hmaj f g P P'‖ := by
        refine (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun f _ => norm_sum_le _ _
    _ ≤ ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
          (if Nat.Coprime (aProd f) (aProd g) then 0 else
            indY D.Y (aProd f) * indY D.Y (aProd g)) * W := by
        refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ => ?_
        split_ifs
        · simp
        · exact norm_par_maj_le H f g
    _ = (∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
          (if Nat.Coprime (aProd f) (aProd g) then 0 else
            indY D.Y (aProd f) * indY D.Y (aProd g))) * W := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_mul]
    _ ≤ (⌊4 * D.Y⌋₊ : ℝ) ^ 2 / Pp * W := mul_le_mul_of_nonneg_right (soma_pares_comuns_le H) hW0

/-! ## 5. Pares não primitivos (Lema 9.2(ii)) -/

theorem ind_nao_prim_le {J : Finset ℕ} {f g : J → ℕ} (α x : ℝ) (hf : f ∈ Afam α x J)
    (hg : g ∈ Afam α x J) (P P' : ℕ × ℕ) :
    (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then (0 : ℝ) else 1)
      ≤ ∑ j : J, (if g j ∣ P'.2 then (1 : ℝ) else 0) + ∑ j : J, (if f j ∣ P.2 then (1 : ℝ) else 0) := by
  have h0 : ∀ (h : J → ℕ) (s : ℕ), 0 ≤ ∑ j : J, (if h j ∣ s then (1 : ℝ) else 0) :=
    fun h s => Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  by_cases hp : Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2
  · rw [if_pos hp]; linarith [h0 g P'.2, h0 f P.2]
  · rw [if_neg hp]
    rcases not_and_or.mp hp with h1 | h1
    · obtain ⟨j, hj⟩ := fator_de_nao_coprimo hg h1
      have : (1 : ℝ) ≤ ∑ j : J, (if g j ∣ P'.2 then (1 : ℝ) else 0) := by
        calc (1 : ℝ) = if g j ∣ P'.2 then 1 else 0 := by rw [if_pos hj]
          _ ≤ ∑ j : J, (if g j ∣ P'.2 then (1 : ℝ) else 0) :=
              Finset.single_le_sum (f := fun j => if g j ∣ P'.2 then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
      linarith [h0 f P.2]
    · obtain ⟨j, hj⟩ := fator_de_nao_coprimo hf h1
      have : (1 : ℝ) ≤ ∑ j : J, (if f j ∣ P.2 then (1 : ℝ) else 0) := by
        calc (1 : ℝ) = if f j ∣ P.2 then 1 else 0 := by rw [if_pos hj]
          _ ≤ ∑ j : J, (if f j ∣ P.2 then (1 : ℝ) else 0) :=
              Finset.single_le_sum (f := fun j => if f j ∣ P.2 then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
      linarith [h0 g P'.2]

theorem soma_nao_prim_janela_le (H : D.Hip Bb K Pp) {f g : D.J → ℕ} (hf : f ∈ Afam D.α D.x D.J)
    (hg : g ∈ Afam D.α D.x D.J) (hYf : D.Y ≤ (aProd f : ℝ)) (hYg : D.Y ≤ (aProd g : ℝ)) :
    ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
        (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then (0 : ℝ) else 1) *
          janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2)
      ≤ 2 * D.J.card * ((95 / 2) * ((K : ℝ) * (1 + Real.log K) ^ 3) / Real.sqrt Pp) := by
  set Z := (95 / 2) * ((K : ℝ) * (1 + Real.log K) ^ 3) / Real.sqrt Pp
  have hPp1 : (1 : ℝ) ≤ Pp := by exact_mod_cast H.hPp
  -- cada primo ativo é > Pp, logo 1/√p ≤ 1/√Pp
  have hraiz : ∀ p : ℕ, p.Prime → Pp < p →
      (95 / 2) * ((K : ℝ) * (1 + Real.log K) ^ 3) / Real.sqrt p ≤ Z := by
    intro p _ hp
    have hK0 : 0 ≤ (95 / 2) * ((K : ℝ) * (1 + Real.log K) ^ 3) := by
      have := log_nonneg_nat K; positivity
    have hs : Real.sqrt Pp ≤ Real.sqrt p := Real.sqrt_le_sqrt (by exact_mod_cast hp.le)
    have hs0 : 0 < Real.sqrt Pp := Real.sqrt_pos.mpr (by linarith)
    exact div_le_div_of_nonneg_left hK0 hs0 hs
  have hgj : ∀ j : D.J, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
      (if g j ∣ P'.2 then (1 : ℝ) else 0) * janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2)
        ≤ Z := by
    intro j
    have hjA := mem_Afam.mp hg j
    have hpr := prime_of_mem_Pint hjA
    have hgt : Pp < g j := H.hprim _ (by unfold primosAtivos; exact Finset.mem_biUnion.mpr ⟨j, j.2, hjA⟩)
    exact (conta_quadruplas_p D.caixa K H.hcx H.hY hYf hYg hpr).trans (hraiz _ hpr hgt)
  have hfj : ∀ j : D.J, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
      (if f j ∣ P.2 then (1 : ℝ) else 0) * janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2)
        ≤ Z := by
    intro j
    have hjA := mem_Afam.mp hf j
    have hpr := prime_of_mem_Pint hjA
    have hgt : Pp < f j := H.hprim _ (by unfold primosAtivos; exact Finset.mem_biUnion.mpr ⟨j, j.2, hjA⟩)
    exact (conta_quadruplas_p' D.caixa K H.hcx H.hY hYf hYg hpr).trans (hraiz _ hpr hgt)
  calc ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
        (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then (0 : ℝ) else 1) *
          janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2)
      ≤ ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
          (∑ j : D.J, (if g j ∣ P'.2 then (1 : ℝ) else 0) + ∑ j : D.J, (if f j ∣ P.2 then (1 : ℝ) else 0)) *
            janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2) := by
        refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun P' _ => ?_
        exact mul_le_mul_of_nonneg_right (ind_nao_prim_le D.α D.x hf hg P P') (janela_nonneg _ _ _ _ _)
    _ = ∑ j : D.J, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
          (if g j ∣ P'.2 then (1 : ℝ) else 0) * janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2)
        + ∑ j : D.J, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
          (if f j ∣ P.2 then (1 : ℝ) else 0) * janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2) := by
        have e1 : ∀ F : D.J → ℕ × ℕ → ℕ × ℕ → ℝ, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, ∑ j : D.J, F j P P'
            = ∑ j : D.J, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, F j P P' := by
          intro F
          calc ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, ∑ j : D.J, F j P P'
              = ∑ P ∈ D.caixa, ∑ j : D.J, ∑ P' ∈ D.caixa, F j P P' :=
                Finset.sum_congr rfl (fun P _ => Finset.sum_comm)
            _ = ∑ j : D.J, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, F j P P' := Finset.sum_comm
        simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
        congr 1
        · exact e1 _
        · exact e1 _
    _ ≤ ∑ _j : D.J, Z + ∑ _j : D.J, Z :=
        add_le_add (Finset.sum_le_sum fun j _ => hgj j) (Finset.sum_le_sum fun j _ => hfj j)
    _ = 2 * D.J.card * Z := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring

theorem cota_Enp (H : D.Hip Bb K Pp) :
    ‖D.Enp‖ ≤ (⌊4 * D.Y⌋₊ : ℝ) ^ 2 * (Bb ^ 2 * (16 * D.L ^ (3 * D.A₀) / D.Y) *
      (2 * D.J.card * ((95 / 2) * ((K : ℝ) * (1 + Real.log K) ^ 3) / Real.sqrt Pp))) := by
  set Z := 2 * D.J.card * ((95 / 2) * ((K : ℝ) * (1 + Real.log K) ^ 3) / Real.sqrt Pp)
  set c := 16 * D.L ^ (3 * D.A₀) / D.Y
  have hc : 0 ≤ c := by
    have := H.hY; have : 0 ≤ D.L ^ (3 * D.A₀) := Real.rpow_nonneg (by linarith [H.hL]) _
    positivity
  have hZ0 : 0 ≤ Z := by
    have := log_nonneg_nat K; have : 0 ≤ Real.sqrt Pp := Real.sqrt_nonneg _; positivity
  have hpar : ∀ f ∈ Afam D.α D.x D.J, ∀ g ∈ Afam D.α D.x D.J,
      ‖∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
        (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then (0 : ℂ) else
          D.pp f g P P' * D.hmaj f g P P')‖
        ≤ indY D.Y (aProd f) * indY D.Y (aProd g) * (Bb ^ 2 * c * Z) := by
    intro f hf g hg
    by_cases hfi : indY D.Y (aProd f) = 0
    · have hz : ∀ P P', D.pp f g P P' = 0 := by
        intro P P'
        have := norm_pp_le H f g P P'
        rw [hfi, zero_mul, mul_zero] at this
        exact norm_le_zero_iff.mp this
      rw [Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun P' _ => by
        split_ifs <;> simp [hz])), norm_zero]
      exact mul_nonneg (mul_nonneg (indY_nonneg _ _) (indY_nonneg _ _))
        (mul_nonneg (mul_nonneg (sq_nonneg _) hc) hZ0)
    by_cases hgi : indY D.Y (aProd g) = 0
    · have hz : ∀ P P', D.pp f g P P' = 0 := by
        intro P P'
        have := norm_pp_le H f g P P'
        rw [hgi, mul_zero, mul_zero] at this
        exact norm_le_zero_iff.mp this
      rw [Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun P' _ => by
        split_ifs <;> simp [hz])), norm_zero]
      exact mul_nonneg (mul_nonneg (indY_nonneg _ _) (indY_nonneg _ _))
        (mul_nonneg (mul_nonneg (sq_nonneg _) hc) hZ0)
    have hYf : D.Y ≤ (aProd f : ℝ) := by
      unfold indY at hfi; split_ifs at hfi with h; exact h.1; exact absurd rfl hfi
    have hYg : D.Y ≤ (aProd g : ℝ) := by
      unfold indY at hgi; split_ifs at hgi with h; exact h.1; exact absurd rfl hgi
    have hfi1 : indY D.Y (aProd f) = 1 := by
      unfold indY at hfi ⊢; split_ifs at hfi ⊢ <;> simp_all
    have hgi1 : indY D.Y (aProd g) = 1 := by
      unfold indY at hgi ⊢; split_ifs at hgi ⊢ <;> simp_all
    rw [hfi1, hgi1, one_mul, one_mul]
    have hterm : ∀ P ∈ D.caixa, ∀ P' ∈ D.caixa,
        ‖if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then (0 : ℂ) else
          D.pp f g P P' * D.hmaj f g P P'‖
        ≤ Bb ^ 2 * c * ((if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then (0 : ℝ)
            else 1) * janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2)) := by
      intro P _ P' _
      split_ifs with hp
      · simp
      · rw [norm_mul, one_mul]
        have h1 := norm_pp_le H f g P P'
        rw [hfi1, hgi1, mul_one, mul_one] at h1
        have h2 := norm_hmaj_le H f g P P'
        calc ‖D.pp f g P P'‖ * ‖D.hmaj f g P P'‖
            ≤ Bb ^ 2 * (c * janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (sq_nonneg _)
          _ = Bb ^ 2 * c * janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2) := by ring
    have hS := soma_nao_prim_janela_le H hf hg hYf hYg
    calc ‖∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
          (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then (0 : ℂ) else
            D.pp f g P P' * D.hmaj f g P P')‖
        ≤ ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
            ‖if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then (0 : ℂ) else
              D.pp f g P P' * D.hmaj f g P P'‖ := by
          refine (norm_sum_le _ _).trans ?_
          exact Finset.sum_le_sum fun P _ => norm_sum_le _ _
      _ ≤ ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
            Bb ^ 2 * c * ((if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then (0 : ℝ)
              else 1) * janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2)) :=
          Finset.sum_le_sum fun P hP => Finset.sum_le_sum fun P' hP' => hterm P hP P' hP'
      _ = Bb ^ 2 * c * ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
            ((if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then (0 : ℝ) else 1) *
              janela (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.mul_sum]
      _ ≤ Bb ^ 2 * c * Z := mul_le_mul_of_nonneg_left hS (mul_nonneg (sq_nonneg _) hc)
  unfold Dados.Enp
  calc ‖∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
        (if Nat.Coprime (aProd f) (aProd g) then
          ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
            (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then 0 else
              D.pp f g P P' * D.hmaj f g P P')
        else 0)‖
      ≤ ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
          indY D.Y (aProd f) * indY D.Y (aProd g) * (Bb ^ 2 * c * Z) := by
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun f hf => (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun g hg => ?_
        split_ifs
        · exact hpar f hf g hg
        · simp only [norm_zero]
          exact mul_nonneg (mul_nonneg (indY_nonneg _ _) (indY_nonneg _ _))
            (mul_nonneg (mul_nonneg (sq_nonneg _) hc) hZ0)
    _ = (∑ f ∈ Afam D.α D.x D.J, indY D.Y (aProd f)) ^ 2 * (Bb ^ 2 * c * Z) := by
        rw [sq (∑ f ∈ Afam D.α D.x D.J, indY D.Y (aProd f)), Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_mul]
    _ ≤ (⌊4 * D.Y⌋₊ : ℝ) ^ 2 * (Bb ^ 2 * c * Z) := by
        have h := soma_ind_le H
        have h0 : 0 ≤ ∑ f ∈ Afam D.α D.x D.J, indY D.Y (aProd f) :=
          Finset.sum_nonneg fun f _ => indY_nonneg _ _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2)
          (mul_nonneg (mul_nonneg (sq_nonneg _) hc) hZ0)
    _ = _ := by ring

end H1Lichtman

#print axioms H1Lichtman.cota_Eraw
#print axioms H1Lichtman.cota_Emaj
#print axioms H1Lichtman.cota_Enp
