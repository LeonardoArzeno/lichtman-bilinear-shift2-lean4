/-
# H1 a partir das Proposições 8.2 e 9.1 de Lichtman, deslocamento 2   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean". Sub-etapa 1.1: a seção 6 e o Lema 9.2 de Lichtman
  (arXiv 2611.28392) no deslocamento 2. A hipótese H1 = `BilinearLichtman` (cota_vazamento) passa a ser
  consequência de dois enunciados do próprio Lichtman.

DEFINIÇÕES
  `MaioresArcos α β ζ η`   : a Proposição 8.2 de Lichtman (arcos maiores) no deslocamento 2, sem a
       normalização V⁻²: para todos A, A₀, δ, C > 0 e k ≥ 1 existem K, x₀ tais que, para x ≥ x₀ e todas
       as caixas de `BilinearLichtman`, ‖Smaj‖ ≤ K·MN·2^j·(ln x)^{−A}.
  `MenoresReduzida α β ζ η`: a Proposição 9.1 (arcos menores) na forma reduzida (9.4), deslocamento 2,
       sem a normalização V⁻²: para todos A, δ, C > 0 existem A₀ > 0 e k ≥ 1, K, x₀ tais que
       ‖SminPrim‖ ≤ K·MN·2^j·(ln x)^{−A}.
  Smaj, SminPrim: H1Decomposicao (Dados com Y = 2^j, L = ln x).

O QUE ESTÁ PROVADO
  * `eta_le_um`        : ParticaoUnidade η ⟹ η ≤ 1.
  * `aProd_le_exp`     : J ⊆ [1, B(x)] ⟹ a_f ≤ exp(2(ln x)^β).
  * `bilinear_de_arcos`: 0 < α, β < 1, ParticaoUnidade η, MaioresArcos α β ζ η e MenoresReduzida α β ζ η
       ⟹ BilinearLichtman α β ζ.

HIPÓTESES (não provadas aqui)
  * `MaioresArcos` e `MenoresReduzida`.

DE ONDE VÊM AS HIPÓTESES
  * `MaioresArcos`: Lichtman, Proposição 8.2, a partir da Proposição 8.1 (Lü–Wang–Wu, arXiv 2610.20242,
    Prop. 2.2, adaptação de Matomäki–Shao–Tao–Teräväinen, Forum Math. Pi 2023, Lema 3.9(ii); o
    cancelamento vem da região livre de zeros de Vinogradov–Korobov). Lichtman a enuncia para
    Q = V⁻²S com V ≤ 1, o que implica a forma sem normalização.
  * `MenoresReduzida`: Lichtman, Proposição 9.1 (seções 9–11), na forma (9.4); usa o Lema A.1 de
    Lü–Wang–Wu e o arcabouço de determinantes do preprint da OpenAI "The Poisson–Dirichlet law for
    prime predecessors". Lichtman 2611.28392 e Lü–Wang–Wu 2610.20242 são preprints sem revisão.
-/
import H1Assintotica
import Mathlib.Tactic

open Filter Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. As duas hipóteses -/

/-- **Proposição 8.2 de Lichtman** (arcos maiores), deslocamento 2, sem a normalização V⁻². -/
def MaioresArcos (α β ζ : ℝ) (η : ℝ → ℝ) : Prop :=
  ∀ A A₀ δ C : ℝ, 0 < A → 0 < A₀ → 0 < δ → 0 < C → ∀ k : ℕ, 1 ≤ k →
    ∃ K x₀ : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ J : Finset ℕ, J.card = k → J ⊆ Finset.Icc 1 (nB α β x) →
        (∀ i ∈ J, ∀ j ∈ J, i < j → i + 3 ≤ j) →
      ∀ M N : ℝ, x ^ δ ≤ M → x ^ δ ≤ N → x / 4 ≤ M * N → M * N ≤ 3 * x →
      ∀ u₁ v₁ u₂ v₂ : ℕ, (∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M) →
        (∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N) →
      ∀ b : ℕ → ℝ, (∀ n, |b n| ≤ (Real.log x) ^ C) →
      ∀ j : ℤ,
        ‖(Dados.mk α ζ x η J u₁ v₁ u₂ v₂ b ((2 : ℝ) ^ j) (Real.log x) A₀).Smaj‖
          ≤ K * (M * N) * (2 : ℝ) ^ j * (Real.log x) ^ (-A)

/-- **Proposição 9.1 de Lichtman** (arcos menores) na forma (9.4), deslocamento 2, sem V⁻². -/
def MenoresReduzida (α β ζ : ℝ) (η : ℝ → ℝ) : Prop :=
  ∀ A δ C : ℝ, 0 < A → 0 < δ → 0 < C → ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ k : ℕ, 1 ≤ k ∧
    ∃ K x₀ : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ J : Finset ℕ, J.card = k → J ⊆ Finset.Icc 1 (nB α β x) →
        (∀ i ∈ J, ∀ j ∈ J, i < j → i + 3 ≤ j) →
      ∀ M N : ℝ, x ^ δ ≤ M → x ^ δ ≤ N → x / 4 ≤ M * N → M * N ≤ 3 * x →
      ∀ u₁ v₁ u₂ v₂ : ℕ, (∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M) →
        (∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N) →
      ∀ b : ℕ → ℝ, (∀ n, |b n| ≤ (Real.log x) ^ C) →
      ∀ j : ℤ,
        ‖(Dados.mk α ζ x η J u₁ v₁ u₂ v₂ b ((2 : ℝ) ^ j) (Real.log x) A₀).SminPrim‖
          ≤ K * (M * N) * (2 : ℝ) ^ j * (Real.log x) ^ (-A)

/-! ## 2. Fatos auxiliares -/

theorem eta_le_um {η : ℝ → ℝ} (hη : ParticaoUnidade η) (t : ℝ) : η t ≤ 1 := by
  obtain ⟨h0, hs, hsum⟩ := hη
  by_cases ht : t ≤ 0
  · by_contra h
    have hne : η t ≠ 0 := by intro h'; rw [h'] at h; linarith
    have := (hs t hne).1; linarith
  push Not at ht
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n₂, hn₂⟩ := pow_unbounded_of_one_lt (4 / t) (by norm_num : (1 : ℝ) < 2)
  set n := max n₁ n₂
  have hfora : ∀ j : ℤ, j ∉ Finset.Icc (-(n : ℤ)) n → η (t / 2 ^ j) = 0 := by
    intro j hj
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    by_contra hne
    obtain ⟨h1, h4⟩ := hs _ hne
    have h2j : (0 : ℝ) < 2 ^ j := zpow_pos (by norm_num) j
    rcases hj with hj | hj
    · -- j < −n: 2^j ≤ 2^{−n−1} < t/4
      have hle : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (-(n : ℤ) - 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hn2 : (4 / t) < (2 : ℝ) ^ (n : ℤ) := by
        have : (2 : ℝ) ^ n₂ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
        rw [zpow_natCast]; linarith
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (n : ℤ) := zpow_pos (by norm_num) _
      have e : (2 : ℝ) ^ (-(n : ℤ) - 1) = 1 / (2 * (2 : ℝ) ^ (n : ℤ)) := by
        rw [zpow_sub₀ (by norm_num), zpow_neg, zpow_one]; field_simp
      rw [e] at hle
      rw [div_le_iff₀ h2j] at h4
      have h5 : (2 : ℝ) ^ j * (2 * (2 : ℝ) ^ (n : ℤ)) ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hle; linarith
      have h4t : 4 < t * (2 : ℝ) ^ (n : ℤ) := by
        rw [div_lt_iff₀ ht] at hn2; linarith
      have h6 := mul_le_mul_of_nonneg_right h4 hpos.le
      nlinarith
    · -- j > n: 2^j > t
      have hle : (2 : ℝ) ^ ((n : ℤ) + 1) ≤ (2 : ℝ) ^ j :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hn1 : t < (2 : ℝ) ^ (n : ℤ) := by
        have : (2 : ℝ) ^ n₁ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
        rw [zpow_natCast]; linarith
      have e : (2 : ℝ) ^ ((n : ℤ) + 1) = 2 * (2 : ℝ) ^ (n : ℤ) := by
        rw [zpow_add₀ (by norm_num), zpow_one]; ring
      rw [e] at hle
      rw [le_div_iff₀ h2j, one_mul] at h1
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (n : ℤ) := zpow_pos (by norm_num) _
      linarith
  have h1 := hsum t ht (Finset.Icc (-(n : ℤ)) n) hfora
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle := Finset.single_le_sum (f := fun j : ℤ => η (t / 2 ^ j)) (fun j _ => h0 _) hmem
  simp only [zpow_zero, div_one] at hle
  linarith

theorem soma_pot_le (B : ℕ) : ∑ j ∈ Finset.Icc 1 B, (2 : ℝ) ^ (j - 1) ≤ 2 ^ B := by
  induction B with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
    have : (2 : ℝ) ^ (n + 1 - 1) = 2 ^ n := by congr 1
    rw [this]; linarith

theorem aProd_le_exp {α β x : ℝ} (hx : Real.exp 1 ≤ x) {J : Finset ℕ}
    (hJ : J ⊆ Finset.Icc 1 (nB α β x)) {f : J → ℕ} (hf : f ∈ Afam α x J) :
    (aProd f : ℝ) ≤ Real.exp (2 * (Real.log x) ^ β) := by
  set L := Real.log x
  have hL1 : 1 ≤ L := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hL0 : 0 < L := by linarith
  have hLa : 0 ≤ L ^ α := Real.rpow_nonneg hL0.le α
  -- cada fator ≤ exp(2λ_j)
  have hfac : (aProd f : ℝ) ≤ Real.exp (2 * ∑ j ∈ J, lam α x j) := by
    unfold aProd
    push_cast
    rw [Finset.mul_sum, Real.exp_sum]
    rw [← Finset.prod_coe_sort J (fun j => Real.exp (2 * lam α x j))]
    refine Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => ?_)
    exact (mem_Pint.mp (mem_Afam.mp hf j)).2.2
  have hsum : ∑ j ∈ J, lam α x j ≤ L ^ α * ∑ j ∈ Finset.Icc 1 (nB α β x), (2 : ℝ) ^ (j - 1) := by
    calc ∑ j ∈ J, lam α x j ≤ ∑ j ∈ Finset.Icc 1 (nB α β x), lam α x j :=
          Finset.sum_le_sum_of_subset_of_nonneg hJ (fun j _ _ => by unfold lam; positivity)
      _ = L ^ α * ∑ j ∈ Finset.Icc 1 (nB α β x), (2 : ℝ) ^ (j - 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; unfold lam; ring
  have hB : L ^ α * ∑ j ∈ Finset.Icc 1 (nB α β x), (2 : ℝ) ^ (j - 1) ≤ L ^ β := by
    rcases Nat.eq_zero_or_pos (nB α β x) with h0 | hpos
    · rw [h0]; simp; exact Real.rpow_nonneg hL0.le β
    · have hB1 : (1 : ℝ) ≤ (β - α) * Real.log L / Real.log 2 := by
        have := Nat.floor_pos.mp hpos; exact this
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hβα : 0 < (β - α) * Real.log L := by
        have := (le_div_iff₀ hlog2).mp hB1; linarith
      have h2B : (2 : ℝ) ^ (nB α β x) ≤ L ^ (β - α) := by
        have hfl : (nB α β x : ℝ) ≤ (β - α) * Real.log L / Real.log 2 :=
          Nat.floor_le (by positivity)
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos hL0]
        apply Real.exp_le_exp.mpr
        rw [le_div_iff₀ hlog2] at hfl
        linarith
      calc L ^ α * ∑ j ∈ Finset.Icc 1 (nB α β x), (2 : ℝ) ^ (j - 1)
          ≤ L ^ α * 2 ^ (nB α β x) := mul_le_mul_of_nonneg_left (soma_pot_le _) hLa
        _ ≤ L ^ α * L ^ (β - α) := mul_le_mul_of_nonneg_left h2B hLa
        _ = L ^ β := by rw [← Real.rpow_add hL0]; ring_nf
  calc (aProd f : ℝ) ≤ Real.exp (2 * ∑ j ∈ J, lam α x j) := hfac
    _ ≤ Real.exp (2 * L ^ β) := by
        apply Real.exp_le_exp.mpr; linarith

/-! ## 3. O fechamento das três cotas (aritmética) -/

theorem fecha_raw {x X Y L Bb A : ℝ} {K Dd Pp : ℕ} (hx : 2 ≤ x) (hL1 : 1 ≤ L) (hXx : x / 4 ≤ X)
    (hY : 0 < Y) (hPp : 1 ≤ Pp) (hK : (K : ℝ) + 2 ≤ 13 * x) (hD : (Dd : ℝ) ≤ 24 * x ^ (3 / 4 : ℝ))
    (hlD : 1 + Real.log Dd ≤ 2 * L) (hlD0 : 0 ≤ 1 + Real.log Dd) (hT : (⌊4 * Y⌋₊ : ℝ) ≤ 4 * Y)
    (hLA : 0 < L ^ A)
    (h1 : 53248 * Bb ^ 2 * L ^ 3 * L ^ A ≤ Pp)
    (h2 : 98304 * Y * Bb ^ 2 * L ^ 2 * L ^ A ≤ x ^ (1 / 4 : ℝ)) :
    (⌊4 * Y⌋₊ : ℝ) ^ 2 / Pp * Bb ^ 2 *
      (4 * (((K : ℝ) + 2) / Y * (1 + Real.log Dd) ^ 3 + 2 * Dd * (1 + Real.log Dd) ^ 2))
      ≤ X * Y * L ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hPp0 : (0 : ℝ) < Pp := by exact_mod_cast hPp
  have hPp1 : (1 : ℝ) ≤ Pp := by exact_mod_cast hPp
  have hq : x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hq0 : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hT0 : (0 : ℝ) ≤ (⌊4 * Y⌋₊ : ℝ) := Nat.cast_nonneg _
  have hBb2 : 0 ≤ Bb ^ 2 := sq_nonneg _
  have hneg : L ^ (-A) = 1 / L ^ A := by rw [Real.rpow_neg (by linarith), one_div]
  -- substituições monótonas
  have step : (⌊4 * Y⌋₊ : ℝ) ^ 2 / Pp * Bb ^ 2 *
      (4 * (((K : ℝ) + 2) / Y * (1 + Real.log Dd) ^ 3 + 2 * Dd * (1 + Real.log Dd) ^ 2))
      ≤ (4 * Y) ^ 2 / Pp * Bb ^ 2 *
        (4 * ((13 * x) / Y * (2 * L) ^ 3 + 2 * (24 * x ^ (3 / 4 : ℝ)) * (2 * L) ^ 2)) := by
    gcongr
  refine step.trans ?_
  rw [hneg]
  -- reduzir a duas desigualdades
  have e : (4 * Y) ^ 2 / Pp * Bb ^ 2 *
      (4 * ((13 * x) / Y * (2 * L) ^ 3 + 2 * (24 * x ^ (3 / 4 : ℝ)) * (2 * L) ^ 2))
      = (53248 * Bb ^ 2 * L ^ 3) * (x * Y) / (8 * Pp)
        + (98304 * Y * Bb ^ 2 * L ^ 2) * (x ^ (3 / 4 : ℝ) * Y) / (8 * Pp) := by
    field_simp; ring
  rw [e]
  have hA1 : (53248 * Bb ^ 2 * L ^ 3) * (x * Y) / (8 * Pp) ≤ x * Y / 8 * (1 / L ^ A) := by
    rw [div_le_iff₀ (by positivity)]
    have : 53248 * Bb ^ 2 * L ^ 3 ≤ Pp / L ^ A := by rw [le_div_iff₀ hLA]; linarith
    calc (53248 * Bb ^ 2 * L ^ 3) * (x * Y) ≤ (Pp / L ^ A) * (x * Y) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = x * Y / 8 * (1 / L ^ A) * (8 * Pp) := by field_simp
  have hA2 : (98304 * Y * Bb ^ 2 * L ^ 2) * (x ^ (3 / 4 : ℝ) * Y) / (8 * Pp)
      ≤ x * Y / 8 * (1 / L ^ A) := by
    rw [div_le_iff₀ (by positivity)]
    have : 98304 * Y * Bb ^ 2 * L ^ 2 ≤ x ^ (1 / 4 : ℝ) / L ^ A := by
      rw [le_div_iff₀ hLA]; linarith
    calc (98304 * Y * Bb ^ 2 * L ^ 2) * (x ^ (3 / 4 : ℝ) * Y)
        ≤ (x ^ (1 / 4 : ℝ) / L ^ A) * (x ^ (3 / 4 : ℝ) * Y) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = x * Y / L ^ A := by
          rw [show (x ^ (1 / 4 : ℝ) / L ^ A) * (x ^ (3 / 4 : ℝ) * Y)
            = (x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) * Y / L ^ A by ring, hq]
      _ ≤ x * Y / 8 * (1 / L ^ A) * (8 * Pp) := by
          rw [show x * Y / 8 * (1 / L ^ A) * (8 * Pp) = (x * Y / L ^ A) * Pp by field_simp]
          have : 0 ≤ x * Y / L ^ A := by positivity
          nlinarith
  calc (53248 * Bb ^ 2 * L ^ 3) * (x * Y) / (8 * Pp)
        + (98304 * Y * Bb ^ 2 * L ^ 2) * (x ^ (3 / 4 : ℝ) * Y) / (8 * Pp)
      ≤ x * Y / 8 * (1 / L ^ A) + x * Y / 8 * (1 / L ^ A) := add_le_add hA1 hA2
    _ = (x / 4) * Y * (1 / L ^ A) := by ring
    _ ≤ X * Y * (1 / L ^ A) := by
        have : 0 ≤ Y * (1 / L ^ A) := by positivity
        nlinarith

theorem fecha_maj {x X Y L Bb A A₀ : ℝ} {K Pp : ℕ} (hx : 2 ≤ x) (hL1 : 1 ≤ L) (hXx : x / 4 ≤ X)
    (hY : 0 < Y) (hPp : 1 ≤ Pp) (hK : (K : ℝ) ≤ 12 * x) (hlK : 1 + Real.log K ≤ 2 * L)
    (hlK0 : 0 ≤ 1 + Real.log K) (hT : (⌊4 * Y⌋₊ : ℝ) ≤ 4 * Y) (hLA : 0 < L ^ A)
    (hLA0 : 0 ≤ L ^ (3 * A₀))
    (h1 : 1867776 * Bb ^ 2 * L ^ (3 * A₀) * L ^ 3 * L ^ A ≤ Pp) :
    (⌊4 * Y⌋₊ : ℝ) ^ 2 / Pp *
      (Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3)))
      ≤ X * Y * L ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hPp0 : (0 : ℝ) < Pp := by exact_mod_cast hPp
  have hneg : L ^ (-A) = 1 / L ^ A := by rw [Real.rpow_neg (by linarith), one_div]
  have hBb2 : 0 ≤ Bb ^ 2 := sq_nonneg _
  have step : (⌊4 * Y⌋₊ : ℝ) ^ 2 / Pp *
      (Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3)))
      ≤ (4 * Y) ^ 2 / Pp * (Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) * (19 * ((12 * x) * (2 * L) ^ 3))) := by
    gcongr
  refine step.trans ?_
  rw [hneg]
  have e : (4 * Y) ^ 2 / Pp * (Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) * (19 * ((12 * x) * (2 * L) ^ 3)))
      = (1867776 * Bb ^ 2 * L ^ (3 * A₀) * L ^ 3) * (x * Y) / (4 * Pp) := by
    field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have : 1867776 * Bb ^ 2 * L ^ (3 * A₀) * L ^ 3 ≤ Pp / L ^ A := by
    rw [le_div_iff₀ hLA]; linarith
  calc (1867776 * Bb ^ 2 * L ^ (3 * A₀) * L ^ 3) * (x * Y) ≤ (Pp / L ^ A) * (x * Y) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = (x / 4) * Y * (1 / L ^ A) * (4 * Pp) := by field_simp
    _ ≤ X * Y * (1 / L ^ A) * (4 * Pp) := by
        have : 0 ≤ Y * (1 / L ^ A) * (4 * Pp) := by positivity
        nlinarith

theorem fecha_np {x X Y L Bb A A₀ : ℝ} {K Pp k : ℕ} (hx : 2 ≤ x) (hL1 : 1 ≤ L) (hXx : x / 4 ≤ X)
    (hY : 0 < Y) (hPp : 1 ≤ Pp) (hK : (K : ℝ) ≤ 12 * x) (hlK : 1 + Real.log K ≤ 2 * L)
    (hlK0 : 0 ≤ 1 + Real.log K) (hT : (⌊4 * Y⌋₊ : ℝ) ≤ 4 * Y) (hLA : 0 < L ^ A)
    (hLA0 : 0 ≤ L ^ (3 * A₀))
    (h1 : 9338880 * k * Bb ^ 2 * L ^ (3 * A₀) * L ^ 3 * L ^ A ≤ Real.sqrt Pp) :
    (⌊4 * Y⌋₊ : ℝ) ^ 2 * (Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) *
      (2 * k * ((95 / 2) * ((K : ℝ) * (1 + Real.log K) ^ 3) / Real.sqrt Pp)))
      ≤ X * Y * L ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt Pp := Real.sqrt_pos.mpr (by exact_mod_cast hPp)
  have hneg : L ^ (-A) = 1 / L ^ A := by rw [Real.rpow_neg (by linarith), one_div]
  have hBb2 : 0 ≤ Bb ^ 2 := sq_nonneg _
  have step : (⌊4 * Y⌋₊ : ℝ) ^ 2 * (Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) *
      (2 * k * ((95 / 2) * ((K : ℝ) * (1 + Real.log K) ^ 3) / Real.sqrt Pp)))
      ≤ (4 * Y) ^ 2 * (Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) *
        (2 * k * ((95 / 2) * ((12 * x) * (2 * L) ^ 3) / Real.sqrt Pp))) := by
    gcongr
  refine step.trans ?_
  rw [hneg]
  have e : (4 * Y) ^ 2 * (Bb ^ 2 * (16 * L ^ (3 * A₀) / Y) *
      (2 * k * ((95 / 2) * ((12 * x) * (2 * L) ^ 3) / Real.sqrt Pp)))
      = (9338880 * k * Bb ^ 2 * L ^ (3 * A₀) * L ^ 3) * (x * Y) / (4 * Real.sqrt Pp) := by
    field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have : 9338880 * k * Bb ^ 2 * L ^ (3 * A₀) * L ^ 3 ≤ Real.sqrt Pp / L ^ A := by
    rw [le_div_iff₀ hLA]; linarith
  calc (9338880 * k * Bb ^ 2 * L ^ (3 * A₀) * L ^ 3) * (x * Y) ≤ (Real.sqrt Pp / L ^ A) * (x * Y) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = (x / 4) * Y * (1 / L ^ A) * (4 * Real.sqrt Pp) := by field_simp
    _ ≤ X * Y * (1 / L ^ A) * (4 * Real.sqrt Pp) := by
        have : 0 ≤ Y * (1 / L ^ A) * (4 * Real.sqrt Pp) := by positivity
        nlinarith

end H1Lichtman

#print axioms H1Lichtman.eta_le_um
#print axioms H1Lichtman.aProd_le_exp
#print axioms H1Lichtman.fecha_raw
#print axioms H1Lichtman.fecha_maj
#print axioms H1Lichtman.fecha_np
