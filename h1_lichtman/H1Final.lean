/-
# H1 = consequência das Proposições 8.2 e 9.1 (forma (9.4)) de Lichtman, deslocamento 2   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean". Fecha a sub-etapa 1.1: a seção 6 e o Lema 9.2 de Lichtman
  (arXiv 2611.28392) no deslocamento 2.

DEFINIÇÕES
  `MaioresArcos`, `MenoresReduzida` (H1Reducao); `BilinearLichtman` (cota_vazamento/VazamentoBilinear).

O QUE ESTÁ PROVADO COM AS HIPÓTESES `MaioresArcos α β ζ η` E `MenoresReduzida α β ζ η`
  * `bilinear_de_arcos` : se 0 < α, β < 1 e η é uma partição diádica da unidade (`ParticaoUnidade η`),
    então MaioresArcos α β ζ η ∧ MenoresReduzida α β ζ η ⟹ BilinearLichtman α β ζ.
    A prova usa: a identidade `decomposicao` (S_Y = Smaj + SminPrim + Eraw − Emaj − Enp), as cotas
    `cota_Eraw` (Lema 6.2), `cota_Emaj` ((6.13) com (9.3)), `cota_Enp` (Lema 9.2(ii)) e as assíntotas
    exp((ln x)^α) ≫ (ln x)^d, exp(2(ln x)^β) ≪ x^{1/4}.

HIPÓTESES (não provadas aqui)
  * `MaioresArcos α β ζ η`: Proposição 8.2 de Lichtman (arcos maiores), deslocamento 2.
  * `MenoresReduzida α β ζ η`: Proposição 9.1 de Lichtman (arcos menores), forma (9.4), deslocamento 2.

DE ONDE VÊM AS HIPÓTESES
  * Ver o cabeçalho de H1Reducao.lean: Prop. 8.2 vem da Prop. 8.1 (Lü–Wang–Wu Prop. 2.2; Matomäki–Shao–
    Tao–Teräväinen Lema 3.9(ii); região de Vinogradov–Korobov); Prop. 9.1 vem das seções 9–11 de
    Lichtman (Lema A.1 de Lü–Wang–Wu, arcabouço de determinantes da OpenAI). Preprints sem revisão:
    Lichtman 2611.28392, Lü–Wang–Wu 2610.20242.
-/
import H1Reducao
import Mathlib.Tactic

open Filter Finset

namespace H1Lichtman

open CotaDoVazamento

theorem pot_d0 {L C A A₀ : ℝ} (hL : 0 < L) :
    (L ^ C) ^ 2 * L ^ (3 * A₀) * L ^ 3 * L ^ A = L ^ (2 * C + 3 * A₀ + 3 + A) := by
  rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_add hL, show 2 * C = C + C by ring,
    Real.rpow_add hL, sq]
  congr 2
  rw [← Real.rpow_natCast]; norm_num

theorem sqrt_le_self' {t : ℝ} (ht : 1 ≤ t) : Real.sqrt t ≤ t := by
  have h0 : 0 ≤ t := by linarith
  have hs := Real.sq_sqrt h0
  have hs1 : 1 ≤ Real.sqrt t := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt ht
  nlinarith

theorem potA {L C A A₀ d : ℝ} (hL1 : 1 ≤ L)
    (hpot : (L ^ C) ^ 2 * L ^ (3 * A₀) * L ^ 3 * L ^ A = L ^ d) (hA1 : 1 ≤ L ^ (3 * A₀)) :
    (L ^ C) ^ 2 * L ^ 3 * L ^ A ≤ L ^ d := by
  have hL0 : 0 < L := by linarith
  have h0 : 0 ≤ (L ^ C) ^ 2 * L ^ 3 * L ^ A := by
    have := Real.rpow_nonneg hL0.le A; positivity
  calc (L ^ C) ^ 2 * L ^ 3 * L ^ A = ((L ^ C) ^ 2 * L ^ 3 * L ^ A) * 1 := by ring
    _ ≤ ((L ^ C) ^ 2 * L ^ 3 * L ^ A) * L ^ (3 * A₀) := mul_le_mul_of_nonneg_left hA1 h0
    _ = L ^ d := by rw [← hpot]; ring

theorem potB {L C A : ℝ} (hL1 : 1 ≤ L) :
    (L ^ C) ^ 2 * L ^ 2 * L ^ A ≤ (L ^ C) ^ 2 * L ^ 3 * L ^ A := by
  have hL0 : 0 < L := by linarith
  have h0 : 0 ≤ (L ^ C) ^ 2 := sq_nonneg _
  have hA : 0 ≤ L ^ A := Real.rpow_nonneg hL0.le A
  have : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hA

theorem cond_raw1 {k L C A d Pp : ℝ} (hk : 1 ≤ k) (hLd0 : 0 ≤ L ^ d)
    (hX : (L ^ C) ^ 2 * L ^ 3 * L ^ A ≤ L ^ d) (hc1 : 9338880 * k * L ^ d ≤ Real.sqrt Pp)
    (hsq : Real.sqrt Pp ≤ Pp) : 53248 * (L ^ C) ^ 2 * L ^ 3 * L ^ A ≤ Pp := by
  have h1 := mul_le_mul_of_nonneg_right hk hLd0
  calc 53248 * (L ^ C) ^ 2 * L ^ 3 * L ^ A = 53248 * ((L ^ C) ^ 2 * L ^ 3 * L ^ A) := by ring
    _ ≤ 53248 * L ^ d := mul_le_mul_of_nonneg_left hX (by norm_num)
    _ ≤ 9338880 * k * L ^ d := by linarith
    _ ≤ Real.sqrt Pp := hc1
    _ ≤ Pp := hsq

theorem cond_raw2 {Y E L C A d q : ℝ} (hY : 0 < Y) (hYE : Y ≤ E)
    (hX0 : 0 ≤ (L ^ C) ^ 2 * L ^ 2 * L ^ A) (hX : (L ^ C) ^ 2 * L ^ 2 * L ^ A ≤ L ^ d)
    (hc2 : 98304 * L ^ d * E ≤ q) : 98304 * Y * (L ^ C) ^ 2 * L ^ 2 * L ^ A ≤ q := by
  calc 98304 * Y * (L ^ C) ^ 2 * L ^ 2 * L ^ A = 98304 * (Y * ((L ^ C) ^ 2 * L ^ 2 * L ^ A)) := by
        ring
    _ ≤ 98304 * (E * L ^ d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hYE hX hX0 (le_trans hY.le hYE)) (by norm_num)
    _ = 98304 * L ^ d * E := by ring
    _ ≤ q := hc2

theorem cond_maj {k L C A A₀ d Pp : ℝ} (hk : 1 ≤ k) (hLd0 : 0 ≤ L ^ d)
    (hpot : (L ^ C) ^ 2 * L ^ (3 * A₀) * L ^ 3 * L ^ A = L ^ d)
    (hc1 : 9338880 * k * L ^ d ≤ Real.sqrt Pp) (hsq : Real.sqrt Pp ≤ Pp) :
    1867776 * (L ^ C) ^ 2 * L ^ (3 * A₀) * L ^ 3 * L ^ A ≤ Pp := by
  have h1 := mul_le_mul_of_nonneg_right hk hLd0
  calc 1867776 * (L ^ C) ^ 2 * L ^ (3 * A₀) * L ^ 3 * L ^ A = 1867776 * L ^ d := by
        rw [← hpot]; ring
    _ ≤ 9338880 * k * L ^ d := by linarith
    _ ≤ Real.sqrt Pp := hc1
    _ ≤ Pp := hsq

theorem cond_np {k L C A A₀ d Pp : ℝ}
    (hpot : (L ^ C) ^ 2 * L ^ (3 * A₀) * L ^ 3 * L ^ A = L ^ d)
    (hc1 : 9338880 * k * L ^ d ≤ Real.sqrt Pp) :
    9338880 * k * (L ^ C) ^ 2 * L ^ (3 * A₀) * L ^ 3 * L ^ A ≤ Real.sqrt Pp := by
  calc 9338880 * k * (L ^ C) ^ 2 * L ^ (3 * A₀) * L ^ 3 * L ^ A = 9338880 * k * L ^ d := by
        rw [← hpot]; ring
    _ ≤ Real.sqrt Pp := hc1

theorem K_le_12x {K M N x : ℝ} (hK : K ≤ 4 * M * N) (hMN : M * N ≤ 3 * x) : K ≤ 12 * x := by
  nlinarith

/-- **H1 a partir das Proposições 8.2 e 9.1 de Lichtman** (deslocamento 2). -/
theorem bilinear_de_arcos {α β ζ : ℝ} (hα : 0 < α) (hβ1 : β < 1) {η : ℝ → ℝ}
    (hη : ParticaoUnidade η) (hmaj : MaioresArcos α β ζ η) (hmin : MenoresReduzida α β ζ η) :
    BilinearLichtman α β ζ := by
  refine ⟨η, hη, fun A δ C hA hδ hC => ?_⟩
  obtain ⟨A₀, hA₀, k, hk, K₂, x₂, hK₂, hmin'⟩ := hmin A δ C hA hδ hC
  obtain ⟨K₁, x₁, hK₁, hmaj'⟩ := hmaj A A₀ δ C hA hA₀ hδ hC k hk
  set d₀ : ℝ := 2 * C + 3 * A₀ + 3 + A with hd₀
  have ev1 := pot_le_raiz_Pp hα (9338880 * k) d₀
  have ev2 := pot_exp_le_quarta hβ1 98304 d₀
  have ev3 : ∀ᶠ x : ℝ in atTop, 13 ≤ Real.log x := tendsto_log_nat.eventually_ge_atTop 13
  have ev4 : ∀ᶠ x : ℝ in atTop, Real.log 2 ≤ (Real.log x) ^ α :=
    tendsto_log_nat.eventually ((tendsto_rpow_atTop hα).eventually_ge_atTop _)
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.mp (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨k, hk, K₁ + K₂ + 3, max (max x₁ x₂) (max x₃ 2), by linarith, ?_⟩
  intro x hx J hJk hJB hJgap M N hM hN hMN1 hMN2 u₁ v₁ u₂ v₂ hbx1 hbx2 b hb j
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2' : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx2 : 2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨e1, e2, e3, e4⟩ := hx₃ x hx3
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hxe : Real.exp 1 ≤ x := by
    rw [← Real.exp_log hx0]; exact Real.exp_le_exp.mpr hL1
  set Y : ℝ := (2 : ℝ) ^ j with hYdef
  have hY : 0 < Y := zpow_pos (by norm_num) j
  set D : Dados := Dados.mk α ζ x η J u₁ v₁ u₂ v₂ b Y L A₀ with hD
  have hS : ∀ q, SY α ζ x η J u₁ v₁ u₂ v₂ b ((2 : ℝ) ^ j) q = ∑ f ∈ Afam α x J, D.Tq f q :=
    fun q => SY_eq D q
  have hM0 : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 δ) hM
  have hN0 : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 δ) hN
  have hRHS0 : 0 ≤ (K₁ + K₂ + 3) * (M * N) * (2 : ℝ) ^ j * L ^ (-A) := by
    have : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL0.le _
    have : (0 : ℝ) < (2 : ℝ) ^ j := hY
    positivity
  rw [Finset.sum_congr rfl (fun q _ => by rw [hS q])]
  by_cases hbig : Real.exp (2 * L ^ β) < Y
  · -- todos os pesos se anulam
    have hT0 : ∀ f ∈ Afam α x J, ∀ q, D.Tq f q = 0 := by
      intro f hf q
      have haf := aProd_le_exp hxe hJB hf
      have hη0 : η ((aProd f : ℝ) / Y) = 0 := by
        by_contra hne
        have h1 := (hη.2.1 _ hne).1
        rw [le_div_iff₀ hY, one_mul] at h1
        linarith
      unfold Dados.Tq
      refine Finset.sum_eq_zero fun P _ => ?_
      split_ifs
      · show η ((aProd f : ℝ) / Y) * nuZ (zz ζ x) P.1 * b P.2 = 0
        rw [hη0]; ring
      · rfl
    rw [Finset.sum_eq_zero (fun q _ => by rw [Finset.sum_eq_zero (fun f hf => hT0 f hf q)]; ring)]
    exact hRHS0
  push Not at hbig
  -- as hipóteses de tamanho
  set K := ⌊4 * M * N⌋₊ with hKdef
  set Pp := ⌊Real.exp (L ^ α)⌋₊ with hPpdef
  have hLa0 : 0 ≤ L ^ α := Real.rpow_nonneg hL0.le α
  have hPp1 : 1 ≤ Pp := Nat.le_floor (by
    push_cast; have := Real.add_one_le_exp (L ^ α); linarith)
  have hlamj : ∀ i ∈ J, L ^ α ≤ lam α x i := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (hJB hi)).1
    unfold lam
    have : (1 : ℝ) ≤ 2 ^ (i - 1) := one_le_pow₀ (by norm_num)
    rw [← hLdef]; exact le_mul_of_one_le_left hLa0 this
  have hcx : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Finset.Icc 1 K := by
    intro P hP
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hP
    obtain ⟨hm1, hm2⟩ := hbx1 P.1 h1
    obtain ⟨hn1, hn2⟩ := hbx2 P.2 h2
    have hP1 : 1 ≤ P.1 := by
      have : (0 : ℝ) < P.1 := lt_trans hM0 hm1
      exact_mod_cast this
    have hP2 : 1 ≤ P.2 := by
      have : (0 : ℝ) < P.2 := lt_trans hN0 hn1
      exact_mod_cast this
    refine Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    apply Nat.le_floor
    push_cast
    calc (P.1 : ℝ) * P.2 ≤ (2 * M) * (2 * N) :=
          mul_le_mul hm2 hn2 (Nat.cast_nonneg _) (by linarith)
      _ = 4 * M * N := by ring
  have H : D.Hip (L ^ C) K Pp := {
    hx := by show 1 ≤ x; linarith
    hJne := Finset.card_pos.mp (by show 0 < J.card; omega)
    hJ1 := fun i hi => (Finset.mem_Icc.mp (hJB hi)).1
    hlam := fun i hi => le_trans e4 (hlamj i hi)
    hY := hY
    hη0 := hη.1
    hη1 := eta_le_um hη
    hηs := hη.2.1
    hBb := Real.rpow_nonneg hL0.le C
    hb := hb
    hcx := hcx
    hPp := hPp1
    hprim := by
      intro p hp
      unfold primosAtivos at hp
      obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
      have h1 := (mem_Pint.mp hpi).2.1
      have h2 : Real.exp (L ^ α) ≤ Real.exp (lam α x i) := Real.exp_le_exp.mpr (hlamj i hi)
      have h3 : (Pp : ℝ) ≤ Real.exp (L ^ α) := Nat.floor_le (Real.exp_pos _).le
      have : (Pp : ℝ) < p := by linarith
      exact_mod_cast this
    hL := hL1
    hA₀ := hA₀ }
  -- a decomposição
  have hQm : ∀ P ∈ D.caixa, P.1 * P.2 + 2 ≤ K + 2 := by
    intro P hP; have := (Finset.mem_Icc.mp (hcx P hP)).2; omega
  have hdec := decomposicao D H.hlam hY H.hηs (K + 2) hQm
  -- tamanhos auxiliares
  have hK12 : (K : ℝ) ≤ 12 * x :=
    K_le_12x (Nat.floor_le (by positivity)) hMN2
  have hXx : x / 4 ≤ M * N := hMN1
  have hT : (⌊4 * Y⌋₊ : ℝ) ≤ 4 * Y := Nat.floor_le (by positivity)
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hLA0 : 0 ≤ L ^ (3 * A₀) := Real.rpow_nonneg hL0.le _
  have hLA1 : 1 ≤ L ^ (3 * A₀) := Real.one_le_rpow hL1 (by positivity)
  have hlog12 : Real.log 12 ≤ 11 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num); linarith
  have hlogK : 1 + Real.log K ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
    · have hKpos : (0 : ℝ) < K := by exact_mod_cast hpos
      have : Real.log K ≤ Real.log (12 * x) := Real.log_le_log hKpos hK12
      rw [Real.log_mul (by norm_num) hx0.ne'] at this
      linarith
  have hlogK0 : 0 ≤ 1 + Real.log K := by have := log_nonneg_nat K; linarith
  -- Dd = ⌈(12x)^{3/4}⌉
  set Dd := ⌈(12 * x) ^ (3 / 4 : ℝ)⌉₊ with hDddef
  have h12x : 0 < 12 * x := by positivity
  have hq0 : 0 < (12 * x) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos h12x _
  have hDd1 : (12 * x) ^ (3 / 4 : ℝ) ≤ (Dd : ℝ) := Nat.le_ceil _
  have hDd2 : (Dd : ℝ) < (12 * x) ^ (3 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one hq0.le
  have hDd4 : K ^ 3 ≤ Dd ^ 4 := by
    have h1 : ((12 * x) ^ (3 / 4 : ℝ)) ^ 4 = (12 * x) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h12x.le]; norm_num
    have h2 : (K : ℝ) ^ 3 ≤ (12 * x) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK12 3
    have h3 : ((12 * x) ^ (3 / 4 : ℝ)) ^ 4 ≤ (Dd : ℝ) ^ 4 := pow_le_pow_left₀ hq0.le hDd1 4
    have : (K : ℝ) ^ 3 ≤ (Dd : ℝ) ^ 4 := by linarith
    exact_mod_cast this
  have hx34 : 1 ≤ x ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h12q : (12 * x) ^ (3 / 4 : ℝ) ≤ 12 * x ^ (3 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hx0.le]
    have : (12 : ℝ) ^ (3 / 4 : ℝ) ≤ 12 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 12 by norm_num)
        (show (3 / 4 : ℝ) ≤ 1 by norm_num)
      simpa using this
    have hx34' : 0 ≤ x ^ (3 / 4 : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right this hx34'
  have hDd24 : (Dd : ℝ) ≤ 24 * x ^ (3 / 4 : ℝ) := by linarith
  have hlogDd : 1 + Real.log Dd ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos Dd with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
    · have hDpos : (0 : ℝ) < Dd := by exact_mod_cast hpos
      have hle : (Dd : ℝ) ≤ 13 * x := by
        have : x ^ (3 / 4 : ℝ) ≤ x := by
          have := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith)
            (show (3 / 4 : ℝ) ≤ 1 by norm_num)
          simpa using this
        linarith
      have : Real.log Dd ≤ Real.log (13 * x) := Real.log_le_log hDpos hle
      rw [Real.log_mul (by norm_num) hx0.ne'] at this
      have : Real.log 13 ≤ 12 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 13 by norm_num); linarith
      linarith
  have hlogDd0 : 0 ≤ 1 + Real.log Dd := by have := log_nonneg_nat Dd; linarith
  -- as potências de L
  have hpot := pot_d0 (C := C) (A := A) (A₀ := A₀) hL0
  rw [← hd₀] at hpot
  have hLd0 : 0 ≤ L ^ d₀ := Real.rpow_nonneg hL0.le _
  have hBbL : (L ^ C) ^ 2 * L ^ 3 * L ^ A ≤ L ^ d₀ := potA hL1 hpot hLA1
  have hBbL2 : (L ^ C) ^ 2 * L ^ 2 * L ^ A ≤ L ^ d₀ := le_trans (potB hL1) hBbL
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsq : Real.sqrt Pp ≤ Pp := sqrt_le_self' (by exact_mod_cast hPp1)
  have hc1 : 9338880 * k * L ^ d₀ ≤ Real.sqrt Pp := e1
  have hc2 : 98304 * L ^ d₀ * Real.exp (2 * L ^ β) ≤ x ^ (1 / 4 : ℝ) := e2
  -- as três cotas
  have hR := cota_Eraw H (K + 2) Dd hDd4
  have hK2 : (K : ℝ) + 2 ≤ 13 * x := by linarith
  have hRf := fecha_raw (x := x) (X := M * N) (Y := Y) (L := L) (Bb := L ^ C) (A := A) (K := K)
    (Dd := Dd) (Pp := Pp) hx2 hL1 hXx hY hPp1 hK2 hDd24 hlogDd hlogDd0 hT hLA
    (cond_raw1 hk1 hLd0 hBbL hc1 hsq) (by
      have h0 : 0 ≤ (L ^ C) ^ 2 * L ^ 2 * L ^ A := by
        have := Real.rpow_nonneg hL0.le A; positivity
      exact cond_raw2 hY hbig h0 hBbL2 hc2)
  have hMj := cota_Emaj H
  have hMjf := fecha_maj (X := M * N) (A := A) (A₀ := A₀) (Bb := L ^ C) hx2 hL1 hXx hY hPp1 hK12
    hlogK hlogK0 hT hLA hLA0 (cond_maj hk1 hLd0 hpot hc1 hsq)
  have hNp := cota_Enp H
  have hNpf := fecha_np (X := M * N) (A := A) (A₀ := A₀) (Bb := L ^ C) (k := k) hx2 hL1 hXx hY
    hPp1 hK12 hlogK hlogK0 hT hLA hLA0 (cond_np hpot hc1)
  have hJcard : (D.J.card : ℝ) = k := by show (J.card : ℝ) = k; exact_mod_cast hJk
  rw [hJcard] at hNp
  -- as duas hipóteses
  have hSmaj := hmaj' x hx1 J hJk hJB hJgap M N hM hN hMN1 hMN2 u₁ v₁ u₂ v₂ hbx1 hbx2 b hb j
  have hSmin := hmin' x hx2' J hJk hJB hJgap M N hM hN hMN1 hMN2 u₁ v₁ u₂ v₂ hbx1 hbx2 b hb j
  -- juntar
  have hnorm : ‖(((∑ q ∈ Finset.Icc 1 (K + 2), (∑ f ∈ Afam α x J, D.Tq f q) ^ 2 : ℝ)) : ℂ)‖
      ≤ ‖D.Smaj‖ + ‖D.SminPrim‖ + |D.Eraw (K + 2)| + ‖D.Emaj‖ + ‖D.Enp‖ := by
    rw [hdec]
    have h1 := norm_sub_le (D.Smaj + D.SminPrim + (D.Eraw (K + 2) : ℂ) - D.Emaj) D.Enp
    have h2 := norm_sub_le (D.Smaj + D.SminPrim + (D.Eraw (K + 2) : ℂ)) D.Emaj
    have h3 := norm_add_le (D.Smaj + D.SminPrim) (D.Eraw (K + 2) : ℂ)
    have h4 := norm_add_le D.Smaj D.SminPrim
    have h5 : ‖(D.Eraw (K + 2) : ℂ)‖ = |D.Eraw (K + 2)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hsum0 : (∑ q ∈ Finset.Icc 1 (K + 2), (∑ f ∈ Afam α x J, D.Tq f q) ^ 2 : ℝ)
      ≤ ‖(((∑ q ∈ Finset.Icc 1 (K + 2), (∑ f ∈ Afam α x J, D.Tq f q) ^ 2 : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  have hneg : (Real.log x) ^ (-A) = L ^ (-A) := rfl
  calc (∑ q ∈ Finset.Icc 1 (K + 2), (∑ f ∈ Afam α x J, D.Tq f q) ^ 2 : ℝ)
      ≤ ‖D.Smaj‖ + ‖D.SminPrim‖ + |D.Eraw (K + 2)| + ‖D.Emaj‖ + ‖D.Enp‖ := hsum0.trans hnorm
    _ ≤ K₁ * (M * N) * Y * L ^ (-A) + K₂ * (M * N) * Y * L ^ (-A)
        + M * N * Y * L ^ (-A) + M * N * Y * L ^ (-A) + M * N * Y * L ^ (-A) := by
        have hR' : |D.Eraw (K + 2)| ≤ M * N * Y * L ^ (-A) := hR.trans hRf
        have hMj' : ‖D.Emaj‖ ≤ M * N * Y * L ^ (-A) := hMj.trans hMjf
        have hNp' : ‖D.Enp‖ ≤ M * N * Y * L ^ (-A) := hNp.trans hNpf
        have hSmaj' : ‖D.Smaj‖ ≤ K₁ * (M * N) * Y * L ^ (-A) := hSmaj
        have hSmin' : ‖D.SminPrim‖ ≤ K₂ * (M * N) * Y * L ^ (-A) := hSmin
        exact add_le_add (add_le_add (add_le_add (add_le_add hSmaj' hSmin') hR') hMj') hNp'
    _ = (K₁ + K₂ + 3) * (M * N) * (2 : ℝ) ^ j * L ^ (-A) := by rw [hYdef]; ring

end H1Lichtman

#print axioms H1Lichtman.bilinear_de_arcos
