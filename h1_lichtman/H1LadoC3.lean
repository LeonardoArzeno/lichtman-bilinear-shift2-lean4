/-
# Os arcos maiores: a cota com ganho do lado u numa janela   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Numa janela [k₀, k₀ + n] dentro de [−T, T], cada
  classe ρ do polinômio da célula é B·M·N; `janela_BMN` dá (θY)²·∫|MN|² mais um termo com sup|M|²,
  onde entra a Proposição 8.1 (pela hipótese hMm).

DEFINIÇÕES
  cotaER K N T s = N + s·(1 + 114·2^K·N^{1 − 2^{−(K+1)}}) + 8πN(1 + log 2T)   (s real).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cotaE_le_R`     : s ≤ s' ⟹ cotaE K N T s ≤ cotaER K N T s'.
  * `cotaB_mono`     : cG ≤ cG' ⟹ cotaB … cG … ≤ cotaB … cG' ….
  * `janela_Cdc_ref` : ∫_{k₀}^{k₀+n} |Cdc c|² ≤ q⁶·[(θY)²(n + 4K(1 + log K))Lc²K(1 + log K)³
                        + (#Gc)²Mm²·3·cotaER(Kₑ, N₀, T + 1, cotaB)·N₀Lc²].

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas no enunciado; hMm (sup de |M_ρ| na janela) é onde a Proposição 8.1
    será usada.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas neste arquivo.
-/
import H1LadoC2
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

open CotaDoVazamento

/-- `cotaE` com `s` real. -/
noncomputable def cotaER (K N : ℕ) (T s : ℝ) : ℝ :=
  N + s * (1 + 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK K)) + 8 * Real.pi * N * (1 + Real.log (2 * T))

theorem cotaE_le_R {K N : ℕ} {T : ℝ} {s : ℕ} {s' : ℝ} (h : (s : ℝ) ≤ s') :
    cotaE K N T s ≤ cotaER K N T s' := by
  unfold cotaE cotaER
  have hB : 0 ≤ 1 + 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK K) := by positivity
  nlinarith

theorem cotaB_mono {r : ℕ} {θ Y T : ℝ} {M₀ cG cG' k : ℕ} (hθY : 0 < θ * Y) (hT : 0 ≤ T)
    (h : cG ≤ cG') :
    cotaB r θ Y T M₀ cG k ≤ cotaB r θ Y T M₀ cG' k := by
  unfold cotaB
  apply div_le_div_of_nonneg_right _ (pow_nonneg hθY.le _)
  have hlog : 0 ≤ Real.log ((M₀ ^ r : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hpow : (cG : ℝ) ^ r ≤ (cG' : ℝ) ^ r :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) r
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

theorem cotaB_nonneg {r : ℕ} {θ Y T : ℝ} {M₀ cG k : ℕ} (hθY : 0 < θ * Y) (hT : 0 ≤ T) :
    0 ≤ cotaB r θ Y T M₀ cG k := by
  unfold cotaB
  have hlog : 0 ≤ Real.log ((M₀ ^ r : ℕ) : ℝ) := Real.log_natCast_nonneg _
  apply div_nonneg _ (pow_nonneg hθY.le _)
  positivity

theorem cotaER_nonneg {K N : ℕ} {T s : ℝ} (hT : 1 ≤ T) (hs : 0 ≤ s) : 0 ≤ cotaER K N T s := by
  unfold cotaER
  have : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  positivity

theorem cotaER_mono {K N : ℕ} {T s s' : ℝ} (h : s ≤ s') : cotaER K N T s ≤ cotaER K N T s' := by
  unfold cotaER
  have hB : 0 ≤ 1 + 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK K) := by positivity
  nlinarith

/-- **A cota com ganho do lado u numa janela.** -/
theorem janela_Cdc_ref (D : Dados) (hx : 1 ≤ D.x) (hJ1 : ∀ j ∈ D.J, 1 ≤ j) {Lc : ℝ}
    (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1) (hb : ∀ n, |D.b n| ≤ Lc)
    {ε β M N : ℝ} {j₀ : ℤ} {q : ℕ} [NeZero q] (c : ℕ × ℕ × ℕ)
    {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Icc 1 K)
    {M₀ : ℕ} (hM0 : 1 ≤ M₀) (hMG : ∀ g ∈ D.Gc ε c, aProd g ≤ M₀) {r : ℕ} (hr : 1 ≤ r)
    {θl : ℝ} (hθY : 0 < θl * D.Y) {N₀ : ℕ} (hAn : D.Anc ε N c ⊆ Ioc N₀ (2 * N₀))
    {Ke : ℕ} (hKe : 2 ≤ Ke) (hN₀ : 64 ≤ N₀) {T : ℝ} (hT : 1 ≤ T) (hTK : 2 * (T + 1) ≤ supK Ke N₀)
    (k₀ : ℤ) (n : ℕ) (hk₀ : |(k₀ : ℝ)| ≤ T) (hk₁ : |((k₀ : ℝ) + n)| ≤ T) {Mm : ℝ}
    (hMm : ∀ ρ₂ : ZMod q, ∀ t ∈ Set.Icc (k₀ : ℝ) (k₀ + n),
      ‖dpol (coefRes q (fun m => ((nuZ (zz D.ζ D.x) m : ℝ) : ℂ)) ρ₂) (D.Amc ε M c) t‖ ≤ Mm) :
    ∫ t in (k₀ : ℝ)..(k₀ + n), ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
      ≤ (q : ℝ) ^ 3 * ((q : ℝ) ^ 3 * ((θl * D.Y) ^ 2 * (((n : ℝ) + 4 * (K : ℝ) * (1 + Real.log K)) *
          (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))) +
        ((D.Gc ε c).card : ℝ) ^ 2 * Mm ^ 2 *
          (3 * cotaER Ke N₀ (T + 1) (cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card) *
            ((N₀ : ℝ) * Lc ^ 2)))) := by
  have hL : 0 ≤ Lc := le_trans (abs_nonneg _) (hb 0)
  have hMm0 : 0 ≤ Mm := le_trans (norm_nonneg _) (hMm 0 (k₀ : ℝ) ⟨le_refl _, by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith⟩)
  set ν : ℕ → ℂ := fun m => ((nuZ (zz D.ζ D.x) m : ℝ) : ℂ) with hν
  set bb : ℕ → ℂ := fun n => ((D.b n : ℝ) : ℂ) with hbb
  have hG1 : ∀ g ∈ D.Gc ε c, 1 ≤ aProd g := fun g hg =>
    aProd_pos (Gs_sub D (filter_subset _ _ hg))
  have hGA : ∀ g ∈ D.Gc ε c, g ∈ Afam D.α D.x D.J := fun g hg => Gs_sub D (filter_subset _ _ hg)
  have hAm1 : ∀ m ∈ D.Amc ε M c, 1 ≤ m := by
    intro m hm; have := (mem_filter.mp hm).1; rw [mem_Ioc] at this; omega
  have hAn1 : ∀ n ∈ D.Anc ε N c, 1 ≤ n := by
    intro n hn; have := (mem_filter.mp hn).1; rw [mem_Ioc] at this; omega
  have hkn : (k₀ : ℝ) ≤ k₀ + n := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hpt : ∀ t, ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
      ≤ ‖Cd q (Psi q j₀) (D.Gc ε c) (D.Amc ε M c) (D.Anc ε N c) ν bb t‖ ^ 2 := by
    intro t
    rw [Cdc_eq_Cd, norm_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc ‖D.kc ε β c‖ * ‖Cd q (Psi q j₀) (D.Gc ε c) (D.Amc ε M c) (D.Anc ε N c) ν bb t‖
        ≤ 1 * ‖Cd q (Psi q j₀) (D.Gc ε c) (D.Amc ε M c) (D.Anc ε N c) ν bb t‖ :=
          mul_le_mul_of_nonneg_right (norm_kc_le D hη0 hη1 ε β c) (norm_nonneg _)
      _ = _ := one_mul _
  have hCd_c : Continuous (fun t => ‖Cd q (Psi q j₀) (D.Gc ε c) (D.Amc ε M c) (D.Anc ε N c) ν bb t‖ ^ 2) := by
    refine Continuous.pow (Continuous.norm ?_) 2
    unfold Cd
    exact continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun m _ =>
      continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_en _)
  have h1 : ∫ t in (k₀ : ℝ)..(k₀ + n), ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
      ≤ ∫ t in (k₀ : ℝ)..(k₀ + n), ‖Cd q (Psi q j₀) (D.Gc ε c) (D.Amc ε M c) (D.Anc ε N c) ν bb t‖ ^ 2 :=
    intervalIntegral.integral_mono_on hkn
      (((cont_Cdc D ε β M N j₀ q c).norm.pow 2).intervalIntegrable _ _)
      (hCd_c.intervalIntegrable _ _) (fun t _ => hpt t)
  have h2 := Cd_janela q (Psi q j₀) (norm_Psi_le q j₀) (D.Gc ε c) (D.Amc ε M c) (D.Anc ε N c) ν bb
    hG1 hAm1 hAn1 hkn
  refine h1.trans (h2.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hprod : prodSet (D.Amc ε M c) (D.Anc ε N c) ⊆ Icc 1 K := by
    intro k hk
    unfold prodSet at hk
    rw [mem_image] at hk
    obtain ⟨⟨m, n⟩, hmn, rfl⟩ := hk
    rw [mem_product] at hmn
    apply hK (m, n)
    unfold Dados.caixa
    rw [mem_product]
    exact ⟨(mem_filter.mp hmn.1).1, (mem_filter.mp hmn.2).1⟩
  have hcardAn : ((D.Anc ε N c).card : ℝ) ≤ N₀ := by
    have := card_le_card hAn
    rw [Nat.card_Ioc, show 2 * N₀ - N₀ = N₀ by omega] at this
    exact_mod_cast this
  have hclasse : ∀ ρ : ZMod q × ZMod q × ZMod q,
      ∫ t in (k₀ : ℝ)..(k₀ + n), ‖bpol (Gres q (D.Gc ε c) ρ.1) t *
        dpol (coefRes q ν ρ.2.1) (D.Amc ε M c) t * dpol (coefRes q bb ρ.2.2) (D.Anc ε N c) t‖ ^ 2
      ≤ (θl * D.Y) ^ 2 * (((n : ℝ) + 4 * (K : ℝ) * (1 + Real.log K)) *
          (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))) +
        ((D.Gc ε c).card : ℝ) ^ 2 * Mm ^ 2 *
          (3 * cotaER Ke N₀ (T + 1) (cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card) *
            ((N₀ : ℝ) * Lc ^ 2)) := by
    intro ρ
    obtain ⟨s, hs, hint⟩ := janela_BMN hx hJ1 (G := Gres q (D.Gc ε c) ρ.1)
      (fun g hg => hGA g (Gres_sub q _ _ hg)) hM0 (fun g hg => hMG g (Gres_sub q _ _ hg)) hr hθY
      (coefRes q ν ρ.2.1) (D.Amc ε M c) (coefRes q bb ρ.2.2) hAn hKe hN₀ hT hTK k₀ n hk₀ hk₁
      (hMm ρ.2.1)
    refine hint.trans (add_le_add ?_ ?_)
    · -- valor médio
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hMV := valor_medio_MN (coefRes q ν ρ.2.1) (coefRes q bb ρ.2.2) hAm1 hAn1
        (A := 1) (B := Lc) zero_le_one hL
        (fun m _ => norm_coefRes_le q ν ρ.2.1 zero_le_one
          (fun m => by rw [hν]; simp only; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_nuZ_le _ _) m)
        (fun n _ => norm_coefRes_le q bb ρ.2.2 hL
          (fun n => by rw [hbb]; simp only; rw [Complex.norm_real, Real.norm_eq_abs]; exact hb n) n)
        hK1 hprod (T := (n : ℝ) / 2) (by positivity) ((k₀ : ℝ) + (n : ℝ) / 2)
      rw [show (k₀ : ℝ) + (n : ℝ) / 2 - (n : ℝ) / 2 = k₀ by ring,
        show (k₀ : ℝ) + (n : ℝ) / 2 + (n : ℝ) / 2 = k₀ + n by ring] at hMV
      refine hMV.trans (le_of_eq ?_)
      ring
    · -- o termo de grandes valores
      have hGres : ((Gres q (D.Gc ε c) ρ.1).card : ℝ) ≤ (D.Gc ε c).card := by
        exact_mod_cast card_le_card (Gres_sub q _ _)
      have hs' : (s : ℝ) ≤ cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card :=
        hs.trans (cotaB_mono hθY (by linarith) (card_le_card (Gres_sub q _ _)))
      have hE : cotaE Ke N₀ (T + 1) s ≤ cotaER Ke N₀ (T + 1) (cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card) :=
        cotaE_le_R hs'
      have hβ : ∑ m ∈ D.Anc ε N c, ‖coefRes q bb ρ.2.2 m‖ ^ 2 ≤ (N₀ : ℝ) * Lc ^ 2 := by
        calc ∑ m ∈ D.Anc ε N c, ‖coefRes q bb ρ.2.2 m‖ ^ 2 ≤ ∑ _m ∈ D.Anc ε N c, Lc ^ 2 := by
              refine sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              exact norm_coefRes_le q bb ρ.2.2 hL
                (fun n => by rw [hbb]; simp only; rw [Complex.norm_real, Real.norm_eq_abs]; exact hb n) m
          _ = ((D.Anc ε N c).card : ℝ) * Lc ^ 2 := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (N₀ : ℝ) * Lc ^ 2 := mul_le_mul_of_nonneg_right hcardAn (sq_nonneg _)
      have hE0 : 0 ≤ cotaE Ke N₀ (T + 1) s := by
        unfold cotaE
        have : 0 ≤ Real.log (2 * (T + 1)) := Real.log_nonneg (by linarith)
        positivity
      have hβ0 : 0 ≤ ∑ m ∈ D.Anc ε N c, ‖coefRes q bb ρ.2.2 m‖ ^ 2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      have hER0 : 0 ≤ cotaER Ke N₀ (T + 1) (cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card) :=
        cotaER_nonneg (by linarith) (cotaB_nonneg hθY (by linarith))
      gcongr
  calc ∑ ρ : ZMod q × ZMod q × ZMod q,
        ∫ t in (k₀ : ℝ)..(k₀ + n), ‖bpol (Gres q (D.Gc ε c) ρ.1) t *
          dpol (coefRes q ν ρ.2.1) (D.Amc ε M c) t * dpol (coefRes q bb ρ.2.2) (D.Anc ε N c) t‖ ^ 2
      ≤ ∑ _ρ : ZMod q × ZMod q × ZMod q, ((θl * D.Y) ^ 2 * (((n : ℝ) + 4 * (K : ℝ) * (1 + Real.log K)) *
          (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))) +
        ((D.Gc ε c).card : ℝ) ^ 2 * Mm ^ 2 *
          (3 * cotaER Ke N₀ (T + 1) (cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card) *
            ((N₀ : ℝ) * Lc ^ 2))) := sum_le_sum fun ρ _ => hclasse ρ
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_prod, ZMod.card]
        push_cast; ring

end H1Lichtman

#print axioms H1Lichtman.cotaB_mono
#print axioms H1Lichtman.janela_Cdc_ref
