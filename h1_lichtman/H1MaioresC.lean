/-
# Os arcos maiores: a cota de Iθ com as hipóteses de cada célula verificadas   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo verifica, célula a célula, as hipóteses de
  `hVC_ok` e junta `arco_total` com as contas de `H1MaioresB`.

DEFINIÇÕES
  Kth Lη Lψ K81 = 311296(4Lη + 1872Lψ + 7520π) + 32·Cpsi·(24(256 + 98304K81²) + 16·3584 + 40·3584).
  Rr α x        = ⌊8(log x)^{1−α}⌋ + 1   (o expoente r da potência B^r).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `card_chaves_le` : #células ≤ 64ε⁻³   (0 < ε ≤ 1).
  * `hVC_celula`     : a hipótese hVC de `arco_total` para uma célula, a partir de cotas globais.
  * `Mm_celula`      : a cota de M_ρ numa célula a partir de uma cota do tipo Proposição 8.1 por classes.
  * `Y_faixa`        : Gs ≠ ∅ ⟹ exp((log x)^α) < 4Y e Y ≤ exp(2(log x)^β).
  * `cotaB_celula`   : 4 ≤ Y, 2T + 3 ≤ Y^R e log((4Y)^R) ≤ 36L², com R ≥ 8L^{1−α}.
  * `cotaER_le`      : s·115·2^K ≤ N₀^g ⟹ cotaER ≤ 256·N·L.
  * `hER_celula`     : a hipótese hER de `hVC_ok` em cada célula.
  * `cota_Iθ`        : ‖Iθ θ‖ ≤ Kth·S·(MN·Y²) sob os orçamentos B1–B5 e as cotas globais.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * a cota por classes usada em `Mm_celula` é a forma de `prop81_classe` (H1Prop81), que vem da
    hipótese `Prop81` (Proposição 8.1 de Lichtman).
-/
import H1MaioresB
import H1Final
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

open CotaDoVazamento

/-- A constante final da cota de Iθ. -/
noncomputable def Kth (Lη Lψ K81 : ℝ) : ℝ :=
  311296 * (4 * Lη + 1872 * Lψ + 7520 * Real.pi) +
    32 * Cpsi * (24 * (256 + 98304 * K81 ^ 2) + 16 * 3584 + 40 * 3584)

theorem Kth_nonneg {Lη Lψ K81 : ℝ} (hLη : 0 ≤ Lη) (hLψ : 0 ≤ Lψ) : 0 ≤ Kth Lη Lψ K81 := by
  unfold Kth
  have hpi := Real.pi_pos
  have a : 0 ≤ 311296 * (4 * Lη + 1872 * Lψ + 7520 * Real.pi) := by linarith
  have b : 0 ≤ 32 * Cpsi * (24 * (256 + 98304 * K81 ^ 2) + 16 * 3584 + 40 * 3584) :=
    mul_nonneg (mul_nonneg (by norm_num) Cpsi_nonneg) (by positivity)
  exact add_nonneg a b

/-- O expoente r da potência de B. -/
noncomputable def Rr (α x : ℝ) : ℕ := ⌊8 * (Real.log x) ^ (1 - α)⌋₊ + 1

theorem Rr_props {α x : ℝ} (h : 0 ≤ 8 * (Real.log x) ^ (1 - α)) :
    1 ≤ Rr α x ∧ 8 * (Real.log x) ^ (1 - α) ≤ (Rr α x : ℝ) ∧
      (Rr α x : ℝ) ≤ 8 * (Real.log x) ^ (1 - α) + 1 := by
  unfold Rr
  refine ⟨by omega, ?_, ?_⟩
  · push_cast; linarith [Nat.lt_floor_add_one (8 * (Real.log x) ^ (1 - α))]
  · push_cast; linarith [Nat.floor_le h]

theorem exp3_ge : (16 : ℝ) ≤ Real.exp 3 := by
  have h : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have := pow_le_pow_left₀ (by norm_num) h 3
  have e2 : ((2.7 : ℝ)) ^ 3 = 19.683 := by norm_num
  linarith

theorem log4_le : Real.log 4 ≤ 3 / 2 := by
  have h := Real.log_two_lt_d9
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [e]; linarith

theorem card_chaves_le (D : Dados) {ε M N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hY : 0 < D.Y)
    (hM : 0 < M) (hN : 0 < N) (hbm : ∀ m ∈ Ioc D.u₁ D.v₁, M < m ∧ (m : ℝ) ≤ 2 * M)
    (hbn : ∀ n ∈ Ioc D.u₂ D.v₂, N < n ∧ (n : ℝ) ≤ 2 * N) :
    (((D.Gs ×ˢ D.caixa).image (D.chave ε M N)).card : ℝ) ≤ 64 * ε⁻¹ ^ 3 := by
  have h := card_chaves D hε hY hM hN hbm hbn
  have hl4 : Real.log 4 ≤ 3 := by linarith [log4_le]
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have c4 := cel_le hε hε1 (by norm_num : (1 : ℝ) ≤ 4)
  have c2 := cel_le hε hε1 (by norm_num : (1 : ℝ) ≤ 2)
  have hi : 0 < ε⁻¹ := inv_pos.mpr hε
  have he : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have a4 : ((cel ε 4 + 1 : ℕ) : ℝ) ≤ 7 * ε⁻¹ := by
    push_cast
    have : 2 * Real.log 4 / ε ≤ 6 * ε⁻¹ := by rw [div_eq_mul_inv]; nlinarith
    linarith
  have a2 : ((cel ε 2 + 1 : ℕ) : ℝ) ≤ 3 * ε⁻¹ := by
    push_cast
    have : 2 * Real.log 2 / ε ≤ 2 * ε⁻¹ := by rw [div_eq_mul_inv]; nlinarith
    linarith
  calc (((D.Gs ×ˢ D.caixa).image (D.chave ε M N)).card : ℝ)
      ≤ ((cel ε 4 + 1 : ℕ) : ℝ) * (((cel ε 2 + 1 : ℕ) : ℝ) * ((cel ε 2 + 1 : ℕ) : ℝ)) := h
    _ ≤ (7 * ε⁻¹) * ((3 * ε⁻¹) * (3 * ε⁻¹)) :=
        mul_le_mul a4 (mul_le_mul a2 a2 (Nat.cast_nonneg _) (by linarith)) (by positivity)
          (by linarith)
    _ = 63 * ε⁻¹ ^ 3 := by ring
    _ ≤ 64 * ε⁻¹ ^ 3 := by linarith [pow_nonneg hi.le 3]

/-- **hVC numa célula**, a partir das cotas globais. -/
theorem hVC_celula (D : Dados) (hx : 1 ≤ D.x) (hJ1 : ∀ j ∈ D.J, 1 ≤ j) {Lc : ℝ}
    (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1) (hb : ∀ n, |D.b n| ≤ Lc)
    {ε β M N : ℝ} {j₀ : ℤ} {q : ℕ} [NeZero q] {Kc : ℕ} (hK1 : 1 ≤ Kc)
    (hK : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Icc 1 Kc)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hY : 0 < D.Y) (hM : 0 < M) (hN : 130 ≤ N)
    (hbm : ∀ m ∈ Ioc D.u₁ D.v₁, M < m ∧ (m : ℝ) ≤ 2 * M)
    (hbn : ∀ n ∈ Ioc D.u₂ D.v₂, N < n ∧ (n : ℝ) ≤ 2 * N)
    {R : ℕ} (hR : 1 ≤ R) {θl : ℝ} (hθl : 0 < θl) {Ke : ℕ} (hKe : 2 ≤ Ke) {T : ℝ} (hT : 1 ≤ T)
    (hTK : ∀ N₀ : ℕ, N / 2 ≤ (N₀ : ℝ) → 2 * (T + 1) ≤ supK Ke N₀)
    {J₀ : ℕ} {LA : ℝ} (hβY : |β| * D.Y ≤ 2 * LA)
    (hjan : 2 * Real.pi * (16 * (M * N)) * ((J₀ : ℝ) + 1 + 2 * LA) + 2 * Real.pi * (16 * (M * N)) + 3
      ≤ T)
    {Mm ER : ℝ} {c : ℕ × ℕ × ℕ} (hc : c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N))
    (hMm : ∀ ρ₂ : ZMod q, ∀ t : ℝ, |t| ≤ T →
      ‖dpol (coefRes q (fun m => ((nuZ (zz D.ζ D.x) m : ℝ) : ℂ)) ρ₂) (D.Amc ε M c) t‖ ≤ Mm)
    (hER : ∀ N₀ : ℕ, N / 2 ≤ (N₀ : ℝ) → (N₀ : ℝ) ≤ 2 * N →
      cotaER Ke N₀ (T + 1) (cotaB R θl D.Y T ⌊4 * D.Y⌋₊ (D.Gc ε c).card D.J.card) ≤ ER)
    (j : ℤ) (hj : j.natAbs ≤ J₀) :
    ∫ t in (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + 1 + β * D.Y))..
          (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + β * D.Y)),
        ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
      ≤ 2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N)) * ((q : ℝ) ^ 6 * ((θl * D.Y) ^ 2 *
          ((1 + (2 + 4 * (Kc : ℝ) * (1 + Real.log Kc)) / (2 * Real.pi * (M * N))) *
            (Lc ^ 2 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3))) +
        (D.Gs.card : ℝ) ^ 2 * Mm ^ 2 * (3 * ER * (2 * N * Lc ^ 2)) / (2 * Real.pi * (M * N)))) := by
  have hpi := Real.pi_pos
  have hN0 : 0 < N := by linarith
  have hX : 0 < M * N := mul_pos hM hN0
  obtain ⟨w16, -, w2⟩ := chave_props D hε hε1 hY hM hN0 hbm hbn hc
  have hp1 : (1 : ℝ) ≤ (1 + ε) ^ (c.1 + c.2.1 + c.2.2) := one_le_pow₀ (by linarith)
  have haX : M * N ≤ (1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N) := by nlinarith
  have ha16 : (1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N) ≤ 16 * (M * N) := by nlinarith
  -- um ponto de Gs
  have hc' := hc
  rw [mem_image] at hc'
  obtain ⟨⟨g, P⟩, hgP, -⟩ := hc'
  have hg : g ∈ D.Gs := (mem_product.mp hgP).1
  have hgY := ((mem_Gs D).mp hg).2
  have hag1 : (1 : ℝ) ≤ aProd g := by
    have := aProd_pos ((mem_Gs D).mp hg).1; exact_mod_cast this
  have hM0 : 1 ≤ ⌊4 * D.Y⌋₊ := Nat.le_floor (by push_cast; linarith [hgY.2])
  have hMG : ∀ g' ∈ D.Gc ε c, aProd g' ≤ ⌊4 * D.Y⌋₊ := by
    intro g' hg'
    exact Nat.le_floor ((mem_Gs D).mp (mem_filter.mp hg').1).2.2
  -- N₀
  obtain ⟨hAn, hN₀ge⟩ := Anc_diadico D hε hε1 (by linarith : (3 : ℝ) ≤ N) hbn c
  obtain ⟨N₀, hN₀eq⟩ : ∃ N₀ : ℕ, N₀ = ⌈N * (1 + ε) ^ c.2.2⌉₊ - 1 := ⟨_, rfl⟩
  rw [← hN₀eq] at hAn hN₀ge
  have hy0 : 0 < N * (1 + ε) ^ c.2.2 := mul_pos hN0 (pow_pos (by linarith) _)
  have hc1 : 1 ≤ ⌈N * (1 + ε) ^ c.2.2⌉₊ := Nat.ceil_pos.mpr hy0
  have hN₀2 : (N₀ : ℝ) ≤ 2 * N := by
    have h1 : N₀ + 1 = ⌈N * (1 + ε) ^ c.2.2⌉₊ := by omega
    have h2 := Nat.ceil_lt_add_one hy0.le
    have h3 : ((N₀ + 1 : ℕ) : ℝ) < N * (1 + ε) ^ c.2.2 + 1 := by rw [h1]; exact h2
    push_cast at h3
    nlinarith [mul_le_mul_of_nonneg_left w2 hN0.le]
  have hN₀64 : 64 ≤ N₀ := by
    have : (64 : ℝ) ≤ N₀ := by linarith
    exact_mod_cast this
  have hN₀half : N / 2 ≤ (N₀ : ℝ) := by linarith
  -- a janela
  have h2pa : 0 < 2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N)) :=
    mul_pos (by positivity) (lt_of_lt_of_le hX haX)
  have hjan' : |(-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) *
        ((j : ℝ) + 1 + β * D.Y))| + 2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N)) + 3
      ≤ T := by
    have hjR : |(j : ℝ)| ≤ J₀ := by
      have h := (Nat.cast_le (α := ℝ)).mpr hj
      rwa [Nat.cast_natAbs, Int.cast_abs] at h
    have hβ' : |β * D.Y| ≤ 2 * LA := by rw [abs_mul, abs_of_pos hY]; exact hβY
    have hs : |(j : ℝ) + 1 + β * D.Y| ≤ (J₀ : ℝ) + 1 + 2 * LA := by
      have t1 := abs_add_le ((j : ℝ) + 1) (β * D.Y)
      have t2 := abs_add_le (j : ℝ) 1
      rw [abs_one] at t2
      linarith
    have hLA0 : 0 ≤ (J₀ : ℝ) + 1 + 2 * LA := by
      have := abs_nonneg ((j : ℝ) + 1 + β * D.Y); linarith
    rw [abs_mul, abs_neg, abs_of_pos h2pa]
    have e1 := mul_le_mul_of_nonneg_left hs h2pa.le
    have e2 : 2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N)) * ((J₀ : ℝ) + 1 + 2 * LA)
        ≤ 2 * Real.pi * (16 * (M * N)) * ((J₀ : ℝ) + 1 + 2 * LA) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha16 (by positivity)) hLA0
    have e3 : 2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))
        ≤ 2 * Real.pi * (16 * (M * N)) := mul_le_mul_of_nonneg_left ha16 (by positivity)
    linarith
  exact hVC_ok D hx hJ1 hη0 hη1 hb c hK1 hK hM0 hMG hR (mul_pos hθl hY) hAn hN₀2 hKe hN₀64 hT
    (hTK N₀ hN₀half) hX haX (j : ℝ) (β * D.Y) hjan' hMm (hER N₀ hN₀half hN₀2)

/-- **A cota de M_ρ numa célula**, a partir da cota por classes. -/
theorem Mm_celula (D : Dados) {ε M N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hY : 0 < D.Y)
    (hM1 : 1 ≤ M) (hN : 0 < N) (hbm : ∀ m ∈ Ioc D.u₁ D.v₁, M < m ∧ (m : ℝ) ≤ 2 * M)
    (hbn : ∀ n ∈ Ioc D.u₂ D.v₂, N < n ∧ (n : ℝ) ≤ 2 * N) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N)) {q : ℕ} {T K81 LA' δ : ℝ}
    (hK81 : 0 ≤ K81) (hLA' : 0 ≤ LA') (hxM : D.x ^ δ ≤ M) (h2M : 2 * M ≤ 3 * D.x)
    (H81 : ∀ D' : ℝ, D.x ^ δ ≤ D' → D' ≤ 3 * D.x → ∀ u v : ℕ,
      (∀ d ∈ Ioc u v, D' ≤ d ∧ (d : ℝ) ≤ 2 * D') → ∀ ρ : ZMod q, ∀ t : ℝ, |t| ≤ T →
        ‖∑ d ∈ Ioc u v, (if ((d : ℕ) : ZMod q) = ρ then (1 : ℂ) else 0) *
            ((nuZ (zz D.ζ D.x) d : ℝ) : ℂ) * en d t‖ ≤ K81 * D' * LA') :
    ∀ ρ₂ : ZMod q, ∀ t : ℝ, |t| ≤ T →
      ‖dpol (coefRes q (fun m => ((nuZ (zz D.ζ D.x) m : ℝ) : ℂ)) ρ₂) (D.Amc ε M c) t‖
        ≤ K81 * (2 * M) * LA' := by
  intro ρ₂ t ht
  have hM : 0 < M := by linarith
  obtain ⟨-, w2, -⟩ := chave_props D hε hε1 hY hM hN hbm hbn hc
  obtain ⟨u', v', hA, hI⟩ := Amc_Ioc D hε (by linarith) hM1 hbm c
  rw [hA, dpol_coefRes_eq]
  have hp1 : (1 : ℝ) ≤ (1 + ε) ^ c.2.1 := one_le_pow₀ (by linarith)
  have hD1 : D.x ^ δ ≤ M * (1 + ε) ^ c.2.1 := by nlinarith
  have hD2 : M * (1 + ε) ^ c.2.1 ≤ 3 * D.x := by nlinarith
  have h := H81 (M * (1 + ε) ^ c.2.1) hD1 hD2 u' v' hI ρ₂ t ht
  refine h.trans ?_
  have h2 : M * (1 + ε) ^ c.2.1 ≤ 2 * M := by nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK81) hLA'

/-- A faixa de Y quando Gs não é vazio. -/
theorem Y_faixa (D : Dados) {β : ℝ} (hx : Real.exp 1 ≤ D.x) (hJ : D.J ⊆ Icc 1 (nB D.α β D.x))
    (hJne : D.J.Nonempty) {g : D.J → ℕ} (hg : g ∈ D.Gs) :
    Real.exp ((Real.log D.x) ^ D.α) < 4 * D.Y ∧ D.Y ≤ Real.exp (2 * (Real.log D.x) ^ β) := by
  obtain ⟨hgA, hY1, hY4⟩ := (mem_Gs D).mp hg
  have hJ1 : ∀ j ∈ D.J, 1 ≤ j := fun j hj => (mem_Icc.mp (hJ hj)).1
  have hx1 : 1 ≤ D.x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx
  have hL : 0 ≤ Real.log D.x := Real.log_nonneg hx1
  have h1 := aProd_gt_exp hJ1 hJne hL hgA
  have h2 := aProd_le_exp hx hJ hgA
  exact ⟨by linarith, by linarith⟩

/-- Os tamanhos usados em `cotaB_explicita`. -/
theorem cotaB_celula {Y L α β T : ℝ} {R : ℕ} (hL : 1 ≤ L) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ1 : β ≤ 1) (hLα : 3 ≤ L ^ α) (hYlo : Real.exp (L ^ α) < 4 * Y)
    (hYhi : Y ≤ Real.exp (2 * L ^ β)) (hR1 : 8 * L ^ (1 - α) ≤ R)
    (hR2 : (R : ℝ) ≤ 8 * L ^ (1 - α) + 1) (hT : 2 * T + 3 ≤ Real.exp (4 * L)) :
    4 ≤ Y ∧ 2 * T + 3 ≤ Y ^ R ∧ Real.log ((4 * Y) ^ R) ≤ 36 * L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have h16 : (16 : ℝ) ≤ Real.exp (L ^ α) := le_trans exp3_ge (Real.exp_le_exp.mpr hLα)
  have hY4 : 4 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hl4 := log4_le
  have hl40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hLa0 : 0 ≤ L ^ α := Real.rpow_nonneg hL0.le α
  have hlogY1 : L ^ α / 2 ≤ Real.log Y := by
    have h1 : L ^ α < Real.log (4 * Y) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]; exact hYlo
    rw [Real.log_mul (by norm_num) hY0.ne'] at h1
    linarith
  have hlogY2 : Real.log Y ≤ 2 * L ^ β := by
    rw [Real.log_le_iff_le_exp hY0]; exact hYhi
  have hprod : L ^ (1 - α) * L ^ α = L := by
    rw [← Real.rpow_add hL0]; simp
  have hs0 : 0 ≤ L ^ (1 - α) := Real.rpow_nonneg hL0.le _
  have hsL : L ^ (1 - α) ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le hL (show 1 - α ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have hβL : L ^ β ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le hL hβ1
    rwa [Real.rpow_one] at this
  refine ⟨hY4, ?_, ?_⟩
  · have hRlog : 4 * L ≤ (R : ℝ) * Real.log Y := by
      have h := mul_le_mul hR1 hlogY1 (div_nonneg hLa0 (by norm_num)) (Nat.cast_nonneg _)
      have e : 8 * L ^ (1 - α) * (L ^ α / 2) = 4 * L := by
        rw [show 8 * L ^ (1 - α) * (L ^ α / 2) = 4 * (L ^ (1 - α) * L ^ α) by ring, hprod]
      linarith
    calc 2 * T + 3 ≤ Real.exp (4 * L) := hT
      _ ≤ Real.exp ((R : ℝ) * Real.log Y) := Real.exp_le_exp.mpr hRlog
      _ = Y ^ R := by rw [← Real.log_pow, Real.exp_log (pow_pos hY0 R)]
  · rw [Real.log_pow, Real.log_mul (by norm_num) hY0.ne']
    have h9 : (R : ℝ) ≤ 9 * L := by linarith
    have hlo : Real.log 4 + Real.log Y ≤ 2 + 2 * L := by linarith
    have hlo0 : 0 ≤ Real.log 4 + Real.log Y := by linarith
    calc (R : ℝ) * (Real.log 4 + Real.log Y) ≤ (9 * L) * (2 + 2 * L) :=
          mul_le_mul h9 hlo hlo0 (by linarith)
      _ ≤ 36 * L ^ 2 := by nlinarith

/-- **cotaER ≤ 256·N·L** quando a contagem s é pequena diante de N₀^g. -/
theorem cotaER_le {Ke N₀ : ℕ} {T s N L : ℝ} (hN₀ : 1 ≤ N₀) (hs : 0 ≤ s)
    (hsN : s * 115 * 2 ^ Ke ≤ (N₀ : ℝ) ^ ganhoK Ke) (hlog : Real.log (2 * T) ≤ 4 * L)
    (hL : 1 ≤ L) (hN₀2 : (N₀ : ℝ) ≤ 2 * N) : cotaER Ke N₀ T s ≤ 256 * N * L := by
  unfold cotaER
  have hN0 : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  have hg0 : 0 < ganhoK Ke := by unfold ganhoK; positivity
  have hg1 : ganhoK Ke ≤ 1 := by
    unfold ganhoK; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hpow1 : 1 ≤ (N₀ : ℝ) ^ (1 - ganhoK Ke) := Real.one_le_rpow hN0 (by linarith)
  have hprod : (N₀ : ℝ) ^ ganhoK Ke * (N₀ : ℝ) ^ (1 - ganhoK Ke) = N₀ := by
    rw [← Real.rpow_add (by linarith)]; simp
  have h2K : (1 : ℝ) ≤ 2 ^ Ke := one_le_pow₀ (by norm_num)
  have a1 : s * (1 + 114 * (2 : ℝ) ^ Ke * (N₀ : ℝ) ^ (1 - ganhoK Ke))
      ≤ s * 115 * 2 ^ Ke * (N₀ : ℝ) ^ (1 - ganhoK Ke) := by
    have h : 1 + 114 * (2 : ℝ) ^ Ke * (N₀ : ℝ) ^ (1 - ganhoK Ke)
        ≤ 115 * 2 ^ Ke * (N₀ : ℝ) ^ (1 - ganhoK Ke) := by nlinarith
    have := mul_le_mul_of_nonneg_left h hs
    linarith
  have a2 : s * 115 * 2 ^ Ke * (N₀ : ℝ) ^ (1 - ganhoK Ke) ≤ N₀ := by
    calc s * 115 * 2 ^ Ke * (N₀ : ℝ) ^ (1 - ganhoK Ke)
        ≤ (N₀ : ℝ) ^ ganhoK Ke * (N₀ : ℝ) ^ (1 - ganhoK Ke) :=
          mul_le_mul_of_nonneg_right hsN (by linarith)
      _ = N₀ := hprod
  have b1 : 8 * Real.pi * N₀ * (1 + Real.log (2 * T)) ≤ 8 * Real.pi * N₀ * (5 * L) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have b2 : 8 * Real.pi * N₀ * (5 * L) ≤ 126 * L * N₀ := by
    nlinarith [Real.pi_lt_d2, mul_pos (by linarith : (0 : ℝ) < L) (by linarith : (0 : ℝ) < N₀)]
  have c1 : (N₀ : ℝ) ≤ L * N₀ := by nlinarith
  have c2 : L * (N₀ : ℝ) ≤ L * (2 * N) := mul_le_mul_of_nonneg_left hN₀2 (by linarith)
  nlinarith

/-- **hER em cada célula.** -/
theorem hER_celula (D : Dados) {β δ Q : ℝ} {k Ke : ℕ} (hα0 : 0 ≤ D.α) (hα1 : D.α ≤ 1)
    (hβ1 : β ≤ 1) (hQ : 0 ≤ Q) (hx : Real.exp 1 ≤ D.x) (hJ : D.J ⊆ Icc 1 (nB D.α β D.x))
    (hJk : D.J.card = k) (hk : 1 ≤ k) (hLα : 3 ≤ (Real.log D.x) ^ D.α) (hY : 0 < D.Y)
    (hx4 : 2 * D.x ^ 3 + 3 ≤ Real.exp (4 * Real.log D.x))
    (hlogT : Real.log (2 * (D.x ^ 3 + 1)) ≤ 4 * Real.log D.x)
    (hcotab : 30 * (1 + (36 * (Real.log D.x) ^ 2) ^ 2) * (1 + 36 * (Real.log D.x) ^ 2) *
        (16 : ℝ) ^ (Rr D.α D.x) * ((Rr D.α D.x : ℕ) : ℝ) ^ (Rr D.α D.x * k) /
        ((Real.log D.x) ^ (-(4 * Q))) ^ (2 * Rr D.α D.x) * 115 * 2 ^ Ke
      ≤ (D.x ^ δ / 2) ^ ganhoK Ke)
    {ε M N : ℝ} (hxN : D.x ^ δ ≤ N) (hxδ : 2 ≤ D.x ^ δ) :
    ∀ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N), ∀ N₀ : ℕ, N / 2 ≤ (N₀ : ℝ) → (N₀ : ℝ) ≤ 2 * N →
      cotaER Ke N₀ (D.x ^ 3 + 1) (cotaB (Rr D.α D.x) ((Real.log D.x) ^ (-(4 * Q))) D.Y (D.x ^ 3)
        ⌊4 * D.Y⌋₊ (D.Gc ε c).card D.J.card) ≤ 256 * N * Real.log D.x := by
  intro c hc N₀ hN₀ hN₀2
  rw [hJk]
  have hc' := hc
  rw [mem_image] at hc'
  obtain ⟨⟨g, P⟩, hgP, -⟩ := hc'
  have hg : g ∈ D.Gs := (mem_product.mp hgP).1
  have hJne : D.J.Nonempty := by rw [← Finset.card_pos, hJk]; omega
  obtain ⟨hYlo, hYhi⟩ := Y_faixa D hx hJ hJne hg
  have hx1 : 1 ≤ D.x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx
  have hL1 : 1 ≤ Real.log D.x := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hL0 : 0 < Real.log D.x := by linarith
  obtain ⟨hR1, hR1', hR2'⟩ := Rr_props (α := D.α) (x := D.x)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hL0.le _))
  obtain ⟨hY4, hYr, hΛ⟩ := cotaB_celula hL1 hα0 hα1 hβ1 hLα hYlo hYhi hR1' hR2' (T := D.x ^ 3) hx4
  have hGs := card_Gs_le D hx1 (fun j hj => (mem_Icc.mp (hJ hj)).1) hY
  have hGc : ((D.Gc ε c).card : ℝ) ≤ 4 * D.Y := by
    have h1 : (D.Gc ε c).card ≤ D.Gs.card := card_le_card (filter_subset _ _)
    have h2 : ((D.Gc ε c).card : ℝ) ≤ D.Gs.card := by exact_mod_cast h1
    linarith
  have hθ0 : 0 < (Real.log D.x) ^ (-(4 * Q)) := Real.rpow_pos_of_pos hL0 _
  have hθ1 : (Real.log D.x) ^ (-(4 * Q)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hM01 : 1 ≤ ⌊4 * D.Y⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hM0 : ((⌊4 * D.Y⌋₊ : ℕ) : ℝ) ≤ 4 * D.Y := Nat.floor_le (by linarith)
  have hT0 : 0 ≤ D.x ^ 3 := pow_nonneg (by linarith) 3
  have hB := cotaB_explicita (k := k) hθ0 hθ1 hY4 hM01 hM0 hGc hR1 hT0 hYr hΛ
  have hCB0 := (cotaB_nonneg (k := k) (r := Rr D.α D.x) (M₀ := ⌊4 * D.Y⌋₊)
    (cG := (D.Gc ε c).card) (mul_pos hθ0 hY) hT0).trans hB
  have hN₀1 : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ N₀ := by linarith
    exact_mod_cast this
  have hxN₀ : D.x ^ δ / 2 ≤ (N₀ : ℝ) := by linarith
  have hsN := hcotab.trans (Real.rpow_le_rpow
    (div_nonneg (Real.rpow_nonneg (by linarith) δ) (by norm_num)) hxN₀
    (by unfold ganhoK; positivity))
  exact (cotaER_mono hB).trans (cotaER_le hN₀1 hCB0 hsN hlogT hL1 hN₀2)

/-- **A cota de Iθ** com as escolhas de parâmetros dadas por hipótese. -/
theorem cota_Iθ (D : Dados) (hx : 1 ≤ D.x) (hJ1 : ∀ j ∈ D.J, 1 ≤ j)
    (hηs : ∀ t, D.η t ≠ 0 → 1 ≤ t ∧ t ≤ 4) (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    {Lη Lψ : ℝ} (hLη : ∀ a b, |D.η a - D.η b| ≤ Lη * |a - b|) (hLη0 : 0 ≤ Lη)
    (hLψ : ∀ a b, |psi1 a - psi1 b| ≤ Lψ * |a - b|) (hLψ0 : 0 ≤ Lψ)
    {Lc : ℝ} (hb : ∀ n, |D.b n| ≤ Lc)
    {θ β : ℝ} {j₀ : ℤ} {q : ℕ} (hq : 1 ≤ q) (hθ : θ = (j₀ : ℝ) / q + β)
    {LA : ℝ} (hLA : 1 ≤ LA) (hqLA : (q : ℝ) ≤ LA) (hβY : |β| * D.Y ≤ 2 * LA)
    {ε M N L : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hεX : 1 / (M * N) ≤ ε) (hY : 0 < D.Y)
    (hM : 0 < M) (hN : 130 ≤ N) (hX : 18 ≤ M * N)
    (hbm : ∀ m ∈ Ioc D.u₁ D.v₁, M < m ∧ (m : ℝ) ≤ 2 * M)
    (hbn : ∀ n ∈ Ioc D.u₂ D.v₂, N < n ∧ (n : ℝ) ≤ 2 * N)
    {Kc : ℕ} (hK1 : 1 ≤ Kc) (hK : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Icc 1 Kc)
    (hKX : (Kc : ℝ) ≤ 4 * (M * N)) (hL : 1 ≤ L) (hlK : 1 + Real.log Kc ≤ 2 * L)
    {lam : ℝ} (hlam : 0 < lam) (J₀ : ℕ)
    {R : ℕ} (hR : 1 ≤ R) {θl : ℝ} (hθl : 0 < θl) {Ke : ℕ} (hKe : 2 ≤ Ke) {T : ℝ} (hT : 1 ≤ T)
    (hTK : ∀ N₀ : ℕ, N / 2 ≤ (N₀ : ℝ) → 2 * (T + 1) ≤ supK Ke N₀)
    (hjan : 2 * Real.pi * (16 * (M * N)) * ((J₀ : ℝ) + 1 + 2 * LA) + 2 * Real.pi * (16 * (M * N)) + 3
      ≤ T)
    {K81 LA' : ℝ} (hK81 : 0 ≤ K81) (hLA' : 0 ≤ LA')
    (hMm : ∀ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N), ∀ ρ₂ : ZMod q, ∀ t : ℝ, |t| ≤ T →
      ‖dpol (coefRes q (fun m => ((nuZ (zz D.ζ D.x) m : ℝ) : ℂ)) ρ₂) (D.Amc ε M c) t‖
        ≤ K81 * (2 * M) * LA')
    (hER : ∀ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N), ∀ N₀ : ℕ, N / 2 ≤ (N₀ : ℝ) →
      (N₀ : ℝ) ≤ 2 * N →
        cotaER Ke N₀ (T + 1) (cotaB R θl D.Y T ⌊4 * D.Y⌋₊ (D.Gc ε c).card D.J.card) ≤ 256 * N * L)
    {S : ℝ}
    (hB1 : ε * (Lc ^ 2 * LA * L ^ 3) ≤ S)
    (hB2 : ε⁻¹ ^ 3 * lam * (LA ^ 6 * θl ^ 2 * Lc ^ 2 * L ^ 4) ≤ S)
    (hB3 : ε⁻¹ ^ 3 * lam * (LA ^ 6 * LA' ^ 2 * Lc ^ 2 * L ^ 1) ≤ S)
    (hB4 : ε⁻¹ ^ 3 * lam * (LA ^ 6 * Lc ^ 2 * L ^ 4) / ((J₀ : ℝ) + 1) ≤ S)
    (hB5 : ε⁻¹ ^ 3 * lam⁻¹ * (Lc ^ 2 * L ^ 4) ≤ S) :
    ‖D.Iθ θ‖ ≤ Kth Lη Lψ K81 * S * (M * N * D.Y ^ 2) := by
  haveI : NeZero q := ⟨by omega⟩
  have hN0 : 0 < N := by linarith
  have hX0 : 0 < M * N := mul_pos hM hN0
  have hL0 : 0 < L := by linarith
  have hGs := card_Gs_le D hx hJ1 hY
  have haX : ∀ c : ℕ × ℕ × ℕ, M * N ≤ (1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N) := fun c => by
    have : (1 : ℝ) ≤ (1 + ε) ^ (c.1 + c.2.1 + c.2.2) := one_le_pow₀ (by linarith)
    nlinarith
  have htot := arco_total D θ hY hηs hη0 hη1 hLη hLη0 hLψ hLψ0 hb hθ hε hε1 hM hN0 hX hbm hbn hK
    hlam J₀
    (VC := (q : ℝ) ^ 6 * ((θl * D.Y) ^ 2 *
          ((1 + (2 + 4 * (Kc : ℝ) * (1 + Real.log Kc)) / (2 * Real.pi * (M * N))) *
            (Lc ^ 2 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3))) +
        (D.Gs.card : ℝ) ^ 2 * (K81 * (2 * M) * LA') ^ 2 * (3 * (256 * N * L) * (2 * N * Lc ^ 2)) /
          (2 * Real.pi * (M * N))))
    (VC' := (q : ℝ) ^ 6 * ((D.Gs.card : ℝ) ^ 2 *
          (1 + 4 * (Kc : ℝ) * (1 + Real.log Kc) / (2 * Real.pi * (M * N))) *
          (Lc ^ 2 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3))))
    (VD := (D.Gs.card : ℝ) ^ 2 * (1 + 4 * (Kc : ℝ) * (1 + Real.log Kc) / (2 * Real.pi * (M * N))) *
          (Lc ^ 2 * ((Kc : ℝ) * (1 + Real.log Kc) ^ 3)))
    (fun c hc j hj => hVC_celula D hx hJ1 hη0 hη1 hb (j₀ := j₀) hK1 hK hε hε1 hY hM hN hbm hbn hR
      hθl hKe hT hTK hβY hjan hc (hMm c hc) (hER c hc) j hj)
    (fun c _ j => hVC'_ok D hη0 hη1 hb (ε := ε) (β := β) (M := M) (N := N) (j₀ := j₀) (q := q) c
      hK1 hK hX0 (haX c) (j : ℝ) (β * D.Y))
    (fun c _ j => hVD_ok D hη0 hη1 hb θ β hK1 hK hX0 (haX c) (j : ℝ) (β * D.Y))
  refine htot.trans ?_
  have hnk := card_chaves_le D hε (by linarith) hY hM hN0 hbm hbn
  have hE := cota_E (Lc := Lc) (Y := D.Y) (G := (D.Gs.card : ℝ)) (L := L) (LA := LA) (Lη := Lη)
    (Lψ := Lψ) (bY := |β| * D.Y) (S := S) (Kc := Kc) hε hX0 hεX (Nat.cast_nonneg _) hGs hK1 hKX hlK
    hLA (mul_nonneg (abs_nonneg _) hY.le) hβY hLη0 hLψ0 hB1
  have hVD := cota_VD (Lc := Lc) (Nat.cast_nonneg _) hGs hX0 hL hK1 hKX hlK
  have hVCl := cota_VCl (Lc := Lc) (q := q) (Nat.cast_nonneg _) hGs hX0 hL hK1 hKX hlK hqLA
  have hVC := cota_VC (Lc := Lc) (θl := θl) (K81 := K81) (LA' := LA') (q := q) (Nat.cast_nonneg _)
    hGs hM hN0 (by linarith) hL hK1 hKX hlK hqLA
  have hW : 0 ≤ M * N * D.Y ^ 2 := mul_nonneg hX0.le (sq_nonneg _)
  have hV1 : 0 ≤ LA ^ 6 * (256 * (θl ^ 2 * Lc ^ 2 * L ^ 4) +
      98304 * K81 ^ 2 * (LA' ^ 2 * Lc ^ 2 * L ^ 1)) * (M * N * D.Y ^ 2) := by
    refine mul_nonneg (mul_nonneg (by positivity) (add_nonneg (by positivity) ?_)) hW
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg hL0.le 1))
  have hV2 : 0 ≤ LA ^ 6 * (3584 * (Lc ^ 2 * L ^ 4)) * (M * N * D.Y ^ 2) :=
    mul_nonneg (by positivity) hW
  have hV3 : 0 ≤ 3584 * (Lc ^ 2 * L ^ 4) * (M * N * D.Y ^ 2) := mul_nonneg (by positivity) hW
  have hP := cota_principal (Nat.cast_nonneg _) hnk hlam Cpsi_nonneg (Nat.cast_nonneg J₀) hVC hVCl
    hVD hV1 hV2 hV3
  have hO := cota_orcamento (K81 := K81) Cpsi_nonneg hW hB2 hB3 hB4 hB5
  calc _ ≤ 311296 * (4 * Lη + 1872 * Lψ + 7520 * Real.pi) * S * (M * N * D.Y ^ 2) +
        32 * Cpsi * (24 * (256 + 98304 * K81 ^ 2) + 16 * 3584 + 40 * 3584) * S *
          (M * N * D.Y ^ 2) := add_le_add hE (hP.trans hO)
    _ = Kth Lη Lψ K81 * S * (M * N * D.Y ^ 2) := by unfold Kth; ring

end H1Lichtman

#print axioms H1Lichtman.card_chaves_le
#print axioms H1Lichtman.hVC_celula
#print axioms H1Lichtman.Mm_celula
#print axioms H1Lichtman.Y_faixa
#print axioms H1Lichtman.cotaB_celula
#print axioms H1Lichtman.cotaER_le
#print axioms H1Lichtman.hER_celula
#print axioms H1Lichtman.cota_Iθ
