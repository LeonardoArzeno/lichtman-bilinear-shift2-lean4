/-
# A Proposição 8.2 de Lichtman a partir da 8.1, deslocamento 2   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2: a
  hipótese `MaioresArcos` (Proposição 8.2 de Lichtman, arcos maiores, deslocamento 2) passa a ser
  consequência de `Prop81` (Proposição 8.1 de Lichtman), com a partição η = eta0.

DEFINIÇÕES
  nenhuma nova (Kth, Rr: H1MaioresC; Kexp, Cond: H1MaioresD).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cota_Iθ_x`         : num x que satisfaz `Cond`, para θ nos arcos maiores,
                          ‖Iθ θ‖ ≤ Kth·(log x)^{−(A+3A₀)}·MN·Y².
  * `cota_Smaj_x`       : no mesmo x, ‖Smaj‖ ≤ 16·Kth·MN·Y·(log x)^{−A}.
  * `maiores_de_prop81` : 0 < α, β < 1, 0 < ζ e Prop81 ζ ⟹ MaioresArcos α β ζ eta0.
  * `bilinear_de_prop81`: além disso MenoresReduzida α β ζ eta0 ⟹ BilinearLichtman α β ζ (H1).
  * `gemeos_de_prop81`, `assintotica_de_prop81`: as conclusões de H1Gemeos com `MaioresArcos`
    trocada por `Prop81 (3/4)`.

HIPÓTESES (não provadas aqui)
  * `Prop81 ζ` (H1Prop81), `MenoresReduzida` (H1Reducao); nos corolários de gêmeos também
    `EHLonga c` e `BVMoebius`.

DE ONDE VÊM AS HIPÓTESES
  * `Prop81`: Lichtman (arXiv 2611.28392), Proposição 8.1 = Lü–Wang–Wu (arXiv 2610.20242),
    Proposição 2.2, forma (2.5); o cancelamento vem da região livre de zeros de Vinogradov–Korobov.
  * `MenoresReduzida`: Lichtman, Proposição 9.1 (seções 9–11), forma (9.4).
  * `EHLonga c`: conjectura (nível da Conjectura 1 de Preobrazhenskii–Preobrazhenskaya).
  * `BVMoebius`: Lichtman Lema 5.4, de Murty–Vatwani (J. Ramanujan Math. Soc. 33 (2018), Prop. 3).
-/
import H1MaioresD
import H1Prop81
import H1Gemeos
import Mathlib.Tactic

open Filter Finset MeasureTheory MostradoresEHLonga CotaDoVazamento

namespace H1Lichtman

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ## 1. Contas numéricas com contexto pequeno -/

theorem num_x4 {x : ℝ} (hx : 2000 ≤ x) : 2 * x ^ 3 + 3 ≤ Real.exp (4 * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have e : Real.exp (4 * Real.log x) = x ^ 4 := by
    rw [show 4 * Real.log x = Real.log (x ^ 4) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hx0 4)]
  rw [e]
  have h1 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hx (pow_nonneg hx0.le 3)
  have h3 : x ^ 3 * x = x ^ 4 := by ring
  linarith

theorem num_logT {x : ℝ} (hx : 2000 ≤ x) : Real.log (2 * (x ^ 3 + 1)) ≤ 4 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h3 := pow_pos hx0 3
  have h1 : 2 * (x ^ 3 + 1) ≤ x ^ 4 := by
    have a1 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ (by linarith)
    have a2 := mul_le_mul_of_nonneg_left hx (pow_nonneg hx0.le 3)
    have a3 : x ^ 3 * x = x ^ 4 := by ring
    linarith
  calc Real.log (2 * (x ^ 3 + 1)) ≤ Real.log (x ^ 4) := Real.log_le_log (by linarith) h1
    _ = 4 * Real.log x := by rw [Real.log_pow]; norm_num

theorem num_jan {x M N LA J : ℝ} (hx : 2000 ≤ x) (hX0 : 0 < M * N) (hX2 : M * N ≤ 3 * x)
    (hJ0 : 0 ≤ J) (hJ : J ≤ x) (hLA0 : 0 ≤ LA) (hLA : 2 * LA ≤ x) :
    2 * Real.pi * (16 * (M * N)) * (J + 1 + 2 * LA) + 2 * Real.pi * (16 * (M * N)) + 3
      ≤ x ^ 3 := by
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hx0 : 0 < x := by linarith
  have a1 : J + 1 + 2 * LA ≤ 2 * x + 1 := by linarith
  have a2 : 0 ≤ J + 1 + 2 * LA := by linarith
  have a3 : 2 * Real.pi * (16 * (M * N)) ≤ 2 * Real.pi * (16 * (3 * x)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a4 := mul_le_mul a3 a1 a2 (mul_nonneg (by positivity) (by linarith))
  have a5 : 2 * Real.pi * (16 * (3 * x)) * (2 * x + 1) + 2 * Real.pi * (16 * (3 * x)) + 3
      ≤ x ^ 3 := by
    have b0 : 0 ≤ 96 * x * (2 * x + 1) + 96 * x := by
      have := mul_pos hx0 (by linarith : (0 : ℝ) < 2 * x + 1); linarith
    have b1 := mul_le_mul_of_nonneg_right hpi2.le b0
    have c1 := mul_le_mul_of_nonneg_left hx (sq_nonneg x)
    have c2 := mul_le_mul_of_nonneg_left hx hx0.le
    linarith
  linarith

theorem num_lK {x M N : ℝ} (hx : 2000 ≤ x) (hL4 : 4 ≤ Real.log x) (hX0 : 0 < M * N)
    (hX2 : M * N ≤ 3 * x) (hK1 : 1 ≤ ⌊4 * (M * N)⌋₊) :
    1 + Real.log ((⌊4 * (M * N)⌋₊ : ℕ) : ℝ) ≤ 2 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hKpos : (0 : ℝ) < ((⌊4 * (M * N)⌋₊ : ℕ) : ℝ) := Nat.cast_pos.mpr hK1
  have hKX : ((⌊4 * (M * N)⌋₊ : ℕ) : ℝ) ≤ 4 * (M * N) := Nat.floor_le (by linarith)
  have h1 : Real.log ((⌊4 * (M * N)⌋₊ : ℕ) : ℝ) ≤ Real.log (12 * x) :=
    Real.log_le_log hKpos (by linarith)
  rw [Real.log_mul (by norm_num) hx0.ne'] at h1
  have h12 : Real.log 12 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [exp3_ge]
  linarith

theorem num_caixa {M N : ℝ} {u₁ v₁ u₂ v₂ : ℕ} (hM0 : 0 < M) (hN0 : 0 < N)
    (hbm : ∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M)
    (hbn : ∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N) :
    ∀ P ∈ Finset.Ioc u₁ v₁ ×ˢ Finset.Ioc u₂ v₂, P.1 * P.2 ∈ Finset.Icc 1 ⌊4 * (M * N)⌋₊ := by
  intro P hP
  rw [Finset.mem_product] at hP
  obtain ⟨hm1, hm2⟩ := hbm P.1 hP.1
  obtain ⟨hn1, hn2⟩ := hbn P.2 hP.2
  have hm0 : 0 < P.1 := by exact_mod_cast (show (0 : ℝ) < P.1 by linarith)
  have hn0 : 0 < P.2 := by exact_mod_cast (show (0 : ℝ) < P.2 by linarith)
  refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hm0 hn0, Nat.le_floor ?_⟩
  push_cast
  have := mul_le_mul hm2 hn2 (by positivity) (by linarith)
  linarith

/-! ## 2. A cota de Iθ e a de Smaj -/

/-- **A cota de Iθ num x bom.** -/
theorem cota_Iθ_x {α β ζ A A₀ δ C Q : ℝ} {k : ℕ} (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1)
    (hA : 0 < A) (hA₀ : 0 < A₀) (hδ : 0 < δ) (hC : 0 < C) (hk : 1 ≤ k)
    (hQ : Q = A + 9 * A₀ + 2 * C + 6)
    {K81 Lη Lψ : ℝ} (hK81 : 0 ≤ K81) (hLη0 : 0 ≤ Lη)
    (hLη : ∀ a b, |eta0 a - eta0 b| ≤ Lη * |a - b|) (hLψ0 : 0 ≤ Lψ)
    (hLψ : ∀ a b, |psi1 a - psi1 b| ≤ Lψ * |a - b|)
    {x : ℝ} (hc : Cond α δ A A₀ C Q k x)
    (H81 : ∀ D : ℝ, x ^ δ ≤ D → D ≤ 3 * x → ∀ u v : ℕ, (∀ d ∈ Ioc u v, D ≤ d ∧ (d : ℝ) ≤ 2 * D) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A₀ → ∀ ρ : ZMod q, ∀ t : ℝ, |t| ≤ x ^ (3 : ℝ) →
        ‖∑ d ∈ Ioc u v, (if ((d : ℕ) : ZMod q) = ρ then (1 : ℂ) else 0) *
            ((nuZ (zz ζ x) d : ℝ) : ℂ) * en d t‖ ≤ K81 * D * (Real.log x) ^ (-(4 * Q)))
    {J : Finset ℕ} (hJk : J.card = k) (hJ : J ⊆ Finset.Icc 1 (nB α β x))
    {M N : ℝ} (hM : x ^ δ ≤ M) (hN : x ^ δ ≤ N) (hX1 : x / 4 ≤ M * N) (hX2 : M * N ≤ 3 * x)
    {u₁ v₁ u₂ v₂ : ℕ} (hbm : ∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M)
    (hbn : ∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N)
    {b : ℕ → ℝ} (hb : ∀ n, |b n| ≤ (Real.log x) ^ C) (j : ℤ) {θ : ℝ}
    (hθ : θ ∈ arcoMaior (Real.log x) A₀ ((2 : ℝ) ^ j)) :
    ‖(Dados.mk α ζ x eta0 J u₁ v₁ u₂ v₂ b ((2 : ℝ) ^ j) (Real.log x) A₀).Iθ θ‖
      ≤ Kth Lη Lψ K81 * (Real.log x) ^ (-(A + 3 * A₀)) * (M * N * ((2 : ℝ) ^ j) ^ 2) := by
  have hx2000 := hc.x2000
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL4 := hc.L4
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hxδ := hc.xδ
  have hN130 : 130 ≤ N := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hX0 : 0 < M * N := mul_pos hM0 hN0
  have hJ1 : ∀ i ∈ J, 1 ≤ i := fun i hi => (Finset.mem_Icc.mp (hJ hi)).1
  have hY : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hQ0 : 0 < Q := by rw [hQ]; linarith
  -- θ nos arcos maiores
  simp only [arcoMaior, Set.mem_iUnion, Set.mem_ofPred_eq] at hθ
  obtain ⟨q, j₀, ⟨hq1, hqL, -⟩, hθr⟩ := hθ
  have hθeq : θ = (j₀ : ℝ) / q + (θ - (j₀ : ℝ) / q) := by ring
  have hβY : |θ - (j₀ : ℝ) / q| * (2 : ℝ) ^ j ≤ 2 * (Real.log x) ^ A₀ := by
    unfold raio at hθr
    rwa [le_div_iff₀ hY] at hθr
  -- Kc = ⌊4MN⌋
  have hK1 : 1 ≤ ⌊4 * (M * N)⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hKX : ((⌊4 * (M * N)⌋₊ : ℕ) : ℝ) ≤ 4 * (M * N) := Nat.floor_le (by linarith)
  have hK := num_caixa hM0 hN0 hbm hbn
  have hlK := num_lK hx2000 hL4 hX0 hX2 hK1
  have hjan := num_jan (J := ((⌊x⌋₊ : ℕ) : ℝ)) (LA := (Real.log x) ^ A₀) hx2000 hX0 hX2
    (Nat.cast_nonneg _) (Nat.floor_le hx0.le) (Real.rpow_nonneg hL0.le A₀) hc.LAx
  -- ε, K, T
  have hε0 : 0 < (Real.log x) ^ (-Q) := Real.rpow_pos_of_pos hL0 _
  have hεX : 1 / (M * N) ≤ (Real.log x) ^ (-Q) := by
    have h1 : 1 / (M * N) ≤ 4 / x := by rw [div_le_div_iff₀ hX0 hx0]; linarith
    exact h1.trans hc.epsx
  obtain ⟨hKe2, -⟩ := Kexp_props hδ
  have hTK : ∀ N₀ : ℕ, N / 2 ≤ (N₀ : ℝ) → 2 * (x ^ 3 + 1) ≤ supK (Kexp δ) N₀ :=
    fun N₀ h => hc.supk N₀ (by linarith)
  have hx3 : x ^ (3 : ℝ) = x ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  obtain ⟨hR1, -, -⟩ := Rr_props (α := α) (x := x)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hL0.le _))
  have hxe : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  have hx4 := num_x4 hx2000
  have hlogT := num_logT hx2000
  -- os orçamentos
  obtain ⟨hB1, hB2, hB3, hB5⟩ := orcamentos (C := C) hL1 hA₀ hQ
  have hB4 := orcamento4 (L := Real.log x) (A := A) (A₀ := A₀) (C := C) (Q := Q)
    (J := ((⌊x⌋₊ : ℕ) : ℝ)) hL1 (Nat.cast_nonneg _) (hc.B4.trans (Nat.lt_floor_add_one x).le)
  -- a cota
  have h2M : 2 * M ≤ 3 * x := by
    have : M * 2 ≤ M * N := mul_le_mul_of_nonneg_left (by linarith) hM0.le
    linarith
  set D := Dados.mk α ζ x eta0 J u₁ v₁ u₂ v₂ b ((2 : ℝ) ^ j) (Real.log x) A₀ with hD
  have hMm : ∀ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ((Real.log x) ^ (-Q)) M N), ∀ ρ₂ : ZMod q,
      ∀ t : ℝ, |t| ≤ x ^ 3 →
        ‖dpol (coefRes q (fun m => ((nuZ (zz D.ζ D.x) m : ℝ) : ℂ)) ρ₂)
          (D.Amc ((Real.log x) ^ (-Q)) M c) t‖ ≤ K81 * (2 * M) * (Real.log x) ^ (-(4 * Q)) := by
    intro c hcc
    refine Mm_celula D hε0 hc.eps hY hM1 hN0 hbm hbn hcc (T := x ^ 3) hK81
      (Real.rpow_nonneg hL0.le _) hM h2M ?_
    intro D' h1 h2 u v hI ρ t ht
    exact H81 D' h1 h2 u v hI q hq1 hqL ρ t (by rw [hx3]; exact ht)
  have hER := hER_celula D (β := β) (δ := δ) (Q := Q) (k := k) (Ke := Kexp δ) hα.le
    (show α ≤ 1 by linarith) hβ1.le hQ0.le hxe hJ hJk hk hc.Lα hY hx4 hlogT hc.cotab
    (ε := (Real.log x) ^ (-Q)) (M := M) hN (by linarith)
  exact cota_Iθ D hx1 hJ1 (fun t ht => ⟨(eta0_suporte ht).1.le, (eta0_suporte ht).2.le⟩)
    eta0_nonneg eta0_le_um hLη hLη0 hLψ hLψ0 hb hq1 hθeq (Real.one_le_rpow hL1 hA₀.le) hqL hβY
    hε0 hc.eps hεX hY hM0 hN130 (by linarith) hbm hbn hK1 hK hKX hL1 hlK
    (Real.rpow_pos_of_pos hL0 (4 * Q)) ⌊x⌋₊ hR1 (Real.rpow_pos_of_pos hL0 (-(4 * Q))) hKe2
    (one_le_pow₀ hx1) hTK hjan hK81 (Real.rpow_nonneg hL0.le _) hMm hER hB1 hB2 hB3 hB4 hB5

/-- **A cota de Smaj num x bom.** -/
theorem cota_Smaj_x {α β ζ A A₀ δ C Q : ℝ} {k : ℕ} (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1)
    (hA : 0 < A) (hA₀ : 0 < A₀) (hδ : 0 < δ) (hC : 0 < C) (hk : 1 ≤ k)
    (hQ : Q = A + 9 * A₀ + 2 * C + 6)
    {K81 Lη Lψ : ℝ} (hK81 : 0 ≤ K81) (hLη0 : 0 ≤ Lη)
    (hLη : ∀ a b, |eta0 a - eta0 b| ≤ Lη * |a - b|) (hLψ0 : 0 ≤ Lψ)
    (hLψ : ∀ a b, |psi1 a - psi1 b| ≤ Lψ * |a - b|)
    {x : ℝ} (hc : Cond α δ A A₀ C Q k x)
    (H81 : ∀ D : ℝ, x ^ δ ≤ D → D ≤ 3 * x → ∀ u v : ℕ, (∀ d ∈ Ioc u v, D ≤ d ∧ (d : ℝ) ≤ 2 * D) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A₀ → ∀ ρ : ZMod q, ∀ t : ℝ, |t| ≤ x ^ (3 : ℝ) →
        ‖∑ d ∈ Ioc u v, (if ((d : ℕ) : ZMod q) = ρ then (1 : ℂ) else 0) *
            ((nuZ (zz ζ x) d : ℝ) : ℂ) * en d t‖ ≤ K81 * D * (Real.log x) ^ (-(4 * Q)))
    (J : Finset ℕ) (hJk : J.card = k) (hJ : J ⊆ Finset.Icc 1 (nB α β x))
    (M N : ℝ) (hM : x ^ δ ≤ M) (hN : x ^ δ ≤ N) (hX1 : x / 4 ≤ M * N) (hX2 : M * N ≤ 3 * x)
    (u₁ v₁ u₂ v₂ : ℕ) (hbm : ∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M)
    (hbn : ∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N)
    (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ (Real.log x) ^ C) (j : ℤ) :
    ‖(Dados.mk α ζ x eta0 J u₁ v₁ u₂ v₂ b ((2 : ℝ) ^ j) (Real.log x) A₀).Smaj‖
      ≤ 16 * Kth Lη Lψ K81 * (M * N) * (2 : ℝ) ^ j * (Real.log x) ^ (-A) := by
  have hx0 : 0 < x := by linarith [hc.x2000]
  have hL1 : 1 ≤ Real.log x := by linarith [hc.L4]
  have hL0 : 0 < Real.log x := by linarith
  have hY : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hxδ : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
  have hM0 : 0 < M := lt_of_lt_of_le hxδ hM
  have hN0 : 0 < N := lt_of_lt_of_le hxδ hN
  have hKth := Kth_nonneg (K81 := K81) hLη0 hLψ0
  have hB0 : 0 ≤ Kth Lη Lψ K81 * (Real.log x) ^ (-(A + 3 * A₀)) * (M * N * ((2 : ℝ) ^ j) ^ 2) :=
    mul_nonneg (mul_nonneg hKth (Real.rpow_nonneg hL0.le _))
      (mul_nonneg (mul_pos hM0 hN0).le (sq_nonneg _))
  have hsup : ∀ θ ∈ arcoMaior (Real.log x) A₀ ((2 : ℝ) ^ j), θ ∈ Set.Icc (0 : ℝ) 1 →
      ‖(Dados.mk α ζ x eta0 J u₁ v₁ u₂ v₂ b ((2 : ℝ) ^ j) (Real.log x) A₀).Iθ θ‖
        ≤ Kth Lη Lψ K81 * (Real.log x) ^ (-(A + 3 * A₀)) * (M * N * ((2 : ℝ) ^ j) ^ 2) :=
    fun θ hθ _ => cota_Iθ_x hα hαβ hβ1 hA hA₀ hδ hC hk hQ hK81 hLη0 hLη hLψ0 hLψ hc H81 hJk hJ
      hM hN hX1 hX2 hbm hbn hb j hθ
  have hSm := norm_Smaj_le (Dados.mk α ζ x eta0 J u₁ v₁ u₂ v₂ b ((2 : ℝ) ^ j) (Real.log x) A₀)
    hB0 hsup
  have hvol := vol_arcoMaior_le hL1 hA₀ hY
  refine hSm.trans ((mul_le_mul_of_nonneg_left hvol hB0).trans (le_of_eq ?_))
  have hYne : ((2 : ℝ) ^ j) ≠ 0 := hY.ne'
  have hS : (Real.log x) ^ (-(A + 3 * A₀)) * (Real.log x) ^ (3 * A₀) = (Real.log x) ^ (-A) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  calc Kth Lη Lψ K81 * (Real.log x) ^ (-(A + 3 * A₀)) * (M * N * ((2 : ℝ) ^ j) ^ 2) *
        (16 * (Real.log x) ^ (3 * A₀) / (2 : ℝ) ^ j)
      = 16 * Kth Lη Lψ K81 * (M * N) * (((2 : ℝ) ^ j) ^ 2 / (2 : ℝ) ^ j) *
          ((Real.log x) ^ (-(A + 3 * A₀)) * (Real.log x) ^ (3 * A₀)) := by ring
    _ = 16 * Kth Lη Lψ K81 * (M * N) * (2 : ℝ) ^ j * (Real.log x) ^ (-A) := by
        rw [hS, sq, mul_div_assoc, div_self hYne, mul_one]

/-- **A Proposição 8.2 de Lichtman (arcos maiores) a partir da 8.1**, deslocamento 2, η = eta0. -/
theorem maiores_de_prop81 {α β ζ : ℝ} (hα : 0 < α) (hβ1 : β < 1) (hζ : 0 < ζ) (h81 : Prop81 ζ) :
    MaioresArcos α β ζ eta0 := by
  intro A A₀ δ C hA hA₀ hδ hC k hk
  by_cases hαβ : α < β
  swap
  · -- β ≤ α: não há J com k ≥ 1 elementos
    refine ⟨0, Real.exp (Real.exp 1), le_refl 0, ?_⟩
    intro x hx J hJk hJ _ M N _ _ _ _ u₁ v₁ u₂ v₂ _ _ b _ j
    exfalso
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hlx : Real.exp 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]; exact hx
    have hll : 0 ≤ Real.log (Real.log x) :=
      Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hnB : nB α β x = 0 := by
      unfold nB
      apply Nat.floor_of_nonpos
      apply div_nonpos_of_nonpos_of_nonneg _ (Real.log_nonneg (by norm_num))
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hαβ]) hll
    rw [hnB] at hJ
    have hJe : J = ∅ := Finset.subset_empty.mp
      (fun i hi => absurd (Finset.mem_Icc.mp (hJ hi)) (by omega))
    rw [hJe, Finset.card_empty] at hJk
    omega
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = A + 9 * A₀ + 2 * C + 6 := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; linarith
  have hα1 : α < 1 := lt_trans hαβ hβ1
  obtain ⟨K81, x81, hK81, H81⟩ := prop81_classe hζ h81 hδ hA₀ (show (0 : ℝ) < 3 by norm_num)
    (show (0 : ℝ) < 4 * Q by linarith)
  obtain ⟨Lη, hLη0, hLη⟩ := lip_eta0
  obtain ⟨Lψ, hLψ0, hLψ⟩ := lip_psi1
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp
    (cond_ev (A := A) (A₀ := A₀) (C := C) hα hα1 hδ hQ0 k)
  refine ⟨16 * Kth Lη Lψ K81, max x₀ x81,
    by have := Kth_nonneg (K81 := K81) hLη0 hLψ0; linarith, ?_⟩
  intro x hx J hJk hJ _ M N hM hN hX1 hX2 u₁ v₁ u₂ v₂ hbm hbn b hb j
  exact cota_Smaj_x hα hαβ hβ1 hA hA₀ hδ hC hk hQ hK81 hLη0 hLη hLψ0 hLψ
    (hx₀ x (le_trans (le_max_left _ _) hx)) (H81 x (le_trans (le_max_right _ _) hx))
    J hJk hJ M N hM hN hX1 hX2 u₁ v₁ u₂ v₂ hbm hbn b hb j

/-- **H1 a partir das Proposições 8.1 e 9.1 de Lichtman**, deslocamento 2. -/
theorem bilinear_de_prop81 {α β ζ : ℝ} (hα : 0 < α) (hβ1 : β < 1) (hζ : 0 < ζ) (h81 : Prop81 ζ)
    (hmin : MenoresReduzida α β ζ eta0) : BilinearLichtman α β ζ :=
  bilinear_de_arcos hα hβ1 eta0_particao (maiores_de_prop81 hα hβ1 hζ h81) hmin

theorem gemeos_de_prop81 {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (h81 : Prop81 (3 / 4))
    (hmin : MenoresReduzida (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4) eta0)
    (hBV : BVMoebius) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime := by
  have hα : 0 < c + (1 / 6 - c) / 2 := by linarith
  have hβ : 1 / 2 - (1 / 6 - c) / 2 < 1 := by linarith
  exact gemeos_de_arcos hc hc6 hEH
    ⟨eta0, eta0_particao, maiores_de_prop81 hα hβ (by norm_num) h81, hmin⟩ hBV

theorem assintotica_de_prop81 {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (h81 : Prop81 (3 / 4))
    (hmin : MenoresReduzida (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4) eta0)
    (hBV : BVMoebius) (η' : ℝ) (hη' : 0 < η') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * Λ (n + 2) - SS * N| ≤ η' * N := by
  have hα : 0 < c + (1 / 6 - c) / 2 := by linarith
  have hβ : 1 / 2 - (1 / 6 - c) / 2 < 1 := by linarith
  exact assintotica_de_arcos hc hc6 hEH
    ⟨eta0, eta0_particao, maiores_de_prop81 hα hβ (by norm_num) h81, hmin⟩ hBV η' hη'

end H1Lichtman

#print axioms H1Lichtman.num_jan
#print axioms H1Lichtman.cota_Iθ_x
#print axioms H1Lichtman.cota_Smaj_x
#print axioms H1Lichtman.maiores_de_prop81
#print axioms H1Lichtman.bilinear_de_prop81
#print axioms H1Lichtman.gemeos_de_prop81
#print axioms H1Lichtman.assintotica_de_prop81
