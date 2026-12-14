/-
# Os arcos maiores: a cota de Iθ para θ fixo   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo junta o erro das células
  (`erro_celulas`) e os termos principais (`main_cota`), e limita o número de células.

DEFINIÇÕES
  janC c j = a janela [−2πa(j + 1 + ω), −2πa(j + ω)] da célula c (a = w_c·MN, ω = βY).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cel_mono`     : v ≤ v' ⟹ cel ε v ≤ cel ε v'   (v ≥ 1).
  * `cel_le`       : 0 < ε ≤ 1, 1 ≤ v ⟹ cel ε v ≤ 2·log v/ε.
  * `card_chaves`  : #células ≤ (cel ε 4 + 1)·(cel ε 2 + 1)².
  * `arco_total`   : ‖Iθ θ‖ ≤ erro + #células·[(λ/2)Cpsi(24VC + 16VC'/(J₀+1)) + (λ⁻¹/2)Cpsi(24VD + 16VD/(J₀+1))],
                     sob as cotas de janela VC (|j| ≤ J₀), VC' e VD para todas as células.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1Intervalos
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

open CotaDoVazamento

theorem cel_mono {ε v v' : ℝ} (hε : 0 < ε) (hv : 1 ≤ v) (hvv : v ≤ v') : cel ε v ≤ cel ε v' := by
  unfold cel
  apply Nat.floor_le_floor
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by linarith)).le
  exact Real.log_le_log (by linarith) hvv

theorem cel_le {ε v : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hv : 1 ≤ v) :
    (cel ε v : ℝ) ≤ 2 * Real.log v / ε := by
  unfold cel
  have hl : ε / 2 ≤ Real.log (1 + ε) := by
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + ε by linarith)
    have h3 : ε / 2 ≤ 1 - (1 + ε)⁻¹ := by
      rw [show 1 - (1 + ε)⁻¹ = ε / (1 + ε) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    linarith
  have hlpos : 0 < Real.log (1 + ε) := by linarith
  have hlv : 0 ≤ Real.log v := Real.log_nonneg hv
  calc ((⌊Real.log v / Real.log (1 + ε)⌋₊ : ℕ) : ℝ) ≤ Real.log v / Real.log (1 + ε) :=
        Nat.floor_le (div_nonneg hlv hlpos.le)
    _ ≤ Real.log v / (ε / 2) := div_le_div_of_nonneg_left hlv (by positivity) hl
    _ = 2 * Real.log v / ε := by field_simp

theorem card_chaves (D : Dados) {ε M N : ℝ} (hε : 0 < ε) (hY : 0 < D.Y) (hM : 0 < M) (hN : 0 < N)
    (hbm : ∀ m ∈ Ioc D.u₁ D.v₁, M < m ∧ (m : ℝ) ≤ 2 * M)
    (hbn : ∀ n ∈ Ioc D.u₂ D.v₂, N < n ∧ (n : ℝ) ≤ 2 * N) :
    (((D.Gs ×ˢ D.caixa).image (D.chave ε M N)).card : ℝ)
      ≤ ((cel ε 4 + 1 : ℕ) : ℝ) * (((cel ε 2 + 1 : ℕ) : ℝ) * ((cel ε 2 + 1 : ℕ) : ℝ)) := by
  have hsub : (D.Gs ×ˢ D.caixa).image (D.chave ε M N)
      ⊆ range (cel ε 4 + 1) ×ˢ (range (cel ε 2 + 1) ×ˢ range (cel ε 2 + 1)) := by
    intro c hc
    rw [mem_image] at hc
    obtain ⟨⟨g, m, n⟩, hx, rfl⟩ := hc
    rw [mem_product] at hx
    have hg := ((mem_Gs D).mp hx.1).2
    unfold Dados.caixa at hx
    rw [mem_product] at hx
    obtain ⟨hm1, hm2⟩ := hbm m hx.2.1
    obtain ⟨hn1, hn2⟩ := hbn n hx.2.2
    have ha1 : 1 ≤ (aProd g : ℝ) / D.Y := by rw [le_div_iff₀ hY]; linarith [hg.1]
    have ha4 : (aProd g : ℝ) / D.Y ≤ 4 := by rw [div_le_iff₀ hY]; linarith [hg.2]
    have hm1' : 1 ≤ (m : ℝ) / M := by rw [le_div_iff₀ hM]; linarith
    have hm2' : (m : ℝ) / M ≤ 2 := by rw [div_le_iff₀ hM]; linarith
    have hn1' : 1 ≤ (n : ℝ) / N := by rw [le_div_iff₀ hN]; linarith
    have hn2' : (n : ℝ) / N ≤ 2 := by rw [div_le_iff₀ hN]; linarith
    unfold Dados.chave
    simp only [mem_product, mem_range]
    exact ⟨Nat.lt_succ_of_le (cel_mono hε ha1 ha4), Nat.lt_succ_of_le (cel_mono hε hm1' hm2'),
      Nat.lt_succ_of_le (cel_mono hε hn1' hn2')⟩
  have := card_le_card hsub
  rw [card_product, card_product, card_range, card_range] at this
  exact_mod_cast this

/-- **A cota de Iθ para θ fixo.** -/
theorem arco_total (D : Dados) {ε β M N Lc Lη Lψ : ℝ} {j₀ : ℤ} {q K : ℕ} (θ : ℝ)
    (hY : 0 < D.Y) (hηs : ∀ t, D.η t ≠ 0 → 1 ≤ t ∧ t ≤ 4)
    (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hLη : ∀ a b, |D.η a - D.η b| ≤ Lη * |a - b|) (hLη0 : 0 ≤ Lη)
    (hLψ : ∀ a b, |psi1 a - psi1 b| ≤ Lψ * |a - b|) (hLψ0 : 0 ≤ Lψ)
    (hb : ∀ n, |D.b n| ≤ Lc)
    (hθ : θ = (j₀ : ℝ) / q + β) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hM : 0 < M) (hN : 0 < N) (hX : 18 ≤ M * N)
    (hbm : ∀ m ∈ Ioc D.u₁ D.v₁, M < m ∧ (m : ℝ) ≤ 2 * M)
    (hbn : ∀ n ∈ Ioc D.u₂ D.v₂, N < n ∧ (n : ℝ) ≤ 2 * N)
    (hK : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Icc 1 K)
    {lam : ℝ} (hlam : 0 < lam) {VC VC' VD : ℝ} (J₀ : ℕ)
    (hVC : ∀ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N), ∀ j : ℤ, j.natAbs ≤ J₀ →
      ∫ t in (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + 1 + β * D.Y))..
          (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + β * D.Y)),
        ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
        ≤ 2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N)) * VC)
    (hVC' : ∀ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N), ∀ j : ℤ,
      ∫ t in (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + 1 + β * D.Y))..
          (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + β * D.Y)),
        ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
        ≤ 2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N)) * VC')
    (hVD : ∀ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N), ∀ j : ℤ,
      ∫ t in (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + 1 + β * D.Y))..
          (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + β * D.Y)),
        ‖D.Ddc θ β t‖ ^ 2
        ≤ 2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N)) * VD) :
    ‖D.Iθ θ‖ ≤ Lc ^ 2 * (4 * ε * (Lη + 4 * Real.pi * (|β| * D.Y)) +
          (Lψ + 2 * Real.pi * (|β| * D.Y)) * (576 * ε + 1296 / (M * N))) *
        ((D.Gs.card : ℝ) ^ 2 * (608 * ((K : ℝ) * (1 + Real.log K) ^ 3)))
      + (((D.Gs ×ˢ D.caixa).image (D.chave ε M N)).card : ℝ) *
        ((lam / 2) * (Cpsi * (24 * VC + 16 / ((J₀ : ℝ) + 1) * VC'))
          + (lam⁻¹ / 2) * (Cpsi * (24 * VD + 16 / ((J₀ : ℝ) + 1) * VD))) := by
  have herr := erro_celulas D θ hY hηs hη0 hη1 hLη hLη0 hLψ hLψ0 hb hθ hε hε1 hM hN hX hbm hbn hK
    (j₀ := j₀) (q := q)
  have hmain : ∀ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N), ‖D.Main ε β M N j₀ q θ c‖
      ≤ (lam / 2) * (Cpsi * (24 * VC + 16 / ((J₀ : ℝ) + 1) * VC'))
        + (lam⁻¹ / 2) * (Cpsi * (24 * VD + 16 / ((J₀ : ℝ) + 1) * VD)) := by
    intro c hc
    exact main_cota D θ c hη0 hη1 hb (by positivity) hlam J₀ (hVC c hc) (hVC' c hc) (hVD c hc)
  have hsum : ‖∑ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N), D.Main ε β M N j₀ q θ c‖
      ≤ (((D.Gs ×ˢ D.caixa).image (D.chave ε M N)).card : ℝ) *
        ((lam / 2) * (Cpsi * (24 * VC + 16 / ((J₀ : ℝ) + 1) * VC'))
          + (lam⁻¹ / 2) * (Cpsi * (24 * VD + 16 / ((J₀ : ℝ) + 1) * VD))) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum hmain).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have htri : ‖D.Iθ θ‖ ≤ ‖D.Iθ θ - ∑ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N), D.Main ε β M N j₀ q θ c‖
      + ‖∑ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N), D.Main ε β M N j₀ q θ c‖ := by
    have := norm_add_le (D.Iθ θ - ∑ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N), D.Main ε β M N j₀ q θ c)
      (∑ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N), D.Main ε β M N j₀ q θ c)
    rwa [sub_add_cancel] at this
  linarith

end H1Lichtman

#print axioms H1Lichtman.cel_le
#print axioms H1Lichtman.card_chaves
#print axioms H1Lichtman.arco_total
