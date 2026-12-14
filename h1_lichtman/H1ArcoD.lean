/-
# Os arcos maiores: o erro de um termo dentro de uma célula   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo limita, termo a termo, o erro das duas
  trocas feitas dentro das células (peso no canto da célula e núcleo Φ_ω(w_c·X·log(u/u'))).

DEFINIÇÕES
  coefErro = Lc²·(4ε(Lη + 4π|β|Y) + (Lψ + 2π|β|Y)(576ε + 1296/X)),  X = MN.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `celula_props` : para x = (g, P) com Y ≤ a_g ≤ 4Y, M < m ≤ 2M, N < n ≤ 2N e c = chave x, o número
                     w = (a_g/Y)(m/M)(n/N) satisfaz w_c ≤ w ≤ w_c(1 + 4ε), 1 ≤ w ≤ 16, e
                     |a_g/Y − (1 + ε)^{c₁}| ≤ 4ε.
  * `dif_Wu`       : |Wu − Wuc| ≤ Lc·4ε(Lη + 4π|β|Y)  (η Lipschitz, |a_g/Y − (1 + ε)^{c₁}| ≤ 4ε).
  * `termo_erro`   : o erro de um par (x, y) é ≤ coefErro·[|a_g·mn − a_f·rs| ≤ 288Y].

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1ArcoC
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

theorem pot_cubo_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) : (1 + ε) ^ 3 ≤ 1 + 4 * ε := by
  nlinarith [sq_nonneg ε, mul_nonneg hε (sq_nonneg ε)]

theorem celula_props {ε Y M N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hY : 0 < Y) (hM : 0 < M)
    (hN : 0 < N) {a m n : ℕ} (ha1 : Y ≤ a) (ha4 : (a : ℝ) ≤ 4 * Y) (hm1 : M < m) (hm2 : (m : ℝ) ≤ 2 * M)
    (hn1 : N < n) (hn2 : (n : ℝ) ≤ 2 * N) :
    let c₁ := cel ε ((a : ℝ) / Y)
    let c₂ := cel ε ((m : ℝ) / M)
    let c₃ := cel ε ((n : ℝ) / N)
    let w := ((a : ℝ) / Y) * ((m : ℝ) / M) * ((n : ℝ) / N)
    (1 + ε) ^ (c₁ + c₂ + c₃) ≤ w ∧ w ≤ (1 + ε) ^ (c₁ + c₂ + c₃) * (1 + 4 * ε) ∧
      1 ≤ w ∧ w ≤ 16 ∧ |(a : ℝ) / Y - (1 + ε) ^ c₁| ≤ 4 * ε ∧ 1 ≤ (1 + ε) ^ c₁ := by
  intro c₁ c₂ c₃ w
  have hA1 : 1 ≤ (a : ℝ) / Y := by rw [le_div_iff₀ hY]; linarith
  have hA4 : (a : ℝ) / Y ≤ 4 := by rw [div_le_iff₀ hY]; linarith
  have hB1 : 1 ≤ (m : ℝ) / M := by rw [le_div_iff₀ hM]; linarith
  have hB2 : (m : ℝ) / M ≤ 2 := by rw [div_le_iff₀ hM]; linarith
  have hC1 : 1 ≤ (n : ℝ) / N := by rw [le_div_iff₀ hN]; linarith
  have hC2 : (n : ℝ) / N ≤ 2 := by rw [div_le_iff₀ hN]; linarith
  obtain ⟨a1, a2⟩ := cel_spec hε hA1
  obtain ⟨b1, b2⟩ := cel_spec hε hB1
  obtain ⟨d1, d2⟩ := cel_spec hε hC1
  have hp1 : (1 : ℝ) ≤ (1 + ε) ^ c₁ := one_le_pow₀ (by linarith)
  have hp2 : (1 : ℝ) ≤ (1 + ε) ^ c₂ := one_le_pow₀ (by linarith)
  have hp3 : (1 : ℝ) ≤ (1 + ε) ^ c₃ := one_le_pow₀ (by linarith)
  have hsucc : ∀ k : ℕ, (1 + ε) ^ (k + 1) = (1 + ε) ^ k * (1 + ε) := fun k => pow_succ _ _
  rw [hsucc] at a2 b2 d2
  have hpow : (1 + ε) ^ (c₁ + c₂ + c₃) = (1 + ε) ^ c₁ * (1 + ε) ^ c₂ * (1 + ε) ^ c₃ := by
    rw [pow_add, pow_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, hp1⟩
  · rw [hpow]
    have h12 := mul_le_mul a1 b1 (by positivity) (by linarith)
    exact mul_le_mul h12 d1 (by positivity) (by positivity)
  · rw [hpow]
    have h3 := pot_cubo_le hε.le hε1
    have h12 : (a : ℝ) / Y * ((m : ℝ) / M) ≤ ((1 + ε) ^ c₁ * (1 + ε)) * ((1 + ε) ^ c₂ * (1 + ε)) :=
      mul_le_mul a2.le b2.le (by linarith) (by positivity)
    have h123 : w ≤ ((1 + ε) ^ c₁ * (1 + ε)) * ((1 + ε) ^ c₂ * (1 + ε)) * ((1 + ε) ^ c₃ * (1 + ε)) :=
      mul_le_mul h12 d2.le (by linarith) (by positivity)
    calc w ≤ ((1 + ε) ^ c₁ * (1 + ε)) * ((1 + ε) ^ c₂ * (1 + ε)) * ((1 + ε) ^ c₃ * (1 + ε)) := h123
      _ = (1 + ε) ^ c₁ * (1 + ε) ^ c₂ * (1 + ε) ^ c₃ * (1 + ε) ^ 3 := by ring
      _ ≤ (1 + ε) ^ c₁ * (1 + ε) ^ c₂ * (1 + ε) ^ c₃ * (1 + 4 * ε) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  · have h12 := mul_le_mul hA1 hB1 zero_le_one (by linarith)
    have := mul_le_mul h12 hC1 zero_le_one (by positivity)
    simpa [w] using this
  · have h12 := mul_le_mul hA4 hB2 (by linarith) (by norm_num)
    have := mul_le_mul h12 hC2 (by linarith) (by norm_num)
    have e : (4 : ℝ) * 2 * 2 = 16 := by norm_num
    simpa [w, e] using this
  · have h0 : 0 ≤ (a : ℝ) / Y - (1 + ε) ^ c₁ := by linarith
    rw [abs_of_nonneg h0]
    have h4 : (1 + ε) ^ c₁ ≤ 4 := le_trans a1 hA4
    nlinarith

/-! ## Lemas pequenos -/

theorem norm_nub_le {z Lc : ℝ} (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ Lc) (m n : ℕ) :
    ‖((nuZ z m * b n : ℝ) : ℂ)‖ ≤ Lc := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h1 := abs_nuZ_le z m
  have h2 := hb n
  calc |nuZ z m| * |b n| ≤ 1 * Lc := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = Lc := one_mul _

theorem ee_dif_le {β a Y s ε : ℝ} (hY : 0 < Y) (h : |a / Y - s| ≤ 4 * ε) :
    ‖ee (2 * β * a) - ee (2 * β * (Y * s))‖ ≤ 2 * Real.pi * (2 * |β| * (4 * ε * Y)) := by
  refine (lip_ee _ _).trans ?_
  have e : 2 * β * a - 2 * β * (Y * s) = 2 * β * Y * (a / Y - s) := by field_simp
  rw [e, abs_mul, abs_mul, abs_mul, abs_of_pos hY, abs_two]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  apply mul_le_mul_of_nonneg_left _ hpi
  calc 2 * |β| * Y * |a / Y - s| ≤ 2 * |β| * Y * (4 * ε) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * |β| * (4 * ε * Y) := by ring

theorem dif_Wu (D : Dados) {ε β Lc Lη : ℝ} {j₀ : ℤ} {q : ℕ} {θ : ℝ} (hY : 0 < D.Y)
    (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hLη : ∀ a b, |D.η a - D.η b| ≤ Lη * |a - b|) (hLη0 : 0 ≤ Lη) (hb : ∀ n, |D.b n| ≤ Lc)
    (hθ : θ = (j₀ : ℝ) / q + β) (c : ℕ × ℕ × ℕ) (g : D.J → ℕ) (P : ℕ × ℕ)
    (hdif : |(aProd g : ℝ) / D.Y - (1 + ε) ^ c.1| ≤ 4 * ε) :
    ‖D.Wu θ β g P - D.Wuc ε β j₀ q c (g, P)‖ ≤ Lc * (4 * ε * (Lη + 4 * Real.pi * (|β| * D.Y))) := by
  have hL : 0 ≤ Lc := le_trans (abs_nonneg _) (hb 0)
  have hfiu : D.fiu θ β g P = (j₀ / q : ℝ) * ((aProd g : ℝ) * (((P.1 * P.2 : ℕ) : ℝ) + 2))
      + 2 * β * (aProd g : ℝ) := by
    unfold Dados.fiu Dados.uval; rw [hθ]; push_cast; ring
  unfold Dados.Wu Dados.Wuc Dados.peso
  rw [hfiu, ee_add]
  simp only
  set A := ee ((j₀ / q : ℝ) * ((aProd g : ℝ) * (((P.1 * P.2 : ℕ) : ℝ) + 2))) with hA
  set η₁ := D.η ((aProd g : ℝ) / D.Y) with hη₁
  set η₂ := D.η ((1 + ε) ^ c.1) with hη₂
  set E₁ := ee (2 * β * (aProd g : ℝ)) with hE₁
  set E₂ := ee (2 * β * (D.Y * (1 + ε) ^ c.1)) with hE₂
  set νb := nuZ (zz D.ζ D.x) P.1 * D.b P.2 with hνb
  have e : ((η₁ * nuZ (zz D.ζ D.x) P.1 * D.b P.2 : ℝ) : ℂ) * (A * E₁)
      - ((η₂ * nuZ (zz D.ζ D.x) P.1 * D.b P.2 : ℝ) : ℂ) * A * E₂
      = ((νb : ℝ) : ℂ) * A * (((η₁ - η₂ : ℝ) : ℂ) * E₁ + (η₂ : ℂ) * (E₁ - E₂)) := by
    rw [hνb]; push_cast; ring
  rw [e, norm_mul, norm_mul, hA, norm_ee, mul_one]
  have hνb' : ‖((νb : ℝ) : ℂ)‖ ≤ Lc := norm_nub_le D.b hb P.1 P.2
  have h1 : ‖((η₁ - η₂ : ℝ) : ℂ) * E₁‖ ≤ Lη * (4 * ε) := by
    rw [norm_mul, hE₁, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (hLη _ _).trans (mul_le_mul_of_nonneg_left hdif hLη0)
  have h2 : ‖(η₂ : ℂ) * (E₁ - E₂)‖ ≤ 2 * Real.pi * (2 * |β| * (4 * ε * D.Y)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hη0 _)]
    have h3 : ‖E₁ - E₂‖ ≤ 2 * Real.pi * (2 * |β| * (4 * ε * D.Y)) := ee_dif_le hY hdif
    calc η₂ * ‖E₁ - E₂‖ ≤ 1 * (2 * Real.pi * (2 * |β| * (4 * ε * D.Y))) :=
          mul_le_mul (hη1 _) h3 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc ‖((νb : ℝ) : ℂ)‖ * ‖((η₁ - η₂ : ℝ) : ℂ) * E₁ + (η₂ : ℂ) * (E₁ - E₂)‖
      ≤ Lc * (Lη * (4 * ε) + 2 * Real.pi * (2 * |β| * (4 * ε * D.Y))) :=
        mul_le_mul hνb' ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _) hL
    _ = Lc * (4 * ε * (Lη + 4 * Real.pi * (|β| * D.Y))) := by ring

theorem dif_termo {Wu Wuc Wv P₁ P₂ : ℂ} {Lc eW eP : ℝ} (hL : 0 ≤ Lc) (hWv : ‖Wv‖ ≤ Lc)
    (hW : ‖Wu - Wuc‖ ≤ eW) (hP₁ : ‖P₁‖ ≤ 1) (hWuc : ‖Wuc‖ ≤ Lc) (hP : ‖P₁ - P₂‖ ≤ eP) :
    ‖Wu * Wv * P₁ - Wuc * Wv * P₂‖ ≤ Lc * (eW + Lc * eP) := by
  have e : Wu * Wv * P₁ - Wuc * Wv * P₂ = Wv * ((Wu - Wuc) * P₁ + Wuc * (P₁ - P₂)) := by ring
  rw [e, norm_mul]
  have hA : ‖(Wu - Wuc) * P₁‖ ≤ eW := by
    rw [norm_mul]
    calc ‖Wu - Wuc‖ * ‖P₁‖ ≤ eW * 1 :=
          mul_le_mul hW hP₁ (norm_nonneg _) (le_trans (norm_nonneg _) hW)
      _ = eW := mul_one _
  have hB : ‖Wuc * (P₁ - P₂)‖ ≤ Lc * eP := by
    rw [norm_mul]; exact mul_le_mul hWuc hP (norm_nonneg _) hL
  exact mul_le_mul hWv ((norm_add_le _ _).trans (add_le_add hA hB)) (norm_nonneg _) hL

/-- A geometria de um par (x, y): o núcleo e o logaritmo em termos de w, w'. -/
theorem geom_par (D : Dados) {M N : ℝ} (hY : 0 < D.Y) (hM : 0 < M) (hN : 0 < N)
    (g f : D.J → ℕ) (P P' : ℕ × ℕ) (hw0 : 0 < ((aProd g : ℝ) / D.Y) * ((P.1 : ℝ) / M) * ((P.2 : ℝ) / N))
    (hw'0 : 0 < ((aProd f : ℝ) / D.Y) * ((P'.1 : ℝ) / M) * ((P'.2 : ℝ) / N)) :
    ((D.uval g P : ℝ) - (D.uval f P' : ℝ)) / D.Y
        = (M * N) * (((aProd g : ℝ) / D.Y) * ((P.1 : ℝ) / M) * ((P.2 : ℝ) / N)
          - ((aProd f : ℝ) / D.Y) * ((P'.1 : ℝ) / M) * ((P'.2 : ℝ) / N)) ∧
      Real.log (D.uval g P) - Real.log (D.uval f P')
        = Real.log (((aProd g : ℝ) / D.Y) * ((P.1 : ℝ) / M) * ((P.2 : ℝ) / N))
          - Real.log (((aProd f : ℝ) / D.Y) * ((P'.1 : ℝ) / M) * ((P'.2 : ℝ) / N)) := by
  have hYMN : 0 < D.Y * (M * N) := by positivity
  have hu : (D.uval g P : ℝ) = D.Y * (M * N) * (((aProd g : ℝ) / D.Y) * ((P.1 : ℝ) / M) * ((P.2 : ℝ) / N)) := by
    unfold Dados.uval; push_cast; field_simp
  have hu' : (D.uval f P' : ℝ) = D.Y * (M * N) * (((aProd f : ℝ) / D.Y) * ((P'.1 : ℝ) / M) * ((P'.2 : ℝ) / N)) := by
    unfold Dados.uval; push_cast; field_simp
  constructor
  · rw [hu, hu']; field_simp
  · rw [hu, hu', Real.log_mul hYMN.ne' hw0.ne', Real.log_mul hYMN.ne' hw'0.ne']; ring

/-- O erro de um termo. -/
theorem termo_erro (D : Dados) {ε β M N Lc Lη Lψ : ℝ} {j₀ : ℤ} {q : ℕ} (θ : ℝ)
    (hY : 0 < D.Y) (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hLη : ∀ a b, |D.η a - D.η b| ≤ Lη * |a - b|) (hLη0 : 0 ≤ Lη)
    (hLψ : ∀ a b, |psi1 a - psi1 b| ≤ Lψ * |a - b|) (hLψ0 : 0 ≤ Lψ)
    (hb : ∀ n, |D.b n| ≤ Lc)
    (hθ : θ = (j₀ : ℝ) / q + β) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hM : 0 < M) (hN : 0 < N) (hX : 18 ≤ M * N)
    {g f : D.J → ℕ} (hg1 : D.Y ≤ aProd g) (hg4 : (aProd g : ℝ) ≤ 4 * D.Y)
    (hf1 : D.Y ≤ aProd f) (hf4 : (aProd f : ℝ) ≤ 4 * D.Y)
    {P P' : ℕ × ℕ} (hm1 : M < P.1) (hm2 : (P.1 : ℝ) ≤ 2 * M) (hn1 : N < P.2) (hn2 : (P.2 : ℝ) ≤ 2 * N)
    (hr1 : M < P'.1) (hr2 : (P'.1 : ℝ) ≤ 2 * M) (hs1 : N < P'.2) (hs2 : (P'.2 : ℝ) ≤ 2 * N) :
    ‖D.Wu θ β g P * D.Wv θ β f P' * Phi (β * D.Y) (((D.uval g P : ℝ) - (D.uval f P' : ℝ)) / D.Y)
      - D.Wuc ε β j₀ q (D.chave ε M N (g, P)) (g, P) * D.Wv θ β f P' *
        Phi (β * D.Y) ((1 + ε) ^ ((D.chave ε M N (g, P)).1 + (D.chave ε M N (g, P)).2.1 +
            (D.chave ε M N (g, P)).2.2) *
          ((M * N) * (Real.log (D.uval g P) - Real.log (D.uval f P'))))‖
      ≤ Lc ^ 2 * (4 * ε * (Lη + 4 * Real.pi * (|β| * D.Y)) +
          (Lψ + 2 * Real.pi * (|β| * D.Y)) * (576 * ε + 1296 / (M * N))) *
        janelaL (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2) := by
  have hL : 0 ≤ Lc := le_trans (abs_nonneg _) (hb 0)
  obtain ⟨wc1, wc2, w1, w16, hdif, -⟩ := celula_props hε hε1 hY hM hN hg1 hg4 hm1 hm2 hn1 hn2
  obtain ⟨-, -, w'1, w'16, -, -⟩ := celula_props hε hε1 hY hM hN hf1 hf4 hr1 hr2 hs1 hs2
  obtain ⟨hkern, hlog⟩ := geom_par D hY hM hN g f P P' (by linarith) (by linarith)
  have hwc1 : (1 : ℝ) ≤ (1 + ε) ^ ((D.chave ε M N (g, P)).1 + (D.chave ε M N (g, P)).2.1 +
      (D.chave ε M N (g, P)).2.2) := one_le_pow₀ (by linarith)
  rw [hkern, hlog]
  set w := ((aProd g : ℝ) / D.Y) * ((P.1 : ℝ) / M) * ((P.2 : ℝ) / N) with hw
  set w' := ((aProd f : ℝ) / D.Y) * ((P'.1 : ℝ) / M) * ((P'.2 : ℝ) / N) with hw'
  set c := D.chave ε M N (g, P) with hc
  set wc := (1 + ε) ^ (c.1 + c.2.1 + c.2.2) with hwc
  have hcoef0 : 0 ≤ Lc ^ 2 * (4 * ε * (Lη + 4 * Real.pi * (|β| * D.Y)) +
      (Lψ + 2 * Real.pi * (|β| * D.Y)) * (576 * ε + 1296 / (M * N))) := by
    have : 0 ≤ 1296 / (M * N) := by positivity
    positivity
  by_cases hfar : 216 < |(M * N) * (w - w')|
  · have hPhi1 : Phi (β * D.Y) ((M * N) * (w - w')) = 0 := Phi_fora _ (by linarith)
    have hPhi2 : Phi (β * D.Y) (wc * ((M * N) * (Real.log w - Real.log w'))) = 0 :=
      Phi_fora _ (nucleo_fora hX w1 w16 w'1 hwc1 hfar)
    rw [hPhi1, hPhi2]
    simp only [mul_zero, sub_zero, norm_zero]
    have : 0 ≤ janelaL (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2) := by
      unfold janelaL; split_ifs <;> norm_num
    exact mul_nonneg hcoef0 this
  · push Not at hfar
    have hjan : janelaL (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2) = 1 := by
      unfold janelaL
      rw [if_pos]
      have e : (aProd g : ℝ) * ((P.1 * P.2 : ℕ) : ℝ) - (aProd f : ℝ) * ((P'.1 * P'.2 : ℕ) : ℝ)
          = D.Y * ((M * N) * (w - w')) := by
        rw [← hkern]; unfold Dados.uval; push_cast; field_simp
      push_cast at e ⊢
      rw [e, abs_mul, abs_of_pos hY]
      nlinarith
    rw [hjan, mul_one]
    have hΔ := nucleo_aprox hLψ0 hLψ (β * D.Y) hX hε.le w1 w'1 w16 hwc1 wc1 wc2
    rw [abs_mul, abs_of_pos hY] at hΔ
    have hW := dif_Wu D hY hη0 hη1 hLη hLη0 hb hθ c g P hdif
    have h := dif_termo hL (norm_Wv_le D hη0 hη1 hb θ β f P') hW (norm_Phi_le _ _)
      (norm_Wuc_le D hη0 hη1 hb ε β j₀ q c (g, P)) hΔ
    calc _ ≤ Lc * (Lc * (4 * ε * (Lη + 4 * Real.pi * (|β| * D.Y))) +
          Lc * ((Lψ + 2 * Real.pi * (|β| * D.Y)) * (576 * ε + 1296 / (M * N)))) := h
      _ = _ := by ring

end H1Lichtman

#print axioms H1Lichtman.celula_props
#print axioms H1Lichtman.termo_erro
