/-
# Os arcos maiores: a cota com ganho na forma de `arco_total`   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo traduz `janela_Cdc_ref` na hipótese hVC
  de `arco_total`: a janela de comprimento 2πa é posta dentro da janela inteira [⌊s₀⌋, ⌊s₀⌋ + ⌈2πa⌉ + 1].

DEFINIÇÕES
  VCf = q⁶·[(θY)²(1 + (2 + 4K(1 + log K))/(2πX))·Lc²K(1 + log K)³ + (#Gs)²·Mm²·3·ER·(2N·Lc²)/(2πX)].

O QUE ESTÁ PROVADO (com as hipóteses escritas no enunciado)
  * `hVC_ok` : ∫ de |Cdc c|² na janela [−2πa(j + 1 + ω), −2πa(j + ω)] ≤ 2πa·VCf, quando a janela cabe
               em [−T + 3, T − 3], |M_ρ| ≤ Mm em [−T, T], cotaER(…) ≤ ER e N₀ ≤ 2N.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas no enunciado.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1Janelas
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

open CotaDoVazamento

/-- **hVC na forma de `arco_total`.** -/
theorem hVC_ok (D : Dados) (hx : 1 ≤ D.x) (hJ1 : ∀ j ∈ D.J, 1 ≤ j) {Lc : ℝ}
    (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1) (hb : ∀ n, |D.b n| ≤ Lc)
    {ε β M N : ℝ} {j₀ : ℤ} {q : ℕ} [NeZero q] (c : ℕ × ℕ × ℕ)
    {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Icc 1 K)
    {M₀ : ℕ} (hM0 : 1 ≤ M₀) (hMG : ∀ g ∈ D.Gc ε c, aProd g ≤ M₀) {r : ℕ} (hr : 1 ≤ r)
    {θl : ℝ} (hθY : 0 < θl * D.Y) {N₀ : ℕ} (hAn : D.Anc ε N c ⊆ Ioc N₀ (2 * N₀))
    (hN₀2 : (N₀ : ℝ) ≤ 2 * N)
    {Ke : ℕ} (hKe : 2 ≤ Ke) (hN₀ : 64 ≤ N₀) {T : ℝ} (hT : 1 ≤ T) (hTK : 2 * (T + 1) ≤ supK Ke N₀)
    {X a : ℝ} (hX : 0 < X) (haX : X ≤ a) (j ω : ℝ)
    (hjan : |(-(2 * Real.pi * a) * (j + 1 + ω))| + 2 * Real.pi * a + 3 ≤ T)
    {Mm : ℝ} (hMm : ∀ ρ₂ : ZMod q, ∀ t : ℝ, |t| ≤ T →
      ‖dpol (coefRes q (fun m => ((nuZ (zz D.ζ D.x) m : ℝ) : ℂ)) ρ₂) (D.Amc ε M c) t‖ ≤ Mm)
    {ER : ℝ} (hER : cotaER Ke N₀ (T + 1) (cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card) ≤ ER) :
    ∫ t in (-(2 * Real.pi * a) * (j + 1 + ω))..(-(2 * Real.pi * a) * (j + ω)),
        ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
      ≤ 2 * Real.pi * a * ((q : ℝ) ^ 6 * ((θl * D.Y) ^ 2 *
          ((1 + (2 + 4 * (K : ℝ) * (1 + Real.log K)) / (2 * Real.pi * X)) *
            (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))) +
        (D.Gs.card : ℝ) ^ 2 * Mm ^ 2 * (3 * ER * (2 * N * Lc ^ 2)) / (2 * Real.pi * X))) := by
  have hpi := Real.pi_pos
  have ha : 0 < a := lt_of_lt_of_le hX haX
  have h2pa : 0 < 2 * Real.pi * a := by positivity
  have hL : 0 ≤ Lc := le_trans (abs_nonneg _) (hb 0)
  set s₀ := -(2 * Real.pi * a) * (j + 1 + ω) with hs₀
  have hs₁ : -(2 * Real.pi * a) * (j + ω) = s₀ + 2 * Real.pi * a := by rw [hs₀]; ring
  rw [hs₁]
  set k₀ : ℤ := ⌊s₀⌋ with hk₀
  set n : ℕ := ⌈2 * Real.pi * a⌉₊ + 1 with hn
  have hk₀le : (k₀ : ℝ) ≤ s₀ := Int.floor_le s₀
  have hk₀gt : s₀ - 1 < (k₀ : ℝ) := by have := Int.lt_floor_add_one s₀; linarith
  have hnge : 2 * Real.pi * a + 1 ≤ (n : ℝ) := by
    rw [hn]; push_cast; linarith [Nat.le_ceil (2 * Real.pi * a)]
  have hnle : (n : ℝ) ≤ 2 * Real.pi * a + 2 := by
    rw [hn]; push_cast; linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * Real.pi * a)]
  have hsub1 : (k₀ : ℝ) ≤ s₀ := hk₀le
  have hsub2 : s₀ + 2 * Real.pi * a ≤ (k₀ : ℝ) + n := by linarith
  -- integral na janela ≤ integral na janela inteira
  have hcont : Continuous (fun t => ‖D.Cdc ε β M N j₀ q c t‖ ^ 2) :=
    (cont_Cdc D ε β M N j₀ q c).norm.pow 2
  have hmono : ∫ t in s₀..(s₀ + 2 * Real.pi * a), ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
      ≤ ∫ t in (k₀ : ℝ)..((k₀ : ℝ) + n), ‖D.Cdc ε β M N j₀ q c t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_interval hsub1 (by linarith) hsub2
    · exact Filter.Eventually.of_forall fun t => sq_nonneg _
    · exact hcont.intervalIntegrable _ _
  have hk₀T : |(k₀ : ℝ)| ≤ T := by
    rw [abs_le]; constructor
    · have := neg_abs_le s₀; linarith
    · have := le_abs_self s₀; linarith
  have hk₁T : |((k₀ : ℝ) + n)| ≤ T := by
    rw [abs_le]; constructor
    · have := neg_abs_le s₀; linarith
    · have := le_abs_self s₀; linarith
  have hMm' : ∀ ρ₂ : ZMod q, ∀ t ∈ Set.Icc (k₀ : ℝ) (k₀ + n),
      ‖dpol (coefRes q (fun m => ((nuZ (zz D.ζ D.x) m : ℝ) : ℂ)) ρ₂) (D.Amc ε M c) t‖ ≤ Mm := by
    intro ρ₂ t ht
    apply hMm ρ₂ t
    rw [abs_le] at hk₀T hk₁T ⊢
    constructor <;> linarith [ht.1, ht.2]
  have href := janela_Cdc_ref D hx hJ1 hη0 hη1 hb (ε := ε) (β := β) (M := M) (N := N) (j₀ := j₀)
    (q := q) c hK1 hK hM0 hMG hr hθY hAn hKe hN₀ hT hTK k₀ n hk₀T hk₁T hMm'
  refine hmono.trans (href.trans ?_)
  -- comparação final
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
  have hGc : ((D.Gc ε c).card : ℝ) ≤ D.Gs.card := by
    exact_mod_cast card_le_card (filter_subset _ _)
  have hERpos : 0 ≤ cotaER Ke N₀ (T + 1) (cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card) :=
    cotaER_nonneg (by linarith) (cotaB_nonneg hθY (by linarith))
  have hA : ((n : ℝ) + 4 * (K : ℝ) * (1 + Real.log K))
      ≤ 2 * Real.pi * a * (1 + (2 + 4 * (K : ℝ) * (1 + Real.log K)) / (2 * Real.pi * X)) := by
    have hB : 0 ≤ 2 + 4 * (K : ℝ) * (1 + Real.log K) := by positivity
    have := razao_janela hX haX hB
    linarith
  have hBterm : ((D.Gc ε c).card : ℝ) ^ 2 * Mm ^ 2 *
        (3 * cotaER Ke N₀ (T + 1) (cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card) * ((N₀ : ℝ) * Lc ^ 2))
      ≤ 2 * Real.pi * a * ((D.Gs.card : ℝ) ^ 2 * Mm ^ 2 * (3 * ER * (2 * N * Lc ^ 2)) / (2 * Real.pi * X)) := by
    have h1 : ((D.Gc ε c).card : ℝ) ^ 2 * Mm ^ 2 *
        (3 * cotaER Ke N₀ (T + 1) (cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card) * ((N₀ : ℝ) * Lc ^ 2))
        ≤ (D.Gs.card : ℝ) ^ 2 * Mm ^ 2 * (3 * ER * (2 * N * Lc ^ 2)) := by
      have a1 : ((D.Gc ε c).card : ℝ) ^ 2 ≤ (D.Gs.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hGc 2
      have a2 : 3 * cotaER Ke N₀ (T + 1) (cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card) ≤ 3 * ER := by
        linarith
      have a3 : (N₀ : ℝ) * Lc ^ 2 ≤ 2 * N * Lc ^ 2 := mul_le_mul_of_nonneg_right hN₀2 (sq_nonneg _)
      have a4 : 0 ≤ 3 * cotaER Ke N₀ (T + 1) (cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card) := by
        linarith
      have a5 : 0 ≤ (N₀ : ℝ) * Lc ^ 2 := by positivity
      have a6 : 3 * cotaER Ke N₀ (T + 1) (cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card) * ((N₀ : ℝ) * Lc ^ 2)
          ≤ 3 * ER * (2 * N * Lc ^ 2) := mul_le_mul a2 a3 a5 (by linarith)
      have a7 := mul_le_mul_of_nonneg_right a1 (sq_nonneg Mm)
      exact mul_le_mul a7 a6 (mul_nonneg a4 a5) (by positivity)
    have h2 : 0 ≤ (D.Gs.card : ℝ) ^ 2 * Mm ^ 2 * (3 * ER * (2 * N * Lc ^ 2)) := by
      have : 0 ≤ ER := hERpos.trans hER
      have : (0 : ℝ) ≤ N := by
        have := hN₀2; have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _; linarith
      positivity
    have h3 : (D.Gs.card : ℝ) ^ 2 * Mm ^ 2 * (3 * ER * (2 * N * Lc ^ 2))
        ≤ 2 * Real.pi * a * ((D.Gs.card : ℝ) ^ 2 * Mm ^ 2 * (3 * ER * (2 * N * Lc ^ 2)) / (2 * Real.pi * X)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ (by positivity)]
      have : 2 * Real.pi * X ≤ 2 * Real.pi * a := by nlinarith
      nlinarith
    linarith
  have hc0 : 0 ≤ Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3) := by positivity
  calc (q : ℝ) ^ 3 * ((q : ℝ) ^ 3 * ((θl * D.Y) ^ 2 * (((n : ℝ) + 4 * (K : ℝ) * (1 + Real.log K)) *
          (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))) +
        ((D.Gc ε c).card : ℝ) ^ 2 * Mm ^ 2 *
          (3 * cotaER Ke N₀ (T + 1) (cotaB r θl D.Y T M₀ (D.Gc ε c).card D.J.card) *
            ((N₀ : ℝ) * Lc ^ 2))))
      ≤ (q : ℝ) ^ 3 * ((q : ℝ) ^ 3 * ((θl * D.Y) ^ 2 * ((2 * Real.pi * a *
            (1 + (2 + 4 * (K : ℝ) * (1 + Real.log K)) / (2 * Real.pi * X))) *
          (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))) +
        2 * Real.pi * a * ((D.Gs.card : ℝ) ^ 2 * Mm ^ 2 * (3 * ER * (2 * N * Lc ^ 2)) / (2 * Real.pi * X)))) := by
        gcongr
    _ = _ := by ring

end H1Lichtman

#print axioms H1Lichtman.hVC_ok
