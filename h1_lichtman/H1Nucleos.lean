/-
# Os núcleos de Fourier da seção 6 de Lichtman, deslocamento 2   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean". Este arquivo: a decomposição (6.15) de Lichtman
  (arXiv 2611.28392) de 1_{t = 2(a − b)} em arcos maiores e menores, no deslocamento 2.

DEFINIÇÕES
  ee t           = exp(2πit).
  psi1 u         = S(9 − |u|), S = `Real.smoothTransition`: suave, 0 ≤ ψ₁ ≤ 1, ψ₁ = 1 em [−8, 8],
                   ψ₁ = 0 fora de (−9, 9)  (o corte ψ₁ de Lichtman (6.15), igual a 1 em [−8, 8]
                   porque no deslocamento 2 |t| = 2|a − b| ≤ 6Y).
  raio L A₀ Y    = 2L^{A₀}/Y.
  arcoMaior L A₀ Y = {θ : |θ − j/q| ≤ 2L^{A₀}/Y para algum 1 ≤ q ≤ L^{A₀}, j ∈ ℤ, mdc(j, q) = 1}
                   (restrito a [0, 1] é o 𝔐 de (6.15)).
  fase t a b     = t + 2b − 2a.
  Hmaj L A₀ Y t a b = ψ₁(t/Y)·∫₀¹ 1_𝔐(θ)·e(θ·fase) dθ,   Hmin = o mesmo com 1_{𝔐ᶜ}.

O QUE ESTÁ PROVADO (sem hipótese)
  * `integral_ee_int` : ∫₀¹ e(θk) dθ = [k = 0] para k inteiro.
  * `Hmaj_add_Hmin`   : Hmaj + Hmin = ψ₁(t/Y)·[fase t a b = 0].
  * `bruto_eq`        : se Y ≤ a, b ≤ 4Y (reais positivos), [fase t a b = 0] = Hmaj + Hmin.
  * `vol_arcoMaior_le`: medida(𝔐 ∩ [0, 1]) ≤ 16·L^{3A₀}/Y  (L ≥ 1, A₀ > 0, Y > 0).
  * `norm_Hmaj_le`    : ‖Hmaj‖ ≤ 16·L^{3A₀}/Y.   `norm_Hmin_le` : ‖Hmin‖ ≤ 1.
  * `Hmaj_fora`       : |t| ≥ 9Y ⟹ Hmaj = 0.

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses; as definições são as de Lichtman (6.15)–(6.16), com a − b trocado por 2(a − b).
-/
import H1Divisores
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

open MeasureTheory Set

namespace H1Lichtman

/-! ## 1. e(t) e a ortogonalidade -/

/-- `e(t) = exp(2πit)`. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

theorem norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  rw [Complex.norm_exp]
  simp

theorem continuous_ee : Continuous ee := by
  unfold ee
  fun_prop

theorem integral_ee_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..1, ee (θ * k) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [ee]
  · rw [if_neg hk]
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
      simp [hpi, Complex.I_ne_zero, hk']
    have e : ∀ θ : ℝ, ee (θ * k) = Complex.exp ((2 * Real.pi * Complex.I * k) * θ) := by
      intro θ; unfold ee; congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I * k) * ((1 : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; congr 1; push_cast; ring
    have h0 : Complex.exp ((2 * Real.pi * Complex.I * k) * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [h1, h0, sub_self, zero_div]

/-! ## 2. O corte ψ₁ -/

/-- O corte ψ₁: suave, par, igual a 1 em [−8, 8] e 0 fora de (−9, 9). -/
noncomputable def psi1 (u : ℝ) : ℝ := Real.smoothTransition (9 - |u|)

theorem psi1_nonneg (u : ℝ) : 0 ≤ psi1 u := Real.smoothTransition.nonneg _

theorem psi1_le_one (u : ℝ) : psi1 u ≤ 1 := Real.smoothTransition.le_one _

theorem psi1_eq_one {u : ℝ} (h : |u| ≤ 8) : psi1 u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem psi1_eq_zero {u : ℝ} (h : 9 ≤ |u|) : psi1 u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem norm_psi1_le (u : ℝ) : ‖(psi1 u : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psi1_nonneg u)]
  exact psi1_le_one u

/-! ## 3. Os arcos maiores -/

/-- Raio dos arcos maiores, `2L^{A₀}/Y`. -/
noncomputable def raio (L A₀ Y : ℝ) : ℝ := 2 * L ^ A₀ / Y

/-- Os arcos maiores de (6.15). -/
def arcoMaior (L A₀ Y : ℝ) : Set ℝ :=
  ⋃ q : ℕ, ⋃ j : ℤ,
    {θ | (1 ≤ q ∧ (q : ℝ) ≤ L ^ A₀ ∧ IsCoprime j (q : ℤ)) ∧ |θ - j / q| ≤ raio L A₀ Y}

theorem arcoMaior_mens (L A₀ Y : ℝ) : MeasurableSet (arcoMaior L A₀ Y) := by
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun j => ?_
  rw [Set.setOf_and]
  refine (MeasurableSet.const _).inter ?_
  exact measurableSet_le (by fun_prop) measurable_const

theorem vol_arcoMaior_le {L A₀ Y : ℝ} (hL : 1 ≤ L) (hA : 0 < A₀) (hY : 0 < Y) :
    (volume (arcoMaior L A₀ Y ∩ Set.Icc 0 1)).toReal ≤ 16 * L ^ (3 * A₀) / Y := by
  set r := raio L A₀ Y with hr
  have hLA : 1 ≤ L ^ A₀ := Real.one_le_rpow hL hA.le
  have hL3 : L ^ (3 * A₀) = L ^ A₀ * L ^ A₀ * L ^ A₀ := by
    rw [show 3 * A₀ = A₀ + A₀ + A₀ by ring, Real.rpow_add (by linarith), Real.rpow_add (by linarith)]
  by_cases hr1 : 1 ≤ r
  · -- caso trivial: medida ≤ 1
    have hvol : (volume (arcoMaior L A₀ Y ∩ Set.Icc 0 1)).toReal ≤ 1 := by
      have h1 : volume (arcoMaior L A₀ Y ∩ Set.Icc (0 : ℝ) 1) ≤ volume (Set.Icc (0 : ℝ) 1) :=
        measure_mono Set.inter_subset_right
      rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h1
      have := ENNReal.toReal_mono ENNReal.one_ne_top h1
      simpa using this
    have hY2 : Y ≤ 2 * L ^ A₀ := by
      rw [hr, raio, le_div_iff₀ hY] at hr1; linarith
    have : 1 ≤ 16 * L ^ (3 * A₀) / Y := by
      rw [le_div_iff₀ hY, hL3]
      nlinarith [mul_le_mul hLA hLA zero_le_one (by linarith)]
    linarith
  · push Not at hr1
    have hr0 : 0 ≤ r := by rw [hr, raio]; positivity
    set Q₀ := ⌊L ^ A₀⌋₊ with hQ₀
    have hQ₀le : (Q₀ : ℝ) ≤ L ^ A₀ := Nat.floor_le (by linarith)
    set S : Finset (ℕ × ℤ) := Finset.Icc 1 Q₀ ×ˢ Finset.Icc (-(Q₀ : ℤ)) (2 * Q₀) with hS
    have hsub : arcoMaior L A₀ Y ∩ Set.Icc 0 1
        ⊆ ⋃ i ∈ S, Set.Icc ((i.2 : ℝ) / i.1 - r) ((i.2 : ℝ) / i.1 + r) := by
      intro θ ⟨hθ, hθ01⟩
      simp only [arcoMaior, Set.mem_iUnion, Set.mem_setOf_eq] at hθ
      obtain ⟨q, j, ⟨hq1, hqL, -⟩, hdist⟩ := hθ
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      have hqQ : q ≤ Q₀ := Nat.le_floor hqL
      have hab := abs_le.mp hdist
      have hθ0 := hθ01.1
      have hθ1 := hθ01.2
      -- j/q ∈ (−1, 2), logo −q < j < 2q
      have hj1 : -(q : ℝ) < j := by
        have : (j : ℝ) / q > -1 := by linarith
        rwa [gt_iff_lt, lt_div_iff₀ hq0, neg_one_mul] at this
      have hj2 : (j : ℝ) < 2 * q := by
        have : (j : ℝ) / q < 2 := by linarith
        rwa [div_lt_iff₀ hq0] at this
      have hj1' : -(Q₀ : ℤ) ≤ j := by
        have : -(q : ℤ) < j := by exact_mod_cast hj1
        have : (q : ℤ) ≤ Q₀ := by exact_mod_cast hqQ
        omega
      have hj2' : j ≤ 2 * (Q₀ : ℤ) := by
        have : j < 2 * (q : ℤ) := by exact_mod_cast hj2
        have : (q : ℤ) ≤ Q₀ := by exact_mod_cast hqQ
        omega
      simp only [Set.mem_iUnion]
      refine ⟨(q, j), ?_, ?_⟩
      · rw [hS, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨hq1, hqQ⟩, hj1', hj2'⟩
      · exact ⟨by linarith, by linarith⟩
    have hmeas : volume (arcoMaior L A₀ Y ∩ Set.Icc 0 1)
        ≤ ∑ i ∈ S, volume (Set.Icc ((i.2 : ℝ) / i.1 - r) ((i.2 : ℝ) / i.1 + r)) :=
      (measure_mono hsub).trans (measure_biUnion_finset_le S _)
    have hcada : ∀ i ∈ S, volume (Set.Icc ((i.2 : ℝ) / i.1 - r) ((i.2 : ℝ) / i.1 + r))
        = ENNReal.ofReal (2 * r) := by
      intro i _
      rw [Real.volume_Icc]; congr 1; ring
    rw [Finset.sum_congr rfl hcada] at hmeas
    have hfin : ∀ i ∈ S, ENNReal.ofReal (2 * r) ≠ ⊤ := fun _ _ => ENNReal.ofReal_ne_top
    have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hmeas
    rw [ENNReal.toReal_sum hfin] at hreal
    simp only [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * r), Finset.sum_const,
      nsmul_eq_mul] at hreal
    have hcard : (S.card : ℝ) ≤ 4 * (L ^ A₀) ^ 2 := by
      rw [hS, Finset.card_product, Nat.card_Icc, Int.card_Icc]
      have hQ1 : 1 ≤ Q₀ := Nat.le_floor (by exact_mod_cast hLA)
      have e : (2 * (Q₀ : ℤ) + 1 - -(Q₀ : ℤ)).toNat = 3 * Q₀ + 1 := by omega
      rw [e, Nat.add_sub_cancel]
      push_cast
      have hQr : (1 : ℝ) ≤ Q₀ := by exact_mod_cast hQ1
      nlinarith
    calc (volume (arcoMaior L A₀ Y ∩ Set.Icc 0 1)).toReal
        ≤ (S.card : ℝ) * (2 * r) := hreal
      _ ≤ 4 * (L ^ A₀) ^ 2 * (2 * r) := mul_le_mul_of_nonneg_right hcard (by linarith)
      _ = 16 * L ^ (3 * A₀) / Y := by
          rw [hr, raio, hL3]; field_simp; ring

/-! ## 4. Os núcleos -/

/-- A fase do deslocamento 2: `t + 2b − 2a`. -/
def fase (t a b : ℤ) : ℤ := t + 2 * b - 2 * a

/-- `H^maj(t; a, b) = ψ₁(t/Y)·∫_𝔐 e(θ(t + 2b − 2a)) dθ`. -/
noncomputable def Hmaj (L A₀ Y : ℝ) (t a b : ℤ) : ℂ :=
  (psi1 (t / Y) : ℂ) *
    ∫ θ in (0 : ℝ)..1, (arcoMaior L A₀ Y).indicator (fun θ => ee (θ * fase t a b)) θ

/-- `H^min(t; a, b) = ψ₁(t/Y)·∫_𝔪 e(θ(t + 2b − 2a)) dθ`. -/
noncomputable def Hmin (L A₀ Y : ℝ) (t a b : ℤ) : ℂ :=
  (psi1 (t / Y) : ℂ) *
    ∫ θ in (0 : ℝ)..1, (arcoMaior L A₀ Y)ᶜ.indicator (fun θ => ee (θ * fase t a b)) θ

theorem intInd {s : Set ℝ} (hs : MeasurableSet s) (k : ℤ) :
    IntervalIntegrable (s.indicator (fun θ => ee (θ * k))) volume 0 1 := by
  have hc : Continuous (fun θ : ℝ => ee (θ * k)) := continuous_ee.comp (by fun_prop)
  have h := hc.intervalIntegrable (μ := volume) 0 1
  exact ⟨h.1.indicator hs, h.2.indicator hs⟩

theorem Hmaj_add_Hmin (L A₀ Y : ℝ) (t a b : ℤ) :
    Hmaj L A₀ Y t a b + Hmin L A₀ Y t a b
      = (psi1 (t / Y) : ℂ) * (if fase t a b = 0 then 1 else 0) := by
  unfold Hmaj Hmin
  rw [← mul_add, ← intervalIntegral.integral_add (intInd (arcoMaior_mens L A₀ Y) _)
    (intInd (arcoMaior_mens L A₀ Y).compl _), ← integral_ee_int]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  exact congrFun (Set.indicator_self_add_compl _ _) θ

/-- **O indicador bruto se decompõe** quando `a, b ∈ [Y, 4Y]`. -/
theorem bruto_eq {L A₀ Y : ℝ} (hY : 0 < Y) {t a b : ℤ}
    (ha1 : Y ≤ a) (ha2 : (a : ℝ) ≤ 4 * Y) (hb1 : Y ≤ b) (hb2 : (b : ℝ) ≤ 4 * Y) :
    (if fase t a b = 0 then (1 : ℂ) else 0) = Hmaj L A₀ Y t a b + Hmin L A₀ Y t a b := by
  rw [Hmaj_add_Hmin]
  by_cases h : fase t a b = 0
  · have ht : (t : ℝ) = 2 * a - 2 * b := by
      have : t = 2 * a - 2 * b := by unfold fase at h; omega
      exact_mod_cast this
    have hle : |(t : ℝ) / Y| ≤ 8 := by
      rw [abs_div, abs_of_pos hY, div_le_iff₀ hY, ht, abs_le]
      constructor <;> linarith
    rw [if_pos h, psi1_eq_one hle]; simp
  · rw [if_neg h, mul_zero]

theorem norm_int_ind_le {s : Set ℝ} (hs : MeasurableSet s) (k : ℤ) :
    ‖∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ee (θ * k)) θ‖
      ≤ (volume (s ∩ Set.Icc 0 1)).toReal := by
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := s.indicator (fun θ => ee (θ * k))) (zero_le_one : (0 : ℝ) ≤ 1)
  have e : ∀ θ, ‖s.indicator (fun θ => ee (θ * k)) θ‖ = s.indicator (fun _ => (1 : ℝ)) θ := by
    intro θ
    rw [norm_indicator_eq_indicator_norm]
    congr 1; ext θ'; exact norm_ee _
  simp_rw [e] at h1
  have hR : ∫ θ in (0 : ℝ)..1, s.indicator (fun _ => (1 : ℝ)) θ
      = (volume (Set.Ioc (0 : ℝ) 1 ∩ s)).toReal := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hs, setIntegral_const]
    simp [Measure.real]
  rw [hR] at h1
  refine h1.trans ?_
  have hsub : Set.Ioc (0 : ℝ) 1 ∩ s ⊆ s ∩ Set.Icc 0 1 := by
    intro θ ⟨h1, h2⟩; exact ⟨h2, Set.Ioc_subset_Icc_self h1⟩
  have hfin : volume (s ∩ Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  exact ENNReal.toReal_mono hfin (measure_mono hsub)

theorem norm_Hmaj_le {L A₀ Y : ℝ} (hL : 1 ≤ L) (hA : 0 < A₀) (hY : 0 < Y) (t a b : ℤ) :
    ‖Hmaj L A₀ Y t a b‖ ≤ 16 * L ^ (3 * A₀) / Y := by
  unfold Hmaj
  rw [norm_mul]
  have h2 := (norm_int_ind_le (arcoMaior_mens L A₀ Y) (fase t a b)).trans (vol_arcoMaior_le hL hA hY)
  calc ‖(psi1 (t / Y) : ℂ)‖ * ‖∫ θ in (0 : ℝ)..1,
        (arcoMaior L A₀ Y).indicator (fun θ => ee (θ * fase t a b)) θ‖
      ≤ 1 * (16 * L ^ (3 * A₀) / Y) := mul_le_mul (norm_psi1_le _) h2 (norm_nonneg _) zero_le_one
    _ = 16 * L ^ (3 * A₀) / Y := one_mul _

theorem norm_Hmin_le (L A₀ Y : ℝ) (t a b : ℤ) : ‖Hmin L A₀ Y t a b‖ ≤ 1 := by
  unfold Hmin
  rw [norm_mul]
  have h2 := norm_int_ind_le (arcoMaior_mens L A₀ Y).compl (fase t a b)
  have h3 : (volume ((arcoMaior L A₀ Y)ᶜ ∩ Set.Icc (0 : ℝ) 1)).toReal ≤ 1 := by
    have h1 : volume ((arcoMaior L A₀ Y)ᶜ ∩ Set.Icc (0 : ℝ) 1) ≤ volume (Set.Icc (0 : ℝ) 1) :=
      measure_mono Set.inter_subset_right
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h1
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  calc ‖(psi1 (t / Y) : ℂ)‖ * ‖∫ θ in (0 : ℝ)..1,
        (arcoMaior L A₀ Y)ᶜ.indicator (fun θ => ee (θ * fase t a b)) θ‖
      ≤ 1 * 1 := mul_le_mul (norm_psi1_le _) (h2.trans h3) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul _

/-- Fora de `|t| < 9Y` o núcleo dos arcos maiores é zero. -/
theorem Hmaj_fora {L A₀ Y : ℝ} (hY : 0 < Y) {t a b : ℤ} (ht : 9 * Y ≤ |(t : ℝ)|) :
    Hmaj L A₀ Y t a b = 0 := by
  unfold Hmaj
  have : 9 ≤ |(t : ℝ) / Y| := by
    rw [abs_div, abs_of_pos hY, le_div_iff₀ hY]; linarith
  rw [psi1_eq_zero this]; simp

end H1Lichtman

#print axioms H1Lichtman.integral_ee_int
#print axioms H1Lichtman.Hmaj_add_Hmin
#print axioms H1Lichtman.bruto_eq
#print axioms H1Lichtman.vol_arcoMaior_le
#print axioms H1Lichtman.norm_Hmaj_le
#print axioms H1Lichtman.norm_Hmin_le
#print axioms H1Lichtman.Hmaj_fora
