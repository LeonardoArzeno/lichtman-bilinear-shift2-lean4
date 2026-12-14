/-
# O peso trapezoidal, a sua transformada de Mellin e a soma suavizada como integral   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "use a GRH da openai para provar a Prop81". Este arquivo prepara a fórmula de
  Perron suavizada usada para passar da cota de 1/L(s, χ) à cota da soma de μ·R_z·χ.

DEFINIÇÕES
  peso U V h t  = (max(V−t,0) − max(V−h−t,0) − max(U+h−t,0) + max(U−t,0))/h
                  (0 fora de (U, V), 1 em [U+h, V−h], rampas lineares de largura h).
  pesoM U V h s = (U^{s+1} − (U+h)^{s+1} − (V−h)^{s+1} + V^{s+1}) / (h·s·(s+1)).

O QUE ESTÁ PROVADO (com 0 < U, 0 < h, U + h ≤ V − h)
  * `peso_esq`, `peso_dir`, `peso_rampa1`, `peso_meio`, `peso_rampa2`, `peso_mem` : os valores do peso;
    0 ≤ peso ≤ 1.
  * `mellin_peso`       : a transformada de Mellin do peso é pesoM (s ≠ 0, s ≠ −1).
  * `norm_pesoM_le`     : |pesoM(σ+iy)| ≤ 16·V^{σ+1}/h · (1+y²)^{−1}  para σ ≥ 1/2.
  * `differentiableOn_pesoM` : pesoM é holomorfa em Re s > 0.
  * `inversao_peso`     : ∫ x^{−(σ+iy)} pesoM(σ+iy) dy = 2π·peso(x)   (x > 0, σ ≥ 1/2).
  * `representacao`     : |a| ≤ 1, σ > 1 ⟹
                          2π·Σ_n a(n)·peso(n) = ∫ L(a, σ+iy)·pesoM(σ+iy) dy.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas; a inversão de Mellin é `mellinInv_mellin_eq` do Mathlib.
-/
import H1GRHEuler2
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open Complex MeasureTheory
open scoped Real

namespace H1Lichtman

/-- O peso trapezoidal. -/
noncomputable def peso (U V h t : ℝ) : ℝ :=
  (max (V - t) 0 - max (V - h - t) 0 - max (U + h - t) 0 + max (U - t) 0) / h

/-- A transformada de Mellin explícita do peso trapezoidal. -/
noncomputable def pesoM (U V h : ℝ) (s : ℂ) : ℂ :=
  (((U : ℝ) : ℂ) ^ (s + 1) - ((U + h : ℝ) : ℂ) ^ (s + 1) - ((V - h : ℝ) : ℂ) ^ (s + 1) +
    ((V : ℝ) : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

/-! ## Os valores do peso -/

section Valores

variable {U V h : ℝ}

theorem peso_esq (hh : 0 < h) (hUV : U + h ≤ V - h) {t : ℝ} (ht : t ≤ U) : peso U V h t = 0 := by
  unfold peso
  rw [max_eq_left (show (0 : ℝ) ≤ V - t by linarith),
    max_eq_left (show (0 : ℝ) ≤ V - h - t by linarith),
    max_eq_left (show (0 : ℝ) ≤ U + h - t by linarith),
    max_eq_left (show (0 : ℝ) ≤ U - t by linarith)]
  rw [show V - t - (V - h - t) - (U + h - t) + (U - t) = 0 by ring, zero_div]

theorem peso_dir (hh : 0 < h) (hUV : U + h ≤ V - h) {t : ℝ} (ht : V ≤ t) : peso U V h t = 0 := by
  unfold peso
  rw [max_eq_right (show V - t ≤ 0 by linarith), max_eq_right (show V - h - t ≤ 0 by linarith),
    max_eq_right (show U + h - t ≤ 0 by linarith), max_eq_right (show U - t ≤ 0 by linarith)]
  simp

theorem peso_rampa1 (hh : 0 < h) (hUV : U + h ≤ V - h) {t : ℝ} (h1 : U ≤ t) (h2 : t ≤ U + h) :
    peso U V h t = (t - U) / h := by
  unfold peso
  rw [max_eq_left (show (0 : ℝ) ≤ V - t by linarith),
    max_eq_left (show (0 : ℝ) ≤ V - h - t by linarith),
    max_eq_left (show (0 : ℝ) ≤ U + h - t by linarith), max_eq_right (show U - t ≤ 0 by linarith)]
  congr 1; ring

theorem peso_meio (hh : 0 < h) (hUV : U + h ≤ V - h) {t : ℝ} (h1 : U + h ≤ t) (h2 : t ≤ V - h) :
    peso U V h t = 1 := by
  unfold peso
  rw [max_eq_left (show (0 : ℝ) ≤ V - t by linarith),
    max_eq_left (show (0 : ℝ) ≤ V - h - t by linarith),
    max_eq_right (show U + h - t ≤ 0 by linarith), max_eq_right (show U - t ≤ 0 by linarith)]
  rw [show V - t - (V - h - t) - 0 + 0 = h by ring, div_self hh.ne']

theorem peso_rampa2 (hh : 0 < h) (hUV : U + h ≤ V - h) {t : ℝ} (h1 : V - h ≤ t) (h2 : t ≤ V) :
    peso U V h t = (V - t) / h := by
  unfold peso
  rw [max_eq_left (show (0 : ℝ) ≤ V - t by linarith), max_eq_right (show V - h - t ≤ 0 by linarith),
    max_eq_right (show U + h - t ≤ 0 by linarith), max_eq_right (show U - t ≤ 0 by linarith)]
  congr 1; ring

theorem peso_mem (hh : 0 < h) (hUV : U + h ≤ V - h) (t : ℝ) :
    0 ≤ peso U V h t ∧ peso U V h t ≤ 1 := by
  rcases le_total t U with h1 | h1
  · rw [peso_esq hh hUV h1]; norm_num
  rcases le_total t (U + h) with h2 | h2
  · rw [peso_rampa1 hh hUV h1 h2]
    exact ⟨div_nonneg (by linarith) hh.le, (div_le_one hh).mpr (by linarith)⟩
  rcases le_total t (V - h) with h3 | h3
  · rw [peso_meio hh hUV h2 h3]; norm_num
  rcases le_total t V with h4 | h4
  · rw [peso_rampa2 hh hUV h3 h4]
    exact ⟨div_nonneg (by linarith) hh.le, (div_le_one hh).mpr (by linarith)⟩
  · rw [peso_dir hh hUV h4]; norm_num

end Valores

theorem continuous_peso (U V h : ℝ) : Continuous (peso U V h) := by
  have c1 : ∀ c : ℝ, Continuous (fun t : ℝ => max (c - t) 0) := fun c =>
    (continuous_const.sub continuous_id).max continuous_const
  unfold peso
  exact ((((c1 V).sub (c1 (V - h))).sub (c1 (U + h))).add (c1 U)).div_const h

/-! ## A transformada de Mellin -/

theorem integral_afim {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ -1)
    (α β : ℂ) :
    ∫ t in a..b, (t : ℂ) ^ (s - 1) * (α + β * t) =
      α * (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) +
        β * (((b : ℂ) ^ (s + 1) - (a : ℂ) ^ (s + 1)) / (s + 1)) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; intro h; exact absurd h.1 (not_le.mpr ha)
  have e : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * (α + β * t))
      (fun t : ℝ => α * (t : ℂ) ^ (s - 1) + β * (t : ℂ) ^ s) (Set.uIcc a b) := by
    intro t ht
    have htpos : 0 < t := by rw [Set.uIcc_of_le hab] at ht; linarith [ht.1]
    have htne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr htpos.ne'
    have hp : (t : ℂ) ^ (s - 1) * t = (t : ℂ) ^ s := by
      rw [cpow_sub _ _ htne, cpow_one, div_mul_cancel₀ _ htne]
    simp only
    rw [mul_add, ← hp]; ring
  rw [intervalIntegral.integral_congr e]
  have i1 : IntervalIntegrable (fun t : ℝ => α * (t : ℂ) ^ (s - 1)) volume a b :=
    (intervalIntegral.intervalIntegrable_cpow (Or.inr h0)).const_mul α
  have i2 : IntervalIntegrable (fun t : ℝ => β * (t : ℂ) ^ s) volume a b :=
    (intervalIntegral.intervalIntegrable_cpow (Or.inr h0)).const_mul β
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cpow (Or.inr ⟨fun h => hs0 (by linear_combination h), h0⟩),
    integral_cpow (Or.inr ⟨hs1, h0⟩), sub_add_cancel]

theorem cpow_add_um {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ((x : ℝ) : ℂ) ^ (s + 1) = (x : ℂ) * (x : ℂ) ^ s := by
  rw [cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one, mul_comm]

theorem continuousOn_integrando (U V h : ℝ) (s : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((peso U V h t : ℝ) : ℂ)) (Set.uIcc a b) := by
  intro t ht
  have htpos : 0 < t := by
    rcases le_total a b with hab | hab
    · rw [Set.uIcc_of_le hab] at ht; linarith [ht.1]
    · rw [Set.uIcc_of_ge hab] at ht; linarith [ht.1]
  apply ContinuousAt.continuousWithinAt
  exact ((continuous_ofReal.continuousAt).cpow continuousAt_const
    (ofReal_mem_slitPlane.mpr htpos)).mul
    ((continuous_ofReal.comp (continuous_peso U V h)).continuousAt)

/-- **A transformada de Mellin do peso trapezoidal.** -/
theorem mellin_peso {U V h : ℝ} (hU : 0 < U) (hh : 0 < h) (hUV : U + h ≤ V - h) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    mellin (fun t => ((peso U V h t : ℝ) : ℂ)) s = pesoM U V h s := by
  have hUV' : U ≤ V := by linarith
  unfold mellin
  simp only [smul_eq_mul]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (show Set.Ioc U V ⊆ Set.Ioi 0 from fun t ht => lt_trans hU ht.1)]
  swap
  · intro t ht
    simp only [Set.mem_diff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht
    rcases le_or_gt t U with h1 | h1
    · rw [peso_esq hh hUV h1]; simp
    · rw [peso_dir hh hUV (ht.2 h1).le]; simp
  rw [← intervalIntegral.integral_of_le hUV']
  have hp1 : 0 < U + h := by linarith
  have hp2 : 0 < V - h := by linarith
  have hp3 : 0 < V := by linarith
  have hI : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable
      (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((peso U V h t : ℝ) : ℂ)) volume a b :=
    fun a b ha hb => (continuousOn_integrando U V h s ha hb).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI U (U + h) hU hp1)
      (hI (U + h) V hp1 hp3),
    ← intervalIntegral.integral_add_adjacent_intervals (hI (U + h) (V - h) hp1 hp2)
      (hI (V - h) V hp2 hp3)]
  have e1 : ∫ t in U..(U + h), (t : ℂ) ^ (s - 1) * ((peso U V h t : ℝ) : ℂ) =
      ∫ t in U..(U + h), (t : ℂ) ^ (s - 1) * (-(U : ℂ) / h + (1 / (h : ℂ)) * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [peso_rampa1 hh hUV ht.1 ht.2]
    push_cast
    ring
  have e2 : ∫ t in (U + h)..(V - h), (t : ℂ) ^ (s - 1) * ((peso U V h t : ℝ) : ℂ) =
      ∫ t in (U + h)..(V - h), (t : ℂ) ^ (s - 1) * (1 + 0 * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hUV] at ht
    rw [peso_meio hh hUV ht.1 ht.2]
    push_cast
    ring
  have e3 : ∫ t in (V - h)..V, (t : ℂ) ^ (s - 1) * ((peso U V h t : ℝ) : ℂ) =
      ∫ t in (V - h)..V, (t : ℂ) ^ (s - 1) * ((V : ℂ) / h + (-1 / (h : ℂ)) * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [peso_rampa2 hh hUV ht.1 ht.2]
    push_cast
    ring
  rw [e1, e2, e3, integral_afim hU (by linarith) hs0 hs1, integral_afim hp1 hUV hs0 hs1,
    integral_afim hp2 (by linarith) hs0 hs1]
  unfold pesoM
  rw [cpow_add_um hU, cpow_add_um hp1, cpow_add_um hp2, cpow_add_um hp3]
  generalize ((U : ℝ) : ℂ) ^ s = A
  generalize ((U + h : ℝ) : ℂ) ^ s = B
  generalize ((V - h : ℝ) : ℂ) ^ s = C
  generalize ((V : ℝ) : ℂ) ^ s = E
  have hhC : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hs1' : s + 1 ≠ 0 := fun h0 => hs1 (by linear_combination h0)
  push_cast
  field_simp
  ring

/-! ## A cota de pesoM -/

theorem norm_pesoM_le {U V h : ℝ} (hU : 0 < U) (hh : 0 < h) (hUV : U + h ≤ V - h) {s : ℂ}
    (hσ : 1 / 2 ≤ s.re) :
    ‖pesoM U V h s‖ ≤ 16 * V ^ (s.re + 1) / h * (1 + s.im ^ 2)⁻¹ := by
  have hV : 0 < V := by linarith
  have hb : ∀ x : ℝ, 0 < x → x ≤ V → ‖((x : ℝ) : ℂ) ^ (s + 1)‖ ≤ V ^ (s.re + 1) := by
    intro x hx hxV
    rw [norm_cpow_eq_rpow_re_of_pos hx, add_re, one_re]
    exact Real.rpow_le_rpow hx.le hxV (by linarith)
  have hnum : ‖((U : ℝ) : ℂ) ^ (s + 1) - ((U + h : ℝ) : ℂ) ^ (s + 1) -
      ((V - h : ℝ) : ℂ) ^ (s + 1) + ((V : ℝ) : ℂ) ^ (s + 1)‖ ≤ 4 * V ^ (s.re + 1) := by
    have b1 := hb U hU (by linarith)
    have b2 := hb (U + h) (by linarith) (by linarith)
    have b3 := hb (V - h) (by linarith) (by linarith)
    have b4 := hb V hV le_rfl
    have t1 := norm_add_le (((U : ℝ) : ℂ) ^ (s + 1) - ((U + h : ℝ) : ℂ) ^ (s + 1) -
      ((V - h : ℝ) : ℂ) ^ (s + 1)) (((V : ℝ) : ℂ) ^ (s + 1))
    have t2 := norm_sub_le (((U : ℝ) : ℂ) ^ (s + 1) - ((U + h : ℝ) : ℂ) ^ (s + 1))
      (((V - h : ℝ) : ℂ) ^ (s + 1))
    have t3 := norm_sub_le (((U : ℝ) : ℂ) ^ (s + 1)) (((U + h : ℝ) : ℂ) ^ (s + 1))
    linarith
  have hs2 : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hs12 : ‖s + 1‖ ^ 2 = (s.re + 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hle : ‖s‖ ≤ ‖s + 1‖ := by
    have : ‖s‖ ^ 2 ≤ ‖s + 1‖ ^ 2 := by rw [hs2, hs12]; nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  have hden : h * ((1 + s.im ^ 2) / 4) ≤ ‖(h : ℂ) * s * (s + 1)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hh.le
    calc (1 + s.im ^ 2) / 4 ≤ ‖s‖ ^ 2 := by rw [hs2]; nlinarith
      _ = ‖s‖ * ‖s‖ := sq _
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hdpos : 0 < h * ((1 + s.im ^ 2) / 4) := mul_pos hh (by positivity)
  unfold pesoM
  rw [norm_div]
  have hpos1 : (1 + s.im ^ 2) ≠ 0 := by positivity
  calc _ ≤ 4 * V ^ (s.re + 1) / (h * ((1 + s.im ^ 2) / 4)) :=
        div_le_div₀ (mul_nonneg (by norm_num) (Real.rpow_nonneg hV.le _)) hnum hdpos hden
    _ = 16 * V ^ (s.re + 1) / h * (1 + s.im ^ 2)⁻¹ := by
        field_simp
        ring

theorem differentiableOn_pesoM {U V h : ℝ} (hU : 0 < U) (hh : 0 < h) (hUV : U + h ≤ V - h) :
    DifferentiableOn ℂ (pesoM U V h) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hs0 : s ≠ 0 := by intro h0; rw [h0, zero_re] at hs'; exact lt_irrefl 0 hs'
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [add_re, one_re, zero_re] at this
    linarith
  have hc : ∀ x : ℝ, 0 < x → DifferentiableAt ℂ (fun w : ℂ => ((x : ℝ) : ℂ) ^ (w + 1)) s :=
    fun x hx => (differentiableAt_id.add_const (1 : ℂ)).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  have hnum := (((hc U hU).sub (hc (U + h) (by linarith))).sub (hc (V - h) (by linarith))).add
    (hc V (by linarith))
  have hden : DifferentiableAt ℂ (fun w : ℂ => (h : ℂ) * w * (w + 1)) s := by fun_prop
  have hne : (h : ℂ) * s * (s + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hh.ne') hs0) hs1
  exact (hnum.div hden hne).differentiableWithinAt

theorem linha_re (σ y : ℝ) : ((σ : ℂ) + (y : ℂ) * I).re = σ := by simp

theorem linha_im (σ y : ℝ) : ((σ : ℂ) + (y : ℂ) * I).im = y := by simp

theorem linha_ne_zero {σ : ℝ} (hσ : 0 < σ) (y : ℝ) : (σ : ℂ) + (y : ℂ) * I ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  rw [linha_re, zero_re] at this
  linarith

theorem linha_ne_neg_one {σ : ℝ} (hσ : 0 < σ) (y : ℝ) : (σ : ℂ) + (y : ℂ) * I ≠ -1 := by
  intro h0
  have := congrArg Complex.re h0
  rw [linha_re] at this
  simp at this
  linarith

theorem continuous_pesoM_linha {U V h : ℝ} (hU : 0 < U) (hh : 0 < h) (hUV : U + h ≤ V - h)
    {σ : ℝ} (hσ : 0 < σ) : Continuous (fun y : ℝ => pesoM U V h ((σ : ℂ) + (y : ℂ) * I)) := by
  have hc : Continuous (fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) := by fun_prop
  refine (differentiableOn_pesoM hU hh hUV).continuousOn.comp_continuous hc (fun y => ?_)
  show 0 < ((σ : ℂ) + (y : ℂ) * I).re
  rw [linha_re]; exact hσ

theorem integrable_pesoM {U V h : ℝ} (hU : 0 < U) (hh : 0 < h) (hUV : U + h ≤ V - h) {σ : ℝ}
    (hσ : 1 / 2 ≤ σ) : Integrable (fun y : ℝ => pesoM U V h ((σ : ℂ) + (y : ℂ) * I)) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (16 * V ^ (σ + 1) / h))
    (continuous_pesoM_linha hU hh hUV (by linarith)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have := norm_pesoM_le hU hh hUV (s := (σ : ℂ) + (y : ℂ) * I) (by rw [linha_re]; exact hσ)
  rw [linha_re, linha_im] at this
  exact this

theorem mellinConvergent_peso {U V h : ℝ} (hU : 0 < U) (hh : 0 < h) (hUV : U + h ≤ V - h)
    (s : ℂ) : MellinConvergent (fun t => ((peso U V h t : ℝ) : ℂ)) s := by
  unfold MellinConvergent
  have hUV' : U ≤ V := by linarith
  have hIcc : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((peso U V h t : ℝ) : ℂ))
      (Set.Icc U V) := by
    have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((peso U V h t : ℝ) : ℂ))
        (Set.Icc U V) := by
      have := continuousOn_integrando U V h s hU (show 0 < V by linarith)
      rwa [Set.uIcc_of_le hUV'] at this
    simp only [smul_eq_mul]
    exact hc.integrableOn_Icc
  refine hIcc.of_forall_sdiff_eq_zero measurableSet_Ioi (fun t ht => ?_)
  simp only [Set.mem_diff, Set.mem_Ioi, Set.mem_Icc, not_and, not_le] at ht
  rcases le_or_gt t U with h1 | h1
  · rw [peso_esq hh hUV h1]; simp
  · rw [peso_dir hh hUV (ht.2 h1.le).le]; simp

theorem verticalIntegrable_peso {U V h : ℝ} (hU : 0 < U) (hh : 0 < h) (hUV : U + h ≤ V - h)
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Complex.VerticalIntegrable (mellin (fun t => ((peso U V h t : ℝ) : ℂ))) σ := by
  unfold Complex.VerticalIntegrable
  have hσ0 : 0 < σ := by linarith
  have e : (fun y : ℝ => mellin (fun t => ((peso U V h t : ℝ) : ℂ)) ((σ : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ => pesoM U V h ((σ : ℂ) + (y : ℂ) * I) := by
    funext y
    exact mellin_peso hU hh hUV (linha_ne_zero hσ0 y) (linha_ne_neg_one hσ0 y)
  rw [e]
  exact integrable_pesoM hU hh hUV hσ

/-- **Inversão de Mellin para o peso.** -/
theorem inversao_peso {U V h : ℝ} (hU : 0 < U) (hh : 0 < h) (hUV : U + h ≤ V - h) {σ : ℝ}
    (hσ : 1 / 2 ≤ σ) {x : ℝ} (hx : 0 < x) :
    ∫ y : ℝ, ((x : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) * pesoM U V h ((σ : ℂ) + (y : ℂ) * I) =
      2 * π * ((peso U V h x : ℝ) : ℂ) := by
  have hσ0 : 0 < σ := by linarith
  have hm := mellinInv_mellin_eq σ (fun t => ((peso U V h t : ℝ) : ℂ)) hx
    (mellinConvergent_peso hU hh hUV _) (verticalIntegrable_peso hU hh hUV hσ)
    ((continuous_ofReal.comp (continuous_peso U V h)).continuousAt)
  unfold mellinInv at hm
  have hcongr : ∀ y : ℝ, ((x : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) •
      mellin (fun t => ((peso U V h t : ℝ) : ℂ)) ((σ : ℂ) + (y : ℂ) * I) =
      ((x : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) * pesoM U V h ((σ : ℂ) + (y : ℂ) * I) := by
    intro y
    rw [smul_eq_mul, mellin_peso hU hh hUV (linha_ne_zero hσ0 y) (linha_ne_neg_one hσ0 y)]
  simp_rw [hcongr] at hm
  rw [Complex.real_smul] at hm
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  set J := ∫ y : ℝ, ((x : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) *
    pesoM U V h ((σ : ℂ) + (y : ℂ) * I) with hJ
  rw [← hm]
  push_cast
  field_simp

/-! ## A soma suavizada como integral na reta Re s = σ -/

/-- **Representação**: `2π Σ a(n) w(n) = ∫ L(a, σ+iy) ŵ(σ+iy) dy` para σ > 1. -/
theorem representacao {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {U V h : ℝ} (hU : 0 < U) (hh : 0 < h)
    (hUV : U + h ≤ V - h) {σ : ℝ} (hσ : 1 < σ) :
    2 * π * ∑' n : ℕ, a n * ((peso U V h n : ℝ) : ℂ) =
      ∫ y : ℝ, LSeries a ((σ : ℂ) + (y : ℂ) * I) * pesoM U V h ((σ : ℂ) + (y : ℂ) * I) := by
  have hσ2 : 1 / 2 ≤ σ := by linarith
  have hσ0 : 0 < σ := by linarith
  set F : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term a ((σ : ℂ) + (y : ℂ) * I) n * pesoM U V h ((σ : ℂ) + (y : ℂ) * I) with hF
  have hP := integrable_pesoM hU hh hUV hσ2
  have hnt : ∀ (n : ℕ) (y : ℝ), ‖LSeries.term a ((σ : ℂ) + (y : ℂ) * I) n‖ =
      ‖LSeries.term a (σ : ℂ) n‖ := by
    intro n y
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, linha_re, ofReal_re]
  have hcont : ∀ n, Continuous (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [hF, LSeries.term_zero, zero_mul]; exact continuous_const
    · simp only [hF, LSeries.term_of_ne_zero hn]
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      refine (continuous_const.div ?_ (fun y => ?_)).mul (continuous_pesoM_linha hU hh hUV hσ0)
      · exact (continuous_const.add (continuous_ofReal.mul continuous_const)).const_cpow
          (Or.inl hn')
      · intro h0
        exact hn' ((cpow_eq_zero_iff _ _).mp h0).1
  have hint : ∀ n, Integrable (F n) := by
    intro n
    refine Integrable.mono' hP.norm (hcont n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [hF, norm_mul]
    have h1 : ‖LSeries.term a ((σ : ℂ) + (y : ℂ) * I) n‖ ≤ 1 := by
      rw [LSeries.norm_term_eq, linha_re]
      split_ifs with hn
      · norm_num
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hpow : 1 ≤ (n : ℝ) ^ σ := Real.one_le_rpow hn1 hσ0.le
        rw [div_le_one (by linarith)]
        linarith [ha n]
    calc _ ≤ 1 * ‖pesoM U V h ((σ : ℂ) + (y : ℂ) * I)‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = _ := one_mul _
  have hsum : Summable (fun n => ∫ y, ‖F n y‖) := by
    have e : ∀ n, ∫ y, ‖F n y‖ =
        ‖LSeries.term a (σ : ℂ) n‖ * ∫ y : ℝ, ‖pesoM U V h ((σ : ℂ) + (y : ℂ) * I)‖ := by
      intro n
      have hfun : (fun y : ℝ => ‖F n y‖) = fun y : ℝ => ‖LSeries.term a (σ : ℂ) n‖ *
          ‖pesoM U V h ((σ : ℂ) + (y : ℂ) * I)‖ := by
        funext y; simp only [hF, norm_mul, hnt]
      rw [hfun, integral_const_mul]
    rw [show (fun n => ∫ y, ‖F n y‖) = fun n => ‖LSeries.term a (σ : ℂ) n‖ *
        ∫ y : ℝ, ‖pesoM U V h ((σ : ℂ) + (y : ℂ) * I)‖ from funext e]
    exact (summable_norm_term ha (by rw [ofReal_re]; exact hσ)).mul_right _
  have h1 := integral_tsum_of_summable_integral_norm hint hsum
  have h2 : ∀ y, ∑' n, F n y =
      LSeries a ((σ : ℂ) + (y : ℂ) * I) * pesoM U V h ((σ : ℂ) + (y : ℂ) * I) := by
    intro y; simp only [hF]; rw [tsum_mul_right]; rfl
  have h3 : ∀ n, ∫ y, F n y = 2 * π * (a n * ((peso U V h n : ℝ) : ℂ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [hF, LSeries.term_zero, zero_mul, integral_zero]
      rw [peso_esq hh hUV (by simp; linarith)]; simp
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have e : ∀ y : ℝ, F n y = a n * ((((n : ℕ) : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) *
          pesoM U V h ((σ : ℂ) + (y : ℂ) * I)) := by
        intro y
        simp only [hF, LSeries.term_of_ne_zero hn, ofReal_natCast, cpow_neg]
        ring
      simp_rw [e]
      rw [integral_const_mul, inversao_peso hU hh hUV hσ2 hnpos]
      ring
  simp_rw [h2] at h1
  rw [← h1]
  simp_rw [h3]
  rw [tsum_mul_left]

end H1Lichtman

#print axioms H1Lichtman.mellin_peso
#print axioms H1Lichtman.norm_pesoM_le
#print axioms H1Lichtman.inversao_peso
#print axioms H1Lichtman.representacao
